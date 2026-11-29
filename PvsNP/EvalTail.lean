import PvsNP.ReencodeD23
import PvsNP.SeamShift

/-!
# E18 · tail-tolerant 入口（右带允许任意尾巴 `T`）

E17 的 `seamSh_run` 出口右带 = `hx :: hw^{mb+1} ++ [hz] ++ (hw :: r)` ——
`roundIn` 形状**但右带多了尾巴**。`roundIn` 的右带到 `[hz]` 就截断，所以
`seamFull_run`（`hsh : sh.run … = roundIn a n L'`）不可满足。

本文件：

* `scan_list_tail` / `streamEndTail_run`：**收尾相天然吃尾巴** —— `streamEnd`
  状态 `0` 只扫 `{hw,hx}` 流、遇第一个 `hz` 转状态 `1`、下一步 halt（`state 9`），
  全程不看 `hz` 之后的格。所以把入口右带写成 `… ++ (hz :: T)`，出口右带就是
  原封不动的 `T`（显式）。这条是真定理、无附加前提。
* `polyEvalTail_run`：迭代 + 收尾的「尾巴保持」接口。**迭代段吃不掉尾巴**
  （`mulU` 把乘积块写进 `[hz]` 右侧的空白里，入口有尾巴时它会把 `[hz]` 那格
  当成尾巴首格、termintor 写不进去 —— 见 `NOTES_E18_TAIL.md` §2 的实测），
  所以迭代段以一条**显式契约** `hIter` 给出：尾巴 `T` 逐字进、逐字出。
  收尾段的闭式由 `streamEndTail_run` 无条件提供。
* `seamThenEval_run`：`seamSh ▸ polyEvalTail_run`，从 E 侧接缝入口一路到 accept，
  步数显式 `(ns + 2*mb + 9) + arbSteps`。

判据：零 sorry / 零 admit；公理 ⊆ `[propext, Quot.sound, Classical.choice]`。
未改任何已存在 `.lean`。
-/

namespace PvsNP
namespace EvalTail

open PvsNP.HeadTM3
open PvsNP.StreamEnd (streamEnd cfH_state d0_hz d1 run_one step_right step_stay step_stream)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 4000000

/-! ## 1. 收尾相：单空白扫尾 **允许任意尾巴** -/

/-- **`scan_list_tail`**：扫过 `{hw,hx}` 流 `l` 后见到**一格** `hz`，然后整条尾巴 `T`
原封不动（`streamEnd` 在 `hz` 那一步转状态 `1`、下一步 `accept` 且 `stay`）。
出口右带显式 `T`。`l.length + 2` 步。 -/
theorem scan_list_tail (l : List ΓH) (hl : ∀ g ∈ l, g = hw ∨ g = hx) (L T : List ΓH) :
    streamEnd.run (l.length + 2) (cfH 0 L (l ++ (hz :: T)))
      = cfH 9 (hz :: (l.reverse ++ L)) T := by
  induction l generalizing L with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.reverse_nil, Nat.zero_add]
    rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add (m := 1) (n := 1)]
    rw [run_one, run_one]
    rw [step_right 0 1 hz hz (by decide) (by decide) d0_hz L T]
    cases T with
    | nil =>
      exact step_stay 1 9 hz hz (by decide) (by decide) (d1 hz) (hz :: L) []
    | cons g T' =>
      exact step_stay 1 9 g g (by decide) (by decide) (d1 g) (hz :: L) T'
  | cons g l ih =>
    have hg : g = hw ∨ g = hx := hl g List.mem_cons_self
    have hl' : ∀ x ∈ l, x = hw ∨ x = hx := fun x hx =>
      hl x (List.mem_cons_of_mem g hx)
    rw [List.length_cons, List.cons_append, List.reverse_cons]
    rw [show l.length + 1 + 2 = 1 + (l.length + 2) from by omega,
      TM.run_add (m := 1) (n := l.length + 2), run_one,
      step_stream g hg L (l ++ (hz :: T))]
    rw [ih hl' (g :: L)]
    simp only [List.append_assoc, List.singleton_append]

/-- **`streamEndTail_run`**：`roundIn` 形状（单空白）**加任意尾巴** `T` 的显式出口。
入口 `cfH 0 L (hw^a ++ hx :: hw^n ++ [hz] ++ T)`，`a + n + 3` 步后出口右带 = `T` 逐字。 -/
theorem streamEndTail_run (a n : ℕ) (L T : List ΓH) :
    streamEnd.run (a + n + 3)
        (cfH 0 L (List.replicate a hw
          ++ (hx :: (List.replicate n hw ++ (hz :: T)))))
      = cfH 9 (hz :: (List.replicate n hw
          ++ (hx :: (List.replicate a hw ++ L)))) T := by
  have hl : ∀ g ∈ (List.replicate a hw ++ (hx :: List.replicate n hw)),
      g = hw ∨ g = hx := by
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact Or.inl (List.eq_of_mem_replicate h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr rfl
      · exact Or.inl (List.eq_of_mem_replicate h)
  have hlen : (List.replicate a hw ++ (hx :: List.replicate n hw)).length + 2
      = a + n + 3 := by
    simp [List.length_replicate]
    omega
  have hrev : (List.replicate a hw ++ (hx :: List.replicate n hw)).reverse
      = List.replicate n hw ++ (hx :: List.replicate a hw) := by
    rw [List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.reverse_replicate]
    simp [List.append_assoc]
  rw [← hlen,
    show List.replicate a hw ++ (hx :: (List.replicate n hw ++ (hz :: T)))
        = (List.replicate a hw ++ (hx :: List.replicate n hw)) ++ (hz :: T) from by
      simp [List.append_assoc]]
  rw [scan_list_tail _ hl L T, hrev]
  simp only [List.append_assoc, List.cons_append]

/-- `roundIn` 形状（无尾巴）是本定理 `T = []` 的特例（对账 E17 §3 的截断）。 -/
theorem streamEndTail_run_nil (a n : ℕ) (L : List ΓH) :
    streamEnd.run (a + n + 3)
        (PvsNP.HornerPoly.roundIn a n L)
      = cfH 9 (hz :: (List.replicate n hw
          ++ (hx :: (List.replicate a hw ++ L)))) [] := by
  have h := streamEndTail_run a n L []
  simpa [PvsNP.HornerPoly.roundIn, List.singleton_append] using h

/-! ## 2. 带尾巴的入口形 -/

/-- `roundIn` 的尾巴版右带：`hw^a ++ hx :: hw^n ++ [hz] ++ T`。 -/
def dEntryRightT (a n : ℕ) (T : List ΓH) : List ΓH :=
  List.replicate a hw ++ (hx :: (List.replicate n hw ++ (hz :: T)))

theorem dEntryRightT_nil (a n : ℕ) :
    dEntryRightT a n [] = PvsNP.CrossSeam.dEntryRight a n := rfl

/-- `roundIn` 的尾巴版整体。 -/
def roundInT (a n : ℕ) (L T : List ΓH) : Cfg ℕ ΓH :=
  cfH 0 L (dEntryRightT a n T)

theorem roundInT_nil (a n : ℕ) (L : List ΓH) :
    roundInT a n L [] = PvsNP.HornerPoly.roundIn a n L := rfl

/-! ## 3. 迭代 + 收尾：尾巴保持接口 -/

/-- **`polyEvalTail_run`**：迭代 + 收尾在「右带允许任意尾巴 `T`」下的接口。

* `hIter` 是迭代段的**尾巴保持契约**：`runFK` 从尾巴入口跑完 `K` 拍后，
  acc 块就位、`hzPrefixFK` 堆到左带、尾巴 `T` **逐字**留在 `[hz]` 右侧；
* 出口带子显式含 `T`（收尾相把它原样带到终点，`streamEndTail_run` 无条件）；
* 自动 accept，总步数 `iterStepsFK n cs a + (accFK n cs a + n + 3)`。

⚠️ 迭代段本身**不是** free 的（`mulU` 会把乘积块写进 `[hz]` 右侧空白，
入口带尾巴时 terminator 写不进去 —— 见 `NOTES_E18_TAIL.md` §2 实测），
所以这里把它作为唯一的显式前提露出，不做隐瞒。 -/
theorem polyEvalTail_run (n : ℕ) (cs : List ℕ) (a : ℕ) (L' T : List ΓH)
    (hIter : PvsNP.CoeffPerRound.runFK n cs a (roundInT a n L' T)
      = roundInT (PvsNP.CoeffPerRound.accFK n cs a) n
          (PvsNP.CoeffPerRound.hzPrefixFK n cs a ++ L') T) :
    streamEnd.run (PvsNP.CoeffPerRound.accFK n cs a + n + 3)
        (PvsNP.CoeffPerRound.runFK n cs a (roundInT a n L' T))
      = cfH 9 (hz :: (List.replicate n hw
          ++ (hx :: (List.replicate (PvsNP.CoeffPerRound.accFK n cs a) hw
              ++ (PvsNP.CoeffPerRound.hzPrefixFK n cs a ++ L'))))) T
    ∧ streamEnd.halted
        (streamEnd.run (PvsNP.CoeffPerRound.accFK n cs a + n + 3)
          (PvsNP.CoeffPerRound.runFK n cs a (roundInT a n L' T)))
    ∧ PvsNP.ReencodeD23.arbSteps n cs a
        = PvsNP.CoeffPerRound.iterStepsFK n cs a
            + (PvsNP.CoeffPerRound.accFK n cs a + n + 3) := by
  rw [hIter]
  have hrun := streamEndTail_run (PvsNP.CoeffPerRound.accFK n cs a) n
    (PvsNP.CoeffPerRound.hzPrefixFK n cs a ++ L') T
  refine ⟨hrun, ?_, rfl⟩
  rw [show roundInT (PvsNP.CoeffPerRound.accFK n cs a) n
        (PvsNP.CoeffPerRound.hzPrefixFK n cs a ++ L') T
      = cfH 0 (PvsNP.CoeffPerRound.hzPrefixFK n cs a ++ L')
          (List.replicate (PvsNP.CoeffPerRound.accFK n cs a) hw
            ++ (hx :: (List.replicate n hw ++ (hz :: T)))) from rfl]
  rw [hrun]
  exact Or.inl (by rw [cfH_state]; rfl)

/-! ## 4. `seamSh ▸ polyEvalTail_run`：E 侧出口一路到接受 -/

/-- **`seamThenEval_run`**：`seamSh_run` 的出口（右带 `hx :: hw^{mb+1} ++ [hz] ++ (hw::r)`）
正好是 `roundInT 1 (mb+1)` 的尾巴入口（`a = 1`、`n = mb+1`、`T = hw :: r`、
`L' = hw^{ns} ++ (hz :: L)`）。接上尾巴保持迭代 + 收尾后一路到 accept，
总步数 `(ns + 2*mb + 9) + arbSteps`（`shSteps` 部分显式）。 -/
theorem seamThenEval_run (ns mb : ℕ) (L r : List ΓH) (cs : List ℕ)
    (hIter : PvsNP.CoeffPerRound.runFK (mb + 1) cs 1
        (roundInT 1 (mb + 1) (List.replicate ns hw ++ (hz :: L)) (hw :: r))
      = roundInT (PvsNP.CoeffPerRound.accFK (mb + 1) cs 1) (mb + 1)
          (PvsNP.CoeffPerRound.hzPrefixFK (mb + 1) cs 1
            ++ (List.replicate ns hw ++ (hz :: L))) (hw :: r)) :
    streamEnd.halted
        (streamEnd.run (PvsNP.CoeffPerRound.accFK (mb + 1) cs 1 + (mb + 1) + 3)
          (PvsNP.CoeffPerRound.runFK (mb + 1) cs 1
            (PvsNP.SeamShift.seamSh.run (ns + 2 * mb + 9)
              ⟨0, L, hz, List.replicate (ns + 1) hw
                ++ (List.replicate (mb + 3) hz ++ (hw :: r))⟩)))
    ∧ streamEnd.run (PvsNP.CoeffPerRound.accFK (mb + 1) cs 1 + (mb + 1) + 3)
          (PvsNP.CoeffPerRound.runFK (mb + 1) cs 1
            (PvsNP.SeamShift.seamSh.run (ns + 2 * mb + 9)
              ⟨0, L, hz, List.replicate (ns + 1) hw
                ++ (List.replicate (mb + 3) hz ++ (hw :: r))⟩))
        = cfH 9 (hz :: (List.replicate (mb + 1) hw
            ++ (hx :: (List.replicate (PvsNP.CoeffPerRound.accFK (mb + 1) cs 1) hw
                ++ (PvsNP.CoeffPerRound.hzPrefixFK (mb + 1) cs 1
                    ++ (List.replicate ns hw ++ (hz :: L))))))) (hw :: r) := by
  have hs := PvsNP.SeamShift.seamSh_run ns mb L r
  have h := polyEvalTail_run (mb + 1) cs 1
    (List.replicate ns hw ++ (hz :: L)) (hw :: r) hIter
  rw [hs]
  exact ⟨h.2.1, h.1⟩

/-! ## 5. `decide` 小例（`W = 4, mb = 2` → `a = W-mb-2 = 0`，`n = mb+1 = 3`） -/

/-- `W = 4, mb = 2`：尾巴 `[hx]` 扫尾 6 步，`hz` 之后那格原样带出。 -/
example : PvsNP.StreamEnd.streamEnd.run (0 + 3 + 3) ⟨0, [], hx,
    [hw, hw, hw, hz, hx]⟩
      = ⟨9, [hz, hw, hw, hw, hx], hx, []⟩ :=
  streamEndTail_run 0 3 ([] : List ΓH) [hx]

/-- 同上无尾巴：`T = []` 时和 `streamEnd_run_single` 口径一致（对账）。 -/
example : PvsNP.StreamEnd.streamEnd.run (0 + 3 + 3) ⟨0, [], hx,
    [hw, hw, hw, hz]⟩
      = ⟨9, [hz, hw, hw, hw, hx], hz, []⟩ :=
  streamEndTail_run 0 3 ([] : List ΓH) ([] : List ΓH)

#print axioms streamEndTail_run
#print axioms polyEvalTail_run
#print axioms seamThenEval_run

end EvalTail
end PvsNP
