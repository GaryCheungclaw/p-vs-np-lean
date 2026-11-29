import PvsNP.BlankContract

/-!
# E23 · 走到尾巴首格转空白（计数器版）+ 接缝闭环

E22 的精确卡点：`seamSh` 出口的尾巴首格必是 `hw`（`⟨0, L, hw, hx :: hw^{mb+1} ++ [hz] ++ (hw :: r)⟩`），
而空白契约（`polyEvalFull_run`）要求尾巴整段是 `replicate k hz`。所以接缝之后需要一台
「走到块尾 `hz` 右侧第一格、把那格转空白、再走回左端」的机器。

本文件给出**计数器版**（E22 推荐方案 (a)）：外部给步数，机器只做三件互不相干的事 ——
右扫、原地转空白、左走 —— 各段步数由定理显式给出，总 `2·mb + 8` 步。

1. 三台走带机 `walkR` / `blankHere` / `walkL`（都取 `ℕ` 状态族，状态恒 `0`，停机态 `7` 永不触发）
   + `noHalt` + 逐字 `run` 律；
2. `walkToTail_run`（一般形）：`p ++ (b :: rest)` ▸ 右扫 `p.length+1` ▸ 转空白 ▸ 左走 `p.length+1`
   = `p ++ (hz :: rest)`（尾巴首格变空白，左带逐字复原）；
3. `walkToTail_blank_run`：套到 `seamSh` 出口，出口 = `roundInT 1 (mb+1) L' (replicate (kk+1) hz)`；
4. `seamThenEval_blank_run`：`seamSh ▸ walkToTail ▸ polyEvalFull_run`，从接缝入口直达 accept，
   **零前提**（`hIter` 全消）。

判据：零 sorry / 零 admit；公理 ⊆ `[propext, Quot.sound, Classical.choice]`。未改任何已存在 `.lean`。
-/

namespace PvsNP
namespace WalkTail

open PvsNP.HeadTM3
open PvsNP.TailForms

set_option synthInstance.maxSize 4000

/-! ## 1. 三台走带机 -/

/-- 右扫机：读 `a` 写回 `a`，右移（状态恒 `0`）。 -/
def walkR : TM ℕ ΓH where
  start := 0
  accept := 7
  reject := 7
  blank := hz
  inp := fun _ => hz
  δ := fun _ a => (0, a, Dir.right)

/-- 原地转空白：读 `a` 写 `hz`，不动（状态恒 `0`）。 -/
def blankHere : TM ℕ ΓH where
  start := 0
  accept := 7
  reject := 7
  blank := hz
  inp := fun _ => hz
  δ := fun _ _ => (0, hz, Dir.stay)

/-- 左走机：读 `a` 写回 `a`，左移（状态恒 `0`）。 -/
def walkL : TM ℕ ΓH where
  start := 0
  accept := 7
  reject := 7
  blank := hz
  inp := fun _ => hz
  δ := fun _ a => (0, a, Dir.left)

theorem walkR_noHalt (l : List ΓH) (a : ΓH) (r : List ΓH) :
    ¬ walkR.halted (⟨0, l, a, r⟩ : Cfg ℕ ΓH) := by
  simp [TM.halted, walkR]

theorem blankHere_noHalt (l : List ΓH) (a : ΓH) (r : List ΓH) :
    ¬ blankHere.halted (⟨0, l, a, r⟩ : Cfg ℕ ΓH) := by
  simp [TM.halted, blankHere]

theorem walkL_noHalt (l : List ΓH) (a : ΓH) (r : List ΓH) :
    ¬ walkL.halted (⟨0, l, a, r⟩ : Cfg ℕ ΓH) := by
  simp [TM.halted, walkL]

/-- **右移一步**：`a → a`，读 `b`。 -/
theorem walkR_step (l : List ΓH) (a b : ΓH) (r : List ΓH) :
    walkR.step (⟨0, l, a, b :: r⟩ : Cfg ℕ ΓH) = ⟨0, a :: l, b, r⟩ := by
  have h : ¬ walkR.halted (⟨0, l, a, b :: r⟩ : Cfg ℕ ΓH) := walkR_noHalt l a (b :: r)
  rw [TM.step, if_neg h]
  rfl

/-- **转空白一步**：读头格 `a → hz`，不动。 -/
theorem blankHere_step (l : List ΓH) (a : ΓH) (r : List ΓH) :
    blankHere.step (⟨0, l, a, r⟩ : Cfg ℕ ΓH) = ⟨0, l, hz, r⟩ := by
  have h : ¬ blankHere.halted (⟨0, l, a, r⟩ : Cfg ℕ ΓH) := blankHere_noHalt l a r
  rw [TM.step, if_neg h]
  rfl

/-- **左移一步**：`a → a`，左带非空。 -/
theorem walkL_step (l : List ΓH) (b a : ΓH) (r : List ΓH) :
    walkL.step (⟨0, b :: l, a, r⟩ : Cfg ℕ ΓH) = ⟨0, l, b, a :: r⟩ := by
  have h : ¬ walkL.halted (⟨0, b :: l, a, r⟩ : Cfg ℕ ΓH) := walkL_noHalt (b :: l) a r
  rw [TM.step, if_neg h]
  rfl

/-! ## 2. 逐字 `run` 律 -/

/-- **右扫**：走 `p.length + 1` 步后读头落在 `p` 之后那格（`b`），左带 = `p.reverse ++ (a :: L)`。 -/
theorem walkR_run : ∀ (p : List ΓH) (L : List ΓH) (a b : ΓH) (rest : List ΓH),
    walkR.run (p.length + 1) (⟨0, L, a, p ++ (b :: rest)⟩ : Cfg ℕ ΓH)
      = ⟨0, p.reverse ++ (a :: L), b, rest⟩
  | [], L, a, b, rest => by
    show walkR.step (⟨0, L, a, b :: rest⟩ : Cfg ℕ ΓH) = _
    rw [walkR_step]
    simp
  | x :: xs, L, a, b, rest => by
    simp only [List.cons_append]
    have hstep : walkR.step (⟨0, L, a, x :: (xs ++ (b :: rest))⟩ : Cfg ℕ ΓH)
        = ⟨0, a :: L, x, xs ++ (b :: rest)⟩ := by
      rw [walkR_step]
    have key : walkR.run ((xs.length + 1) + 1) (⟨0, L, a, x :: (xs ++ (b :: rest))⟩ : Cfg ℕ ΓH)
        = walkR.run (xs.length + 1)
            (walkR.step (⟨0, L, a, x :: (xs ++ (b :: rest))⟩ : Cfg ℕ ΓH)) := rfl
    rw [show ((x :: xs).length + 1) = (xs.length + 1) + 1 from rfl, key, hstep,
      walkR_run xs (a :: L) x b rest]
    simp [List.reverse_cons, List.append_assoc]

/-- **左走**：从左带 `q ++ (a :: L)`、读头 `h` 起，走 `q.length + 1` 步后读头回到 `a`，
左带逐字复原，右带 = `q.reverse ++ (h :: rest)`。 -/
theorem walkL_run : ∀ (q : List ΓH) (L : List ΓH) (a h : ΓH) (rest : List ΓH),
    walkL.run (q.length + 1) (⟨0, q ++ (a :: L), h, rest⟩ : Cfg ℕ ΓH)
      = ⟨0, L, a, q.reverse ++ (h :: rest)⟩
  | [], L, a, h, rest => by
    show walkL.step (⟨0, a :: L, h, rest⟩ : Cfg ℕ ΓH) = _
    rw [walkL_step]
    simp
  | x :: xs, L, a, h, rest => by
    simp only [List.cons_append]
    have hstep : walkL.step (⟨0, x :: (xs ++ (a :: L)), h, rest⟩ : Cfg ℕ ΓH)
        = ⟨0, xs ++ (a :: L), x, h :: rest⟩ := by
      rw [walkL_step]
    have key : walkL.run ((xs.length + 1) + 1) (⟨0, x :: (xs ++ (a :: L)), h, rest⟩ : Cfg ℕ ΓH)
        = walkL.run (xs.length + 1)
            (walkL.step (⟨0, x :: (xs ++ (a :: L)), h, rest⟩ : Cfg ℕ ΓH)) := rfl
    rw [show ((x :: xs).length + 1) = (xs.length + 1) + 1 from rfl, key, hstep,
      walkL_run xs L a x (h :: rest)]
    simp [List.reverse_cons, List.append_assoc]

/-- **转空白一步**（`run 1`）。 -/
theorem blankHere_run (l : List ΓH) (a : ΓH) (r : List ΓH) :
    blankHere.run 1 (⟨0, l, a, r⟩ : Cfg ℕ ΓH) = ⟨0, l, hz, r⟩ := by
  show blankHere.step (⟨0, l, a, r⟩ : Cfg ℕ ΓH) = _
  rw [blankHere_step]

/-! ## 3. 三段串起来：`walkToTail` -/

/-- **`walkToTail_run`**：右带 = `p ++ (b :: rest)`、读头 `a` 时，走 `2·p.length + 3` 步
（右扫 `p.length+1` ▸ 转空白 1 步 ▸ 左走 `p.length+1`）后：
尾巴首格 `b` 变 `hz`，左带与读头逐字复原。 -/
theorem walkToTail_run (p : List ΓH) (L : List ΓH) (a b : ΓH) (rest : List ΓH) :
    walkL.run (p.reverse.length + 1)
        (blankHere.run 1
          (walkR.run (p.length + 1) (⟨0, L, a, p ++ (b :: rest)⟩ : Cfg ℕ ΓH)))
      = ⟨0, L, a, p ++ (hz :: rest)⟩ := by
  rw [walkR_run p L a b rest, blankHere_run,
    walkL_run p.reverse L a hz rest, List.reverse_reverse]

/-! ## 4. 套到 `seamSh` 出口 -/

/-- 接缝出口的「块尾 `hz` 右侧第一格」之前的路径：`hx :: hw^{mb+1} ++ [hz]`。 -/
theorem seamPath_len (mb : ℕ) :
    (hx :: (List.replicate (mb + 1) hw ++ [hz])).length = mb + 3 := by
  simp

/-- 尾巴首格 `hw → hz` 后，右带形状与 `roundInT` 入口一致。 -/
theorem seamTail_blank_eq (mb kk : ℕ) :
    (hx :: (List.replicate (mb + 1) hw ++ [hz])) ++ (hz :: List.replicate kk hz)
      = hx :: (List.replicate (mb + 1) hw ++ (hz :: List.replicate (kk + 1) hz)) := by
  simp [List.append_assoc, List.replicate_succ]

/-- `seamSh` 出口的右带（`hz :: (hw :: r)` 形）与 `p ++ (b :: r)` 形对齐。 -/
theorem seamEntry_right (mb kk : ℕ) :
    hx :: (List.replicate (mb + 1) hw ++ (hz :: (hw :: List.replicate kk hz)))
      = (hx :: (List.replicate (mb + 1) hw ++ [hz])) ++ (hw :: List.replicate kk hz) := by
  simp [List.append_assoc]

/-- **`walkToTail_blank_run`**：从 `seamSh` 出口（状态 `0`、读头块首 `hw`、右带
`hx :: hw^{mb+1} ++ [hz] ++ (hw :: hz^kk)`）出发，右扫 `mb+4` 格到「块尾 `hz` 右侧第一格」，
把那格转成空白，再左走 `mb+3` 格回到块首 —— 共 `2·mb + 8` 步。
出口 = `roundInT 1 (mb+1) L' (replicate (kk+1) hz)`，即尾巴整段空白。 -/
theorem walkToTail_blank_run (ns mb kk : ℕ) (L : List ΓH) :
    walkL.run ((hx :: (List.replicate (mb + 1) hw ++ [hz])).reverse.length + 1)
        (blankHere.run 1
          (walkR.run ((hx :: (List.replicate (mb + 1) hw ++ [hz])).length + 1)
            (PvsNP.SeamShift.seamSh.run (ns + 2 * mb + 9)
              (⟨0, L, hz, List.replicate (ns + 1) hw
                ++ (List.replicate (mb + 3) hz ++ (hw :: List.replicate kk hz))⟩ : Cfg ℕ ΓH))))
      = PvsNP.EvalTail.roundInT 1 (mb + 1) (List.replicate ns hw ++ (hz :: L))
          (List.replicate (kk + 1) hz) := by
  rw [PvsNP.SeamShift.seamSh_run, seamEntry_right,
    walkToTail_run (hx :: (List.replicate (mb + 1) hw ++ [hz]))
      (List.replicate ns hw ++ (hz :: L)) hw hw (List.replicate kk hz),
    seamTail_blank_eq]
  rfl
/-! ## 5. 接缝闭环：`seamThenEval_blank_run`（零前提） -/

/-- 接缝 ▸ 走尾 之后的入口配置（形状 = 空白尾巴的 `roundInT` 入口）。 -/
def seamBlankEntry (ns mb kk : ℕ) (L : List ΓH) : Cfg ℕ ΓH :=
  walkL.run ((hx :: (List.replicate (mb + 1) hw ++ [hz])).reverse.length + 1)
    (blankHere.run 1
      (walkR.run ((hx :: (List.replicate (mb + 1) hw ++ [hz])).length + 1)
        (PvsNP.SeamShift.seamSh.run (ns + 2 * mb + 9)
          ⟨0, L, hz, List.replicate (ns + 1) hw
            ++ (List.replicate (mb + 3) hz ++ (hw :: List.replicate kk hz))⟩)))

/-- `seamBlankEntry` = 尾巴整段空白的 `roundInT` 入口（§4 的直接推论）。 -/
theorem seamBlankEntry_eq (ns mb kk : ℕ) (L : List ΓH) :
    seamBlankEntry ns mb kk L
      = PvsNP.EvalTail.roundInT 1 (mb + 1) (List.replicate ns hw ++ (hz :: L))
          (List.replicate (kk + 1) hz) :=
  walkToTail_blank_run ns mb kk L

/-- **`seamThenEval_blank_run`**：E 侧接缝入口 ▸ 走尾转空白 ▸ 空白尾巴全消的迭代收尾，
一路到 accept（状态 `9`）—— **零前提**（E21 判死的 `hIter` 不再需要）。
出口 = `∃ j ≤ kk+1, pad (hz^j) (evalOut (mb+1) cs 1 L')`。 -/
theorem seamThenEval_blank_run (ns mb kk : ℕ) (L : List ΓH) (cs : List ℕ) :
    ∃ j ≤ kk + 1,
      (PvsNP.StreamEnd.streamEnd.run
          (PvsNP.CoeffPerRound.accFK (mb + 1) cs 1 + (mb + 1) + 3)
          (PvsNP.CoeffPerRound.runFK (mb + 1) cs 1 (seamBlankEntry ns mb kk L))).state = 9
      ∧ PvsNP.StreamEnd.streamEnd.halted
          (PvsNP.StreamEnd.streamEnd.run
            (PvsNP.CoeffPerRound.accFK (mb + 1) cs 1 + (mb + 1) + 3)
            (PvsNP.CoeffPerRound.runFK (mb + 1) cs 1 (seamBlankEntry ns mb kk L)))
      ∧ PvsNP.StreamEnd.streamEnd.run
          (PvsNP.CoeffPerRound.accFK (mb + 1) cs 1 + (mb + 1) + 3)
          (PvsNP.CoeffPerRound.runFK (mb + 1) cs 1 (seamBlankEntry ns mb kk L))
          = TailForms.pad (List.replicate j hz)
              (PvsNP.BlankContract.evalOut (mb + 1) cs 1 (List.replicate ns hw ++ (hz :: L))) := by
  have hwalk := seamBlankEntry_eq ns mb kk L
  obtain ⟨j, hj, h1, h2, -⟩ :=
    PvsNP.BlankContract.polyEvalFull_run (mb + 1) cs 1
      (List.replicate ns hw ++ (hz :: L)) (kk + 1)
  refine ⟨j, hj, ?_, ?_, ?_⟩
  · rw [hwalk]
    exact (PvsNP.BlankContract.polyEvalFull_accept (mb + 1) cs 1
      (List.replicate ns hw ++ (hz :: L)) (kk + 1)).1
  · rw [hwalk]
    exact h2
  · rw [hwalk]
    exact h1

/-! ## 6. `decide` 小例 -/

/-- 小例：`p = [hw]`、尾巴 `[hw, hz]` —— 2 步右扫 + 转空白 + 2 步左走。 -/
theorem walkToTail_decide :
    walkL.run 2 (blankHere.run 1 (walkR.run 2 (⟨0, [], hw, [hw, hw, hz]⟩ : Cfg ℕ ΓH)))
      = ⟨0, [], hw, [hw, hz, hz]⟩ := by
  decide

/-- 小例：整条接缝链 `ns = mb = kk = 0, L = [], cs = []` 真跑到状态 `9`。 -/
theorem seamThenEval_blank_decide :
    (PvsNP.StreamEnd.streamEnd.run (PvsNP.CoeffPerRound.accFK 1 [] 1 + 1 + 3)
      (PvsNP.CoeffPerRound.runFK 1 [] 1
        (walkL.run ((hx :: (List.replicate 1 hw ++ [hz])).reverse.length + 1)
          (blankHere.run 1
            (walkR.run ((hx :: (List.replicate 1 hw ++ [hz])).length + 1)
              (PvsNP.SeamShift.seamSh.run (0 + 2 * 0 + 9)
                (⟨0, [], hz, List.replicate 1 hw
                  ++ (List.replicate 3 hz ++ (hw :: List.replicate 0 hz))⟩ : Cfg ℕ ΓH))))))).state
      = 9 := by
  decide

#print axioms walkR_step
#print axioms blankHere_run
#print axioms walkL_run
#print axioms walkToTail_run
#print axioms walkToTail_blank_run
#print axioms seamThenEval_blank_run
#print axioms walkToTail_decide
#print axioms seamThenEval_blank_decide

end WalkTail
end PvsNP
