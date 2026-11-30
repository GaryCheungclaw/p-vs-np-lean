/-
# L115 · `step6TM_run` 第二次总装

本文件是**总装的机检记账**（新文件，不改任何已存在 `.lean`）。

## 结论（先给判词）

| 问题 | 答 |
|---|---|
| 零件（S0/S4/S5/S6/S8）齐了吗？ | 各自的**段定理**在（见各自文件），互不冲突 |
| `step6TM_run` 拼成了吗？ | ❌ **没有**。卡在 S1/S2，不在接线 |
| 卡点是什么？ | 引擎 `deltaEngine6` 的**精确 run 只对 `f6` 像带子成立**（`deltaEngine6_run` 的输入形是 `cfgSym f6 c`），而布局 `layOf6`/`layIso6` 含 `mkA`、**不是任何 `f6` 像带的抬升**（§1 机检）。投影版 `deltaEngine6_run_proj` 只给 `proj6`，反推不出带子（L101 §2） |
| 引擎末步还会吃什么？ | `wr q a (3w)` 相**写回读到的符号**；读到的若是 `mkA`，写回 `f6 none` ⇒ 锚被抹平（§2 机检） |
| 还缺什么？ | 一条**帧引理**：`deltaEngine6` 在「左帧任意 `Sym6`」上的精确 `run`（或 `7w+2` 早停版）。这是唯一真缺口；其余段只需接线 |

§1/§2 是把 L101 §2 的两条判断在本轮**重新机检**并写成可复用定理（供后续 L116 帧引理直接引用）。
-/
import PvsNP.UniversalShiftCfg
import PvsNP.UniversalShiftAsym
import PvsNP.UniversalSymRecode
import PvsNP.UniversalShiftSameFrame
import PvsNP.UniversalEngineLift

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace UnivStep6Final

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS3
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UnivFinS10
open PvsNP.UnivDelta
open PvsNP.UnivStep6
open PvsNP.UnivEngineLift

/-! ## §1 布局含 `mkA` ⇒ 不是任何 `f6` 像带子的抬升

`deltaEngine6_run` / `deltaEngine6_tape` 的输入形固定是 `cfgSym f6 c`，即
「整条带子都在 `f6` 的像里」。而 `f6` 的像**永不含 `mkA`**（`f6_ne_mkA`），
`layOf6`/`layIso6` 又**必含 `mkA`**。所以那条逐字定理**无法**在布局上实例化——
这不是记账失误，是结构性的。 -/

/-- `f6` 的像里没有 `mkA`（`List` 版）。 -/
theorem mkA_not_mem_map_f6 (l : List (Option Bool)) : mkA ∉ l.map f6 := by
  intro h
  obtain ⟨o, _, ho⟩ := List.mem_map.mp h
  exact f6_ne_mkA o ho

/-- `layOf6` 必含第一个 `mkA`。 -/
theorem mkA_mem_layOf6 (w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    mkA ∈ layOf6 w d e L R := by
  unfold layOf6
  simp

/-- **★ 布局不是 `f6` 像带**：不存在 `Option Bool` 配置 `c` 使
`layOf6 = tapeOf (cfgSym f6 c)`。 ⇒ `deltaEngine6_run` 的输入形**喂不进** `layOf6`。 -/
theorem layOf6_no_f6_image {k w d : ℕ} (e : Ent) (L R : List (Option Bool)) :
    ¬ ∃ c : Cfg (Fin k) (Option Bool),
      layOf6 w d e L R = PvsNP.UnivFinS4.tapeOf (cfgSym f6 c) := by
  rintro ⟨c, hc⟩
  have hmem : mkA ∈ PvsNP.UnivFinS4.tapeOf (cfgSym f6 c) := by
    rw [← hc]
    exact mkA_mem_layOf6 w d e L R
  rw [PvsNP.UnivFinS6.tapeOf_cfgSym] at hmem
  exact mkA_not_mem_map_f6 _ hmem

/-- 同一判据的「带子形」：`layOf6` 不等于任何 `f6` 像带子。 -/
theorem layOf6_no_f6_image_tape {k w d : ℕ} (e : Ent) (L R : List (Option Bool))
    (t : List (Option Bool)) : layOf6 w d e L R ≠ t.map f6 := by
  intro h
  have hmem : mkA ∈ layOf6 w d e L R := mkA_mem_layOf6 w d e L R
  rw [h] at hmem
  exact mkA_not_mem_map_f6 t hmem

/-! ## §2 引擎末步在锚上：写回 `f6 none`，锚被抹平

`deltaEngine6 = mapTM f6 dec6 deltaEngineTM`；`delta_wr_done`：`wr q a (3w)` 相
`δ (wr q a (3w)) g = (haltAccept, g, stay)` —— **写回读到的符号**。抬到 `Sym6` 后
写回值是 `f6 (dec6 g)`（`mapTM` 的定义，`rfl`）。遇 `g = mkA`：`dec6 mkA = none`
⇒ 写回 `f6 none` = 空白。这就是 L101 §2 的第 1 条，这里写成可引用的定理。 -/

/-- `dec6 mkA = none`（本文件自足，不依赖 `UniversalRebase`）。 -/
theorem dec6_mkA_local : dec6 mkA = none := by decide

/-- **`wr` 末相（`Sym6` 版）**：`δ` 写回 `f6 (dec6 g)`、方向 `stay`。 -/
theorem deltaEngine6_delta_wr_done {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (g : Sym6) :
    (deltaEngine6 U w).δ (DSt.wr q a (3 * w)) g
      = (DSt.haltAccept, f6 (dec6 g), Dir.stay) := by
  have h : (deltaEngine6 U w).δ (DSt.wr q a (3 * w)) g
      = (fun r : DSt k × Option Bool × Dir => (r.1, f6 r.2.1, r.2.2))
          ((deltaEngineTM U w).δ (DSt.wr q a (3 * w)) (dec6 g)) := rfl
  rw [h, delta_wr_done]

/-- **★ 末步落在锚上 = 抹平**：`step ⟨wr q a (3w), l, mkA, rest⟩ = ⟨haltAccept, l, f6 none, rest⟩`。 -/
theorem deltaEngine6_step_wr_done_mkA {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l rest : List Sym6) :
    (deltaEngine6 U w).step ⟨DSt.wr q a (3 * w), l, mkA, rest⟩
      = ⟨DSt.haltAccept, l, f6 none, rest⟩ := by
  have hnh : ¬ (deltaEngine6 U w).halted ⟨DSt.wr q a (3 * w), l, mkA, rest⟩ := by
    show ¬ (DSt.wr q a (3 * w) = DSt.haltAccept ∨ DSt.wr q a (3 * w) = DSt.haltReject)
    rintro (h1 | h2)
    · cases h1
    · cases h2
  simp only [TM.step, if_neg hnh, deltaEngine6_delta_wr_done, dec6_mkA_local, TM.move]

/-- **★ 锚不被保住**：末步落点 ≠ 原配置（头符号被判成空白）。 -/
theorem deltaEngine6_wr_done_not_preserve_mkA {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (q : Fin k) (a : Fin 3) (l rest : List Sym6) :
    (deltaEngine6 U w).step ⟨DSt.wr q a (3 * w), l, mkA, rest⟩
      ≠ ⟨DSt.haltAccept, l, mkA, rest⟩ := by
  rw [deltaEngine6_step_wr_done_mkA]
  intro h
  have hh := congrArg (fun c : Cfg (DSt k) Sym6 => c.head) h
  exact f6_ne_mkA none hh

/-- 落点摊平：`l.reverse ++ f6 none :: rest`（锚格变空白，位置不变）。 -/
theorem deltaEngine6_tape_wr_done_mkA {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l rest : List Sym6) :
    PvsNP.UnivFinS4.tapeOf ((deltaEngine6 U w).step ⟨DSt.wr q a (3 * w), l, mkA, rest⟩)
      = l.reverse ++ f6 none :: rest := by
  rw [deltaEngine6_step_wr_done_mkA]
  simp [PvsNP.UnivFinS4.tapeOf]

/-! ## §3 段状态表（`dir` 三分支）：`stay` 恰好闭、`right`/`left` 差一个 `sym` 字段

`layStep6` 用 `e := ⟨step.state, step.head, entryOf.dir⟩` 组新入口块 ⇒ 新 `T` 的
`sym` 字段必须是**新头格的内容**（`(stepByEntry).head.val`），而引擎 `wr` 相写的是
`(entryOf U q a).sym`（= `U.δ` 的写入符号号）。二者何时相同？

* `dir = stay`：头格不动、内容恰为写入符号 ⇒ **恒等**（§3.1，机检）。
* `dir = right / left`：新头是**邻格内容** ⇒ 一般**不等**（§4，机检反例）。

这就是 S5/S7 的机检依据（L101 §3.2 标「待核」的那条）。 -/

/-- **§3.1 `stay` 分支闭**：`dir = stay` 时 `stepByEntry` 的头号 = `entryOf.sym`。 -/
theorem stepByEntry_stay_head {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) (h : (U.δ q a).2.2 = Dir.stay) :
    ((stepByEntry U q a l r).head : ℕ) = (entryOf U q a).sym := by
  simp only [stepByEntry, entryOf, h, dirOfCode_dirCode, TM.move]

/-- **§3.2 S5 的「值那一半」是通的**：`symRecode` 写进 `sym` 字段的 `symIdx (f6 (e3 s))`
恰是模拟机符号号 `s.val`。⇒ 重编码机在**值**上对；缺的只是**接线顺序**
（必须先让邻格贴到块右边界，再读它）。 -/
theorem symIdx_f6_e3 (s : Fin 3) : PvsNP.UnivSymRecode.symIdx (f6 (e3 s)) = (s : ℕ) := by
  fin_cases s <;> rfl

/-! ## §4 S5/S7 反例（机检）：`right` 分支 `sym` 字段确实对不上

取具体模拟机 `Ugap`：唯一状态、写 `1`、**右移**。入口 `(0,0)`，右邻格内容 `0`。
则 `stepByEntry.head = 0`，而 `entryOf.sym = 1`。⇒ 引擎写出的入口块 `sym` 字段（= 1）
**不是** `layStep6` 要的（= 0）。`left` 同理（镜像）。 -/

/-- 反例机：`Fin 1` 状态、读任意符号都写 `1`、右移。 -/
def Ugap : TM (Fin 1) (Fin 3) where
  start := 0
  accept := 0
  reject := 0
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (0, 1, Dir.right)

/-- **§4.1 `right` 反例**：`(stepByEntry).head.val = 0 ≠ 1 = entryOf.sym`。 -/
theorem S5_gap_right :
    ((stepByEntry Ugap 0 0 [] [0]).head : ℕ) ≠ (entryOf Ugap 0 0).sym := by
  have h1 : (entryOf Ugap 0 0).sym = 1 := rfl
  have h2 : ((stepByEntry Ugap 0 0 [] [0]).head : ℕ) = 0 := by
    unfold stepByEntry
    rfl
  rw [h1, h2]
  decide

/-- 镜像反例机：写 `1`、**左移**。 -/
def UgapL : TM (Fin 1) (Fin 3) where
  start := 0
  accept := 0
  reject := 0
  blank := 0
  inp := fun _ => 0
  δ := fun _ _ => (0, 1, Dir.left)

/-- **§4.2 `left` 反例**：左邻格内容 `0` 成为新头，仍 `≠ 1 = entryOf.sym`。 -/
theorem S7_gap_left :
    ((stepByEntry UgapL 0 0 [0] []).head : ℕ) ≠ (entryOf UgapL 0 0).sym := by
  have h1 : (entryOf UgapL 0 0).sym = 1 := rfl
  have h2 : ((stepByEntry UgapL 0 0 [0] []).head : ℕ) = 0 := by
    unfold stepByEntry
    rfl
  rw [h1, h2]
  decide

/-! ## §5 `K6` 账（不变）

段集合没变（本轮只做记账，没加段机）⇒ 沿用 L68 `K6b_le`：`K6b ≤ 11d + 23`。 -/

/-- `K6` 不变（`k, w ≤ d`）。 -/
theorem K6_unchanged (k w d : ℕ) (hk : k ≤ d) (hw : w ≤ d) :
    K6b k w d ≤ 11 * d + 23 :=
  K6b_le k w d hk hw

/-! ## §6 `step6TM_run` 的目标形（**只是记账**，不声称成立）

把「要证什么」写成 `Prop`，供 L116 帧引理直接照抄目标。**本文件不证明它**。 -/

/-- `step6TM_run` 的**目标形**（未证）：存在一台 `M`、步数 `t`，使
`decLay6` 把 `M` 在布局带上的落点解成 `stepByEntry` 的 `e3` 像。
这里只固定「目标长什么样」，不声称有解。 -/
def Step6Spec (k w d : ℕ) (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) : Prop :=
  ∃ (M : TM ℕ Sym6) (t : ℕ) (c0 : Cfg ℕ Sym6),
    decLay6 k w d (PvsNP.UnivFinS4.tapeOf (M.run t c0))
      = some (cfgSym (fun s => e3 s) (stepByEntry U q a l r))

/-! ## §7 回锚机（一步）：把引擎末步抹掉的 `mkA` 写回

引擎落点 `⟨haltAccept, l, f6 none, rest⟩` 的**头正站在被抹掉的那个锚格上**（位置没丢，
只丢了符号）。所以一步「原位写 `mkA`」就能把锚补回——**不依赖下标**。这是 S2 的
「手术式修法」，也是任何后续总装（L116）要用的砖。 -/

/-- 一步回锚机：在头格写 `mkA`、`stay`、进接受态。 -/
def wAnchor : TM (Fin 2) Sym6 where
  start := 0
  accept := 1
  reject := 1
  blank := f6 none
  inp := fun _ => f6 none
  δ := fun _ _ => (1, mkA, Dir.stay)

/-- **一步回锚**：`⟨0, l, a, r⟩ ↦ ⟨1, l, mkA, r⟩`（别的格子一字不动）。 -/
theorem wAnchor_step (l : List Sym6) (a : Sym6) (r : List Sym6) :
    wAnchor.step ⟨(0 : Fin 2), l, a, r⟩ = ⟨(1 : Fin 2), l, mkA, r⟩ := by
  have hnh : ¬ wAnchor.halted ⟨(0 : Fin 2), l, a, r⟩ := by
    show ¬ ((0 : Fin 2) = (1 : Fin 2) ∨ (0 : Fin 2) = (1 : Fin 2))
    decide
  rw [TM.step, if_neg hnh]
  simp only [wAnchor, TM.move]

/-- 摊平：回锚后带子 = `l.reverse ++ mkA :: r`（锚回到原位）。 -/
theorem wAnchor_tape (l : List Sym6) (a : Sym6) (r : List Sym6) :
    PvsNP.UnivFinS4.tapeOf (wAnchor.step ⟨(0 : Fin 2), l, a, r⟩)
      = l.reverse ++ mkA :: r := by
  rw [wAnchor_step]
  simp [PvsNP.UnivFinS4.tapeOf]

/-- **★ 引擎落点 + 一步回锚 = 入口块「就地改写、锚保住」**：
若引擎（任意版）已把带子摊成 `l.reverse ++ f6 none :: r`，则回锚一步后摊成
`l.reverse ++ mkA :: r`。⇒ **S2 的真缺口只剩「引擎在锚世界的精确 run」**（帧引理），
不再是「末步会吃锚」。 -/
theorem reanchor_of_engine_tape {Q : Type} (c : Cfg Q Sym6) (l r : List Sym6)
    (h : PvsNP.UnivFinS4.tapeOf c = l.reverse ++ f6 none :: r) :
    PvsNP.UnivFinS4.tapeOf (wAnchor.step ⟨(0 : Fin 2), l, f6 none, r⟩)
      = l.reverse ++ mkA :: r := by
  rw [wAnchor_tape]

/-- **缺件记账（未证）**：引擎在「左帧任意 `Sym6` + 右尾任意 `Sym6`」上的 `7w+3` 精确 `run`。
**本文件不证明**；`EngineFrame` 只是把 S2 的目标固定下来（供 L116 照抄）。 -/
def EngineFrame (k w : ℕ) (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) (d0 : ℕ) : Prop :=
  ∀ (L rest : List Sym6),
    (deltaEngine6 U w).run (7 * w + 3)
        ⟨DSt.go1 0, L, f6 (some true),
          ((bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6) ++ rest⟩
      = ⟨DSt.haltAccept,
          ((bitsList w (entryOf U q a)).map f6).reverse ++ L, f6 none, rest⟩

end UnivStep6Final
end PvsNP

#print axioms PvsNP.UnivStep6Final.layOf6_no_f6_image
#print axioms PvsNP.UnivStep6Final.deltaEngine6_step_wr_done_mkA
#print axioms PvsNP.UnivStep6Final.deltaEngine6_wr_done_not_preserve_mkA
#print axioms PvsNP.UnivStep6Final.stepByEntry_stay_head
#print axioms PvsNP.UnivStep6Final.symIdx_f6_e3
#print axioms PvsNP.UnivStep6Final.S5_gap_right
#print axioms PvsNP.UnivStep6Final.S7_gap_left
#print axioms PvsNP.UnivStep6Final.wAnchor_step
#print axioms PvsNP.UnivStep6Final.wAnchor_tape
