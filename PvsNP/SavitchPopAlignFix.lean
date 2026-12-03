/-
# L11i · 布局修正（候选 A）：`postPush` 改左移，`popTst` 不再误判空

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 缺口（L11d）与修法（候选 A）

`push` 循环压完一帧后，头停在**空白**（`blankA = 4`）上；而 `popTst` 只读头格：
头是空白 → 一律进 `base`（`delta12_popTst_blank`），完全无视左带。
于是非空栈被误判成空栈（L11d 的 `layout_gap_witness`：`4 ≠ 3`）。

候选 A：**只把 `postPush` 一臂从 `stay` 改成 `Dir.left`**（零新相位、零新状态）。

* 左移把读写头退回**栈顶格**（`a :: t` 的第一格），状态进 `popTst`；
* 同时 `TM.move` 的 `left` 支必然把当前空白 `blankA` **推进右带**
  （右带变成 `blankA :: r`）——这就是差项的来源；
* 非空栈：`popTst` 读到栈顶（非空白）→ `popRd`（不再误判空）；
  空栈：左带为空，左移落空白 → 仍进 `base`。

## 对齐口径（诚实登记）

对齐 = 机器走左移 **且** `enc13` 的 `popTst` 口定义改成 `blankA :: scratch`。
本卡只登记（`enc13_popTst_shifted` / `right_len_shift`），**不改 L11e 文件**。

## 数字

`blankA = 4`、`symOf z1 = 3`、`4 ≠ 3`；`base = 44 + c`、`popRd = 20 + c`、`44 ≠ 20`。
-/

import PvsNP.SavitchDriverBackFix
import PvsNP.SavitchEnc13Shapes
import PvsNP.SavitchPushLayoutGap

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchPopAlignFix

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2 SavitchBackMerge
  SavitchDriverBackFix SavitchEnc13Shapes

/-! ## §1 候选 A 机器：只把 `postPush` 一臂改成左移 -/

/-- 只把 `postPush` 一臂改成左移：其余逐字 `delta15`。 -/
def delta15p (q : Fin 108) (g : Alph) : Fin 108 × Alph × Dir :=
  match phOf13 q with
  | .p11 .postPush => (st13 (.p11 (.p10 .popTst)) (carryOf13 q), g, Dir.left)
  | p => delta15 q g

/-- 候选 A 真机器：状态/字母表不变，只换 `δ`。 -/
def realTM15p : TM (Fin 108) Alph := { realTM15 with δ := delta15p }

/-- 非停机（与 `not_halted15` 同证明；`accept`/`reject` 未动）。 -/
theorem not_halted15p {p : Ph13} (hp : p ≠ .p11 (.p10 .halt)) (c : SG)
    (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM15p.halted (⟨st13 p c, l, a, r⟩ : Cfg (Fin 108) Alph) := by
  intro hh
  rcases hh with hh | hh
  · exact hp (st13_inj (show st13 p c = st13 (.p11 (.p10 .halt)) .z1 from hh)).1
  · exact hp (st13_inj (show st13 p c = st13 (.p11 (.p10 .halt)) .z0 from hh)).1

/-! ## §2 `δ` 的单支：左移一臂 + `popTst` 两支 -/

/-- `postPush`：落 `popTst`，但**方向为左**（这是与 `delta15` 的唯一差别）。 -/
theorem delta15p_postPush (c : SG) (g : Alph) :
    delta15p (st13 (.p11 .postPush) c) g
      = (st13 (.p11 (.p10 .popTst)) c, g, Dir.left) := by
  simp [delta15p, phOf13_st, carryOf13_st]

/-- `delta15` 在 `popTst` 见空白：进 `base`。 -/
theorem delta15_popTst_blank (c : SG) :
    delta15 (st13 (.p11 (.p10 .popTst)) c) blankA
      = (st13 (.p11 (.p10 .base)) c, blankA, Dir.stay) := by
  have hph : phOf13 (st13 (.p11 (.p10 .popTst)) c) = .p11 (.p10 .popTst) :=
    phOf13_st _ c
  have hc : carryOf13 (st13 (.p11 (.p10 .popTst)) c) = c := carryOf13_st _ c
  rw [delta15, hph]
  dsimp only
  rw [hc, delta12_popTst_blank, st13_lift]
  rfl

/-- `delta15` 在 `popTst` 见非空白：进 `popRd`。 -/
theorem delta15_popTst_nonblank (c : SG) (g : Alph) (h : g ≠ blankA) :
    delta15 (st13 (.p11 (.p10 .popTst)) c) g
      = (st13 (.p11 (.p10 .popRd)) c, g, Dir.stay) := by
  have hph : phOf13 (st13 (.p11 (.p10 .popTst)) c) = .p11 (.p10 .popTst) :=
    phOf13_st _ c
  have hc : carryOf13 (st13 (.p11 (.p10 .popTst)) c) = c := carryOf13_st _ c
  rw [delta15, hph]
  dsimp only
  rw [hc, delta12_popTst_nonblank c g h, st13_lift]
  rfl

/-- `popTst` 见空白：进 `base`（与 `delta15` 同）。 -/
theorem delta15p_popTst_blank (c : SG) :
    delta15p (st13 (.p11 (.p10 .popTst)) c) blankA
      = (st13 (.p11 (.p10 .base)) c, blankA, Dir.stay) := by
  have hph : phOf13 (st13 (.p11 (.p10 .popTst)) c) = .p11 (.p10 .popTst) :=
    phOf13_st _ c
  rw [delta15p, hph]
  dsimp only
  exact delta15_popTst_blank c

/-- `popTst` 见非空白：进 `popRd`（与 `delta15` 同）。 -/
theorem delta15p_popTst_nonblank (c : SG) (g : Alph) (h : g ≠ blankA) :
    delta15p (st13 (.p11 (.p10 .popTst)) c) g
      = (st13 (.p11 (.p10 .popRd)) c, g, Dir.stay) := by
  have hph : phOf13 (st13 (.p11 (.p10 .popTst)) c) = .p11 (.p10 .popTst) :=
    phOf13_st _ c
  rw [delta15p, hph]
  dsimp only
  exact delta15_popTst_nonblank c g h

/-- 左移臂之外与 `delta15` 逐字一致（按相位分案）。 -/
theorem delta15p_eq_delta15_elsewhere (q : Fin 108) (g : Alph)
    (hq : phOf13 q ≠ .p11 .postPush) : delta15p q g = delta15 q g := by
  cases h : phOf13 q with
  | p11 p =>
      cases p with
      | postPush => exact absurd h hq
      | p10 p => simp [delta15p, h]
  | bkShift => simp [delta15p, h]
  | bkJoin => simp [delta15p, h]

/-! ## §3 左移的精确构型（验收 1） -/

/-- 左移 + 栈非空：头退回栈顶 `a`，写回的空白进右带（`blankA :: r`）。 -/
theorem step_postPush_left (c : SG) (a : Alph) (t r : List Alph) :
    realTM15p.step (⟨st13 (.p11 .postPush) c, a :: t, blankA, r⟩
        : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .popTst)) c, t, a, blankA :: r⟩ := by
  have hlt := not_halted15p (p := .p11 .postPush) (by decide) c (a :: t) blankA r
  have hδ : delta15p (st13 (.p11 .postPush) c) blankA
      = (st13 (.p11 (.p10 .popTst)) c, blankA, Dir.left) := delta15p_postPush c blankA
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15p]

/-- 左移 + 栈空：头落空白，写回的空白进右带。 -/
theorem step_postPush_left_nil (c : SG) (r : List Alph) :
    realTM15p.step (⟨st13 (.p11 .postPush) c, [], blankA, r⟩
        : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .popTst)) c, [], blankA, blankA :: r⟩ := by
  have hlt := not_halted15p (p := .p11 .postPush) (by decide) c [] blankA r
  have hδ : delta15p (st13 (.p11 .postPush) c) blankA
      = (st13 (.p11 (.p10 .popTst)) c, blankA, Dir.left) := delta15p_postPush c blankA
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15p, realTM15]

/-! ## §4 `popTst` 单步与「2 步」对齐结果（验收 2，核心） -/

/-- `popTst` 见空白（栈空）：转 `base`，带面一格不动。 -/
theorem step_popTst_blank15p (c : SG) (l r : List Alph) :
    realTM15p.step (⟨st13 (.p11 (.p10 .popTst)) c, l, blankA, r⟩
        : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .base)) c, l, blankA, r⟩ := by
  have hlt := not_halted15p (p := .p11 (.p10 .popTst)) (by decide) c l blankA r
  have hδ : delta15p (st13 (.p11 (.p10 .popTst)) c) blankA
      = (st13 (.p11 (.p10 .base)) c, blankA, Dir.stay) := delta15p_popTst_blank c
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15p]

/-- `popTst` 见非空白（栈非空）：转 `popRd`，带面一格不动。 -/
theorem step_popTst_nonblank15p (c : SG) (a : Alph) (l r : List Alph)
    (ha : a ≠ blankA) :
    realTM15p.step (⟨st13 (.p11 (.p10 .popTst)) c, l, a, r⟩
        : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .popRd)) c, l, a, r⟩ := by
  have hlt := not_halted15p (p := .p11 (.p10 .popTst)) (by decide) c l a r
  have hδ : delta15p (st13 (.p11 (.p10 .popTst)) c) a
      = (st13 (.p11 (.p10 .popRd)) c, a, Dir.stay) := delta15p_popTst_nonblank c a ha
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15p]

/-- **栈非空：2 步到 `popRd`**（不再误判空进 `base`）。 -/
theorem popAlign_nonempty (c : SG) (a : Alph) (t r : List Alph) (ha : a ≠ blankA) :
    realTM15p.run 2 ⟨st13 (.p11 .postPush) c, a :: t, blankA, r⟩ =
      ⟨st13 (.p11 (.p10 .popRd)) c, t, a, blankA :: r⟩ := by
  show realTM15p.step (realTM15p.step
    (⟨st13 (.p11 .postPush) c, a :: t, blankA, r⟩ : Cfg (Fin 108) Alph)) = _
  rw [step_postPush_left, step_popTst_nonblank15p c a t (blankA :: r) ha]

/-- **栈空：2 步仍进 `base`**（左带空 → 左移后仍是空白）。 -/
theorem popAlign_empty (c : SG) (r : List Alph) :
    realTM15p.run 2 ⟨st13 (.p11 .postPush) c, [], blankA, r⟩ =
      ⟨st13 (.p11 (.p10 .base)) c, [], blankA, blankA :: r⟩ := by
  show realTM15p.step (realTM15p.step
    (⟨st13 (.p11 .postPush) c, [], blankA, r⟩ : Cfg (Fin 108) Alph)) = _
  rw [step_postPush_left_nil, step_popTst_blank15p c [] (blankA :: r)]

/-- `realTM15` 的 `popTst` 见空白：进 `base`（修前对照用）。 -/
theorem step_popTst_blank15 (c : SG) (l r : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .popTst)) c, l, blankA, r⟩
        : Cfg (Fin 108) Alph) =
      ⟨st13 (.p11 (.p10 .base)) c, l, blankA, r⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .popTst)) (by decide) c l blankA r
  have hδ : delta15 (st13 (.p11 (.p10 .popTst)) c) blankA
      = (st13 (.p11 (.p10 .base)) c, blankA, Dir.stay) := delta15_popTst_blank c
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

/-- 对照：修前（`realTM15`，`postPush = stay`）同一非空构型 2 步落 **`base`**。 -/
theorem preFix_nonempty_to_base (c : SG) (a : Alph) (t r : List Alph) :
    realTM15.run 2 ⟨st13 (.p11 .postPush) c, a :: t, blankA, r⟩ =
      ⟨st13 (.p11 (.p10 .base)) c, a :: t, blankA, r⟩ := by
  show realTM15.step (realTM15.step
    (⟨st13 (.p11 .postPush) c, a :: t, blankA, r⟩ : Cfg (Fin 108) Alph)) = _
  rw [step_postPush15, step_popTst_blank15 c (a :: t) r]

/-! ## §5 对齐后的编码形状：右带必然多一格（验收 3，诚实登记） -/

/-- 左移后的实际构型 ≠ `enc13` 的 `popTst` 口（右带 `blankA :: r` vs `r.map symOf`）。 -/
theorem enc13_popTst_shifted (n : ℕ) (c : SG) (a : Alph) (t r : List Alph) :
    (⟨st13 (.p11 (.p10 .popTst)) c, t, a, blankA :: r⟩ : Cfg (Fin 108) Alph) ≠
      enc13 n ⟨c, .p11 (.p10 .popTst), sgOf a :: t.map sgOf, r.map sgOf⟩ := by
  intro h
  have hlen := congrArg (fun cfg : Cfg (Fin 108) Alph => cfg.right.length) h
  rw [enc13_popTst] at hlen
  simp at hlen

/-- 差项就是一格：`blankA :: r` 的长度 = `r.length + 1`。 -/
theorem right_len_shift (t r : List Alph) :
    (blankA :: r).length = r.length + 1 := by
  simp

/-- 具体到 `[z1]`：右带 `[blankA]` ≠ 空（空 `enc13` 草稿）。 -/
theorem shifted_scratch_nonempty :
    (blankA :: ([] : List Alph)).length = 1 ∧ ([] : List Alph).length = 0 := by
  decide

/-! ## §6 数字（`#eval` + 定理） -/

#eval (blankA : Alph).val
#eval (symOf SG.z1).val
#eval (st13 (.p11 (.p10 .base)) SG.bl).val
#eval (st13 (.p11 (.p10 .popRd)) SG.bl).val
#eval (st13 (.p11 (.p10 .popTst)) SG.bl).val

/-- `blankA = 4`、`symOf z1 = 3`，故 `4 ≠ 3`。 -/
theorem blank_z1_vals : (blankA : Alph).val = 4 ∧ (symOf SG.z1).val = 3 :=
  ⟨rfl, rfl⟩

/-- 状态字：`base = 44 + c`，`popRd = 20 + c`。 -/
theorem base_popRd_vals (c : SG) :
    (st13 (.p11 (.p10 .base)) c).val = 44 + carryIdx c ∧
    (st13 (.p11 (.p10 .popRd)) c).val = 20 + carryIdx c := by
  constructor <;> rfl

/-- **`44 ≠ 20`**：两案落点不同状态（非空 → `popRd`，空 → `base`）。 -/
theorem base_ne_popRd (c : SG) :
    (st13 (.p11 (.p10 .base)) c).val ≠ (st13 (.p11 (.p10 .popRd)) c).val := by
  obtain ⟨hb, hd⟩ := base_popRd_vals c
  rw [hb, hd]
  omega

/-- 状态层面的 `≠`（任意进位符）。 -/
theorem base_state_ne_popRd {c c' : SG} :
    st13 (.p11 (.p10 .base)) c ≠ st13 (.p11 (.p10 .popRd)) c' := by
  intro h
  exact absurd (st13_inj h).1 (by decide)

/-- `4 ≠ 3`（缺口本身）与 `44 ≠ 20`（修法落点）合并。 -/
theorem gap_and_fix_nums :
    (blankA : Alph).val ≠ (symOf SG.z1).val ∧ (44 : ℕ) ≠ 20 := by
  decide

/-! ## §7 公理自检 -/

#print axioms delta15p_postPush
#print axioms delta15p_popTst_blank
#print axioms delta15p_popTst_nonblank
#print axioms delta15p_eq_delta15_elsewhere
#print axioms step_postPush_left
#print axioms step_postPush_left_nil
#print axioms popAlign_nonempty
#print axioms popAlign_empty
#print axioms preFix_nonempty_to_base
#print axioms enc13_popTst_shifted
#print axioms right_len_shift
#print axioms base_popRd_vals
#print axioms base_ne_popRd
#print axioms gap_and_fix_nums

end SavitchPopAlignFix
end PvsNP
