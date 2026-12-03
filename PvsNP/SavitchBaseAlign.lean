/-
# L11k · 对齐验证（一）：`base → backOpen` 在 `enc13` 下逐字成立

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 一句话

`base` 相位（头格 = 空白）写回进位符、右移一格后，构型**逐字落回**
`enc13` 的 `backOpen` 形状：`left` 变成 `symOf c :: 栈`、头格是草稿头、
右带是草稿尾。这是 `step ∘ enc13 = enc13 ∘ (设计步)` 的**真实实例**（正面结果）。

## 两条边一正一负

- **正面**：`base → backOpen` 对齐成立（`base_align`，本文件 §3）；
- **反面**：`pushRd → popTst` 不对齐——push 循环把头顶到空白，`popTst` 把
  「栈非空」误判成「栈空 → base」，差一格（`SavitchPushLayoutGap.layout_gap_witness`，
  本文件 §4 只 `#check` 引用，不重证）。

## 数字（实测）

`base` 状态字 `44 + c`、`backOpen` 状态字 `32 + c`（`phIdx10 base = 11`、`phIdx10 backOpen = 8`），
**`44 ≠ 32`**；`symOf z1 = 3`、`symOf z0 = 2`（`2 ≠ 3`）。
（卡上写 `backOpen = 36 + c` 与相位表不符，以实测 `32 + c` 为准。）
-/

import PvsNP.SavitchEnc13Shapes
import PvsNP.SavitchPushLayoutGap
import PvsNP.SavitchDriverBackFix

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchBaseAlign

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2 SavitchBackMerge
  SavitchEnc13Shapes SavitchDriverBackFix

/-! ## §1 δ 的 `base` 支（经 `delta12` 的已证支，抬到 `Fin 108`） -/

/-- `base`：写回进位符 `symOf c`、`Dir.right`、转 `backOpen`。
（`delta15` 把 `Ph11` 相位委托给 `delta12`，这里把那条已证支抬回来。） -/
theorem delta15_base (c : SG) (g : Alph) :
    delta15 (st13 (.p11 (.p10 .base)) c) g
      = (st13 (.p11 (.p10 .backOpen)) c, symOf c, Dir.right) := by
  have hq : phOf13 (st13 (.p11 (.p10 .base)) c) = .p11 (.p10 .base) := phOf13_st _ c
  have hc : carryOf13 (st13 (.p11 (.p10 .base)) c) = c := carryOf13_st _ c
  have hbase : delta12 (st11 (.p10 .base) c) g
      = (st11 (.p10 .backOpen) c, symOf c, Dir.right) := delta12_base c g
  have hlift : lift3_13 (st11 (.p10 .backOpen) c, symOf c, Dir.right)
      = (st13 (.p11 (.p10 .backOpen)) c, symOf c, Dir.right) := by
    simp [lift3_13, st13_lift]
  simp only [delta15, hq, hc, hbase, hlift]

/-! ## §2 单步（逐字带面） -/

/-- `base` 遇到非空右带：写回进位符进左带、右移一格。 -/
theorem step_base_cons (c : SG) (L : List Alph) (b : Alph) (t : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .base)) c, L, blankA, b :: t⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .backOpen)) c, symOf c :: L, b, t⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .base)) (by decide) c L blankA (b :: t)
  have hδ : delta15 (st13 (.p11 (.p10 .base)) c) blankA
      = (st13 (.p11 (.p10 .backOpen)) c, symOf c, Dir.right) := delta15_base c blankA
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

/-- `base` 遇到空右带：写回进位符进左带，新头格是空白。 -/
theorem step_base_nil (c : SG) (L : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .base)) c, L, blankA, []⟩ : Cfg (Fin 108) Alph)
      = ⟨st13 (.p11 (.p10 .backOpen)) c, symOf c :: L, blankA, []⟩ := by
  have hlt := not_halted15 (p := .p11 (.p10 .base)) (by decide) c L blankA []
  have hδ : delta15 (st13 (.p11 (.p10 .base)) c) blankA
      = (st13 (.p11 (.p10 .backOpen)) c, symOf c, Dir.right) := delta15_base c blankA
  simp only [TM.step, hlt, ite_false]
  simp [TM.move, hδ, realTM15]

/-! ## §3 编码对齐（验收 1，正面结果） -/

/-- **`base_align`**：真机走一步 `base`，`enc13` 的像逐字变成 `backOpen` 的像，
栈顶多出写回的进位符 `c`（即 `step ∘ enc13 = enc13 ∘ (base ↦ backOpen)`）。 -/
theorem base_align (n : ℕ) (c : SG) (stk : List SG) (scr : List SG) :
    realTM15.step (enc13 n ⟨c, .p11 (.p10 .base), stk, scr⟩) =
      enc13 n ⟨c, .p11 (.p10 .backOpen), c :: stk, scr⟩ := by
  rw [enc13_base, enc13_backOpen]
  cases scr with
  | nil =>
      show realTM15.step ⟨st13 (.p11 (.p10 .base)) c, stk.map symOf, blankA, []⟩
        = ⟨st13 (.p11 (.p10 .backOpen)) c, (c :: stk).map symOf, blankA, []⟩
      rw [step_base_nil]
      simp
  | cons b t =>
      rw [List.map_cons]
      rw [step_base_cons c (stk.map symOf) (symOf b) (t.map symOf)]
      simp

/-! ## §4 反面对照（验收 2）：回边不成立 -/

-- 同一文件里钉死另一头：`pushRd → popTst` **不对齐**（差一格，头在空白而非栈顶）。
#check SavitchPushLayoutGap.layout_gap_witness

/-! ## §5 数字（`#eval` + 定理，必须有 `≠`） -/

#eval (st13 (.p11 (.p10 .base)) SG.bl).val
#eval (st13 (.p11 (.p10 .backOpen)) SG.bl).val

/-- `base` 状态字 = `44 + carryIdx`。 -/
theorem base_st_val (c : SG) :
    (st13 (.p11 (.p10 .base)) c).val = 44 + carryIdx c := rfl

/-- `backOpen` 状态字 = `32 + carryIdx`（相位号 8，与 `base` 的 11 不同）。 -/
theorem backOpen_st_val (c : SG) :
    (st13 (.p11 (.p10 .backOpen)) c).val = 32 + carryIdx c := rfl

/-- **`44 ≠ 32`**：`base` 与 `backOpen` 永不是同一状态（差 12）。 -/
theorem base_ne_backOpen_num : (44 : ℕ) ≠ 32 := by decide

/-- 状态层面：二者不相等。 -/
theorem base_ne_backOpen_state {c c' : SG} :
    st13 (.p11 (.p10 .base)) c ≠ st13 (.p11 (.p10 .backOpen)) c' := by
  intro h
  have hv : (st13 (.p11 (.p10 .base)) c).val = (st13 (.p11 (.p10 .backOpen)) c').val := by
    rw [h]
  rw [base_st_val, backOpen_st_val] at hv
  have h1 := carryIdx_lt c
  have h2 := carryIdx_lt c'
  omega

/-- `symOf z1 = 3`。 -/
theorem symOf_z1_val : (symOf SG.z1).val = 3 := rfl

/-- `symOf z0 = 2`。 -/
theorem symOf_z0_val : (symOf SG.z0).val = 2 := rfl

/-- **`2 ≠ 3`**。 -/
theorem two_ne_three : (2 : ℕ) ≠ 3 := by decide

/-! ## §6 公理表 -/

#print axioms delta15_base
#print axioms step_base_cons
#print axioms step_base_nil
#print axioms base_align
#print axioms base_ne_backOpen_num
#print axioms base_ne_backOpen_state

end SavitchBaseAlign
end PvsNP
