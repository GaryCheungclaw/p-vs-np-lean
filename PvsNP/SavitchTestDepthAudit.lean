/-
# L11o · 缺口审计：`test` 没有深度判据（永远 only-descend）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 结论（先钉死）

1. **机器侧**：`realTM15` 的 `test` 只有一条边 `→ descend`。不看头符、不看深度、
   不进 `base` / `halt` / `mergeAll` / `mergeAny`；进位 `c` 原样带过（**不是** `sgOf g`——
   卡片草拟的 `(…, sgOf g, …)` 与源码不符，源码 `delta12_test`/`delta14_test`/`delta15_test`
   三处都是 `c`）。
2. **设计侧**：`stepK` 的 `.test` 落默认 arm `_ => s`，**原地不动（连 descend 都不走）**；
   `delta10` 的 `.test` 也是 `_ => (q, g, .stay)`；只有 `delta12` 起才补了
   `test → descend`（仍是无条件，无深度分叉）。即**设计本来就不分叉**。
3. 于是：**深度语义根本不在机器里**，`test` 从来不是判据，需要单独补一层
   （spec 级：深度到 0 走基例/接受，否则下降）。本卡只钉事实，不补语义。
-/

import PvsNP.SavitchDriverBackFix
import PvsNP.SavitchEnc13Shapes

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchTestDepthAudit

open SavitchStackTM SavitchRealTM SavitchFinalLoop SavitchDepth2 SavitchBackMerge
  SavitchPushExit SavitchDriverBackFix SavitchDriverEntry SavitchRealTQBF

/-! ## §1 机器事实：`test` 的唯一边 -/

/-- **验收 1a**：`test` 的下一相恒为 `descend`。 -/
theorem test_only_descend (c : SG) (g : Alph) :
    phOf13 (delta15 (st13 (.p11 (.p10 .test)) c) g).1 = .p11 (.p10 .descend) := by
  rw [delta15_test, phOf13_st]

/-- **验收 1b**：逐字单步（进位 `c` 原样带过，头符 `g` 写回，`stay`）。 -/
theorem test_carry_kept (c : SG) (g : Alph) :
    delta15 (st13 (.p11 (.p10 .test)) c) g
      = (st13 (.p11 (.p10 .descend)) c, g, .stay) :=
  delta15_test c g

/-- `test` 的落点状态与头符 `g` 无关（同一个状态字，读什么符都一样）。 -/
theorem test_state_head_indep (c : SG) (g : Alph) :
    (delta15 (st13 (.p11 (.p10 .test)) c) g).1
      = st13 (.p11 (.p10 .descend)) c := by
  rw [delta15_test]

/-! ## §2 全称版：任何到达 `test` 的构型，下一相永不是 base / halt / merge* -/

/-- **验收 2a**：永不到 `base`。 -/
theorem test_never_base :
    ∀ (q : Fin 108) (g : Alph),
      phOf13 q = .p11 (.p10 .test) → phOf13 (delta15 q g).1 ≠ .p11 (.p10 .base) := by
  decide

/-- **验收 2b**：永不到 `halt`。 -/
theorem test_never_halt :
    ∀ (q : Fin 108) (g : Alph),
      phOf13 q = .p11 (.p10 .test) → phOf13 (delta15 q g).1 ≠ .p11 (.p10 .halt) := by
  decide

/-- **验收 2c**：永不到 `mergeAll`。 -/
theorem test_never_mergeAll :
    ∀ (q : Fin 108) (g : Alph),
      phOf13 q = .p11 (.p10 .test) → phOf13 (delta15 q g).1 ≠ .p11 (.p10 .mergeAll) := by
  decide

/-- 附带：永不到 `mergeAny`（`bkJoin` 的∨支也不可达）。 -/
theorem test_never_mergeAny :
    ∀ (q : Fin 108) (g : Alph),
      phOf13 q = .p11 (.p10 .test) → phOf13 (delta15 q g).1 ≠ .p11 (.p10 .mergeAny) := by
  decide

/-- **验收 2（合并）**：三条「永不」合成一条合取。 -/
theorem test_never_branch :
    ∀ (q : Fin 108) (g : Alph),
      phOf13 q = .p11 (.p10 .test) →
        phOf13 (delta15 q g).1 ≠ .p11 (.p10 .base) ∧
        phOf13 (delta15 q g).1 ≠ .p11 (.p10 .halt) ∧
        phOf13 (delta15 q g).1 ≠ .p11 (.p10 .mergeAll) := by
  decide

/-! ## §3 设计侧对照：设计本来就不分叉 -/

/-- 设计单步 `stepK` 的 `.test` 支：**恒等**（原地不动，连 descend 都不走）。 -/
theorem design_stepK_test_fixed (n : ℕ) (c : SG) (stk scr : List SG) :
    stepK n ⟨c, .test, stk, scr⟩ = ⟨c, .test, stk, scr⟩ := rfl

/-- `delta10` 的 `.test` 支：也落 `_` 默认 arm，恒等。 -/
theorem design_delta10_test_fixed (c : SG) (g : Alph) :
    delta10 (st10 .test c) g = (st10 .test c, g, .stay) := by
  simp [delta10, phOf10_st]

/-- 设计到 `delta12` 才补的边：`test → descend`，仍是**无条件**（没有深度分叉）。 -/
theorem design_delta12_test_unconditional (c : SG) (g : Alph) :
    delta12 (st11 (.p10 .test) c) g = (st11 (.p10 .descend) c, g, .stay) :=
  delta12_test c g

/-! ## §4 数字：相位字面值 -/

#eval (st13 (.p11 (.p10 .test)) SG.bl).val      -- 4
#eval (st13 (.p11 (.p10 .descend)) SG.bl).val   -- 16
#eval (st13 (.p11 (.p10 .base)) SG.bl).val      -- 44
#eval (st13 (.p11 (.p10 .halt)) SG.bl).val      -- 36
#eval (Fintype.card (Fin 108))                  -- 108

/-- 相位字面值：`test = 4+c`、`descend = 16+c`、`base = 44+c`；`108` 是状态总数
（`halt` 状态字是 `36+c`，不是 108——卡片把总状态数写到了 halt 位上）。 -/
theorem phase_words :
    (st13 (.p11 (.p10 .test)) SG.bl).val = 4 ∧
    (st13 (.p11 (.p10 .descend)) SG.bl).val = 16 ∧
    (st13 (.p11 (.p10 .base)) SG.bl).val = 44 ∧
    (st13 (.p11 (.p10 .halt)) SG.bl).val = 36 ∧
    Fintype.card (Fin 108) = 108 := by
  decide

/-- `4 ≠ 16`（test 与 descend 不是同一个状态字）。 -/
theorem test_ne_descend : (4 : ℕ) ≠ 16 := by decide

/-- `4 ≠ 44`（test 与 base 不是同一个状态字）。 -/
theorem test_ne_base : (4 : ℕ) ≠ 44 := by decide

/-! ## §5 公理自检 -/

#print axioms test_only_descend
#print axioms test_carry_kept
#print axioms test_state_head_indep
#print axioms test_never_base
#print axioms test_never_halt
#print axioms test_never_mergeAll
#print axioms test_never_mergeAny
#print axioms test_never_branch
#print axioms design_stepK_test_fixed
#print axioms design_delta10_test_fixed
#print axioms design_delta12_test_unconditional
#print axioms phase_words
#print axioms test_ne_descend
#print axioms test_ne_base

end SavitchTestDepthAudit
end PvsNP
