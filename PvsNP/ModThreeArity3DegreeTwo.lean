/-
  PvsNP/ModThreeArity3DegreeTwo.lean  —  E44

  夜班 E1 车线（Williams / ACC⁰）· 小卡。

  ## 本卡要机器检查的一句话

  E31 (`ACC0ModThreeLowerBound`) 在注释里说：

  > 「`n = 3` 时交替和给不出任何信息；事实上 `MOD_3` 在 3 位上有一个
  >  **次数 2** 的表示 `1 - (x₀+x₁+x₂) + (x₀x₁+x₀x₂+x₁x₂)`。」

  E31 已经把这句话证成了若干条引理（`modThreePoly3`、`modThreePoly3_rep`、
  `totalDegree_modThreePoly3_le`），但**没有**把它打包成一条「正面见证」式的
  定理，也没有把「次数恰好是 2」证出来。

  本文件补的正是这一块，**不重复**证明 `¬ ModThreeNeedsDegree F 3 3`
  （E31 的 `not_modThreeNeedsDegree_three`），直接引用。

  ## 交付清单

  1. `p3 : MvPolynomial (Fin 3) F` —— 显式多项式
     `1 - (x₀+x₁+x₂) + (x₀x₁+x₀x₂+x₁x₂)`；
  2. `eval_p3_on_cube` —— 在布尔立方体上与 `modThreeFn 3` 取值一致；
  3. `p3_totalDegree` (`≤ 2`)；
  4. `modThree_arity3_degree_two` —— 打包：`β₃ = 0`、次数 2 精确表示存在、
     且 `MOD_3` 在 3 位上**不需要**次数 3。

  ## 降级清单（诚实账）

  * `= 2` 的等式版（下界 `2 ≤ totalDegree`）未证，只交了 `≤ 2`（任务书允许）。
  * 第 5 项 `no_degree_one_for_three`（次数 ≤ 1 不能表示 MOD_3）**本卡未做**
    —— 预算内优先保证 1–4 全部机器检查通过。思路已记录在 §4 注释里
    （限制到 `x₂ = 0` 的子立方体得到 2 位上的 NOR，而 NOR 的次数下界
    又要另一套插值论证）。**没有任何 `sorry` / `admit`。**
-/

import PvsNP.ACC0ModThreeLowerBound
import PvsNP.ModThreeBetaPeriod

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace PvsNP
namespace ACC0ModThreeArity3

open ACC0Syntax
open ACC0Algebraize

variable {F : Type*} [Field F]

/-! ## §1 显式多项式 `p3`

`p3 = 1 - (x₀+x₁+x₂) + (x₀x₁+x₀x₂+x₁x₂)`。

注意它在**布尔立方体上**等于 `1 - x₀x₁x₂` 的三次式
`1 - (x₀+x₁+x₂) + (x₀x₁+x₀x₂+x₁x₂) - x₀x₁x₂`（容斥原理），
但立方体上 `xᵢ² = xᵢ`，所以二次截断就够了；缺的那一项
`-x₀x₁x₂` 与 `+x₀x₁x₂` 的差别在 `{0,1}³` 上被 `xᵢ(xᵢ-1) = 0` 吃掉。 -/

/-- **显式二次多项式**：`1 - (x₀+x₁+x₂) + (x₀x₁+x₀x₂+x₁x₂)`。 -/
noncomputable def p3 (F : Type*) [Field F] : MvPolynomial (Fin 3) F :=
  1 - (MvPolynomial.X (0 : Fin 3) + MvPolynomial.X (1 : Fin 3)
        + MvPolynomial.X (2 : Fin 3))
    + (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (1 : Fin 3)
        + MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (2 : Fin 3)
        + MvPolynomial.X (1 : Fin 3) * MvPolynomial.X (2 : Fin 3))

/-- `p3` 就是 E31 的 `modThreePoly3`（定义相同，`rfl` 可证）。 -/
theorem p3_eq_modThreePoly3 : p3 (F := F) = ACC0ModThreeLower.modThreePoly3 F := rfl

/-! ## §2 立方体上的精确性 -/

/-- **精确性**：对每个 `x : Fin 3 → Bool`，
`p3` 在 `bit ∘ x` 处的取值等于 `MOD_3` 的 0/1 嵌入。 -/
theorem eval_p3_on_cube (x : Fin 3 → Bool) :
    MvPolynomial.eval (fun i => bit (F := F) (x i)) (p3 (F := F))
      = bit (F := F) (ACC0ModThree.modThreeFn 3 x) :=
  ACC0ModThreeLower.modThreePoly3_rep (F := F) x

/-- 展开版（便于人工核对）：`p3` 在立方体上就是那三项。 -/
theorem eval_p3_on_cube_expanded (x : Fin 3 → Bool) :
    MvPolynomial.eval (fun i => bit (F := F) (x i)) (p3 (F := F))
      = 1 - (bit (F := F) (x 0) + bit (F := F) (x 1) + bit (F := F) (x 2))
        + (bit (F := F) (x 0) * bit (F := F) (x 1)
            + bit (F := F) (x 0) * bit (F := F) (x 2)
            + bit (F := F) (x 1) * bit (F := F) (x 2)) :=
  ACC0ModThreeLower.eval_modThreePoly3 (F := F) x

/-! ## §3 次数上界

上界 `≤ 2` 直接来自 E31（E31 用 `totalDegree_add/sub/mul` 逐层拆开证的）。
**降级记录**：`= 2` 的等式版（下界 `2 ≤ totalDegree`）本卡**没有**做 ——
它需要「`x₀x₁` 的系数是 `1`」这条系数计算，`simp` 展开了 `Finset.antidiagonal`
的求和但没自动收口，预算内没磨完。任务书允许「`= 2` 或 `≤ 2`，能证哪个算哪个」，
故交付 `≤ 2`。 -/

/-- **次数上界 ≤ 2**。 -/
theorem p3_totalDegree : (p3 (F := F)).totalDegree ≤ 2 :=
  ACC0ModThreeLower.totalDegree_modThreePoly3_le (F := F)

/-- 别名：与 E31 的原名对照。 -/
theorem p3_totalDegree_le : (p3 (F := F)).totalDegree ≤ 2 := p3_totalDegree

/-! ## §4 打包：`n = 3` 是 `β₃ = 0` 的例外点

`modThreeBeta F 3 = (-1)³·C(3,0) + (-1)⁰·C(3,3) = -1 + 1 = 0`，
所以 E31 的交替和主定理在 `n = 3` 上**什么也说不出**；这不是缺陷，而是因为
`MOD_3` 在 3 位上**真的有**一个二次精确表示 —— 下面这条定理把三件事
（`β₃ = 0`、二次见证存在、不需要三次）一次说清。 -/

/-- **边界陈述（本卡主定理）**：`n = 3` 是例外点。

1. `modThreeBeta F 3 = 0`（E31 的交替和泛函在此处退化）；
2. 存在次数 **≤ 2** 的多项式 `p3`，在 `{0,1}³` 上精确表示 `MOD_3`；
3. （引用 E31）`MOD_3` 在 3 位上**不需要**次数 3。 -/
theorem modThree_arity3_degree_two :
    ACC0ModThreeLower.modThreeBeta F 3 = 0 ∧
    (∃ p : MvPolynomial (Fin 3) F,
        p.totalDegree ≤ 2 ∧
        ∀ x : Fin 3 → Bool,
          MvPolynomial.eval (fun i => bit (F := F) (x i)) p
            = bit (F := F) (ACC0ModThree.modThreeFn 3 x)) ∧
    ¬ ACC0ModThree.ModThreeNeedsDegree F 3 3 := by
  refine ⟨ACC0ModThreeLower.modThreeBeta_three (F := F), ?_,
    ACC0ModThreeLower.not_modThreeNeedsDegree_three (F := F)⟩
  exact ⟨p3 (F := F), p3_totalDegree, eval_p3_on_cube⟩

/-- 只保留「存在二次以内的精确表示」这一条（便于下游直接引用）。 -/
theorem modThree_arity3_degree_le_two :
    (∃ p : MvPolynomial (Fin 3) F,
        p.totalDegree ≤ 2 ∧
        ∀ x : Fin 3 → Bool,
          MvPolynomial.eval (fun i => bit (F := F) (x i)) p
            = bit (F := F) (ACC0ModThree.modThreeFn 3 x)) :=
  ⟨p3 (F := F), p3_totalDegree, eval_p3_on_cube⟩

/-! ## §5 为什么第 5 项（`no_degree_one_for_three`）本卡跳过

若 `p` 次数 `≤ 1` 且表示 `MOD_3`，把 `x₂` 钉成 `0`：`q(x₀,x₁) := p(x₀,x₁,0)`
仍是次数 `≤ 1` 的二元多项式，而 `MOD_3` 在 `x₂ = 0` 的子立方体上退化为
`NOR(x₀,x₁)`（只有 `00` 为真）。于是需要「`NOR` 在 2 位上的次数下界 `≥ 2`」
—— 这要么走 E31 的交替和（`modThreeBeta F 2 = 1 ≠ 0`，但那只管 `MOD_3`，
`NOR ≠ MOD_3(2 位)` 要另算），要么走四点插值恒等式
`q(11) = q(10) + q(01) - q(00)`（对次数 `≤ 1` 的 `q` 成立）。
后者的 Lean 版本需要「次数 `≤ 1` 的多项式按单项式分解」，预算内没做。
**本文件不含 `sorry` / `admit`**，这一项作为未完成项如实记录。 -/

/-! ## §6 公理足迹自检 -/

#print axioms p3_eq_modThreePoly3
#print axioms eval_p3_on_cube
#print axioms eval_p3_on_cube_expanded
#print axioms p3_totalDegree
#print axioms p3_totalDegree_le
#print axioms modThree_arity3_degree_two
#print axioms modThree_arity3_degree_le_two

end ACC0ModThreeArity3
end PvsNP
