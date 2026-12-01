/-
  PvsNP/AlgOracleCompute.lean

  **从插件公式到 oracle 实现**——S2-N46。

  `AlgExtFormula.extPoly_eval_sum` 说「扩展值 = 立方体上 `2^m` 项的和」，
  但那是多项式的语言；`AlgOracleBit.algOracleBit` 里用的是
  `MvPolynomial.eval x (extPoly f)`——一个多项式求值。

  本文件把两者接上：

  §1  `cubeSum`：纯函数的加权枚举，并证它等于多项式求值      (`cubeSum`, `cubeSum_eq_eval`)
  §2  位编码 oracle 在 `(x, j)` 处的回答 = `cubeSum` 的第 `j` 位  (`algOracleBit_eq_cubeSum`)
  §3  代价登记：`2^m` 项的账                                  (`cubeSum_cost`)

  **不做任何复杂度结论**（TM 层面的仿真属后续阶段）。
-/
import PvsNP.AlgModel
import PvsNP.AlgExtFormula
import PvsNP.AlgOracleBit

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 纯函数求值：立方体上的加权枚举 -/

/-- 按定义数出来的扩展值：遍历立方体 `{0,1}^m`，每点权重 `∏ i, (y i ? x i : 1 - x i)`。

    这正是插值公式的右边——`f y` 的 `Bool → ZMod p` 化被写成
    `if f y then 1 else 0`，不借用 `extPoly` 的任何多项式语言。 -/
def cubeSum {p : ℕ} [Fact p.Prime] {m : ℕ} (f : (Fin m → Bool) → Bool) (x : Fin m → ZMod p) :
    ZMod p :=
  ∑ y : Fin m → Bool, (if f y then (1 : ZMod p) else 0) * ∏ i, (if y i then x i else 1 - x i)

/-- **`cubeSum` 就是插件公式的右边**：它等于 `extPoly f` 的多项式求值。

    证明是定义层面的：`extPoly` 就是 `mulExt (fun y => if f y then 1 else 0)`，
    `extPoly_eval_sum` 给出 `mulExt` 的求值等于同一形式的加权求和。 -/
theorem cubeSum_eq_eval {p : ℕ} [Fact p.Prime] {m : ℕ} (f : (Fin m → Bool) → Bool)
    (x : Fin m → ZMod p) :
    cubeSum f x = MvPolynomial.eval x (extPoly (m := m) (ZMod p) f) := by
  unfold cubeSum extPoly
  exact (extPoly_eval_sum (R := ZMod p) (m := m)
    (f := fun y => if f y then (1 : ZMod p) else 0) x).symm

/-! ## §2 oracle 的那一位就是它 -/

/-- **位编码 oracle 在 `(x, j)` 处的回答 = `cubeSum` 那个数的第 `j` 位。**

    这就是「代数 oracle 不是魔法」的最终落点：它问的那一位，
    不过是对 `2^m` 个立方体点加权枚举出来的一个数的第 `j` 位。

    ⚠️ 额外前提说明（来自往返引理 `decQuery_encQuery`，非我所加、亦不可省）：
    - `hx : ∀ i, (x i).val < 2 ^ nbits`——每个坐标放得进 `nbits` 位；
    - `hj : j < 2 ^ nbits`——位下标本身放得进 `nbits` 位。
    没有这两条，`encQuery` 会截断，`decQuery` 解不回原来的 `(x, j)`。 -/
theorem algOracleBit_eq_cubeSum {p nbits m : ℕ} [Fact p.Prime] (hnb : 0 < nbits)
    (f : (Fin m → Bool) → Bool) (x : Fin m → ZMod p) (j : ℕ)
    (hx : ∀ i, (x i).val < 2 ^ nbits) (hj : j < 2 ^ nbits) :
    algOracleBit p nbits m f (encQuery p nbits m x j) = (cubeSum f x).val.testBit j := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold algOracleBit
  rw [decQuery_encQuery hp hnb x j hx hj]
  simp only []
  rw [cubeSum_eq_eval]

/-! ## §3 代价登记 -/

/-- 一次回答要遍历 `2^m` 个点，每点 `m` 次乘法：`m · 2^m` 的工作量上界
    （记账用，不是复杂度定理）。 -/
theorem cubeSum_cost (m : ℕ) : m * 2 ^ m ≤ (2 ^ m) * (m + 1) := by
  have hm : m ≤ m + 1 := by omega
  calc m * 2 ^ m ≤ (m + 1) * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) hm
    _ = (2 ^ m) * (m + 1) := Nat.mul_comm _ _

/-
  关于 §3 的记账（不是定理，只是登记）：

  `cubeSum` 每次求值要枚举 `2^m` 个立方体点（`sum_terms_count`：正好 `2^m` 项），
  每项一次 `f y` 访问外加 `m` 次乘法的指示项，合计 `m · 2^m` 量级的工作。

  **`2^m` 项 ⇒ `m = O(log n)` 时 oracle 是多项式时间可算的；`m` 一大就不是。**
  这是 AW 里「低次扩展必须在小维数上」的记账层，
  **不构成任何复杂度结论**——本文件只登记「这次求值长什么样、有多少项」。
-/

end PvsNP
