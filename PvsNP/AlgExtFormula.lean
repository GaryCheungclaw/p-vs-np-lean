/-
  PvsNP/AlgExtFormula.lean

  扩展值的**显式求和公式**（插值公式本体）—— S2-N43。

  `AlgModel` 里的 `mulExt` 是个「黑盒」：知道它取对值（`mulExt_eval`）、知道它唯一
  （`mulExt_unique`），但从没人写过它到底长什么样。本文件把它显式写出来：

  §1  指示项的 `∏` 形式与求值                    (`indTerm`, `indTerm_eval`)
  §2  插值公式本体：`mulExt` 的显式求和           (`extPoly_eval_sum`)
  §3  项数计数：立方体上正好 `2^m` 个点           (`sum_terms_count`)

  本文件只登记两件事：「`mulExt` 长什么样」和「右边有多少项」。
  **不做任何复杂度结论**（多项式时间仿真需要 TM 层面，属后续阶段）。
-/
import PvsNP.AlgModel

namespace PvsNP

/-! ## §1 指示项的 `∏` 形式 -/

/-- 立方体点 `y` 的指示多项式：`∏ i, (y i ? X i : 1 - X i)`。

    直接复用 `AlgModel.lagrangeTerm`——两者是同一个对象，这里只是给出插值公式
    惯用的名字与表述，避免重造。 -/
noncomputable def indTerm {R : Type*} [CommRing R] {m : ℕ} (y : Fin m → Bool) :
    MvPolynomial (Fin m) R :=
  lagrangeTerm (R := R) y

/-- 单个指示因子在**任意**点 `x : Fin m → R` 处的取值。

    注意与 `lagrangeTerm_eval` 的区别：那条只在立方体点（`cubePt`）上求值、
    给出 Kronecker delta；这条在任意环点上求值，给出真正的因子值。 -/
theorem eval_lagrangeFactor {R : Type*} [CommRing R] {m : ℕ} (y : Fin m → Bool)
    (x : Fin m → R) (i : Fin m) :
    MvPolynomial.eval x
        ((if y i then MvPolynomial.X i else 1 - MvPolynomial.X i) : MvPolynomial (Fin m) R)
      = if y i then x i else 1 - x i := by
  by_cases h : y i
  · rw [ite_eq_left h, ite_eq_left h, MvPolynomial.eval_X]
  · rw [ite_eq_right h, ite_eq_right h, map_sub, map_one, MvPolynomial.eval_X]

/-- 指示多项式在任意点 `x` 处的求值：`∏ i, (y i ? x i : 1 - x i)`。 -/
theorem indTerm_eval {R : Type*} [CommRing R] {m : ℕ} (y : Fin m → Bool) (x : Fin m → R) :
    MvPolynomial.eval x (indTerm (R := R) y) = ∏ i : Fin m, (if y i then x i else 1 - x i) := by
  rw [indTerm, lagrangeTerm, map_prod]
  exact Finset.prod_congr rfl (fun i _ => eval_lagrangeFactor y x i)

/-! ## §2 插值公式本体：`mulExt` 的显式求和 -/

/-- **插值公式本体**：低次扩展就是「在立方体上按指示项加权求和」。

    `mulExt f = ∑_{y ∈ {0,1}^m} f(y) · ∏_i (y_i ? X_i : 1 - X_i)`
    两边在任意环点 `x` 处取值得本条。

    证明走**直接展开**：`mulExt` 的定义本身就是 Lagrange 项 `C (f y) * lagrangeTerm y`
    的线性组合，`eval` 是环同态，逐项拆开用 §1 的 `indTerm_eval` 即可，
    不需要 `multilinear_unique`。 -/
theorem extPoly_eval_sum {R : Type*} [CommRing R] {m : ℕ} (f : (Fin m → Bool) → R)
    (x : Fin m → R) :
    MvPolynomial.eval x (mulExt (R := R) f)
      = ∑ y : Fin m → Bool, f y * ∏ i : Fin m, (if y i then x i else 1 - x i) := by
  rw [mulExt, map_sum]
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [map_mul, MvPolynomial.eval_C]
  change f y * MvPolynomial.eval x (indTerm (R := R) y)
      = f y * ∏ i : Fin m, (if y i then x i else 1 - x i)
  rw [indTerm_eval]

/-! ## §3 「小 `m` 就能算」的诚实账 -/

/-- 右边的求和只有 `2^m` 项：这就是代数 oracle 的可计算性来源。 -/
theorem sum_terms_count (m : ℕ) : Fintype.card (Fin m → Bool) = 2 ^ m := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-
  关于 §3 的说明（不是定理，只是登记）：

  由 `extPoly_eval_sum`，`mulExt f` 的每一次求值都等于对立方体 `{0,1}^m` 的
  **枚举求和**，而由 `sum_terms_count`，这个枚举正好有 `2^m` 项、每项是一次
  `f y` 访问外加 `m` 次乘法的指示项。

  所以「代数 oracle 是个神秘对象」这句话，唯一的现实翻译就是：
  **枚举 `2^m` 个立方体点、按插值公式加权。**

  若 `2^m` 相对于输入规模是多项式的，那么这套枚举就是多项式时间可做的——
  但**本文件不做这个判断**，也不由此推出任何复杂度结论（那需要 TM 层面的仿真证明，
  属下一阶段）。这里只登记计数事实本身。
-/

end PvsNP
