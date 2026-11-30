/-
# L230 · 补 `HornerFrontFamily` 的两个翻译器

本文件**不改任何已存在 `.lean`**。

按 L227 的收窄，`MvToBoolFront` 只差两个翻译器：
1. 编码器 `1^n ↦ cInF …`（`In` 从 `oneEntry n` 变成 ΓH 编码带）；
2. 解码器 ΓH 出口带 → `oneEntry (polyEval cs n)`。

本文件先拿下**纯多项式**那条便宜引理，再逐步补翻译器。
-/

import PvsNP.SliceFamilyCoeffs

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace PvsNP
namespace MvFrontTranslators

open Polynomial
open PvsNP.SliceFamilyCoeffs (coeffsOf coeffsOf_length)

/-! ## 1. `coeffsOf q = [0, c1]` ⇒ `q = C c1 * X`（纯系数论证） -/

/-- **一次多项式的系数刻画**：`coeffsOf q = [0, c1]` 时 `q = c1·X`。

`coeffsOf q = (range (natDegree+1)).map q.coeff`，长度 2 ⇒ `natDegree = 1`，
于是 `coeffsOf q = [q.coeff 0, q.coeff 1] = [0, c1]` ⇒ `q.coeff 0 = 0`、`q.coeff 1 = c1`；
其余系数因 `natDegree = 1` 全为 0。逐系数 `ext` 即得。 -/
theorem eq_C_mul_X_of_coeffsOf {q : ℕ[X]} {c1 : ℕ} (h : coeffsOf q = [0, c1]) :
    q = Polynomial.C c1 * Polynomial.X := by
  -- 长度 2 ⇒ natDegree = 1
  have hlen : q.natDegree + 1 = 2 := by
    have := coeffsOf_length q
    rw [h] at this
    simpa using this
  have hdeg : q.natDegree = 1 := by omega
  -- coeffsOf 展开成 [q.coeff 0, q.coeff 1]
  have hexp : coeffsOf q = [q.coeff 0, q.coeff 1] := by
    unfold coeffsOf
    rw [hdeg]
    simp only [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil]
  rw [hexp] at h
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨h0, h1⟩ := h
  -- 逐系数比较
  ext n
  rw [Polynomial.coeff_C_mul]
  match n with
  | 0 => simp [Polynomial.coeff_X, h0]
  | 1 => simp [Polynomial.coeff_X, h1]
  | (k + 2) =>
    have hz : q.coeff (k + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [Polynomial.coeff_X, hz]

end MvFrontTranslators
end PvsNP

#print axioms PvsNP.MvFrontTranslators.eq_C_mul_X_of_coeffsOf
