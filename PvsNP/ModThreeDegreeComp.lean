import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxRecDepth 100000

open MvPolynomial

namespace PvsNP
namespace ModThreeDegreeComp

/-! ## §1 复合的总次数界 -/

theorem totalDegree_bind₁_le {σ τ : Type*} {R : Type*} [CommSemiring R]
    (f : σ → MvPolynomial τ R) (p : MvPolynomial σ R) (e : ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ e) :
    (MvPolynomial.bind₁ f p).totalDegree ≤ p.totalDegree * e := by
  have key : ∀ p : MvPolynomial σ R,
      (MvPolynomial.bind₁ f p).totalDegree ≤ p.totalDegree * e := by
    intro p
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum]
    refine MvPolynomial.totalDegree_finsetSum_le ?_
    intro d hd
    rw [MvPolynomial.bind₁_monomial]
    have hprod : (∏ i ∈ d.support, f i ^ d i).totalDegree
        ≤ ∑ i ∈ d.support, d i * e := by
      refine (MvPolynomial.totalDegree_finsetProd d.support
        (fun i => f i ^ d i)).trans ?_
      refine Finset.sum_le_sum ?_
      intro i _
      exact (MvPolynomial.totalDegree_pow (f i) (d i)).trans (Nat.mul_le_mul_left _ (hf i))
    calc (C (p.coeff d) * ∏ i ∈ d.support, f i ^ d i).totalDegree
        ≤ (C (p.coeff d)).totalDegree + (∏ i ∈ d.support, f i ^ d i).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + ∑ i ∈ d.support, d i * e := by
          rw [MvPolynomial.totalDegree_C]
          exact Nat.add_le_add_left hprod 0
      _ = (∑ i ∈ d.support, d i) * e := by
          rw [Nat.zero_add, Finset.sum_mul]
      _ ≤ p.totalDegree * e :=
          Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hd)
  exact key p

/-- `degree_comp`：`p` 的每个变量同时代入一个次数 ≤ `e` 的多项式，
总次数不超过 `deg p * e`。 -/
theorem degree_comp {σ τ : Type*} {R : Type*} [CommSemiring R]
    (f : σ → MvPolynomial τ R) (p : MvPolynomial σ R) (d e : ℕ)
    (hp : p.totalDegree ≤ d) (hf : ∀ i, (f i).totalDegree ≤ e) :
    (MvPolynomial.bind₁ f p).totalDegree ≤ d * e :=
  (totalDegree_bind₁_le f p e hf).trans (Nat.mul_le_mul_right e hp)

/-- 特例 `d = 2, e = 2`：二次复合二次，次数 ≤ 4。
正好对上 `band(band x y, band x y) = (xy)²`（次数 4），说明界是紧的。 -/
theorem degree_comp_two {σ τ : Type*} {R : Type*} [CommSemiring R]
    (f : σ → MvPolynomial τ R) (p : MvPolynomial σ R)
    (hp : p.totalDegree ≤ 2) (hf : ∀ i, (f i).totalDegree ≤ 2) :
    (MvPolynomial.bind₁ f p).totalDegree ≤ 4 := by
  simpa using degree_comp f p 2 2 hp hf

end ModThreeDegreeComp
end PvsNP
