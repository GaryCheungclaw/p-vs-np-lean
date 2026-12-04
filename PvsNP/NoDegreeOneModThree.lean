/-
  PvsNP/NoDegreeOneModThree.lean  —  E47

  夜班 E1 车线（Williams / ACC⁰）· 小卡。

  ## 本卡要机器检查的一句话

  补上 E44 (`ModThreeArity3DegreeTwo`) §4 第 5 项：

  > 「次数 ≤ 1 的多项式**不能**表示 3 元 `MOD_3`。」

  与 E31 的 `¬ ModThreeNeedsDegree F 3 3`（次数 3 不需要）和 E44 的
  「次数 2 足够」合起来，三元 `MOD_3` 的精确次数谱就闭合了：**恰好是 2**。

  ## 路线（E44 §5 注释里给的，本卡实现）

  1. 次数 ≤ 1 ⇒ 仿射形式 `p = C c + ∑ i, C (a i) * X i`
     （对支撑里的单项式按指数和 ≤ 1 分类：只能是 `0` 或 `single i 1`）；
  2. 四点上取值：`p(0,0) = c`、`p(1,0) = c + a₀`、`p(0,1) = c + a₁`、
     `p(1,1) = c + a₀ + a₁`；
  3. NOR 在这四点的值是 `1, 0, 0, 0`，于是
     `0 = p(1,1) = p(1,0) + p(0,1) - p(0,0) = -1`，即 `(1 : F) = 0`，矛盾。
     注意这个论证在**任意域**上都成立（char 2 时 `-1 = 1 ≠ 0`），
     因此**不需要** `(2 : F) ≠ 0` 前提。

  3 元情形只需在 `x₂ = 0` 的四个点上做同样的论证（`a₂` 项自动消失），
  无需多项式替换/限制。

  ## 降级清单

  * 无。`affine` 分解是本文件机器证明的引理，不是假设。
  * `deg_one_cannot_nor` 与 `no_degree_one_for_three` 都是**无条件**
    （任意域 `F`，不需要 `char ≠ 2`）。
  * 零 `sorry` / `admit` / 新增 `axiom`。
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
open MvPolynomial

variable {F : Type*} [Field F]

/-! ## §1 次数 ≤ 1 的单项式分类 -/

/-- 指数和 ≤ 1 的单项式指数向量只能是 `0` 或某个 `single i 1`。 -/
lemma finsupp_eq_zero_or_single_one {σ : Type*} {m : σ →₀ ℕ}
    (hm : m.sum (fun _ e => e) ≤ 1) : m = 0 ∨ ∃ i, m = Finsupp.single i 1 := by
  by_cases h0 : m = 0
  · exact Or.inl h0
  · right
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr h0
    have hcard : m.support.card ≤ 1 := by
      have hle : m.support.card ≤ m.sum (fun _ e => e) := by
        have h := Finset.card_nsmul_le_sum m.support (fun x => m x) 1
          (fun x hx => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx))
        show m.support.card ≤ ∑ x ∈ m.support, m x
        simpa using h
      exact hle.trans hm
    have hsingle : ∀ j ∈ m.support, j = i := fun j hj =>
      Finset.card_le_one.mp hcard j hj i hi
    have hmi : m i = 1 := by
      have h1 : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have h2 : m i ≤ m.sum (fun _ e => e) := by
        rw [Finsupp.sum]
        exact Finset.single_le_sum (fun x _ => Nat.zero_le _) hi
      omega
    refine ⟨i, ?_⟩
    ext j
    by_cases hj : j = i
    · subst hj
      simp [Finsupp.single_eq_same, hmi]
    · have hzero : m j = 0 := by
        by_contra hne
        exact hj (hsingle j (Finsupp.mem_support_iff.mpr hne))
      simp [Finsupp.single_eq_of_ne hj, hzero]

/-! ## §2 次数 ≤ 1 ⇒ 仿射形式 -/

/-- **仿射分解**：全次数 ≤ 1 的多项式是常数加线性项。 -/
lemma eq_affine_of_totalDegree_le_one {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p : MvPolynomial σ F) (hp : p.totalDegree ≤ 1) :
    ∃ c : F, ∃ a : σ → F, p = C c + ∑ i, C (a i) * X i := by
  classical
  refine ⟨p.coeff 0, fun i => p.coeff (Finsupp.single i 1), ?_⟩
  ext m
  have hcoeff_single : ∀ i : σ,
      (C (p.coeff (Finsupp.single i 1)) * X i : MvPolynomial σ F).coeff m
        = if Finsupp.single i 1 = m then p.coeff (Finsupp.single i 1) else 0 := by
    intro i
    rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
  simp only [hcoeff_single]
  by_cases hm0 : m = 0
  · subst hm0
    rw [if_pos rfl]
    have hz : ∀ i : σ,
        (if Finsupp.single i 1 = (0 : σ →₀ ℕ) then p.coeff (Finsupp.single i 1) else 0) = 0 := by
      intro i
      rw [if_neg]
      intro h
      exact one_ne_zero (Finsupp.single_eq_zero.mp h)
    rw [Finset.sum_eq_zero (fun i _ => hz i)]
    simp
  · by_cases hms : ∃ j, m = Finsupp.single j 1
    · obtain ⟨j, rfl⟩ := hms
      rw [if_neg]
      · rw [Finset.sum_eq_single j]
        · rw [if_pos rfl]
          simp
        · intro b _ hb
          rw [if_neg]
          intro h
          exact hb (Finsupp.single_left_injective one_ne_zero h)
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      · intro h
        exact one_ne_zero (Finsupp.single_eq_zero.mp h.symm)
    · have hpcoeff : p.coeff m = 0 := by
        by_contra hne
        have hm : m ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
        rcases finsupp_eq_zero_or_single_one
          (le_trans (MvPolynomial.le_totalDegree hm) hp) with h | ⟨i, hi⟩
        · exact hm0 h
        · exact hms ⟨i, hi⟩
      have h0 : ¬ (0 = m) := fun h => hm0 h.symm
      have hn : ∀ i : σ, ¬ (Finsupp.single i 1 = m) := fun i h => hms ⟨i, h.symm⟩
      rw [if_neg h0, Finset.sum_eq_zero]
      · simp [hpcoeff]
      · intro i _
        rw [if_neg (hn i)]

/-! ## §3 仿射形式在一点上的求值 -/

lemma eval_affine {σ : Type*} [Fintype σ] (c : F) (a : σ → F) (v : σ → F) :
    MvPolynomial.eval v (C c + ∑ i, C (a i) * X i) = c + ∑ i, a i * v i := by
  simp [MvPolynomial.eval_sum, MvPolynomial.eval_mul]

/-! ## §4 二元 NOR：次数 ≤ 1 不可能 -/

/-- 二元 NOR：只有 `(false, false)` 为真（即 `modThreeFn 2`）。 -/
def nor2 (x : Fin 2 → Bool) : Bool := decide (x 0 = false ∧ x 1 = false)

/-- **主引理（2 元）**：次数 ≤ 1 的多项式不能在 `{0,1}²` 上表示 NOR。 -/
theorem deg_one_cannot_nor (p : MvPolynomial (Fin 2) F) (hp : p.totalDegree ≤ 1) :
    ¬ (∀ x : Fin 2 → Bool,
        MvPolynomial.eval (fun i => bit (F := F) (x i)) p = bit (F := F) (nor2 x)) := by
  intro hrep
  obtain ⟨c, a, hp_eq⟩ := eq_affine_of_totalDegree_le_one (F := F) p hp
  -- 四个点的方程
  have h00 : c = 1 := by
    have h := hrep (fun _ => false)
    rw [hp_eq, eval_affine] at h
    simpa [bit, nor2] using h
  have h10 : c + a 0 = 0 := by
    have h := hrep ![true, false]
    rw [hp_eq, eval_affine] at h
    simpa [bit, nor2, Fin.sum_univ_two] using h
  have h01 : c + a 1 = 0 := by
    have h := hrep ![false, true]
    rw [hp_eq, eval_affine] at h
    simpa [bit, nor2, Fin.sum_univ_two] using h
  have h11 : c + (a 0 + a 1) = 0 := by
    have h := hrep ![true, true]
    rw [hp_eq, eval_affine] at h
    simpa [bit, nor2, Fin.sum_univ_two] using h
  -- 线性组合给 `1 = 0`
  have hE : (c + (a 0 + a 1)) - (c + a 0) - (c + a 1) + c = (0 : F) := by ring
  rw [h11, h10, h01, h00] at hE
  simp only [sub_zero, zero_add] at hE
  exact one_ne_zero hE

/-! ## §5 三元 MOD_3：次数 ≤ 1 不可能 -/

/-- **主定理（3 元）**：次数 ≤ 1 的多项式不能在 `{0,1}³` 上表示 `MOD_3`。 -/
theorem no_degree_one_for_three (p : MvPolynomial (Fin 3) F) (hp : p.totalDegree ≤ 1) :
    ¬ (∀ x : Fin 3 → Bool,
        MvPolynomial.eval (fun i => bit (F := F) (x i)) p
          = bit (F := F) (ACC0ModThree.modThreeFn 3 x)) := by
  intro hrep
  obtain ⟨c, a, hp_eq⟩ := eq_affine_of_totalDegree_le_one (F := F) p hp
  have h00 : c = 1 := by
    have h := hrep (fun _ => false)
    rw [hp_eq, eval_affine] at h
    simpa [bit, ACC0ModThree.modThreeFn, ACC0ModThree.modThreeOnes] using h
  have hv10 : ACC0ModThree.modThreeFn 3 ![true, false, false] = false := by decide
  have hv01 : ACC0ModThree.modThreeFn 3 ![false, true, false] = false := by decide
  have hv11 : ACC0ModThree.modThreeFn 3 ![true, true, false] = false := by decide
  have h10 : c + a 0 = 0 := by
    have h := hrep ![true, false, false]
    rw [hp_eq, eval_affine] at h
    rw [hv10] at h
    simpa [bit, Fin.sum_univ_three] using h
  have h01 : c + a 1 = 0 := by
    have h := hrep ![false, true, false]
    rw [hp_eq, eval_affine] at h
    rw [hv01] at h
    simpa [bit, Fin.sum_univ_three] using h
  have h11 : c + (a 0 + a 1) = 0 := by
    have h := hrep ![true, true, false]
    rw [hp_eq, eval_affine] at h
    rw [hv11] at h
    simpa [bit, Fin.sum_univ_three] using h
  have hE : (c + (a 0 + a 1)) - (c + a 0) - (c + a 1) + c = (0 : F) := by ring
  rw [h11, h10, h01, h00] at hE
  simp only [sub_zero, zero_add] at hE
  exact one_ne_zero hE

/-! ## §6 与 E31 / E44 合起来的三元次数谱 -/

/-- **三元 `MOD_3` 的精确次数谱**：次数 2 足够、次数 1 不够、
    次数 3 不需要。即精确值是 2。 -/
theorem modThree_arity3_exact_degree_two :
    (∃ p : MvPolynomial (Fin 3) F,
        p.totalDegree ≤ 2 ∧
        ∀ x : Fin 3 → Bool,
          MvPolynomial.eval (fun i => bit (F := F) (x i)) p
            = bit (F := F) (ACC0ModThree.modThreeFn 3 x)) ∧
    (∀ p : MvPolynomial (Fin 3) F, p.totalDegree ≤ 1 →
        ¬ (∀ x : Fin 3 → Bool,
            MvPolynomial.eval (fun i => bit (F := F) (x i)) p
              = bit (F := F) (ACC0ModThree.modThreeFn 3 x))) ∧
    ¬ ACC0ModThree.ModThreeNeedsDegree F 3 3 :=
  ⟨⟨ACC0ModThreeLower.modThreePoly3 F,
      ACC0ModThreeLower.totalDegree_modThreePoly3_le (F := F),
      ACC0ModThreeLower.modThreePoly3_rep (F := F)⟩,
    fun p hp => no_degree_one_for_three p hp,
    ACC0ModThreeLower.not_modThreeNeedsDegree_three (F := F)⟩

/-! ## §7 公理足迹自检 -/

#print axioms finsupp_eq_zero_or_single_one
#print axioms eq_affine_of_totalDegree_le_one
#print axioms eval_affine
#print axioms nor2
#print axioms deg_one_cannot_nor
#print axioms no_degree_one_for_three
#print axioms modThree_arity3_exact_degree_two

end ACC0ModThreeArity3
end PvsNP
