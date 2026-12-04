/-
  PvsNP/ParityPoly.lean —— 「PARITY 的多项式次数」（下界阶梯·第一级 3/4）

  **修正版**：任务书原文（最高项系数为 1）在 F₂ 上是假的——parity 在 F₂ 上
  就是 `x₀+x₁+…`（1 次）；机检反例见 `xorF2_degree_one`（最高项系数 0）。
  在 ℚ 上（特征 0，表示唯一）命题为真且更强：任何在全体 0/1 点上与 parity
  一致、单项式都在 `range n` 内的多项式，其 `X₀…X_{n-1}` 系数恰为
  `(-1)^{n+1}·2^{n-1} ≠ 0`（`parity_top_coeff`），故次数恰为 n。

  路线：Boole 格 Möbius 反演 `∑_{S⊆U}(-1)^{|U|-|S|} = [U=∅]`
  （`sum_powerset_neg_one_pow_sub_card`，由 `Finset.prod_add` 取 f≡1,g≡-1）。

  **诚实条款**：只说「次数是 n」，**不**说「所以 AC⁰ 算不出 parity」
  （那要逼近引理，另一条线）；也不涉及 F₂ 上 ANF 的次数（那是 1）。
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Group.Nat.Even

namespace PvsNP

open Finset

/-- 单项式 = 变量集合（平方自由，天然多线性）。 -/
abbrev Mon := Finset ℕ

/-- 多项式 = 单项式到系数的有限支撑函数。 -/
abbrev Poly (R : Type*) [Zero R] := Mon →₀ R

variable {R : Type*} [CommRing R]

/-- 求值：`∑ m, p m * ∏ i ∈ m, x i`。 -/
def evalPoly (x : ℕ → R) (p : Poly R) : R :=
  p.sum (fun m c => c * ∏ i ∈ m, x i)

theorem evalPoly_single (x : ℕ → R) (m : Mon) (c : R) :
    evalPoly x (Finsupp.single m c) = c * ∏ i ∈ m, x i := by
  simp [evalPoly]

theorem evalPoly_add (x : ℕ → R) (p q : Poly R) :
    evalPoly x (p + q) = evalPoly x p + evalPoly x q := by
  simp only [evalPoly]
  rw [Finsupp.sum_add_index']
  · intro a; simp
  · intro a b₁ b₂; ring

theorem prod_indicator (m S : Finset ℕ) :
    (∏ i ∈ m, (if i ∈ S then (1 : R) else 0)) = if m ⊆ S then 1 else 0 := by
  classical
  by_cases h : m ⊆ S
  · rw [if_pos h]
    exact Finset.prod_eq_one fun i hi => if_pos (h hi)
  · rw [if_neg h]
    obtain ⟨i, hi, hiS⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hi (if_neg hiS)

theorem sum_powerset_neg_one_pow_sub_card (U : Finset ℕ) :
    (∑ T ∈ U.powerset, (-1 : R) ^ (U.card - T.card)) = if U = ∅ then 1 else 0 := by
  classical
  have h0 : (∏ _i ∈ U, ((1 : R) + (-1))) = if U = ∅ then 1 else 0 := by
    have hz : ((1 : R) + (-1)) = 0 := by ring
    rw [hz]
    by_cases hU : U = ∅
    · simp [hU]
    · rw [if_neg hU, Finset.prod_const]
      exact zero_pow (by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU); omega)
  calc (∑ T ∈ U.powerset, (-1 : R) ^ (U.card - T.card))
      = ∑ T ∈ U.powerset, ((∏ _i ∈ T, (1 : R)) * ∏ i ∈ U \ T, (-1 : R)) := by
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [Finset.mem_powerset] at hT
        rw [Finset.prod_const_one, one_mul, Finset.prod_const,
          Finset.card_sdiff_of_subset hT]
    _ = ∏ i ∈ U, ((1 : R) + (-1)) :=
        (Finset.prod_add (fun _ => (1 : R)) (fun _ => (-1 : R)) U).symm
    _ = if U = ∅ then 1 else 0 := h0

theorem sum_supset_neg_one_pow (n : ℕ) {m : Finset ℕ} (hm : m ⊆ Finset.range n) :
    (∑ S ∈ (Finset.range n).powerset.filter (fun S => m ⊆ S), (-1 : R) ^ (n - S.card))
      = if m = Finset.range n then 1 else 0 := by
  classical
  have hbij : (∑ S ∈ (Finset.range n).powerset.filter (fun S => m ⊆ S), (-1 : R) ^ (n - S.card))
      = ∑ T ∈ (Finset.range n \ m).powerset,
          (-1 : R) ^ ((Finset.range n \ m).card - T.card) := by
    refine Finset.sum_bij (fun S _ => S \ m) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hS.1 (Finset.Subset.refl m))
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
      rw [← Finset.union_sdiff_of_subset hS₁.2, heq, Finset.union_sdiff_of_subset hS₂.2]
    · intro T hT
      rw [Finset.mem_powerset] at hT
      have hdisj : Disjoint T m := by
        rw [Finset.disjoint_left]
        intro x hxT hxm
        have hx := hT hxT
        rw [Finset.mem_sdiff] at hx
        exact hx.2 hxm
      refine ⟨m ∪ T, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset hm (hT.trans Finset.sdiff_subset), Finset.subset_union_left⟩
      · ext x
        rw [Finset.union_sdiff_left, Finset.sdiff_eq_self_iff_disjoint.mpr hdisj]
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      have h1 : S.card = m.card + (S \ m).card := by
        rw [Finset.card_sdiff_of_subset hS.2]
        have := Finset.card_le_card hS.2
        omega
      have h2 : (Finset.range n \ m).card = n - m.card := by
        rw [Finset.card_sdiff_of_subset hm, Finset.card_range]
      have hle : m.card + (S \ m).card ≤ n := by
        have := Finset.card_le_card hS.1
        rw [Finset.card_range] at this
        omega
      rw [h1, h2]
      congr 1
      omega
  rw [hbij, sum_powerset_neg_one_pow_sub_card]
  have hiff : (Finset.range n \ m = ∅) ↔ (m = Finset.range n) := by
    rw [Finset.sdiff_eq_empty_iff_subset, Finset.Subset.antisymm_iff]
    exact ⟨fun h => ⟨hm, h⟩, fun h => h.2⟩
  by_cases h : m = Finset.range n
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun hh => h (hiff.mp hh)), if_neg h]

theorem coeff_top_eq_alternating (n : ℕ) (p : Poly R)
    (hsupp : ∀ m ∈ p.support, m ⊆ Finset.range n) :
    (∑ S ∈ (Finset.range n).powerset,
        (-1 : R) ^ (n - S.card) * evalPoly (fun i => if i ∈ S then (1 : R) else 0) p)
      = p (Finset.range n) := by
  classical
  have hstep : ∀ S ∈ (Finset.range n).powerset,
      (-1 : R) ^ (n - S.card) * evalPoly (fun i => if i ∈ S then (1 : R) else 0) p
        = ∑ m ∈ p.support,
            (-1 : R) ^ (n - S.card) * (p m * (if m ⊆ S then 1 else 0)) := by
    intro S _
    rw [evalPoly, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [prod_indicator]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  have hinner : ∀ m ∈ p.support,
      (∑ S ∈ (Finset.range n).powerset,
          (-1 : R) ^ (n - S.card) * (p m * (if m ⊆ S then 1 else 0)))
        = p m * (if m = Finset.range n then 1 else 0) := by
    intro m hm
    have hm' := hsupp m hm
    have h1 : (∑ S ∈ (Finset.range n).powerset,
          (-1 : R) ^ (n - S.card) * (p m * (if m ⊆ S then 1 else 0)))
        = p m * ∑ S ∈ (Finset.range n).powerset,
            (-1 : R) ^ (n - S.card) * (if m ⊆ S then 1 else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by ring
    have h2 : (∑ S ∈ (Finset.range n).powerset,
          (-1 : R) ^ (n - S.card) * (if m ⊆ S then 1 else 0))
        = ∑ S ∈ (Finset.range n).powerset.filter (fun S => m ⊆ S),
            (-1 : R) ^ (n - S.card) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases h : m ⊆ S <;> simp [h]
    rw [h1, h2, sum_supset_neg_one_pow n hm']
  rw [Finset.sum_congr rfl hinner]
  by_cases h : Finset.range n ∈ p.support
  · rw [Finset.sum_eq_single (Finset.range n)]
    · simp
    · intro b _ hb; simp [hb]
    · intro hnot; exact absurd h hnot
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp h).symm
    · intro m hm
      have hne : m ≠ Finset.range n := fun e => h (e ▸ hm)
      simp [hne]
/-- `XOR` 在 ℚ 上的代数表达；在 0/1 点 `S` 上等于 `|S| mod 2`（见 `prod_chi_indicator`）。 -/
noncomputable def chi (n : ℕ) (x : ℕ → ℚ) : ℚ :=
  (1 - ∏ i ∈ Finset.range n, (1 - 2 * x i)) / 2

theorem prod_chi_indicator (n : ℕ) {S : Finset ℕ} (hS : S ⊆ Finset.range n) :
    (∏ i ∈ Finset.range n, (1 - 2 * (if i ∈ S then (1 : ℚ) else 0)))
      = (-1 : ℚ) ^ S.card := by
  have hfac : ∀ i ∈ Finset.range n,
      (1 - 2 * (if i ∈ S then (1 : ℚ) else 0)) = (if i ∈ S then (-1 : ℚ) else 1) := by
    intro i _
    by_cases h : i ∈ S <;> norm_num [h]
  rw [Finset.prod_congr rfl hfac, Finset.prod_ite_mem, Finset.prod_const,
    Finset.inter_eq_right.mpr hS]

theorem sum_chi_alternating (n : ℕ) (hn : 1 ≤ n) :
    (∑ S ∈ (Finset.range n).powerset,
        (-1 : ℚ) ^ (n - S.card) * chi n (fun i => if i ∈ S then (1 : ℚ) else 0))
      = (-1 : ℚ) ^ (n + 1) * 2 ^ (n - 1) := by
  classical
  have hterm : ∀ S ∈ (Finset.range n).powerset,
      (-1 : ℚ) ^ (n - S.card) * chi n (fun i => if i ∈ S then (1 : ℚ) else 0)
        = ((-1 : ℚ) ^ (n - S.card) - (-1) ^ n) * (1 / 2) := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    have hle : S.card ≤ n := by simpa using Finset.card_le_card hS
    unfold chi
    rw [prod_chi_indicator n hS]
    have hk : (-1 : ℚ) ^ (n - S.card) * (-1) ^ S.card = (-1) ^ n := by
      rw [← pow_add]
      congr 1
      omega
    have hmul : (-1 : ℚ) ^ (n - S.card) * (1 - (-1) ^ S.card)
        = (-1) ^ (n - S.card) - (-1) ^ n := by
      rw [mul_sub, mul_one, hk]
    rw [← hmul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_sub_distrib]
  have hne : Finset.range n ≠ ∅ := by
    intro h
    have := congrArg Finset.card h
    simp at this
    omega
  have hsum1 : (∑ S ∈ (Finset.range n).powerset, (-1 : ℚ) ^ (n - S.card)) = 0 := by
    have hc := sum_powerset_neg_one_pow_sub_card (R := ℚ) (Finset.range n)
    rw [Finset.card_range] at hc
    rw [hc, if_neg hne]
  have hsum2 : (∑ S ∈ (Finset.range n).powerset, (-1 : ℚ) ^ n) = (2 : ℚ) ^ n * (-1) ^ n := by
    rw [Finset.sum_const, Finset.card_powerset, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [hsum1, hsum2]
  have h2 : (2 : ℚ) ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = n - 1 + 1 by omega]
    ring
  have hs : (-1 : ℚ) ^ (n + 1) = -((-1) ^ n) := by
    rw [pow_succ]
    ring
  rw [hs, h2]
  field_simp
  ring
/-- **主定理 2（修正版）**：ℚ 上，最高项 `X₀X₁…X_{n-1}` 的系数 = `(-1)^{n+1}2^{n-1}`。 -/
theorem parity_top_coeff (n : ℕ) (hn : 1 ≤ n) (p : Poly ℚ)
    (hsupp : ∀ m ∈ p.support, m ⊆ Finset.range n)
    (hag : ∀ S ∈ (Finset.range n).powerset,
      evalPoly (fun i => if i ∈ S then (1 : ℚ) else 0) p
        = chi n (fun i => if i ∈ S then (1 : ℚ) else 0)) :
    p (Finset.range n) = (-1 : ℚ) ^ (n + 1) * 2 ^ (n - 1) := by
  rw [← coeff_top_eq_alternating n p hsupp, Finset.sum_congr rfl (fun S hS => by rw [hag S hS])]
  exact sum_chi_alternating n hn
/-- **次数恰为 n**：与 parity 一致的（`range n` 内单项式的）多项式，支撑里必有 n 元单项式。 -/
theorem parity_needs_monomial_of_card (n : ℕ) (hn : 1 ≤ n) (p : Poly ℚ)
    (hsupp : ∀ m ∈ p.support, m ⊆ Finset.range n)
    (hag : ∀ S ∈ (Finset.range n).powerset,
      evalPoly (fun i => if i ∈ S then (1 : ℚ) else 0) p
        = chi n (fun i => if i ∈ S then (1 : ℚ) else 0)) :
    ∃ m ∈ p.support, m.card = n := by
  have hne : p (Finset.range n) ≠ 0 := by
    rw [parity_top_coeff n hn p hsupp hag]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt (by positivity))
  exact ⟨Finset.range n, Finsupp.mem_support_iff.mpr hne, Finset.card_range n⟩

theorem evalPoly_two_bits (x : ℕ → ZMod 2) :
    evalPoly x (Finsupp.single {0} 1 + Finsupp.single {1} 1) = x 0 + x 1 := by
  rw [evalPoly_add, evalPoly_single, evalPoly_single]
  simp
/-- **F₂ 反例（n = 2）**：`p = X₀+X₁` 在全部 4 个点上与 parity 一致，但 `X₀X₁` 系数是 0。 -/
theorem xorF2_degree_one :
    ∃ p : Poly (ZMod 2),
      (∀ S ∈ (Finset.range 2).powerset,
          evalPoly (fun i => if i ∈ S then (1 : ZMod 2) else 0) p
            = (if 0 ∈ S then (1 : ZMod 2) else 0) + (if 1 ∈ S then (1 : ZMod 2) else 0))
        ∧ p (Finset.range 2) = 0 := by
  refine ⟨Finsupp.single {0} 1 + Finsupp.single {1} 1, ?_, ?_⟩
  · intro S _
    rw [evalPoly_two_bits]
  · rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    have h1 : ({0} : Finset ℕ) ≠ Finset.range 2 := by
      intro h
      have := congrArg (fun s : Finset ℕ => (1 : ℕ) ∈ s) h
      simp at this
    have h2 : ({1} : Finset ℕ) ≠ Finset.range 2 := by
      intro h
      have := congrArg (fun s : Finset ℕ => (0 : ℕ) ∈ s) h
      simp at this
    simp [h1, h2]

/-- 任务书 §4 的乘积展开：单单项式 `X₀X₁…X_{n-1}` 的取值就是乘积。 -/
theorem parity_monomial_full (x : ℕ → R) (n : ℕ) :
    evalPoly x (Finsupp.single (Finset.range n) 1) = ∏ i ∈ Finset.range n, x i := by
  rw [evalPoly_single, one_mul]

def anfCoeff (m : Finset ℕ) : ℤ :=
  ∑ T ∈ m.powerset, (-1 : ℤ) ^ (m.card - T.card) * ((T.card : ℤ) % 2)


-- n = 3：穷举 8 个位掩码，打印 (掩码, ANF 系数)。期望 {1,2,4}→1；{3,5,6}→-2；{7}→4
#eval (List.range 8).map (fun k => (k, anfCoeff ((Finset.range 3).filter (fun i => k / 2 ^ i % 2 = 1))))
#eval anfCoeff (Finset.range 3)
-- n = 2 的最高项系数应为 -2
#eval anfCoeff (Finset.range 2)

end PvsNP
