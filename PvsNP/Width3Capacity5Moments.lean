/-
  PvsNP/Width3Capacity5Moments.lean — §YY1a 矩：nb 的一阶/二阶矩（n = 5）

  对 A ⊆ OddSet5（`nb` 定义于 Width3Capacity5）：
  * `sum_nb`：∑_{u ∈ EvenSet5} nb(A,u) = 5·|A|（翻位双射）。
  * `sq_nb`：∑_{u ∈ EvenSet5} nb(A,u)² = 5·|A| + 4·M，M = d2pairs A
    （展开 ∑_u (∑_i [flip u i ∈ A])²，换 u ↦ flip u i，再按 (i,j) 计数；
    16×16 `decide` 小表 `pair_count`，最后用 JJ1 的 `sum_prod_adz`）。
-/
import Mathlib.Tactic
import PvsNP.Width3Capacity5
import PvsNP.Width3Capacity5Upper


namespace PvsNP.Width3Capacity5Eq

open Finset
open PvsNP.Width3Capacity5
  (bit w5 Odd5 OddSet5 EvenSet5 mem_OddSet5 mem_EvenSet5 OddSet5_card EvenSet5_card
   flip nb nb_mono Definable3_5 nb_le_of_definable models definable_of_term
   maxCapacity3_5_ge degenerate_n5 Sat LitSat SatLit Falsifies)
open PvsNP.Width3Capacity5Upper (d2 adz d2pairs sum_prod_adz adz_self n5_upper_le)

set_option linter.unusedVariables false

local notation "fl" => PvsNP.Width3Capacity5.flip

/-! ## 0 基本事实 -/

/-- 翻第 `i` 位是偶点集到奇点集的双射（`decide`，5×16 次）。 -/
theorem image_flip_Even :
    ∀ i ∈ Finset.range 5, (EvenSet5.image (fun u => fl u i)) = OddSet5 := by
  decide

/-- 异或抵消：`(u ^^^ 2^i) ^^^ 2^i = u`。 -/
theorem xor_cancel (u i : Nat) : (u ^^^ 2 ^ i) ^^^ 2 ^ i = u := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- `nb` 写成指示函数之和。 -/
theorem nb_eq_sum_ite (A : Finset Nat) (u : Nat) :
    nb A u = ∑ i ∈ Finset.range 5, (if fl u i ∈ A then 1 else 0) := by
  unfold nb
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- 逐点：两个 0/1 指示之积 = 合取指示。 -/
theorem ite_mul_ite (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then (1 : ℤ) else 0) * (if q then (1 : ℤ) else 0))
      = (if p ∧ q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-! ## 1 一阶矩：∑_{偶点} nb = 5|A| -/

/-- 每个偶点对 `i < 5` 的翻位双射保基数：`∑_{u 偶} [flip u i ∈ A] = |A|`。 -/
theorem sum_indicator (A : Finset Nat) (hA : A ⊆ OddSet5) (i : Nat) (hi : i ∈ Finset.range 5) :
    (∑ u ∈ EvenSet5, (if fl u i ∈ A then (1 : ℤ) else 0)) = (A.card : ℤ) := by
  have himg := image_flip_Even i hi
  have hinj : ∀ x ∈ EvenSet5, ∀ y ∈ EvenSet5, fl x i = fl y i → x = y := by
    intro x _ y _ h
    unfold PvsNP.Width3Capacity5.flip at h
    have := congrArg (fun t => t ^^^ 2 ^ i) h
    rwa [xor_cancel x i, xor_cancel y i] at this
  have key : (∑ a ∈ EvenSet5.image (fun u => fl u i), (if a ∈ A then (1 : ℤ) else 0))
      = ∑ u ∈ EvenSet5, (if fl u i ∈ A then (1 : ℤ) else 0) :=
    Finset.sum_image hinj
  calc (∑ u ∈ EvenSet5, (if fl u i ∈ A then (1 : ℤ) else 0))
      = ∑ a ∈ EvenSet5.image (fun u => fl u i), (if a ∈ A then (1 : ℤ) else 0) :=
        key.symm
    _ = ∑ a ∈ OddSet5, (if a ∈ A then (1 : ℤ) else 0) := by rw [himg]
    _ = A.card := by
        have hfilter : OddSet5.filter (fun a => a ∈ A) = A := by
          ext a
          constructor
          · intro h; exact (Finset.mem_filter.mp h).2
          · intro h; exact Finset.mem_filter.mpr ⟨hA h, h⟩
        rw [← Finset.sum_filter, hfilter]
        simp

/-- 一阶矩（ℤ 版）。 -/
theorem sum_nb (A : Finset Nat) (hA : A ⊆ OddSet5) :
    (∑ u ∈ EvenSet5, (nb A u : ℤ)) = 5 * (A.card : ℤ) := by
  have hpt : ∀ u, (nb A u : ℤ) = ∑ i ∈ Finset.range 5, (if fl u i ∈ A then (1 : ℤ) else 0) := by
    intro u
    rw [nb_eq_sum_ite]
    push_cast
    rfl
  calc (∑ u ∈ EvenSet5, (nb A u : ℤ))
      = ∑ u ∈ EvenSet5, ∑ i ∈ Finset.range 5, (if fl u i ∈ A then (1 : ℤ) else 0) := by
        exact Finset.sum_congr rfl (fun u _ => hpt u)
    _ = ∑ i ∈ Finset.range 5, ∑ u ∈ EvenSet5, (if fl u i ∈ A then (1 : ℤ) else 0) :=
        Finset.sum_comm
    _ = ∑ i ∈ Finset.range 5, (A.card : ℤ) := by
        exact Finset.sum_congr rfl (fun i hi => sum_indicator A hA i hi)
    _ = 5 * (A.card : ℤ) := by
        rw [Finset.sum_const, Finset.card_range]
        norm_num

/-! ## 2 二阶矩：∑_{偶点} nb² = 5|A| + 4M -/

/-- 16×16 小表：给定 a,b ∈ OddSet5，(i,j) 使 `a ^^^ 2^i ^^^ 2^j = b` 的数目。 -/
theorem pair_count :
    ∀ a ∈ OddSet5, ∀ b ∈ OddSet5,
      (∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
          (if a ^^^ 2 ^ i ^^^ 2 ^ j = b then (1 : ℤ) else 0))
        = (if a = b then 5 else if d2 a b then 2 else 0) := by
  decide

/-- 每个 `(i,j)`：把 `u` 换成 `a = flip u i`，内层和 = 对 A 的指示和。 -/
theorem inner_eq (A : Finset Nat) (hA : A ⊆ OddSet5) (i : Nat) (hi : i ∈ Finset.range 5)
    (j : Nat) (hj : j ∈ Finset.range 5) :
    (∑ u ∈ EvenSet5, ((if fl u i ∈ A then (1 : ℤ) else 0)
        * (if fl u j ∈ A then (1 : ℤ) else 0)))
      = ∑ a ∈ A, (if a ^^^ 2 ^ i ^^^ 2 ^ j ∈ A then (1 : ℤ) else 0) := by
  have himg := image_flip_Even i hi
  have hinj : ∀ x ∈ EvenSet5, ∀ y ∈ EvenSet5, fl x i = fl y i → x = y := by
    intro x _ y _ h
    unfold PvsNP.Width3Capacity5.flip at h
    have := congrArg (fun t => t ^^^ 2 ^ i) h
    rwa [xor_cancel x i, xor_cancel y i] at this
  rw [Finset.sum_congr rfl (fun u (_ : u ∈ EvenSet5) =>
    ite_mul_ite (fl u i ∈ A) (fl u j ∈ A))]
  have step2 : (∑ u ∈ EvenSet5, (if (fl u i ∈ A ∧ fl u j ∈ A) then (1 : ℤ) else 0))
      = ∑ a ∈ OddSet5,
          (if (a ∈ A ∧ a ^^^ 2 ^ i ^^^ 2 ^ j ∈ A) then (1 : ℤ) else 0) := by
    rw [← himg, Finset.sum_image hinj]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have hc : (u ^^^ 2 ^ i) ^^^ 2 ^ i ^^^ 2 ^ j = u ^^^ 2 ^ j := by
      rw [xor_cancel u i]
    show (if ((u ^^^ 2 ^ i) ∈ A ∧ (u ^^^ 2 ^ j) ∈ A) then (1 : ℤ) else 0)
        = (if ((u ^^^ 2 ^ i) ∈ A ∧ ((u ^^^ 2 ^ i) ^^^ 2 ^ i ^^^ 2 ^ j) ∈ A)
            then (1 : ℤ) else 0)
    rw [hc]
  rw [step2, ← Finset.sum_filter, ← Finset.sum_filter]
  have hfeq : OddSet5.filter (fun a => a ∈ A ∧ a ^^^ 2 ^ i ^^^ 2 ^ j ∈ A)
      = A.filter (fun a => a ^^^ 2 ^ i ^^^ 2 ^ j ∈ A) := by
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨-, ha, hb⟩; exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩; exact ⟨hA ha, ha, hb⟩
  rw [hfeq]

/-- A 中一对 `(a,b)` 的权重：`a = b` 时 5，`d2` 时 2，其余 0。 -/
theorem pair_weight (A : Finset Nat) (hA : A ⊆ OddSet5) (a : Nat) (ha : a ∈ A)
    (b : Nat) (hb : b ∈ A) :
    (if a = b then (5 : ℤ) else if d2 a b then 2 else 0)
      = 5 * (if a = b then (1 : ℤ) else 0) + 2 * adz a b := by
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, if_pos rfl, adz_self]
    norm_num
  · rw [if_neg hab, if_neg hab]
    unfold adz
    by_cases h2 : d2 a b <;> simp [h2]

/-- 二阶矩恒等式。 -/
theorem sq_nb (A : Finset Nat) (hA : A ⊆ OddSet5) :
    (∑ u ∈ EvenSet5, (nb A u : ℤ) ^ 2) = 5 * (A.card : ℤ) + 4 * (d2pairs A : ℤ) := by
  have hpt : ∀ u, (nb A u : ℤ) = ∑ i ∈ Finset.range 5, (if flip u i ∈ A then (1 : ℤ) else 0) := by
    intro u
    rw [nb_eq_sum_ite]
    push_cast
    rfl
  have expand : (∑ u ∈ EvenSet5, (nb A u : ℤ) ^ 2)
      = ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
          ∑ u ∈ EvenSet5, ((if flip u i ∈ A then (1 : ℤ) else 0)
            * (if flip u j ∈ A then (1 : ℤ) else 0)) := by
    simp only [hpt, pow_two]
    rw [Finset.sum_congr rfl (fun u (_ : u ∈ EvenSet5) => Finset.sum_mul_sum _ _ _ _)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  rw [expand]
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => inner_eq A hA i hi j hj))]
  -- 三重求和换序：Σ_i Σ_j Σ_a  →  Σ_a Σ_i Σ_j
  have hswap : (∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5, ∑ a ∈ A,
        (if a ^^^ 2 ^ i ^^^ 2 ^ j ∈ A then (1 : ℤ) else 0))
      = ∑ a ∈ A, ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
        (if a ^^^ 2 ^ i ^^^ 2 ^ j ∈ A then (1 : ℤ) else 0) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.range 5) => Finset.sum_comm)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
  rw [hswap]
  -- 每个 a：内层展开为 Σ_{b∈A} 计数
  have hper : ∀ a ∈ A,
      (∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
        (if a ^^^ 2 ^ i ^^^ 2 ^ j ∈ A then (1 : ℤ) else 0))
      = ∑ b ∈ A, (∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
          (if a ^^^ 2 ^ i ^^^ 2 ^ j = b then (1 : ℤ) else 0)) := by
    intro a ha
    have memb : ∀ x : Nat, (if x ∈ A then (1 : ℤ) else 0)
        = ∑ b ∈ A, (if x = b then (1 : ℤ) else 0) := by
      intro x
      exact (Finset.sum_ite_eq A x (fun _ => (1 : ℤ))).symm
    simp only [memb]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.range 5) => Finset.sum_comm)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
  rw [Finset.sum_congr rfl hper]
  -- 用 16×16 表
  have hper2 : ∀ a ∈ A,
      (∑ b ∈ A, (∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
          (if a ^^^ 2 ^ i ^^^ 2 ^ j = b then (1 : ℤ) else 0)))
      = ∑ b ∈ A, (if a = b then (5 : ℤ) else if d2 a b then 2 else 0) := by
    intro a ha
    refine Finset.sum_congr rfl (fun b hb => ?_)
    exact pair_count a (hA ha) b (hA hb)
  rw [Finset.sum_congr rfl hper2]
  -- 权重分解 + 两条已证事实
  rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb =>
    pair_weight A hA a ha b hb))]
  -- Σ_a Σ_b (5[a=b] + 2·adz)
  have hdiag : (∑ a ∈ A, ∑ b ∈ A, 5 * (if a = b then (1 : ℤ) else 0)) = 5 * (A.card : ℤ) := by
    have h1 : ∀ a, (∑ b ∈ A, 5 * (if a = b then (1 : ℤ) else 0))
        = 5 * (if a ∈ A then (1 : ℤ) else 0) := by
      intro a
      rw [← Finset.mul_sum, Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl (fun a _ => h1 a)]
    have h2 : (∑ a ∈ A, 5 * (if a ∈ A then (1 : ℤ) else 0)) = 5 * (A.card : ℤ) := by
      have : ∀ a ∈ A, 5 * (if a ∈ A then (1 : ℤ) else 0) = 5 := by
        intro a ha; rw [if_pos ha]; norm_num
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_eq_sum_ones]
      ring
    exact h2
  have hoff : (∑ a ∈ A, ∑ b ∈ A, 2 * adz a b) = 4 * (d2pairs A : ℤ) := by
    have h1 : (∑ a ∈ A, ∑ b ∈ A, 2 * adz a b) = 2 * ∑ p ∈ A.product A, adz p.1 p.2 := by
      have h2 : (∑ a ∈ A, ∑ b ∈ A, 2 * adz a b) = ∑ p ∈ A.product A, 2 * adz p.1 p.2 :=
        (Finset.sum_product A A (fun p => 2 * adz p.1 p.2)).symm
      rw [h2, Finset.mul_sum]
    rw [h1, sum_prod_adz]
    ring
  have hd2 : (∑ a ∈ A, ∑ b ∈ A, ((5 * (if a = b then (1 : ℤ) else 0)) + 2 * adz a b))
      = (∑ a ∈ A, ∑ b ∈ A, 5 * (if a = b then (1 : ℤ) else 0))
        + (∑ a ∈ A, ∑ b ∈ A, 2 * adz a b) := by
    have hinner : ∀ a, (∑ b ∈ A, ((5 * (if a = b then (1 : ℤ) else 0)) + 2 * adz a b))
        = (∑ b ∈ A, 5 * (if a = b then (1 : ℤ) else 0)) + (∑ b ∈ A, 2 * adz a b) :=
      fun a => Finset.sum_add_distrib
    rw [Finset.sum_congr rfl (fun a _ => hinner a), Finset.sum_add_distrib]
  rw [hd2, hdiag, hoff]

end PvsNP.Width3Capacity5Eq
