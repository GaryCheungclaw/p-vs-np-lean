/-
  PvsNP/Width3Capacity5Eq.lean — §YY1 焊接：n=5 宽 3 容量 = 8

  用 `Width3Capacity5Moments` 的两条矩恒等式 + `nb_le_of_definable`（偶点 A-邻居 ≤ 3）
  与 `Width3Capacity5Upper.n5_upper_le`（9 点集 M = d2pairs ≥ 22）：

  * `capacity_le_eight`：A ⊆ OddSet5 且 3-CNF 可定义 ⇒ |A| ≤ 8。
    （|A| ≥ 10 鸽笼；|A| = 9 时 ∑ nb² = 45+4M 夹在 [133,135] ⇒ M = 22，
      ∑ nb(3−nb) = 2 逼出唯一 p 使 nb(p) ∈ {1,2}，其余点 nb ∈ {0,3}，
      但 ∑ nb = 45 不可能 ≡ 1 或 2 (mod 3)。）
  * `maxCapacity3_5_le` / `maxCapacity3_5_eq`：容量 = 8。
-/
import Mathlib.Tactic
import PvsNP.Width3Capacity5Moments

namespace PvsNP.Width3Capacity5Eq

open Finset
open PvsNP.Width3Capacity5
  (bit w5 Odd5 OddSet5 EvenSet5 mem_OddSet5 mem_EvenSet5 OddSet5_card EvenSet5_card
   nb Definable3_5 nb_le_of_definable models definable_of_term
   maxCapacity3_5_ge degenerate_n5 Sat)
open PvsNP.Width3Capacity5Upper (d2 d2pairs n5_upper_le)

set_option linter.unusedVariables false

/-! ## 3 主计数：可定义 ⇒ |A| ≤ 8 -/

theorem capacity_le_eight (A : Finset Nat) (hA : A ⊆ OddSet5) (hdef : Definable3_5 A) :
    A.card ≤ 8 := by
  by_contra hcon
  have h9 : 9 ≤ A.card := by omega
  have hnb3 : ∀ u ∈ EvenSet5, nb A u ≤ 3 := nb_le_of_definable A hA hdef
  have hsum : (∑ u ∈ EvenSet5, (nb A u : ℤ)) = 5 * (A.card : ℤ) := sum_nb A hA
  have hupper : (∑ u ∈ EvenSet5, (nb A u : ℤ)) ≤ 48 := by
    have hle : (∑ u ∈ EvenSet5, (nb A u : ℤ)) ≤ ∑ u ∈ EvenSet5, (3 : ℤ) := by
      refine Finset.sum_le_sum (fun u hu => ?_)
      exact_mod_cast hnb3 u hu
    have h3 : (∑ u ∈ EvenSet5, (3 : ℤ)) = 48 := by
      rw [Finset.sum_const, EvenSet5_card]
      norm_num
    linarith
  rcases lt_or_eq_of_le h9 with h10 | hcard9
  · -- |A| ≥ 10：鸽笼
    have : (50 : ℤ) ≤ ∑ u ∈ EvenSet5, (nb A u : ℤ) := by
      rw [hsum]
      have : (9 : ℤ) < (A.card : ℤ) := by exact_mod_cast h10
      linarith
    linarith
  · -- |A| = 9：二阶矩 + M ≥ 22
    have hcard9 : A.card = 9 := hcard9.symm
    have hAsub : A ⊆ PvsNP.Width3Capacity5Upper.OddSet5 := hA
    have hM22 : 22 ≤ d2pairs A := n5_upper_le A hAsub hcard9
    have hsqv : (∑ u ∈ EvenSet5, (nb A u : ℤ) ^ 2) = 45 + 4 * (d2pairs A : ℤ) := by
      rw [sq_nb A hA, hcard9]
      norm_num
    have hupper2 : (∑ u ∈ EvenSet5, (nb A u : ℤ) ^ 2) ≤ 135 := by
      have hle : ∀ u ∈ EvenSet5, (nb A u : ℤ) ^ 2 ≤ 3 * (nb A u : ℤ) := by
        intro u hu
        have h3 : (nb A u : ℤ) ≤ 3 := by exact_mod_cast hnb3 u hu
        have h0 : (0 : ℤ) ≤ (nb A u : ℤ) := by positivity
        nlinarith
      have h1 : (∑ u ∈ EvenSet5, (nb A u : ℤ) ^ 2) ≤ ∑ u ∈ EvenSet5, 3 * (nb A u : ℤ) :=
        Finset.sum_le_sum hle
      have h2 : (∑ u ∈ EvenSet5, 3 * (nb A u : ℤ)) = 135 := by
        rw [← Finset.mul_sum, hsum, hcard9]
        norm_num
      linarith
    have hMle : d2pairs A ≤ 22 := by
      have h4 : 4 * (d2pairs A : ℤ) ≤ 90 := by linarith
      have h0 : (0 : ℤ) ≤ (d2pairs A : ℤ) := by positivity
      have h22 : (d2pairs A : ℤ) ≤ 22 := by omega
      exact_mod_cast h22
    have hM22' : d2pairs A = 22 := le_antisymm hMle hM22
    have hsq133 : (∑ u ∈ EvenSet5, (nb A u : ℤ) ^ 2) = 133 := by
      rw [hsqv, hM22']; norm_num
    have hsum45 : (∑ u ∈ EvenSet5, (nb A u : ℤ)) = 45 := by
      rw [hsum, hcard9]; norm_num
    -- Σ nb(3-nb) = 2
    have hh : (∑ u ∈ EvenSet5, (nb A u : ℤ) * (3 - (nb A u : ℤ))) = 2 := by
      have hpt : ∀ u, (nb A u : ℤ) * (3 - (nb A u : ℤ))
          = 3 * (nb A u : ℤ) - (nb A u : ℤ) ^ 2 := by intro u; ring
      rw [Finset.sum_congr rfl (fun u _ => hpt u)]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum45, hsq133]
      norm_num
    -- 每项 ∈ {0, 2}
    have hval : ∀ u ∈ EvenSet5, (nb A u : ℤ) * (3 - (nb A u : ℤ)) = 0
        ∨ (nb A u : ℤ) * (3 - (nb A u : ℤ)) = 2 := by
      intro u hu
      have h0 : (0 : ℤ) ≤ (nb A u : ℤ) := by positivity
      have h3 : (nb A u : ℤ) ≤ 3 := by exact_mod_cast hnb3 u hu
      set n : ℤ := (nb A u : ℤ) with hn
      interval_cases n <;> norm_num
    -- 找 p，项 = 2
    have hex : ∃ p ∈ EvenSet5, (nb A p : ℤ) * (3 - (nb A p : ℤ)) ≠ 0 := by
      by_contra h
      push_neg at h
      have h0 : (∑ u ∈ EvenSet5, (nb A u : ℤ) * (3 - (nb A u : ℤ))) = 0 :=
        Finset.sum_eq_zero h
      omega
    obtain ⟨p, hpE, hpne⟩ := hex
    have hp2 : (nb A p : ℤ) * (3 - (nb A p : ℤ)) = 2 := by
      rcases hval p hpE with h0 | h2
      · exact absurd h0 hpne
      · exact h2
    have hnp : (nb A p : ℤ) = 1 ∨ (nb A p : ℤ) = 2 := by
      have hfac : ((nb A p : ℤ) - 1) * ((nb A p : ℤ) - 2) = 0 := by
        nlinarith [hp2]
      rcases mul_eq_zero.mp hfac with h | h
      · left; linarith
      · right; linarith
    -- erase 上的项全为 0
    have hzer : (∑ u ∈ EvenSet5.erase p, (nb A u : ℤ) * (3 - (nb A u : ℤ))) = 0 := by
      have h := Finset.sum_erase_add (s := EvenSet5)
        (f := fun u => (nb A u : ℤ) * (3 - (nb A u : ℤ))) hpE
      linarith [h, hh, hp2]
    have hz : ∀ u ∈ EvenSet5.erase p, (nb A u : ℤ) * (3 - (nb A u : ℤ)) = 0 := by
      have hnonneg : ∀ u ∈ EvenSet5.erase p, 0 ≤ (nb A u : ℤ) * (3 - (nb A u : ℤ)) := by
        intro u hu
        rcases hval u (Finset.mem_of_mem_erase hu) with h | h <;> omega
      intro u hu
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzer u hu
    -- 在 erase 上 nb ∈ {0,3}，和 = 3K
    have h3f : ∀ u ∈ EvenSet5.erase p, (nb A u : ℤ)
        = 3 * (if nb A u = 3 then (1 : ℤ) else 0) := by
      intro u hu
      have h := hz u hu
      rcases mul_eq_zero.mp h with h1 | h1
      · have h1n : nb A u = 0 := by exact_mod_cast h1
        rw [h1n]; simp
      · have h3 : (nb A u : ℤ) = 3 := by linarith
        have h3n : nb A u = 3 := by exact_mod_cast h3
        rw [h3n]; simp
    have hK : (∑ u ∈ EvenSet5.erase p, (nb A u : ℤ))
        = 3 * (((EvenSet5.erase p).filter (fun u => nb A u = 3)).card : ℤ) := by
      rw [Finset.sum_congr rfl h3f, ← Finset.mul_sum, Finset.sum_boole]
    have hsplit : (nb A p : ℤ) + ∑ u ∈ EvenSet5.erase p, (nb A u : ℤ) = 45 := by
      have h := Finset.sum_erase_add (s := EvenSet5) (f := fun u => (nb A u : ℤ)) hpE
      linarith [h, hsum45]
    have hk : (45 : ℤ) - (nb A p : ℤ)
        = 3 * (((EvenSet5.erase p).filter (fun u => nb A u = 3)).card : ℤ) := by
      rw [← hK]; linarith
    rcases hnp with h | h <;> omega

/-! ## 4 焊接：容量 = 8 -/

theorem maxCapacity3_5_le (F : Finset (Finset (Nat × Bool)))
    (hwidth : ∀ C ∈ F, C.card ≤ 3) (hvar : ∀ C ∈ F, ∀ l ∈ C, l.1 < 5)
    (hodd : ∀ x < 32, Sat F x → Odd5 x) : (models F).card ≤ 8 := by
  have hA : models F ⊆ OddSet5 := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    exact mem_OddSet5.mpr ⟨Finset.mem_range.mp hx'.1, hodd x (Finset.mem_range.mp hx'.1) hx'.2⟩
  exact capacity_le_eight (models F) hA (definable_of_term F hwidth hvar)

/-- **§YY1 主定理**：n=5 宽 3 容量恰为 8。 -/
theorem maxCapacity3_5_eq :
    (∃ F : Finset (Finset (Nat × Bool)),
      (∀ C ∈ F, C.card ≤ 3) ∧ (∀ C ∈ F, ∀ l ∈ C, l.1 < 5) ∧
      (models F).card = 8 ∧ (∀ x < 32, Sat F x → Odd5 x))
    ∧ (∀ F : Finset (Finset (Nat × Bool)),
      (∀ C ∈ F, C.card ≤ 3) → (∀ C ∈ F, ∀ l ∈ C, l.1 < 5) →
      (∀ x < 32, Sat F x → Odd5 x) → (models F).card ≤ 8) :=
  ⟨maxCapacity3_5_ge, maxCapacity3_5_le⟩

/-- 由容量 8 得计数下界恰为 `16 / 8 = 2`（与 `degenerate_n5` 对齐）。 -/
theorem degenerate_n5_sharp :
    OddSet5.card = 16 ∧ OddSet5.card / 8 = 2 ∧
      (∀ A : Finset Nat, A ⊆ OddSet5 → Definable3_5 A → A.card ≤ 8) :=
  ⟨OddSet5_card, by decide, fun _ hA hd => capacity_le_eight _ hA hd⟩

end PvsNP.Width3Capacity5Eq
