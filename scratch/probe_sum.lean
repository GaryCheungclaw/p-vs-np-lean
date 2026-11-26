import PvsNP.ChainJoin
import PvsNP.CountBits
open Finset
namespace PvsNP
namespace ProbeSum
open PvsNP Lookup ChainJoin
set_option autoImplicit false
def roundSteps (W q m k a v : ℕ) (A : List (ℕ × Bool)) : ℕ :=
  StepB.oneStepSteps W q m k a v A + 1 + phase12Steps W k A
def roundsSteps (W q m a v : ℕ) (A : List (ℕ × Bool)) : ℕ → ℕ
  | 0 => 0
  | K + 1 => roundsSteps W q m a v A K + roundSteps W q m K a v A
theorem roundSteps_linear (W q m a v : ℕ) (A : List (ℕ × Bool)) (k : ℕ) (hW : 1 ≤ W) :
    roundSteps W q m k a v A = roundSteps W q m 0 a v A + (2 * W + 11) * k := by
  induction k with
  | zero => simp
  | succ k ih => sorry

theorem rs_succ (W q m a v : ℕ) (A : List (ℕ × Bool)) (K : ℕ) :
    roundsSteps W q m a v A (K + 1) = roundsSteps W q m a v A K + roundSteps W q m K a v A := rfl
example (W q m a v : ℕ) (A : List (ℕ × Bool)) (K : ℕ) :
    roundsSteps W q m a v A K = ∑ i ∈ Finset.range K, roundSteps W q m i a v A := by
  induction K with
  | zero => simp [roundsSteps]
  | succ K ih => rw [rs_succ, ih, Finset.sum_range_succ]
example (W q m a v : ℕ) (A : List (ℕ × Bool)) (K : ℕ) (hW : 1 ≤ W) :
    roundsSteps W q m a v A K = K * roundSteps W q m 0 a v A + (2 * W + 11) * ∑ i ∈ Finset.range K, i := by
  rw [show roundsSteps W q m a v A K = ∑ i ∈ Finset.range K, roundSteps W q m i a v A from by
    induction K with
    | zero => simp [roundsSteps]
    | succ K ih => rw [rs_succ, ih, Finset.sum_range_succ]]
  rw [show (∑ i ∈ Finset.range K, roundSteps W q m i a v A)
      = ∑ i ∈ Finset.range K, (roundSteps W q m 0 a v A + (2 * W + 11) * i) from by
        apply Finset.sum_congr rfl
        intro i hi
        exact roundSteps_linear W q m a v A i hW]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.mul_sum, smul_eq_mul]
  simp [mul_comm]

end ProbeSum
end PvsNP
