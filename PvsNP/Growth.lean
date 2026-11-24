import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Growth of `ℕ[X]` on naturals, in the shape the BGS gap needs

`exists_slice_space_decider`（`PvsNP/Collapse.lean`）要把「枚举所有长度
`q.eval |x|` 的证书」压进**单一**多项式空间 `n ^ D + D`。需要的不是渐近说法，而是

  `∃ D, ∀ n, q.eval n ≤ n ^ D + D`   （D 是**一个数**，不是随 n 变的一族）

判据：`lake env lean PvsNP/Growth.lean` 零报错，`#print axioms` 只有 propext/Quot.sound。
-/

namespace PvsNP.Growth

open Polynomial Finset

/-- 只要 `2 ≤ n`，`k ≤ n ^ k`（用于把系数和这种常数吸进指数里）。 -/
theorem le_pow_self (k n : ℕ) (hn : 2 ≤ n) : k ≤ n ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hk : k ≤ n ^ k := ih
    have hpos : 0 < n ^ k := pow_pos (by omega) k
    calc k + 1 ≤ n ^ k + 1 := by omega
      _ ≤ n ^ k + n ^ k := by omega
      _ = 2 * n ^ k := by omega
      _ ≤ n * n ^ k := Nat.mul_le_mul_right _ hn
      _ = n ^ (k + 1) := by rw [pow_succ]; exact Nat.mul_comm n (n ^ k)

/-- `n ^ i ≤ n ^ d`：底数至少 1 时指数单调。 -/
theorem pow_le_pow_self {n i d : ℕ} (hn : 1 ≤ n) (h : i ≤ d) : n ^ i ≤ n ^ d :=
  Nat.pow_le_pow_right (by omega) h

/-- 常数项 = 在 0 处求值。 -/
theorem eval_zero_eq_coeff (q : ℕ[X]) : q.eval 0 = q.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range (x := 0)]
  rw [Finset.sum_range_succ']
  simp

/-- 常数项不超过系数和 `q.eval 1`。 -/
theorem coeff_zero_le_eval_one (q : ℕ[X]) : q.coeff 0 ≤ q.eval 1 := by
  conv_rhs => rw [Polynomial.eval_eq_sum_range (x := 1)]
  simp only [one_pow, Nat.mul_one]
  refine Finset.single_le_sum (f := fun i => q.coeff i) (fun i _ => Nat.zero_le _) ?_
  simp only [Finset.mem_range]
  omega

/-- `q.eval n ≤ (系数和) * n ^ deg q`，在 `n ≥ 1` 时。 -/
theorem eval_le_eval_one_mul_pow (q : ℕ[X]) {n : ℕ} (hn : 1 ≤ n) :
    q.eval n ≤ q.eval 1 * n ^ q.natDegree := by
  rw [Polynomial.eval_eq_sum_range (x := n), Polynomial.eval_eq_sum_range (x := 1)]
  simp only [one_pow, Nat.mul_one]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i hi
  simp only [Finset.mem_range] at hi
  exact Nat.mul_le_mul_left _ (pow_le_pow_self hn (by omega))

/-- 具体形式的界（后面所有空间账都用这个显式指数）。 -/
theorem eval_le_pow_add (q : ℕ[X]) (n : ℕ) :
    q.eval n ≤ n ^ (q.eval 1 + q.natDegree) + (q.eval 1 + q.natDegree) := by
  have hC : q.coeff 0 ≤ q.eval 1 := coeff_zero_le_eval_one q
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [eval_zero_eq_coeff]
    rcases Nat.eq_zero_or_pos (q.eval 1 + q.natDegree) with hD | hD
    · have hC0 : q.eval 1 = 0 := by omega
      simp only [hD, pow_zero, Nat.add_zero]
      omega
    · rw [Nat.zero_pow (by omega)]
      omega
  · have h1 : 1 ≤ n := hn
    have hstep : q.eval n ≤ q.eval 1 * n ^ q.natDegree := eval_le_eval_one_mul_pow q h1
    rcases Nat.eq_or_lt_of_le h1 with hone | htwo
    · subst hone
      simp only [one_pow]
      omega
    · have h2 : 2 ≤ n := htwo
      have hC' : q.eval 1 ≤ n ^ q.eval 1 := le_pow_self (q.eval 1) n h2
      calc q.eval n ≤ q.eval 1 * n ^ q.natDegree := hstep
        _ ≤ n ^ q.eval 1 * n ^ q.natDegree := Nat.mul_le_mul_right _ hC'
        _ = n ^ (q.eval 1 + q.natDegree) := (pow_add n (q.eval 1) q.natDegree).symm
        _ ≤ n ^ (q.eval 1 + q.natDegree) + (q.eval 1 + q.natDegree) := Nat.le_add_right _ _

/-- 主结论：每个 `ℕ[X]` 都被**单一**指数 `n ^ D + D` 压住（含 n = 0、1）。 -/
theorem exists_pow_add_bound (q : ℕ[X]) :
    ∃ D : ℕ, ∀ n : ℕ, q.eval n ≤ n ^ D + D :=
  ⟨_, eval_le_pow_add q⟩

/-- 复合：内层预算若已压进 `n ^ D`，其 `d` 次幂仍在单一指数 `D * d` 内。 -/
theorem pow_of_budget {b n D d : ℕ} (_hn : 2 ≤ n) (h : b ≤ n ^ D) :
    b ^ d ≤ n ^ (D * d) := by
  calc b ^ d ≤ (n ^ D) ^ d := Nat.pow_le_pow_left h d
    _ = n ^ (D * d) := by rw [← pow_mul]

/-- 复合后的总账：`b ≤ n^D` 时，`b^d + d ≤ n^(D*d + d) + (D*d + d)`。 -/
theorem composed_budget {b n D d : ℕ} (hn : 2 ≤ n) (h : b ≤ n ^ D) :
    b ^ d + d ≤ n ^ (D * d + d) + (D * d + d) := by
  have h1 : b ^ d ≤ n ^ (D * d) := pow_of_budget hn h
  have h2 : n ^ (D * d) ≤ n ^ (D * d + d) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
  omega

/-- 加法复合：两个 `n^D + D` 形状的预算相加仍在单一指数 `n^(D+E+1) + (D+E+1)` 内。 -/
theorem add_budget {n D E : ℕ} (hn : 1 ≤ n) :
    (n ^ D + D) + (n ^ E + E) ≤ n ^ (D + E + 1) + (D + E + 1) := by
  rcases Nat.eq_or_lt_of_le hn with hone | htwo
  · subst hone
    rw [one_pow, one_pow, one_pow]
    omega
  · have h2 : 2 ≤ n := htwo
    have hD1 : n ^ D * 2 ≤ n ^ (D + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left _ h2
    have hD2 : n ^ D * 2 ≤ n ^ (D + E + 1) :=
      le_trans hD1 (Nat.pow_le_pow_right (by omega) (by omega))
    have hE2 : n ^ E * 2 ≤ n ^ (D + E + 1) := by
      have hE1 : n ^ E * 2 ≤ n ^ (E + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_left _ h2
      exact le_trans hE1 (Nat.pow_le_pow_right (by omega) (by omega))
    have hsum : n ^ D + n ^ E ≤ n ^ (D + E + 1) := by omega
    omega

/-- 小输入（`n ≤ 1`）：各项只有常数级，全被 `K` 吸收。 -/
theorem absorb_small {m n d c K : ℕ} (hn : n ≤ 1) (hm : m ≤ K) (hmd : m ^ d ≤ K)
    (hdc : d + c ≤ K) :
    m + (m ^ d + d) + c ≤ n ^ (3 * K + 1) + (3 * K + 1) := by
  have hcases : n = 0 ∨ n = 1 := by omega
  rcases hcases with h | h
  · subst h
    have hz : (0 : ℕ) ^ (3 * K + 1) = 0 := Nat.zero_pow (by omega)
    rw [hz]; omega
  · subst h
    have ho : (1 : ℕ) ^ (3 * K + 1) = 1 := one_pow _
    rw [ho]; omega

/-- 大输入（`2 ≤ n`）：`m` 和 `m^d` 都已压进 `n^K`，剩余常数靠 `n^(3K+1)` 吸掉。 -/
theorem absorb_large {m n d c K : ℕ} (hn : 2 ≤ n) (hm : m ≤ n ^ K) (hmd : m ^ d ≤ n ^ K)
    (hdc : d + c ≤ K) :
    m + (m ^ d + d) + c ≤ n ^ (3 * K + 1) + (3 * K + 1) := by
  have hpow2 : 2 * n ^ K ≤ n ^ (K + 1) := by
    rw [pow_succ, Nat.mul_comm (n ^ K) n]
    exact Nat.mul_le_mul_right _ hn
  have hmono : n ^ (K + 1) ≤ n ^ (3 * K + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hfin : 2 * n ^ K + K ≤ n ^ (3 * K + 1) + (3 * K + 1) := by omega
  omega

/-- **空间账总表**：给证书多项式 `q` 和内层空间指数 `d`，产出**一个** `D`，使
证书长度、内层开销（`m^d + d`）、再加常数开销全部装进 `n^D + D`。
这就是 `exists_slice_space_decider` 最后要报的 `s.d`。 -/
theorem space_plan (q : ℕ[X]) (d : ℕ) :
    ∃ D : ℕ, ∀ n : ℕ,
      q.eval n + (q.eval n ^ d + d) + (q.natDegree + 4) ≤ n ^ D + D := by
  set A : ℕ := q.eval 1 + q.natDegree with hA
  set K : ℕ := (A + 1) * d + (A + 1) ^ d + A + (q.natDegree + 4) + d + 5 with hK
  have hKA : A ≤ K := by rw [hK]; omega
  have hKA1 : A + 1 ≤ K := by rw [hK]; omega
  have hKAd : (A + 1) * d ≤ K := by rw [hK]; omega
  have hKpow : (A + 1) ^ d ≤ K := by rw [hK]; omega
  have hKc : d + (q.natDegree + 4) ≤ K := by rw [hK]; omega
  refine ⟨3 * K + 1, ?_⟩
  intro n
  have hAq : q.eval n ≤ n ^ A + A := by
    have := eval_le_pow_add q n
    rw [hA]
    exact this
  by_cases hsmall : n ≤ 1
  · have hpow1 : n ^ A ≤ 1 := by
      have hcases : n = 0 ∨ n = 1 := by omega
      rcases hcases with h0 | h1
      · subst h0; cases A <;> simp
      · subst h1; simp
    refine absorb_small hsmall ?_ ?_ hKc
    · omega
    · have h1 : q.eval n ≤ A + 1 := by omega
      have h2 : q.eval n ^ d ≤ (A + 1) ^ d := Nat.pow_le_pow_left h1 d
      omega
  · have hn : 2 ≤ n := by omega
    have hAle : A ≤ n ^ A := le_pow_self A n hn
    have hm1 : q.eval n ≤ n ^ (A + 1) := by
      calc q.eval n ≤ n ^ A + A := hAq
        _ ≤ n ^ A + n ^ A := Nat.add_le_add_left hAle _
        _ = 2 * n ^ A := by omega
        _ ≤ n * n ^ A := Nat.mul_le_mul_right _ hn
        _ = n ^ (A + 1) := by rw [pow_succ]; exact Nat.mul_comm n (n ^ A)
    have hmK : q.eval n ≤ n ^ K := le_trans hm1 (Nat.pow_le_pow_right (by omega) hKA1)
    have hmdK : q.eval n ^ d ≤ n ^ K :=
      le_trans (Nat.pow_le_pow_left hm1 d)
        (le_trans (le_of_eq (pow_mul n (A + 1) d).symm)
          (Nat.pow_le_pow_right (by omega) hKAd))
    exact absorb_large hn hmK hmdK hKc

end PvsNP.Growth

#print axioms PvsNP.Growth.eval_le_pow_add
#print axioms PvsNP.Growth.exists_pow_add_bound
#print axioms PvsNP.Growth.composed_budget
#print axioms PvsNP.Growth.add_budget
#print axioms PvsNP.Growth.space_plan
