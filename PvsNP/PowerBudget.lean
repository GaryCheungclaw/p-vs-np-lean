import PvsNP.DupCycle3

/-!
# 预算的指数层：为什么「只有加倍」就够

方案一的查询里预算写成**一元**。要写 `|x|^d` 个 `true`，直觉上得会「乘 `n`」。
这里证明**不用**：`d * (log₂ n + 1)` 次**加倍**就够压过 `n^d`。

理由一句话：`n ≤ 2 ^ (log₂ n + 1)`，所以 `n^d ≤ 2 ^ (d * (log₂ n + 1))`。

于是幂打印机只需要：
1. 把 `m = d * (log₂ n + 1)` 算出来（`O(log n)`，小）
2. 从 1 个记号开始，加倍 `m` 次

`m = O(log n)`，所以**加倍次数是对数级的**，不是 `n` 级。这比「乘 n」便宜得多。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

/-- `n ≤ 2^(log₂ n + 1)`。 -/
theorem le_two_pow_log (n : ℕ) : n ≤ 2 ^ (Nat.log 2 n + 1) := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
  simpa [Nat.succ_eq_add_one] using Nat.le_of_lt h

/-- **核心不等式**：`n^d ≤ 2^(d * (log₂ n + 1))`。 -/
theorem pow_le_two_pow (n d : ℕ) : n ^ d ≤ 2 ^ (d * (Nat.log 2 n + 1)) := by
  calc n ^ d ≤ (2 ^ (Nat.log 2 n + 1)) ^ d := Nat.pow_le_pow_left (le_two_pow_log n) d
    _ = 2 ^ ((Nat.log 2 n + 1) * d) := by rw [Nat.pow_mul]
    _ = 2 ^ (d * (Nat.log 2 n + 1)) := by rw [Nat.mul_comm]

/-- 加倍 `m` 次之后，一元计数至少是 `n^d`（`m := d * (log₂ n + 1)`）。 -/
theorem dup_rounds_suffice (n d : ℕ) : n ^ d ≤ 2 ^ (d * (Nat.log 2 n + 1)) :=
  pow_le_two_pow n d

/-- 加倍次数是 `O(d log n)`：`d * (log₂ n + 1) ≤ d * (n + 1)`，是多项式。 -/
theorem dup_rounds_poly (n d : ℕ) : d * (Nat.log 2 n + 1) ≤ d * (n + 1) := by
  have h : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  exact Nat.mul_le_mul_left d (Nat.succ_le_succ h)

end PvsNP

#print axioms PvsNP.pow_le_two_pow
#print axioms PvsNP.dup_rounds_poly
