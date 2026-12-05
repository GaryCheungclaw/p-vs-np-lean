/-
  PvsNP/HakenConstants.lean — 修正后的 Haken 常数件（单文件，只 import Mathlib）

  主目标：`4 * 2^(n-1) * 2^(n/4) ≤ 3^n`，对 `n = 4k`、`k ≥ 2`。
  代入 n = 4k 后左边为 `4 * 2^(4k-1) * 2^k = 2^(5k+1)`，故核心是
  `2^(5k+1) ≤ 3^(4k)`（每步左边 ×32、右边 ×81）。

  本文件另含：
  * n = 4 / 8 / 12 的数值对账（`#eval` 与 `decide`、`norm_num` 各一份）；
  * 边界：k = 1（n = 4）时 `2^6 = 64 ≤ 81 = 3^4` 成立；k = 0 时 `2 ≤ 1` 不成立。

  零 `sorry`、零新 `axiom`。
-/
import Mathlib

namespace PvsNP.HakenConstants

/-! ## §0 纯数值展开（`#eval`，非证明） -/

-- 原式在 n = 4 / 8 / 12 上的两边数值。
#eval (4 * 2 ^ (4 - 1) * 2 ^ (4 / 4), 3 ^ 4)
#eval (4 * 2 ^ (8 - 1) * 2 ^ (8 / 4), 3 ^ 8)
#eval (4 * 2 ^ (12 - 1) * 2 ^ (12 / 4), 3 ^ 12)

-- 化简形式 `2^(5k+1)` 与 `3^(4k)` 在 k = 1 / 2 / 3 上的数值。
#eval (2 ^ (5 * 1 + 1), 3 ^ (4 * 1))
#eval (2 ^ (5 * 2 + 1), 3 ^ (4 * 2))
#eval (2 ^ (5 * 3 + 1), 3 ^ (4 * 3))

/-! ## §1 核心算术：`2^(5k+1) ≤ 3^(4k)`（k ≥ 1） -/

/-- `2^(5k+1) ≤ 3^(4k)`：从 k = 1（`64 ≤ 81`）起归纳，
    每步左边 ×`2^5 = 32`、右边 ×`3^4 = 81`。 -/
theorem two_pow_fivek_succ_le_three_pow (k : ℕ) (hk : 1 ≤ k) :
    2 ^ (5 * k + 1) ≤ 3 ^ (4 * k) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
      have h5 : 5 * (k + 1) + 1 = 5 * k + 1 + 5 := by ring
      have h4 : 4 * (k + 1) = 4 * k + 4 := by ring
      rw [h5, h4, pow_add (2 : ℕ) (5 * k + 1) 5, pow_add (3 : ℕ) (4 * k) 4]
      have e2 : (2 : ℕ) ^ 5 = 32 := by norm_num
      have e3 : (3 : ℕ) ^ 4 = 81 := by norm_num
      rw [e2, e3]
      calc 2 ^ (5 * k + 1) * 32 ≤ 3 ^ (4 * k) * 32 := Nat.mul_le_mul_right 32 ih
        _ ≤ 3 ^ (4 * k) * 81 := Nat.mul_le_mul_left _ (by norm_num)

/-- `4 * 2^(4k-1) * 2^k = 2^(5k+1)`（k ≥ 1）：`4 = 2^2`，指数相加。 -/
theorem four_mul_two_pow_pred (k : ℕ) (hk : 1 ≤ k) :
    4 * 2 ^ (4 * k - 1) * 2 ^ k = 2 ^ (5 * k + 1) := by
  have e : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [e, ← pow_add, ← pow_add]
  congr 1
  omega

/-- **主不等式（k 形式）**：`k ≥ 2` 时 `4 * 2^(4k-1) * 2^k ≤ 3^(4k)`。 -/
theorem four_mul_two_pow_pred_le_three_pow (k : ℕ) (hk : 2 ≤ k) :
    4 * 2 ^ (4 * k - 1) * 2 ^ k ≤ 3 ^ (4 * k) := by
  rw [four_mul_two_pow_pred k (by omega)]
  exact two_pow_fivek_succ_le_three_pow k (by omega)

/-- **主不等式（n 形式）**：`n = 4k`、`k ≥ 2` 时
    `4 * 2^(n-1) * 2^(n/4) ≤ 3^n`。 -/
theorem haken_constant {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k) :
    4 * 2 ^ (n - 1) * 2 ^ (n / 4) ≤ 3 ^ n := by
  subst hn
  have hdiv : (4 * k) / 4 = k := by omega
  rw [hdiv]
  exact four_mul_two_pow_pred_le_three_pow k hk

/-! ## §2 n = 4 / 8 / 12 的数值对账（`decide` 与 `norm_num` 各一份） -/

/-- n = 4：`4·2^3·2^1 = 64 ≤ 81 = 3^4`。 -/
theorem haken_n4_decide :
    4 * 2 ^ (4 - 1) * 2 ^ (4 / 4) ≤ 3 ^ 4 := by decide

/-- n = 8：`4·2^7·2^2 = 2048 ≤ 6561 = 3^8`。 -/
theorem haken_n8_decide :
    4 * 2 ^ (8 - 1) * 2 ^ (8 / 4) ≤ 3 ^ 8 := by decide

/-- n = 12：`4·2^11·2^3 = 65536 ≤ 531441 = 3^12`。 -/
theorem haken_n12_decide :
    4 * 2 ^ (12 - 1) * 2 ^ (12 / 4) ≤ 3 ^ 12 := by decide

/-- n = 4 的 `norm_num` 版。 -/
theorem haken_n4_norm :
    4 * 2 ^ (4 - 1) * 2 ^ (4 / 4) ≤ 3 ^ 4 := by norm_num

/-- n = 8 的 `norm_num` 版。 -/
theorem haken_n8_norm :
    4 * 2 ^ (8 - 1) * 2 ^ (8 / 4) ≤ 3 ^ 8 := by norm_num

/-- n = 12 的 `norm_num` 版。 -/
theorem haken_n12_norm :
    4 * 2 ^ (12 - 1) * 2 ^ (12 / 4) ≤ 3 ^ 12 := by norm_num

/-- 一般定理在 n = 8（k = 2）上的实例，独立于上面的 `decide` 交叉核对。 -/
theorem haken_n8_via_general :
    4 * 2 ^ (8 - 1) * 2 ^ (8 / 4) ≤ 3 ^ 8 :=
  haken_constant (n := 8) (k := 2) (by norm_num) rfl

/-- 一般定理在 n = 12（k = 3）上的实例。 -/
theorem haken_n12_via_general :
    4 * 2 ^ (12 - 1) * 2 ^ (12 / 4) ≤ 3 ^ 12 :=
  haken_constant (n := 12) (k := 3) (by norm_num) rfl

/-! ## §3 边界：k = 1 成立，k = 0 不成立 -/

/-- k = 1（n = 4）：`2^6 = 64 ≤ 81 = 3^4`，成立。 -/
theorem boundary_k1 :
    2 ^ (5 * 1 + 1) ≤ 3 ^ (4 * 1) := by norm_num

/-- k = 1 的原式形状：`4·2^3·2^1 = 64 ≤ 81`，成立。 -/
theorem boundary_k1_orig :
    4 * 2 ^ (4 * 1 - 1) * 2 ^ 1 ≤ 3 ^ (4 * 1) := by norm_num

/-- k = 0 不成立：`2^1 = 2 > 1 = 3^0`。 -/
theorem boundary_k0_false :
    ¬ (2 ^ (5 * 0 + 1) ≤ 3 ^ (4 * 0)) := by norm_num

/-- k = 0 的反向严格不等式，写清方向：`3^0 = 1 < 2 = 2^1`。 -/
theorem boundary_k0_lt :
    3 ^ (4 * 0) < 2 ^ (5 * 0 + 1) := by norm_num

/-! ## §4 换算核对：n 形式与 k 形式在 n = 4k 时一致 -/

/-- `(4 * 2^(n-1) * 2^(n/4))` 与 `2^(5k+1)` 在 n = 4k（k ≥ 1）时相等。 -/
theorem n_form_eq_flux (k : ℕ) (hk : 1 ≤ k) :
    4 * 2 ^ (4 * k - 1) * 2 ^ ((4 * k) / 4) = 2 ^ (5 * k + 1) := by
  have hdiv : (4 * k) / 4 = k := by omega
  rw [hdiv]
  exact four_mul_two_pow_pred k hk

end PvsNP.HakenConstants
