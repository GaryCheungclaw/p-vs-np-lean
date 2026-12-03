/-
# L15n · 块宽与圈数的定量关系（`w` 位最多数 `2^w - 1` 圈）

只新建本文件 `PvsNP/BlockWidthBound.lean`，不改任何已有文件。
**纯算术**：不引真机、不跑模拟。零 `sorry` / `admit` / 新 `axiom`。

## 这一卡做了什么

L15m 实测 `13→14 / 14→15 / 15→0`（进位冲出第 4 位就丢，不饱和），
`k = 16` 与 `k = 0` 分不出来。本卡把这件事写成一般规律：

1. **一般界**：`w` 位能表示的数恰是 `k < 2^w`；写回读到的值就是 `k % 2^w`。
   `2^w ≤ k` 时读数绕回、与 `k` 不等（`w_bits_counts` / `w_bits_limit`）。
2. **特化到 4 位**：`2^4 - 1 = 15`，`16 % 2^4 = 0`——L15m 的实测就是这条公式的特例。
3. **反推位数**：`k` 圈需要 `w ≥ Nat.log2 k + 1` 位；`w ≤ Nat.log2 k` 位会绕回。
4. **数字**：`w = 3,4,5` 各能数到 `7,15,31` 圈；`(15:ℕ) ≠ 16`；
   `16 % 16 = 0` 是**取模后的读数**，绝不能被读成「`16 = 0`」这个假命题。
-/

import Mathlib.Tactic
import Mathlib.Data.Nat.Log

set_option linter.unusedVariables false

namespace PvsNP
namespace BlockWidthBound

/-! ## §1 一般界：`w` 位能数多少圈 -/

/-- 写回 `w` 位字段后再读出来的值：取模 `2^w`（进位冲出 `w` 位就被丢掉）。 -/
def wrap (w k : ℕ) : ℕ := k % 2 ^ w

/-- **验收 1（核心）**：`k < 2^w` 时 `w` 位装得下，写回读到的仍是 `k`。 -/
theorem w_bits_counts (w k : ℕ) (hk : k < 2 ^ w) : wrap w k = k :=
  Nat.mod_eq_of_lt hk

/-- 一般界的意义一句话：`w` 位能数的圈数上限是 `2^w - 1`
    （`k ≤ 2^w - 1` 与 `k < 2^w` 是同一件事）。 -/
theorem counts_iff_le_max (w k : ℕ) : k < 2 ^ w ↔ k ≤ 2 ^ w - 1 := by
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  omega

/-- **验收 1（核心）**：`2^w ≤ k` 时 `w` 位装不下，写回读到的值是 `k % 2^w`，
    而且它与 `k` 不相等（这就是「绕回」）。 -/
theorem w_bits_limit (w k : ℕ) (hk : 2 ^ w ≤ k) : wrap w k ≠ k := by
  intro h
  have hlt : wrap w k < 2 ^ w := Nat.mod_lt k (Nat.two_pow_pos w)
  rw [h] at hlt
  omega

/-- 绕回后读数一定变小（不是饱和，是真的掉了）。 -/
theorem wrap_lt_self (w k : ℕ) (hk : 2 ^ w ≤ k) : wrap w k < k :=
  lt_of_lt_of_le (Nat.mod_lt k (Nat.two_pow_pos w)) hk

/-- 位数形式：能装下 `k` 的位数一定多过 `Nat.log2 k`。 -/
theorem w_bits_counts_log2 (w k : ℕ) (hk0 : 0 < k) (hk : k < 2 ^ w) :
    Nat.log2 k < w :=
  (Nat.log2_lt (Nat.ne_of_gt hk0)).mpr hk

/-- 前提形状的推广：L15m 的 `k + 1 < 15` 在任意位宽下都只是 `k, k + 1` 都装得下。 -/
theorem succ_lt_pow (w k : ℕ) (hk : k + 1 < 2 ^ w) : k < 2 ^ w := by omega

/-! ## §2 特化到 4 位（接 L15m 的实测） -/

/-- **验收 2**：`4` 位块的最大值就是 `15`。 -/
theorem four_bits_max : 2 ^ 4 - 1 = 15 := by norm_num

/-- **验收 2**：`16` 写回 `4` 位，取模后读数是 `0`（绕回）。 -/
theorem four_bits_wrap : 16 % 2 ^ 4 = 0 := by norm_num

/-- 上面的取模值用 `wrap` 写：`wrap 4 16 = 0`。 -/
theorem four_bits_wrap_eq : wrap 4 16 = 0 := by decide

/-- 绕回的量：`16` 多出来整整一个 `2^4`。 -/
theorem four_bits_wrap_sub : 16 % 2 ^ 4 = 16 - 2 ^ 4 := by norm_num

/-- L15m 的 `14→15` 也一样是一般公式的特例：`15 < 2^4` 所以读回 `15`。 -/
theorem four_bits_counts_fifteen : wrap 4 15 = 15 :=
  w_bits_counts 4 15 (by norm_num)

/-- L15m 的 `15→0` 也一样：`16` 已经 `≥ 2^4`，读数 `≠ 16`。 -/
theorem four_bits_limit_sixteen : wrap 4 16 ≠ 16 :=
  w_bits_limit 4 16 (by norm_num)

/-- `4` 位的容量区间：`k ≤ 15` 时读回原值，`k ≥ 16` 时绕回。 -/
theorem four_bits_capacity (k : ℕ) : (k ≤ 15 → wrap 4 k = k) ∧ (16 ≤ k → wrap 4 k ≠ k) := by
  have h16 : (2 : ℕ) ^ 4 = 16 := by norm_num
  refine ⟨fun _ => w_bits_counts 4 k ?_, fun _ => w_bits_limit 4 k ?_⟩
  · omega
  · omega

/-! ## §3 反推：要数 `k` 圈需要几位 -/

/-- **验收 3**：任意正圈数都有一够宽的位宽（取 `w = k + 1`）。 -/
theorem bits_needed (k : ℕ) (hk : 0 < k) : ∃ w, k < 2 ^ w := by
  refine ⟨k + 1, ?_⟩
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
  exact lt_of_lt_of_le h1 h2

/-- **验收 3**：`Nat.log2 k + 1` 位就够（正好装下 `k`）。 -/
theorem bits_needed_log2_succ (k : ℕ) (hk : 0 < k) : k < 2 ^ (Nat.log2 k + 1) :=
  (Nat.log2_lt (Nat.ne_of_gt hk)).mp (Nat.lt_succ_self _)

/-- **验收 3**：`w ≤ Nat.log2 k` 位不够——读数会绕回（`w` 位最多数到 `2^w - 1 < k`）。 -/
theorem bits_needed_min (k w : ℕ) (hk : 0 < k) (hw : w ≤ Nat.log2 k) : wrap w k ≠ k := by
  have h : 2 ^ w ≤ k := (Nat.le_log2 (n := k) (Nat.ne_of_gt hk)).mp hw
  exact w_bits_limit w k h

/-- 同一件事的位数不等式：`k` 圈至少要 `Nat.log2 k + 1` 位。 -/
theorem bits_needed_lower (k w : ℕ) (hk : 0 < k) (h : k < 2 ^ w) : Nat.log2 k + 1 ≤ w := by
  have := (Nat.log2_lt (Nat.ne_of_gt hk)).mpr h
  omega

/-- 论文里那句「`w ≥ log2(k+1) + 1`」的充分性（不声称最优）。 -/
theorem bits_needed_succ (k w : ℕ) (h : Nat.log2 (k + 1) < w) : k < 2 ^ w := by
  have h1 : k + 1 < 2 ^ w := by
    by_cases h0 : k + 1 = 0
    · omega
    · exact (Nat.log2_lt h0).mp h
  omega

/-! ## §4 数字（`#eval`） -/

-- `w` 位最多数到 `2^w - 1` 圈：3 位 → 7、4 位 → 15、5 位 → 31
#eval [3, 4, 5].map (fun w => (w, 2 ^ w - 1)) -- [(3, 7), (4, 15), (5, 31)]

-- L15m 的两个关键读数
#eval (16 : ℕ) % 2 ^ 4 -- 0（绕回）
#eval (15 : ℕ) % 2 ^ 4 -- 15（装得下）
#eval (17 : ℕ) % 2 ^ 4 -- 1（绕回一圈再多 1）

-- 位数反推：15 只要 4 位，16 要 5 位
#eval Nat.log2 15 + 1 -- 4
#eval Nat.log2 16 + 1 -- 5

/-- `15 ≠ 16`：块的最大写数是 `15`，写不出 `16`。 -/
theorem fifteen_ne_sixteen : (15 : ℕ) ≠ 16 := by norm_num

/-- `16 ≠ 0`：`16` 作为自然数当然不是 `0`。 -/
theorem sixteen_ne_zero : (16 : ℕ) ≠ 0 := by norm_num

/-- ⚠️ 注意语境：**模 `16` 意义下** `16` 的读数是 `0`；
    这不是「`16 = 0`」（`sixteen_ne_zero` 已否掉），是取模丢进位。 -/
theorem sixteen_mod_sixteen_is_zero : (16 : ℕ) % 2 ^ 4 = 0 := by norm_num

/-- 两条并排放，防止被误读：`16 ≠ 0` 且 `16 % 16 = 0`。 -/
theorem sixteen_not_zero_but_mod_zero : (16 : ℕ) ≠ 0 ∧ (16 : ℕ) % 2 ^ 4 = 0 :=
  ⟨sixteen_ne_zero, sixteen_mod_sixteen_is_zero⟩

/-! ## §5 公理表 -/

#print axioms w_bits_counts
#print axioms counts_iff_le_max
#print axioms w_bits_limit
#print axioms wrap_lt_self
#print axioms w_bits_counts_log2
#print axioms succ_lt_pow
#print axioms four_bits_max
#print axioms four_bits_wrap
#print axioms four_bits_wrap_eq
#print axioms four_bits_counts_fifteen
#print axioms four_bits_limit_sixteen
#print axioms four_bits_capacity
#print axioms bits_needed
#print axioms bits_needed_log2_succ
#print axioms bits_needed_min
#print axioms bits_needed_lower
#print axioms bits_needed_succ
#print axioms fifteen_ne_sixteen
#print axioms sixteen_ne_zero
#print axioms sixteen_mod_sixteen_is_zero
#print axioms sixteen_not_zero_but_mod_zero

end BlockWidthBound
end PvsNP
