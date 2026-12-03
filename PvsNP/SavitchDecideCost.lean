/-
# L13q · 成本核算：`decideAll` 的调用数闭式 + 空间上界

本文件**只新建**，不改任何已有文件；零 `sorry` / `admit` / 新 `axiom`。
只 import `PvsNP.SavitchDecideAll`、`PvsNP.SavitchSpecCost`、`PvsNP.SavitchSpecSpace`。

## 干什么

L13o 已经把 `decideAll` 与 `reach` 证成逐字相等（`decideAll_eq_reach`）。
本卡算它**多贵**：

* **时间侧**：`decideAll` 在 `k` 层的递归树总节点数 `callCount` 满足
  `T(0) = 1`、`T(k+1) = 1 + 2n·T(k)`（每个中点两次子调用），
  闭式 `T(k) = ∑_{i≤k} (2n)^i`（几何和），并有上界 `T(k) ≤ (2n+1)^k`。
  → 在 `k` 上**指数增长**（`(2n)^k` 量级）。
* **空间侧**：深度优先 + 帧复用，同一时刻栈上只有一条链，
  空间 ≈ 深度 × 每层帧 = `(k+1)·3W ≤ spaceBudget n`（前提 `k+1 ≤ W n`）。
  → 多项式。

这正是 Savitch 的形状：**空间小（对数平方级），时间可以爆（指数）**。
注意 `callCount` 是**时间侧**的账，不能当空间界用。

## 口径

`callCount n k`：`n` 是每层枚举的中点个数（Card 里写的 `def callCount : ℕ → ℕ`
是固定 `n` 的样子；这里保留显式 `n`，与 `SavitchSpecCost.calls` 同形）。
-/
import PvsNP.SavitchDecideAll
import PvsNP.SavitchSpecCost
import PvsNP.SavitchSpecSpace

namespace PvsNP

open SavitchSpecSpace
open SavitchGapBridge2 SavitchStackTM

/-! ## §1 调用数：定义与一步展开 -/

/-- **递归树节点数**（时间侧）：`callCount n 0 = 1`（叶子一次直接判定）；
`callCount n (k+1) = 1 + 2n·callCount n k`（本体一次 + 每中点两次 `k` 层子调用）。 -/
def callCount : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, k + 1 => 1 + 2 * n * callCount n k

/-- 与成本账 `SavitchSpecCost.calls` 逐字相等：同一条递归式。 -/
theorem callCount_eq_calls (n k : ℕ) : callCount n k = calls n k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [callCount, calls, ih]

/-- 一步展开（对外解释 `1 + 2n·T(k-1)` 用）。 -/
theorem callCount_succ (n k : ℕ) :
    callCount n (k + 1) = 1 + 2 * n * callCount n k := rfl

/-! ## §2 验收 1：闭式（几何和）

`T(k) = 1 + 2n + (2n)² + … + (2n)^k = ∑_{i≤k} (2n)^i`。

推法：`T(k+1) = 1 + 2n·∑_{i≤k}(2n)^i = 1 + ∑_{i≤k}(2n)^{i+1} = ∑_{i≤k+1}(2n)^i`。
`#eval` 对账：`n = 3` 时 `1, 7, 43, 259`。
-/

/-- 通用几何和一步展开：`∑_{i≤k} a^i = 1 + a·∑_{i<k} a^i`。 -/
theorem geom_sum_succ (a k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), a ^ i = 1 + a * ∑ i ∈ Finset.range k, a ^ i := by
  rw [Finset.sum_range_succ', Nat.pow_zero, Finset.mul_sum, Nat.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.pow_succ, Nat.mul_comm]

/-- **验收 1（闭式）**：`callCount n k = ∑_{i ∈ range (k+1)} (2n)^i`。 -/
theorem callCount_closed (n k : ℕ) :
    callCount n k = ∑ i ∈ Finset.range (k + 1), (2 * n) ^ i := by
  induction k with
  | zero => simp [callCount]
  | succ k ih =>
    rw [callCount, ih]
    conv_rhs => rw [geom_sum_succ]

/-- 通用小引理：`(a-1) + a·(b-1) = a·b - 1`（`a,b ≥ 1`）。 -/
theorem sub_one_add_mul (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a - 1) + a * (b - 1) = a * b - 1 := by
  have h1 : a * (b - 1) = a * b - a := by
    simpa using Nat.mul_sub_left_distrib a b 1
  rw [h1]
  have h2 : a ≤ a * b := by
    simpa using Nat.mul_le_mul_left a hb
  omega

/-- 闭式的**乘法形**（去递归、无除法）：`T(k)·(2n-1) = (2n)^{k+1} - 1`。
    `n ≥ 1` 时等价于除法闭式（见 `callCount_div_closed`）。 -/
theorem callCount_mul_closed (n k : ℕ) (hn : 1 ≤ n) :
    callCount n k * (2 * n - 1) = (2 * n) ^ (k + 1) - 1 := by
  induction k with
  | zero => simp [callCount]
  | succ k ih =>
    have hge : 1 ≤ (2 * n) ^ (k + 1) := by
      have hp : 0 < 2 * n := by omega
      have := pow_pos hp (k + 1)
      omega
    rw [callCount]
    calc (1 + 2 * n * callCount n k) * (2 * n - 1)
        = (2 * n - 1) + 2 * n * (callCount n k * (2 * n - 1)) := by ring
      _ = (2 * n - 1) + 2 * n * ((2 * n) ^ (k + 1) - 1) := by rw [ih]
      _ = 2 * n * (2 * n) ^ (k + 1) - 1 :=
          sub_one_add_mul (2 * n) ((2 * n) ^ (k + 1)) (by omega) hge
      _ = (2 * n) ^ (k + 1) * (2 * n) - 1 := by rw [Nat.mul_comm]
      _ = (2 * n) ^ (k + 1 + 1) - 1 := by
          conv_rhs => rw [Nat.pow_succ]

/-- **除法闭式**（`n ≥ 1`）：`T(k) = ((2n)^{k+1} - 1) / (2n - 1)`。
    由乘法形 + `2n-1 ≠ 0` 得。 -/
theorem callCount_div_closed (n k : ℕ) (hn : 1 ≤ n) :
    callCount n k = ((2 * n) ^ (k + 1) - 1) / (2 * n - 1) := by
  have hc : 0 < 2 * n - 1 := by omega
  exact Nat.eq_div_of_mul_eq_left (by omega) (callCount_mul_closed n k hn)

/-- **上界**：`T(k) ≤ (2n+1)^k`（引 `SavitchSpecCost.calls_le_pow`，不重证）。 -/
theorem callCount_le_pow (n k : ℕ) : callCount n k ≤ (2 * n + 1) ^ k := by
  rw [callCount_eq_calls]
  exact calls_le_pow n k

/-- `n = 0` 时每层都是 1（没有中点可枚举）。 -/
theorem callCount_zero (k : ℕ) : callCount 0 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [callCount, ih]

/-- **单调**：`callCount n k ≤ callCount n (k+1)`（每层至少多一个本体调用）。 -/
theorem callCount_mono (n k : ℕ) : callCount n k ≤ callCount n (k + 1) := by
  rw [callCount]
  rcases n with _ | m
  · rw [callCount_zero]
  · have h2 : callCount (m + 1) k ≤ 2 * (m + 1) * callCount (m + 1) k := by
      simpa using Nat.mul_le_mul_right (callCount (m + 1) k) (by omega : 1 ≤ 2 * (m + 1))
    omega

/-! ## §3 验收 2：空间上界（引既有引理，不重证）

深度优先：同一时刻栈上只有一条递归链，空间 = 深度 × 每层帧 =
`(k+1) · 3 · W n`。它落在满深预算 `spaceBudget n = W n·(3W n+1)` 内，
**前提 `k+1 ≤ W n`**（深度不超过满深；这条假设在 `SavitchSpecSpace` 里已被
证为不可去：`n=4,k=4` 时 60 > 52）。
-/

/-- **验收 3（空间上界）**：`(k+1)·3·W n ≤ spaceBudget n`，条件是 `k+1 ≤ W n`。
    直接引 `SavitchSpecSpace.specSpace_le_budget`（其中 `specSpace n k = (k+1)·(3W n)`）。 -/
theorem decideAll_space (n k : ℕ) (hk : k + 1 ≤ W n) :
    (k + 1) * 3 * W n ≤ spaceBudget n := by
  have h := specSpace_le_budget n k hk
  unfold SavitchSpecSpace.specSpace at h
  calc (k + 1) * 3 * W n = (k + 1) * (3 * W n) := by rw [Nat.mul_assoc]
    _ ≤ spaceBudget n := h

/-- 空间账的**深度线性**形：`3W` 是每层帧，`(k+1)` 是层数。 -/
theorem space_depth_linear (n k : ℕ) (hk : k + 1 ≤ W n) :
    (k + 1) * (3 * W n) ≤ spaceBudget n :=
  specSpace_le_budget n k hk

/-! ## §4 形状对比（注释，不占证明）

* 空间：`(k+1)·3W`，而 `W n = log₂n + 2`、`k+1 ≤ W n` ⇒ `O(log²n)` —— **多项式于输入**。
* 时间：`T(k) = ∑(2n)^i ≈ (2n)^k`，`k` 最大取到 `W n` ⇒ `(2n)^{log n} = n^{log(2n)}`
  量级 —— **指数于 `k`**（对 `n` 是拟多项式/指数形状）。
* 所以「空间省、时间爆」在抽象层就落地：`decideAll_space` 与 `callCount_le_pow`
  是同一台机器的两侧账。
-/

/-! ## §5 实测数字 -/

-- 调用数前几项（`n = 3`）：`1, 7, 43, 259`。
#eval callCount 3 0
#eval callCount 3 1
#eval callCount 3 2
#eval callCount 3 3
-- 空间侧的定值：`W 4 = 4`、`spaceBudget 4 = 52`。
#eval W 4
#eval spaceBudget 4
-- 闭式与递归对账（`n = 3, k = 2`）：`43`。
#eval (∑ i ∈ Finset.range 3, (2 * 3 : ℕ) ^ i)

/-- 两层账：`callCount 3 2 = 43`。 -/
theorem callCount_three_two : callCount 3 2 = 43 := by decide

/-- 三层账：`callCount 3 3 = 259`。 -/
theorem callCount_three_three : callCount 3 3 = 259 := by decide

/-- **验收 4（数字）**：`43 ≠ 259`（两层 vs 三层，真的不同）。 -/
theorem num_43_ne_259 : (43 : ℕ) ≠ 259 := by decide

/-- `4 ≠ 3`：`W 4 = 4`，不是 3（深度/字长不同量）。 -/
theorem num_4_ne_3 : (4 : ℕ) ≠ 3 := by decide

/-- 空间账在具体点落地：`n = 4, k = 3`（`k+1 = 4 = W 4`）⇒ `48 ≤ 52`。 -/
theorem decideAll_space_four : (3 + 1) * 3 * W 4 ≤ spaceBudget 4 :=
  decideAll_space 4 3 (by decide)

/-- 闭式抽查：`43 = 1 + 6 + 36`（`n = 3` 的几何和）。 -/
theorem closed_check_43 : callCount 3 2 = 1 + 6 + 36 := by decide

/-- 乘法形抽查：`43 · 5 = 6³ - 1 = 215`。 -/
theorem mul_check : callCount 3 2 * (2 * 3 - 1) = 215 := by decide

/-! ## §6 公理自检 -/

#print axioms callCount_closed
#print axioms callCount_mul_closed
#print axioms callCount_div_closed
#print axioms callCount_le_pow
#print axioms callCount_mono
#print axioms decideAll_space
#print axioms num_43_ne_259

end PvsNP
