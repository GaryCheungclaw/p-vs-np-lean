/-
# L12l · 规格层的代价账：递归调用数上界 `T(k) ≤ (2n+1)^k`

本文件**只新建**，不改任何已有文件；零 `sorry` / `admit` / 新 `axiom`。
接 L12j（`PvsNP.SavitchSpecGeneral`：`reachZ` 的形状 = `.any` over
`List.finRange n`，每一项是两次 `reachZ k`）。

## 0. 口径（别被误读）

Savitch 的空间省在**深度优先 + 复用**：同一时刻只有一条递归链在栈上，
所以**空间 ≈ 调用深度 × 每层帧**,而**不是**总调用数。本卡的 `calls` 只是
**时间侧**（总调用次数）的上界，用来谈「省空间」时必须再除以深度——它本身
**不是**空间界。

每层枚举 `n` 个中点、每个中点两次子调用：

* `calls n 0 = 1`（叶子，一次直接判定）；
* `calls n (k+1) = 1 + 2·n·calls n k`（本体一次 + 每个中点两次子调用）。

本卡把它的上界 `T(k) ≤ (2n+1)^k` 机检下来（纯算术，不碰机器）。

## 1. 公理账

文末 `#print axioms` 只 `propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.SavitchSpecGeneral

namespace PvsNP

/-! ## §2 计数定义与上界 -/

/-- 规格层递归调用数：`calls n k` 是「每层枚举 `n` 个中点、每个中点两次
子调用」的树总节点数。定义照 Savitch 的 `1 + 2n·T(k-1)`。 -/
def calls : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, k + 1 => 1 + 2 * n * calls n k

/-- **验收 1（上界）**：`calls n k ≤ (2n+1)^k`。

归纳 `k`：
* 基：`calls n 0 = 1 = (2n+1)^0`；
* 步：`1 + 2n·calls n k ≤ 1 + 2n·(2n+1)^k ≤ (2n+1)^k + 2n·(2n+1)^k
  = (2n+1)^(k+1)`，中间用 `(2n+1)^k ≥ 1`。 -/
theorem calls_le_pow (n k : ℕ) : calls n k ≤ (2 * n + 1) ^ k := by
  induction k with
  | zero => simp [calls]
  | succ k ih =>
    rw [calls, Nat.pow_succ]
    have hp : 0 < (2 * n + 1) ^ k := pow_pos (by omega) k
    have h1 : 1 ≤ (2 * n + 1) ^ k := hp
    have h2 : 2 * n * calls n k ≤ 2 * n * (2 * n + 1) ^ k :=
      Nat.mul_le_mul_left _ ih
    calc 1 + 2 * n * calls n k
        ≤ 1 + 2 * n * (2 * n + 1) ^ k := Nat.add_le_add_left h2 1
      _ ≤ (2 * n + 1) ^ k * (2 * n + 1) := by nlinarith [h1]

/-! ## §3 具体数：`n = 3` 的前四层 -/

-- `k = 0`：叶子，一次。
#eval calls 3 0
-- `k = 1`：`1 + 2·3·1 = 7`。
#eval calls 3 1
-- `k = 2`：`1 + 2·3·7 = 43`。
#eval calls 3 2
-- `k = 3`：`1 + 2·3·43 = 259`。
#eval calls 3 3

/-- **验收 2**：`calls 3 2 = 43`（三条中点各两次子调用的账）。 -/
theorem calls_three_two : calls 3 2 = 43 := by decide

/-- 界 `(2·3+1)^2 = 49` 确实容得下 `43`。 -/
theorem calls_three_two_le : 43 ≤ 7 ^ 2 := by decide

/-- 四层数各自落地。 -/
example : calls 3 0 = 1 := by decide
example : calls 3 1 = 7 := by decide
example : calls 3 3 = 259 := by decide

/-- 界**不紧**：`43 ≠ 49`（`(2n+1)^k` 是上界，不是等式）。 -/
example : (43 : ℕ) ≠ 49 := by decide

/-- `43 ≠ 1`：两层账不是叶子。 -/
example : (43 : ℕ) ≠ 1 := by decide

/-- 上界在 `n = 3, k = 2` 处真的算出来：`calls 3 2 = 43 ≤ 49`。 -/
example : calls 3 2 ≤ (2 * 3 + 1) ^ 2 := calls_le_pow 3 2

/-- 界不紧的具体化：`calls 3 2` 严格小于 `(2·3+1)^2`。 -/
example : calls 3 2 < (2 * 3 + 1) ^ 2 := by decide

/-! ## §4 递归式本身（一步展开） -/

/-- `calls` 的一步展开（用于对外解释 `1 + 2n·T(k-1)`）。 -/
theorem calls_succ (n k : ℕ) : calls n (k + 1) = 1 + 2 * n * calls n k := rfl

/-- 两层账手动重算：`calls 3 2 = 1 + 2·3·calls 3 1 = 1 + 6·7 = 43`。 -/
example : calls 3 2 = 1 + 2 * 3 * calls 3 1 := calls_succ 3 1

/-- 上界与递归式并置：`calls 3 (k+1) ≤ (7)^(k+1)` 的具体 `k = 1` 情形。 -/
example : calls 3 1 ≤ 7 ^ 1 := calls_le_pow 3 1

/-! ## §5 公理自检 -/

#print axioms calls_le_pow
#print axioms calls_three_two
#print axioms calls_three_two_le
#print axioms calls_succ

end PvsNP
