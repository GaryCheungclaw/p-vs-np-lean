/-
# L12m · 规格空间账：`(k+1)·3W ≤ spaceBudget`

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 干什么

L12l 给了时间侧 `T(k) ≤ (2n+1)^k`。空间侧的说法是：
- 每一层要存 3 个顶点（左/头/右），每个顶点 `W n` 位；
- 深度是 `k+1` 层；
- 所以按层复用，规格表总共占 `(k+1) * 3 * W n` 位。

这一笔账要求它落在 L10k 的 Savitch 满深预算
`spaceBudget n = W n * (3 * W n + 1)` 之内——**前提是深度不超过 `W n`**
（`k+1 ≤ W n`），也就是不能比满深下潜还深。本卡把这条算术不等式机检下来。

实测（本仓库定义）：`W n = Nat.log2 n + 2`，
`W 1000 = 11`、`specSpace 1000 10 = 363`、`spaceBudget 1000 = 374`。

## 缺口（写明）

假设 `hk : k+1 ≤ W n` **不可去**：深度超过 `W n` 时这笔账就不成立
（`n = 4, k = 4`：`specSpace 4 4 = 60 > 52 = spaceBudget 4`）。
-/

import PvsNP.SavitchGapBridge2

set_option linter.unusedVariables false

namespace PvsNP
namespace SavitchSpecSpace

open SavitchGapBridge2 SavitchStackTM

/-! ## §1 规格空间定义 -/

/-- 规格表空间（位）：深度 `k+1` 层 × 每层 3 个顶点 × 每顶点 `W n` 位。 -/
def specSpace (n k : ℕ) : ℕ := (k + 1) * (3 * W n)

/-! ## §2 主不等式（验收 1） -/

/-- **规格空间 ≤ 满深预算**：`(k+1)·3W ≤ W·3W ≤ W·(3W+1)`。
    条件 `k+1 ≤ W n`（深度不超过满深），不可去（见 §4）。 -/
theorem specSpace_le_budget (n k : ℕ) (hk : k + 1 ≤ W n) :
    specSpace n k ≤ spaceBudget n := by
  unfold specSpace spaceBudget
  calc (k + 1) * (3 * W n) ≤ W n * (3 * W n) := Nat.mul_le_mul_right _ hk
    _ ≤ W n * (3 * W n + 1) := Nat.mul_le_mul_left _ (by omega)

/-- 等价写法：预算减去规格空间仍非负（同一件事的减法形）。 -/
theorem budget_sub_specSpace (n k : ℕ) (hk : k + 1 ≤ W n) :
    specSpace n k ≤ spaceBudget n :=
  specSpace_le_budget n k hk

/-! ## §3 具体数（验收 2） -/

/-- 实测定值：`W 1000 = 11`（`Nat.log2 1000 = 9`）。 -/
theorem W_1000 : W 1000 = 11 := by decide

/-- 具体规格表：`n = 1000`、深度 `11`（`k = 10`）→ `11 * 33 = 363` 位。 -/
theorem specSpace_1000 : specSpace 1000 10 = 363 := by decide

/-- 具体预算：`11 * (33 + 1) = 374` 位。 -/
theorem spaceBudget_1000 : spaceBudget 1000 = 374 := by decide

/-- 两个数不相等（验收 2 的 `≠`）：`363 ≠ 374`。 -/
theorem specSpace_ne_budget_1000 : specSpace 1000 10 ≠ spaceBudget 1000 := by
  rw [specSpace_1000, spaceBudget_1000]
  norm_num

#eval W 1000
#eval specSpace 1000 10
#eval spaceBudget 1000
#eval specSpace 1000 10 == spaceBudget 1000

/-! ## §4 边界：`k+1 > W n` 时不给结论 -/

/-- `n = 4` 时 `W 4 = 4`：深度 5（`k = 4`）已经超过满深。 -/
theorem W_4 : W 4 = 4 := by decide

/-- **反例（假设不可去）**：`n = 4, k = 4`，`specSpace = 5*12 = 60 > 52 = spaceBudget`。 -/
theorem specSpace_gt_budget_at_boundary : spaceBudget 4 < specSpace 4 4 := by
  decide

/-- 同一件的否定形：`specSpace 4 4 ≤ spaceBudget 4` 是**假**的。
    所以 `specSpace_le_budget` 里的 `hk` 不能省。 -/
theorem specSpace_le_budget_fails_without_hk :
    ¬ (specSpace 4 4 ≤ spaceBudget 4) := by
  decide

/-! ## §5 公理审计 -/

#print axioms specSpace_le_budget
#print axioms specSpace_1000
#print axioms spaceBudget_1000
#print axioms specSpace_ne_budget_1000
#print axioms specSpace_gt_budget_at_boundary

end SavitchSpecSpace
end PvsNP
