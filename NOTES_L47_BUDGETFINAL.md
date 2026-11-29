# L47 · 预算半逐输入收口（`Spre` 下移，拿掉 `hpre`）

上游：`NOTES_L44_BUDGET2.md`（`''` 的 `hpre` 是单一常数 `Spre`）、
`NOTES_L45_PREFIXSPACE.md`（`SprePrefix` / `hpre_prefix_space_all` / `SprePrefix_budget`）。

## 结论（一句话）

**终稿第 3 条前提已到最终形态**：

```lean
theorem sliceMachineOracle_bufBudgetFinal ... (hhalts : ∀ x, ∃ K e, … ∧ LoopExitShape …) :
    BufBudgetRun (sliceMachineOracle B l m (budgetD l m b)).M A (budgetD l m b)
```

**唯一的前提是 `hhalts`**（枚举段对每个输入跑完）。`hpre` 已被无条件填掉，不再有
「单一常数 `Spre` ≥ |x|」的真空问题。

## 前提清单（逐条）

| 类别 | 名字 | 是否缺口 | 说明 |
|---|---|---|---|
| ⚠️ **真前提** | `hhalts` | ✅ 是 | 枚举段对每个 `x` 在 `K` 步落到 `LoopExitShape` 出口 —— 终稿里「`L` 可判定」的那一面（真机器事实，非恒真） |
| 机器参数 | `hblank hne hsA hsR haskA haskR hwrA hwrR` | ❌ 否 | `B` 的内层机良构（空白带符号 / 停机态互异 / 等等），构造时给定常数 |
| 机器参数 | `CleanHaltsB_O B A m b` | ❌ 否 | `b` = 每候选步数常数，`Bb = b` |
| 机器参数 | `hm : 1 ≤ m`、`hl : l ≠ []` | ❌ 否 | 切片规格（表非空、分段数 ≥ 1） |
| ~~已填~~ | ~~`hpre`~~ | — | 由 `hpre_prefix_space_all B l m A x` 逐输入给 `Spre := SprePrefix l m x` |
| ~~已填~~ | ~~`hloopS`~~ | — | L44 已推（`hloopS_of_halts`） |
| ~~已填~~ | ~~`hloopB`~~ | — | L43 已推（`hloopB_chain_buf`） |

## `D` 的最终式子

```lean
def budgetD (l : List ℕ) (m b : ℕ) : ℕ :=
  30 + (6 * (l.flatMap CodeBits.unary).length + 14 * m + 27 + b)
```

即 **`D = 30 + 6|tab| + 14m + 27 + b`**，`|tab| = (l.flatMap CodeBits.unary).length`。
与输入无关（常数），且 `∀ x, max(…) ≤ |x|^D + D`。

### 为什么这个 `D` 够（收口方式 = 题面第 3 条「抬一档」）

1. `SprePrefix_budget`：`max (Spre+prefixTime) (max Spre (m+2+Spre) + b) ≤ 6|x| + C`，
   `C = 6|tab| + 14m + 27 + b`。
2. `linear_le_pow_add`：取 `D = 30 + C`，则 `6n + C ≤ n^D + D` 对所有 `n : ℕ`：
   - `n = 0`：`C ≤ 30 + C = D`；
   - `1 ≤ n ≤ 5`：`6n ≤ 30 ≤ D ≤ n^D + D`；
   - `n ≥ 6`：`n^D ≥ n^2 = n·n ≥ 6n`，故 `6n + C ≤ n^D + C ≤ n^D + D`。
3. 合并 ⇒ `budget_le_pow`：`max(…) ≤ |x|^budgetD + budgetD`，逐输入、单一常数 `D`。

> `BufBudgetRun` 本身就是逐输入定义（`∀ x t, …`），所以不需要改定义；
> 需要的只是把 `hD` 从「逐输入不同 `D`」压成**一个常数** `D` —— 上面第 2 步就是抬档。

## 交付

| # | 名字 | 内容 |
|---|---|---|
| 1 | `linear_le_pow_add` | `6n + C ≤ n^(30+C) + (30+C)` 对所有 `n` |
| 2 | `budgetD` | `D = 30 + (6|tab| + 14m + 27 + b)` |
| 3 | `budget_le_pow` | `hD` 的逐输入形式在常数 `budgetD` 下成立 |
| 4 | `sliceMachineOracle_bufBudgetFinal` | **终稿第 3 条前提**：`BufBudgetRun … A (budgetD l m b)`，前提只剩 `hhalts` |

## gate

```
lake env lean PvsNP/SliceFamilyBudget3.lean   # EXIT=0
#print axioms linear_le_pow_add / budget_le_pow / sliceMachineOracle_bufBudgetFinal
# → [propext, Classical.choice, Quot.sound]
```

零 sorry / 零假定理；未改任何已存在 `.lean`；新文件 `PvsNP/SliceFamilyBudget3.lean`。
