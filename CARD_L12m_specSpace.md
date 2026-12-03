# CARD L12m · 规格空间账：`(k+1)·3W ≤ spaceBudget`（深度 × 每层顶点位）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchSpecSpace.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchSpecSpace.lean`｜**18 分钟**
- 背景：L12l 给了时间侧 `T(k) ≤ (2n+1)^k`。空间侧的说法是：
  每层存 3 个顶点（每个 `W n` 位），深度 `k+1` 层，复用后总空间 `(k+1)·3W n` 位；
  要求它落在已有的 `spaceBudget n = W n * (3*W n + 1)` 里（L10k 定的预算）。
  本卡把这条算术不等式机检下来。

## 只读这几个（只用定义，不引入重依赖）
- `PvsNP/SavitchGapBridge2.lean`（`spaceBudget` = `W n * (3*W n+1)`，94 行）
- `PvsNP/SavitchLayeredBound.lean`（`W` 的已知界，若有用；`grep -n "def W\|theorem W_"`）

## 任务（80–120 行）

1. **规格空间定义**：
   ```lean
   def specSpace (n k : ℕ) : ℕ := (k + 1) * (3 * W n)
   ```
2. **主不等式（验收 1）**：
   ```lean
   theorem specSpace_le_budget (n k : ℕ) (hk : k + 1 ≤ W n) :
       specSpace n k ≤ spaceBudget n
   ```
   （`(k+1)·3W ≤ W·3W ≤ W·(3W+1)`；`nlinarith`/`omega` + `Nat.mul_le_mul_right`。）
3. **具体数（验收 2）**：`#eval`：
   - `W 1000 = 11`（若定义不同按实测）、`specSpace 1000 10 = 363`、`spaceBudget 1000 = 374`
   - 定理 `specSpace_1000 : specSpace 1000 10 = 363`、`363 ≠ 374`
4. **边界**：`k+1 > W n` 时不给结论（写明假设 `hk` 不可去），并给一个反例数值
   （如 n=4、k 很大时 `specSpace > spaceBudget`，`decide` 证）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchGapBridge2`（+ 需要时 `SavitchLayeredBound`）
- 不改任何已有文件；`W`/`spaceBudget` 实际值与卡面不符以实测为准

## 判据
两条命令 EXIT=0；`specSpace_le_budget` 真证；`363 ≠ 374`

## 报告（≤ 8 行）
不等式成没成（首句）｜W 与预算的实测值｜边界反例｜数字｜
commit｜行数｜EXIT｜公理表
