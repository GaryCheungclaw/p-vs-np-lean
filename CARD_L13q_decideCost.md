# CARD L13q · 成本核算：`decideAll` 的调用数闭式 + 空间上界

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchDecideCost.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchDecideCost.lean`｜**20 分钟**
- 背景：`decideAll = reach`（L13o，函数逐字相等）已经成立。现在算它多贵 ——
  Savitch 的招牌是空间 `O(log²)`，而时间可以是指数。本卡给调用数闭式与空间上界。

## 只读这几个
- `PvsNP/SavitchDecideAll.lean`（`decideAll` / `decideAll_eq_reach`）
- `PvsNP/SavitchSpecCost.lean`（`calls` / `calls_le_pow`，实测 1/7/43/259）
- `PvsNP/SavitchSpecSpace.lean`（`specSpace` / `spaceBudget`）

## 任务（100–140 行）

1. **调用数（验收 1、2）**：
   ```lean
   def callCount : ℕ → ℕ          -- decideAll 在 k 层的子调用总数
     | 0 => 1
     | k+1 => 1 + ?               -- 枚举 n 个中点 × 两次 k 层调用
   theorem callCount_closed (n k) : callCount … = …   -- 闭式
   theorem callCount_mono : callCount k ≤ callCount (k+1)
   ```
   闭式自己推（如 `(2n+1)^k` 之类），以 `#eval` 对账为准。
2. **空间（验收 3）**：
   ```lean
   theorem decideAll_space (n k) (hk : k + 1 ≤ W n) : (k + 1) * 3 * W n ≤ spaceBudget n
   ```
   尽量 `exact` 既有引理（`specSpace_le_budget`），**不重证**。
3. **对比（验收 4）**：注释写清「空间 `O(k·W)` 多项式于输入，时间 `(2n)^k` 指数」——
   这正是 Savitch 的形状（空间小、时间可以爆）。
4. **数字**：`#eval`：`callCount` 前几项、`W 4`、`spaceBudget 4`；
   证 `(43:ℕ) ≠ 259`、`(4:ℕ) ≠ 3`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件
- 编译一过立刻 commit
- 闭式若证不动，给「上界」版本并如实说明

## 判据
两条命令 EXIT=0；调用数闭式或上界；空间定理；`43 ≠ 259`

## 报告（≤ 9 行）
成本算清没成（首句）｜调用数闭式｜空间上界来源｜数字｜
commit｜行数｜EXIT｜公理表
