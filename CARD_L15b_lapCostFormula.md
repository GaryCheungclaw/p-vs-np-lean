# CARD L15b · 圈长闭式：把 14 个实测点推成公式

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchLapCostFormula.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchLapCostFormula.lean`｜**25 分钟**

## 背景（L14y 的实测数据）
- `N_1/N_2/N_3 = 212/224/238`，读回 `some 1/2/3`，第二圈 12 步、第三圈 14 步。
- 14 个实测圈长：`12 14 14 12 12 16 16 12 12 14 14 12 12 18`。
- 经验闭式（**未证，只拟合**）：`12 + 2·v₂(⌊v/2⌋+1)`。
- 已有 `lap_closed`（任意 `w`）+ `parts_eq_lapCostW`（五段拼成 `lapCostW`），但**没有闭式**。

## 只读这几个
- `PvsNP/SavitchLapClosed.lean`（`lapCostW` / `parts_eq_lapCostW` / 判满段步数 `t'`）
- `PvsNP/SavitchLapEndLoop.lean`（14 个实测圈长 / 经验公式）

## 任务（110–160 行）

1. **公式化 `lapCostW`（验收 1，核心）**：把 `lapCostW w k` 化成 `12 + 2·(判满扫描步数)`，
   判满扫描步数 = 「`k+1` 的二进制末尾连续 1 的个数 + 1」（`w` 位内）。
   用 `Nat` 函数写清楚（比如 `trailingOnes`），给
   ```lean
   theorem lapCostW_eq (w k) (h : k+1 < 2^w - 1) : lapCostW w k = 12 + 2 * (trailingOnes w (k+1) + 1)
   ```
   或等价形态。
2. **逐点核对（验收 2）**：14 个实测点逐个 `decide`，与公式结果相等，给一条 `#eval` 列表打印两边。
3. **v₂ 闭式（验收 3，难点，可失败）**：尝试证 `trailingOnes w v + 1 = v₂(⌊v/2⌋+1) + 1` 之类的关系（注意 `v` 的奇偶要分段）。
   **证不动就明确报卡点**（缺哪条数论引理），不许把拟合写成定理。
4. **数字**：`#eval`：`v=1..14` 的公式值与实测值两列；证 `(12:ℕ) ≠ 14`、`(18:ℕ) ≠ 16`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 **拟合 ≠ 定理**：v₂ 那条没证出来就写「未证」，绝不许用 `decide` 抽查 14 点冒充任意 `v`

## 判据
两条命令 EXIT=0；`lapCostW_eq`（任意 `w,k`）或精确卡点；14 点逐点相等

## 报告（≤ 9 行）
闭式成没成（首句）｜14 点核对结果｜v₂ 那条证到哪一步｜卡点（若没成）｜数字｜
commit｜行数｜EXIT｜公理表
