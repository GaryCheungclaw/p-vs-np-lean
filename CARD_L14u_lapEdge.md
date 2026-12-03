# CARD L14u · 端点那一格：`k+1 = 2^w − 1` 时的出口

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchLapEdge.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchLapEdge.lean`｜**25 分钟**

## 背景（L14q 主动收紧的那一格）
- `lap_closed` 已对**任意 `w`** 成立，但前提是 `k+1 < 2^w − 1`。
- 端点 `k+1 = 2^w − 1`（字段全 1、还差最后一位才满）时判满扫到空白走 `135 → 116`，**不回 127**。
- 这不是 bug，是设计里另一条出口。本卡把它讲清楚。

## 只读这几个
- `PvsNP/SavitchLapClosed.lean`（`lap_closed` / `lapCostW` / `hk` 的前提行 / `parts_eq_lapCostW`）
- `PvsNP/SavitchRewindFold.lean`（`rewind_fold`）
- L14h / L14j 的结论：加满走 `135→116`

## 任务（100–150 行）

1. **端点跑程（验收 1）**：
   ```lean
   theorem lap_edge (w) : ∃ N, run N (startKw w (2^w - 2)) = 到达 116 的配置 ∧ 右带长度 = 1 + 4*W w
   ```
   `w = 5` 实例优先（那一格跑不通就写清卡在哪一步）。
2. **两条出口的对照（验收 2）**：
   ```lean
   theorem exit_differs (w) : 终点态 ≠ 127 处的出口态
   ```
   把「回 127 继续下一圈」和「去 116 交账」写成两个明确的目标状态，证它们不同。
3. **步数（验收 3）**：端点那一圈实测几步（`#eval`），并与 `lapCostW w (2^w-2)` 对照：
   相等就证，不等就差多少。
4. **数字**：`#eval`：`w=5` 端点圈步数、`lapCostW 5 30`；证 `(116:ℕ) ≠ 127`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 端点圈跑不通就如实报「停在第几步、头在哪、带长多少」，不许拿 `k+1 < 2^w−1` 的前提糊过去

## 判据
两条命令 EXIT=0；`lap_edge`（w=5 实例）或精确差项；`116 ≠ 127`

## 报告（≤ 9 行）
端点出口讲清没有（首句）｜实测步数｜和 lapCostW 差多少｜两条出口的差别｜数字｜
commit｜行数｜EXIT｜公理表
