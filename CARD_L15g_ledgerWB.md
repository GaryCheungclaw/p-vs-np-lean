# CARD L15g · 加了写回之后的总账：`realTM23`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchLapLedgerWB.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchLapLedgerWB.lean`｜**20 分钟**

## 背景（L15f 刚补上写回）
- `wbTM`：写回 **22 步**（1 接口 + 6 扫描 + 4 块内 + 11 回扫），只动那 4 格。
- `laps_agree_one_wb` / `laps_agree_two`：一圈两块都 `some 5`，两圈 `some 6`。
- 于是一圈的真实代价从 `lapCostW 4 k` 变成 `lapCostW 4 k + 22`，**旧的 212/224/238 不再适用于新机器**。

## 只读这几个
- `PvsNP/SavitchWriteBack.lean`（`wbTM` / `wb_steps = 22` / `laps_agree_two`）
- `PvsNP/SavitchLapPredict.lean`（`predict` / 旧八点表）
- `PvsNP/SavitchLapLedgerClosed.lean`（`ledger_closed`）

## 任务（100–150 行）

1. **新机与新公式（验收 1，核心）**：
   ```lean
   def realTM23 := realTM22 + wb
   theorem newCost (k) : 到第 k 圈的总步数 = 200 + prefixCost 4 k + 22*k
   ```
   或按实际结构给出等价形态；**必须是闭式，不许只列几个点**。
2. **实跑对账（验收 2）**：`k=1..3` 实跑 `realTM23`，实测步数与公式逐点相等（`decide`），读回 `some (k+1)`。
3. **旧表作废（验收 3）**：明确给出「旧 `predict k` 在新机上偏 `22k` 步」的定理或 `#eval` 对照表，说明为什么旧表不能再用。
4. **数字**：`#eval`：`k=1..3` 新步数、`22*k`、读回值；证 `(212:ℕ) ≠ 234`、`(22:ℕ) ≠ 0`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**（新机建在新文件里）
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 实跑与公式不一致就报「第几圈偏、偏几步」；**不许把公式调成实测值**

## 判据
两条命令 EXIT=0；`newCost` 闭式 + `k=1..3` 逐点相等；`212 ≠ 234`

## 报告（≤ 9 行）
新总账成没成（首句）｜闭式形态｜`k=1..3` 两列｜旧表偏差｜数字｜
commit｜行数｜EXIT｜公理表
