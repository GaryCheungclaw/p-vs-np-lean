# CARD L15e · 闭式预测 vs 机器实跑：五圈对账

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchLapPredict.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchLapPredict.lean`｜**20 分钟**

## 背景（L15d 已给累计闭式）
- `ledger_closed`：`prefixCost w k = 12k + 2·Σ_{i<k} v₂(i/2+1)`（任意 `w,k`）。
- `prefixCost 5 30 = 404`；`total_417 : 404 + 13 = 417`；`200 + lapCostW 4 0 = 212`。
- 现在要**用闭式去预测、再让机器实跑验证**——这是唯一能证明「公式不是事后凑的」的做法。

## 只读这几个
- `PvsNP/SavitchLapLedgerClosed.lean`（`ledger_closed` / `ledger_even`）
- `PvsNP/SavitchLapEndLoop.lean`（`N_1..N_3 = 212/224/238`）
- `PvsNP/SavitchLapEndToEnd.lean`（`realTM22` / 入口 200）

## 任务（100–150 行）

1. **先预测后实测（验收 1，核心）**：对 `k=1..5`，闭式给出预测总步数
   ```lean
   def predict (k) : Nat := 200 + prefixCost 4 (k-1)   -- 形态按实际定义调整
   ```
   然后**实跑** `realTM22` 到第 `k` 圈，取实测步数，证 `predict k = 实测 k`（`decide`）。
   `N_1/N_2/N_3` 已知 `212/224/238`，`N_4/N_5` 是新的。
2. **超出已跑范围（验收 2）**：`k=6..8` 如果跑得动就继续（每一步 `decide` 都要过），跑不动就报「`decide` 在 `N_6` 上超时，用时多少」。
3. **反向检查（验收 3）**：证 `predict 1 = 212`、`predict 2 = 224`、`predict 3 = 238` 三条已知值——三条必须同时成立，否则公式和早期实测就矛盾了。
4. **数字**：`#eval`：`predict 1..5` 与实测两列；证 `(212:ℕ) ≠ 224`、`(238:ℕ) ≠ 200`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning（`decide` 真跑超时就是失败，报出来）
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 **不许先实测再把公式调成实测值**：公式必须来自 `ledger_closed`，如果对不上就如实报「第几圈开始偏、偏多少」

## 判据
两条命令 EXIT=0；`predict k = 实测 k` 对 `k=1..5` 全成立（或精确偏差）

## 报告（≤ 9 行）
预测对不对（首句）｜`k=1..5` 两列｜从第几圈开始偏（若偏）｜数字｜
commit｜行数｜EXIT｜公理表
