# CARD L15h · 修入口常数：块初值 4 → 0

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchBlockReset.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchBlockReset.lean`｜**25 分钟**

## 背景（L15g 报的偏差）
- `realTM23` 一圈完写回后，偏移 6 的 4 位块读回 **`some (4+k)`**（5/6/7），不是 `k+1`。
- 原因：**入口相把这块写成了常数 4**，不是 0。写回逻辑本身是对的（加一），只是基数错了 3。
- 后果：圈数账面上不是 1/2/3，是 5/6/7。数学上等价（差常数），但论文里要写 `k+1`，得修。

## 只读这几个
- `PvsNP/SavitchLapLedgerWB.lean`（`realTM23` / `wb` 相 / `newCost`）
- `PvsNP/SavitchWriteBack.lean`（`wbTM` 的扫描与写回五段）
- 入口相那 200 步的实现（同文件或 `SavitchLapEndToEnd.lean`）

## 任务（110–150 行）

1. **定位（验收 1）**：找出入口相里哪一步/哪几条写把块写成 4（用 `#eval` 打印入口各阶段的块值，`t=0..200` 抽 10 个点），把「第几步变成 4」写进注释。
2. **清零相（验收 2，核心）**：
   ```lean
   def realTM24 : TM …
   theorem reset_spec : 入口跑完块 = some 0
   ```
   在入口后加一个短相（把 4 格逐个写 0），或直接改初始化。**步数要实测写明**。
3. **重跑对账（验收 3，核心）**：
   ```lean
   theorem block_k1 : run … 块读回 = some 1
   theorem block_k2 : … = some 2
   theorem block_k3 : … = some 3
   theorem total24 (k) : 一圈总步数 = 200 + resetCost + prefixCost 4 k + 22*k
   ```
   `k=1..3` 步数逐点 `decide`。
4. **数字**：`#eval`：`resetCost`、总步数三列、块值三列；证 `(1:ℕ) ≠ 4`、`(234:ℕ) ≠ 200+resetCost+12`（按实际常数写）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 不许把期望值改成 5/6/7 来「对上」——要修的是初值，不是断言
- 🔴 清零后如果整机跑飞（圈不再终止），立刻停手报「清零破坏了哪条不变量」

## 判据
两条命令 EXIT=0；`reset_spec` 块 = 0；`k=1..3` 块 = 1/2/3；新总步数三列

## 报告（≤ 9 行）
修成没成（首句）｜原来第几步写成 4｜清零代价步数｜块值三列｜总步数三列｜
commit｜行数｜EXIT｜公理表
