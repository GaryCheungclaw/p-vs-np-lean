# CARD A24 · 把 9 门真造出来：`cellDag` 的最右一格

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/CellDag.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/CellDag.lean`｜**25 分钟**

## 背景（A21 自己留下的缺口）
- A21：`evalTM D` 能算任意抽象 `Dag`，`n+1` 步、`c = 1`。但它**没有造出那张 9 门表**，只接了 A20 的规模数字。
- A22：门字母表 `{konst, not, and, or}`，`card = 4`，每门 12 位，9 门逐门核对过。
- **现在补的正是这个缺口**：给单格造出真的 `Dag`（9 门、4 种门型），再用 `evalTM` 算，证结果 = `cellAt`。

## 只读这几个
- `PvsNP/DagEval.lean`（`Dag` 结构 / `evalTM` / `eval_time_le`）
- `PvsNP/GateAlphabet.lean`（`GateTy` / `stepGate_kinds` / 9 门门型序列）
- `PvsNP/SpaceTimeBridge.lean`（`stepGate` / `cellAt`）

## 任务（120–170 行）

1. **造单格 DAG（验收 1，核心）**：
   ```lean
   def cellDag (t p) : Dag
   theorem cellDag_size : (cellDag t p).n = 9
   ```
   9 门、门型照 `stepGate_kinds = [not,not,and,and,or,not,and,and,or]`、边只指向更小下标。
2. **算得对（验收 2，核心）**：
   ```lean
   theorem cellDag_value (t p) : value (cellDag t p) = cellAt t p
   ```
   或弱化到「单步」：`value (cellDag 1 p) = cellAt 1 p`，再加一条说明为何不能直接推广（如果推广不了，**报清楚是哪一门需要 `t-1` 的值**）。
3. **求值步数（验收 3）**：`run 10 (evalTM (cellDag t p))` 得值，`10 = 9 + 1`，与 `eval_time_le` 的 `n+1` 对上。
4. **数字**：`#eval`：`(cellDag 1 0).n = 9`、求值步数 10、`value` 与 `cellAt` 两列；证 `(9:ℕ) ≠ 10`、`(10:ℕ) ≠ 19`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 9 门凑不够或凑多了，如实报「实际几门、多/少哪一门」
- 🔴 只证了单步就写单步，**不许把单步写成任意 `t`**
- 🔴🔴 **禁止常值门填表**：`konst` 只许用于 `false`/`true` 常量位，**不许把 `cellAt` 的值直接塞进常值门**（A23 就是栽在这，被自己标注为「查找表 DAG」）。门的输入必须是「上一时刻同格 / 相邻格」的符号位。
- 🔴 造出来的 `cellDag` 必须满足：门型序列 = `[not, not, and, and, or, not, and, and, or]`，且**每门的输入下标严格小于自身**。
- 🔴 如果被逼到只能用常值门才能凑出 `value = cellAt`，那就**停手并报「第几门必须拿到当前时刻的值，无法从上一时刻推出」**，不要硬凑。

## 判据
两条命令 EXIT=0；`cellDag_size = 9` + `cellDag_value`（单步或任意 `t`）；`9 ≠ 10`

## 报告（≤ 9 行）
9 门造没造出来（首句）｜`value` 与 `cellAt` 对没对上｜推广到任意 `t` 成没成｜数字｜
commit｜行数｜EXIT｜公理表
