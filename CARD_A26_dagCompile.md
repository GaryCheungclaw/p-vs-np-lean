# CARD A26 · 两种 DAG 之间架桥：`DagModel.Dag` → `DagEval.Dag`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/DagCompile.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/DagCompile.lean`｜**20 分钟**

## 背景（A24 留下的结构缺口）
- A24：9 门真布线成了，门型 `[not,not,and,and,or,not,and,and,or]`、零 const、边严格下行，`cellDag_value` 任意 `t,p` 成立。
- **但布线落在 `DagModel.Dag`（有 `Src.var` 输入槽），而求值机 `evalTM` 吃的是 `DagEval.Dag`（没有输入槽）**。
- 两个 `Dag` 之间没有桥，所以「有 9 门表」和「能在 n+1 步内算完」目前接不上。

## 只读这几个
- `PvsNP/CellDag.lean`（`cellDag` / `cellDag_value` / `dagEval_nine_ten`）
- `PvsNP/DagEval.lean`（`Dag` 结构 / `evalTM` / `eval_time_le`）
- `PvsNP/DagModel.lean`（`Src.var` / 输入槽形态）

## 任务（110–160 行）

1. **编译函数（验收 1，核心）**：
   ```lean
   def compile (D : DagModel.Dag n) (inputs : List Bool) : DagEval.Dag
   ```
   把 `Src.var i` 展开成常值门（`konst inputs[i]`），其余门保序后移；给
   ```lean
   theorem compile_size (D) (inputs) : (compile D inputs).n = D.gates.length + inputs.length
   ```
2. **算得一样（验收 2，核心）**：
   ```lean
   theorem compile_value (D) (inputs) : DagEval.value (compile D inputs) = DagModel.eval D inputs
   ```
   对门数归纳，`Src.var` 那支靠新加的常值门。
3. **接回 A24 + A21（验收 3）**：
   ```lean
   theorem cellDag_eval_time (t p) : ∃ N, N ≤ 9 + 3 + 1 ∧ run N (evalTM (compile (cellDag t p) [cellAt t p, …])) = some (cellAt (t+1) p)
   ```
   常数按实际写死；`3` 是输入个数（`cellAt`、`headAt=p`、`halted`）。
4. **数字**：`#eval`：`9 + 3 = 12` 门、求值步数、`value` 与 `cellAt` 两列；证 `(12:ℕ) ≠ 9`、`(10:ℕ) ≠ 19`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**（两个 `Dag` 都不许动，桥建在新文件里）
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 编译函数写不出来就报「卡在 `Src.var` 展开还是门序偏移」，不许把「规模对」写成「值也对」
- 🔴 常数门只许用来装**输入值**，不许装 `cellAt` 的结果

## 判据
两条命令 EXIT=0；`compile_size` + `compile_value` + `cellDag_eval_time`；`12 ≠ 9`

## 报告（≤ 9 行）
桥成没成（首句）｜规模公式｜`compile_value` 成没成｜求值步数与常数｜数字｜
commit｜行数｜EXIT｜公理表
