# CARD A23 · 闭环：机器 → DAG → 机器

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SpaceTimeLoop.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SpaceTimeLoop.lean`｜**20 分钟**

## 背景（三块已经各就各位）
- A20：`spaceTimeSize t = 9t(2t+1)`，`compact_bundle`（规模 ∧ 窗口内逐格一致 ∧ 窗口外静止）。
- A21：`evalTM D` 每步算一门，`eval_time_le` 常数 `c = 1`，恰 `n+1` 步；对接 `spaceTime_eval` 用 `c = 2`。
- 现在要把两头接成一个闭环：**机器跑 `t` 步 → 造出 DAG → 用求值机算回来 → 结果与 `cellAt` 一致**。

## 只读这几个
- `PvsNP/DagEval.lean`（`Dag` / `evalTM` / `eval_time_le` / `spaceTime_eval`）
- `PvsNP/SpaceTimeCompact.lean`（`spaceTimeSize` / `compact_bundle`）

## 任务（110–150 行）

1. **闭环定理（验收 1，核心）**：
   ```lean
   theorem tm_dag_tm (t p) : ∃ (N : Nat), N ≤ 3 * spaceTimeSize t ∧
     run N (evalTM 造出的 DAG) 输出 = cellAt t p 的值
   ```
   具体常数按实际算（上限 `2·size + 1` 之类），**给数字不给「某个多项式」**。
2. **`t = 1..3` 端到端数字（验收 2）**：`#eval` 三个 `t` 的 步数上限 / 实际步数 / `spaceTimeSize` 三列。
3. **两个方向各自独立（验收 3）**：分别证「DAG 规模 ≤ 9t(2t+1)」与「求值步数 ≤ 2·size + 1」，再说清两者拼起来是闭环，**不许只证方向其一就宣布闭环**。
4. **数字**：`#eval`：`spaceTimeSize 1..3 = [27, 90, 189]`；证 `(27:ℕ) ≠ 90`、`(55:ℕ) ≠ 27`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 闭环接不上就报「断在 造 DAG / 求值 / 取值 哪一段，差什么」

## 判据
两条命令 EXIT=0；`tm_dag_tm`（具体常数）或精确断点；`27 ≠ 90`

## 报告（≤ 9 行）
闭环成没成（首句）｜步数界常数｜`t=1..3` 三列｜断在哪（若没成）｜数字｜
commit｜行数｜EXIT｜公理表
