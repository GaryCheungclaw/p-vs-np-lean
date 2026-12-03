# CARD A16 · 时空图门数接进桥：把 19/35 换掉

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SpaceTimeBridge.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SpaceTimeBridge.lean`｜**25 分钟**

## 背景（A15 把旧口径推翻了）
- A13 / A14 用「窗口」表述，得出 3 格 19 门、5 格 35 门，而且两者都不够（`no_fixed_window`）。
- A15 换成时空图（`cellAt` / `headAt`）后：**半径实际是 1**，每格 **9 门**（1 not + 两级 2:1 选择器），
  `f3_ignores_neighbours` 证明左右邻居根本不用。`9 ≠ 19`、`9 ≠ 35`。
- 本卡：把这套门数接进 A11/A12 的 DAG 规模公式，替换掉 19/35 那个口径。

## 只读这几个
- `PvsNP/SpaceTime.lean`（`cellAt` / `headAt` / `cell_local3` / `stepGate` / 9 门 / `totalGates`）
- `PvsNP/DagSemantics.lean` 与 A11 的规模半边（`size_chainFrom = b + t·|S|`、`a = 2w-1 = 5`、`b = 1`）

## 任务（110–160 行）

1. **总门数公式（验收 1）**：
   ```lean
   theorem total_gates_closed (t m) : totalGates t m = 9 * t * m + 常数项
   ```
   常数项**算出来**（初始化那层、边界格），别猜。`t=3, m=5` 与 `#eval` 对上（A15 给的是 135）。
2. **对照旧口径（验收 2）**：
   ```lean
   theorem new_vs_old : 9 * t * m ≠ 19 * t + 35 * t
   ```
   给至少一组具体数字（`t=3,m=5`），并把「为什么旧口径多算」用一行注释写清（窗口把头位置混进带内容）。
3. **接进 A11 的规模式（验收 3）**：把 A11 的 `a`（原来 `2w-1`）换成时空图的 `a' = 9`，
   重算 `t=1..5` 的规模链长度，与旧值 `[6,11,16,21,26]` 对照，给出新的那组数。
4. **数字**：`#eval`：`totalGates 3 5`、新链长 `t=1..5`；证 `(9:ℕ) ≠ 19`、`(135:ℕ) ≠ 210`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 常数项推不出来就报「差哪一项、差多少」，不许把 135 反推成公式

## 判据
两条命令 EXIT=0；`total_gates_closed`（或精确差项）；`9 ≠ 19`

## 报告（≤ 9 行）
公式成没成（首句）｜常数项多少｜新链长 t=1..5｜与旧口径差在哪｜数字｜
commit｜行数｜EXIT｜公理表
