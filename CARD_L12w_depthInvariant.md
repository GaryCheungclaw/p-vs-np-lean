# CARD L12w · 栈不变量：`depthOf`（数 md 标记）在三段 run 下的变化

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchDepthInvariant.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchDepthInvariant.lean`｜**20 分钟**
- 背景：现在有段 run，但没有「栈深度」这个量的形式化。递归语义全靠它：
  一次递归 = 栈上多一层标记，返回 = 少一层。本卡定义它，并用已证段定理订出三段各改变多少。

## 只读这几个
- `PvsNP/SavitchClearStackRun.lean`、`SavitchLoopBodyRun.lean`、`SavitchAscendRun.lean`（落点陈述）
- `PvsNP/SavitchSegAudit.lean`（15p 版段定理，可引用）

## 任务（100–150 行）

1. **定义**：
   ```lean
   def depthOf (st : List Alph) : ℕ := st.count Alph.md    -- 或按实际构造子名
   ```
   （`Alph` 的构造子名以源码为准；`md` 不在就找标记符号，`grep -n "inductive Alph" -A 12`。）
2. **三段账（验收 1、2、3）**：用已有段定理的**落点**推出：
   ```lean
   theorem depth_clear_stack (…) : depthOf 落点带 = depthOf 起点带 - 1   -- 或实测值
   theorem depth_loop_body (…) : depthOf 落点带 = depthOf 起点带
   theorem depth_ascend (…) : depthOf 落点带 = depthOf 起点带 + 1      -- 或实测值
   ```
   **不预设符号**：实测是 +1 还是 -1 以 `#eval` 为准，写错就按实测改并在报告说明。
3. **边界（验收 4）**：空栈时 `depthOf = 0`，且 clear_stack 在空栈上不出现负数
   （`depthOf` 是 `ℕ`，减不出负数 —— 给「若起点 0 则落点必须 0 或报错」的具体实例）。
4. **数字**：`#eval` 三个起点的 `depthOf` 与落点值（如 2→1 / 2→2 / 2→3）；
   证 `(1:ℕ) ≠ 2`、`(3:ℕ) ≠ 2`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个段文件（+ `SavitchSegAudit` 可选）
- 不改任何已有文件；构造子名以源码为准

## 判据
两条命令 EXIT=0；`depthOf` 定义 + 三段各一条定理；`1 ≠ 2`

## 报告（≤ 8 行）
不变量成没成（首句）｜三段实际符号（+/-）｜边界实例｜数字｜
commit｜行数｜EXIT｜公理表
