# CARD L13a · 深度量的重定义：md 的**位置**而不是个数

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchDepthMark.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchDepthMark.lean`｜**20 分钟**
- 背景：L12w2 实测证明「md 的**个数**」不是递归深度（清栈把栈顶搬进左带，md 反而 +1）。
  真实的深度信号应该是 **md 在左带里的位置**：越靠右（离读头越近）= 越浅。本卡把这个量定义清楚并测三段。

## 只读这几个
- `PvsNP/SavitchDepthInvariant.lean`（`depthOf` 与三段实测：清栈 1→2、圈体 1→1、上升 0→1 的 md 头格）
- `PvsNP/SavitchAscendRepair.lean`（`realTM15r`，md 落在头格）

## 任务（100–150 行）

1. **定义**：
   ```lean
   def firstMark (l : List Alph) : Option ℕ      -- 第一个 md 的下标（从 0 起）
   def markDist (l : List Alph) : ℕ              -- = l.length - (index+1)：离读头多远；无 md 记 0
   ```
   （下标语义写进注释；`md` 用 `symOf SG.md` 或实测构造子。）
2. **三段实测（验收 1、2、3）**：对清栈 / 圈体 / 上升各给一条定理，形态如
   ```lean
   theorem markDist_clear_stack (…) : markDist 落点左带 = markDist 起点左带 + 1   -- 以实测为准
   ```
   **符号与值全按 `#eval` 定**，证不动就降级为 `#eval` + `decide` 实例并注明。
3. **与 L12w2 的关系（验收 4）**：写一条注释/定理说明「个数 +1 但位置 −1（更靠右）」这类互补关系，
   若实测不是这样，如实写实测。
4. **数字**：`#eval` 三个 `markDist` 值；证 `(1:ℕ) ≠ 0`、`(2:ℕ) ≠ 1`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchDepthInvariant` + `PvsNP.SavitchAscendRepair`
- 不改任何已有文件；符号以实测为准
- 编译一过立刻 commit

## 判据
两条命令 EXIT=0；`firstMark`/`markDist` 定义 + 三段各一条；`1 ≠ 0`

## 报告（≤ 9 行）
位置量成没成（首句）｜三段实测符号｜与个数口径的关系｜数字｜
commit｜行数｜EXIT｜公理表
