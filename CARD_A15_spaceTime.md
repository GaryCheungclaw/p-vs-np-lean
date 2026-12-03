# CARD A15 · 换表述：不做「窗口」，做**时空图**（每格只依赖上一刻相邻三格）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SpaceTime.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SpaceTime.lean`｜**25 分钟**
- 背景（A13 + A14 两次证否，说明**「窗口」这个表述本身错了**）：
  - 3 格窗口不够（A13）：右移后新格取旧右带第二格
  - 5 格也不够（A14）：`no_fixed_window` —— 对任意半径 `h` 都能把第 `h+1` 格拉进窗口
  - **根因**：窗口把「头在哪」和「带上有啥」混在一个对象里，而机器向右走时，新暴露的格子离头越来越远
  - **正确表述**：时空图。带上每个格子在 `t+1` 时刻只依赖 `t` 时刻的**左右相邻三格**（加上头/状态那一条线）。这是标准做法，且**与半径无关**。

## 只读这几个
- `PvsNP/SavitchWindow5.lean`（`no_fixed_window` 的证明手法，本卡要绕开它）
- `PvsNP/DagSemantics.lean`（`stepDag` / 门数 19 的构造）
- `TM.step` 与 `Cfg` 定义所在文件

## 任务（120–170 行）

1. **时空图定义（验收 1）**：把「带上第 `i` 格在时刻 `t` 的符号」写成 `cellAt (c) t i`（按 `run` 递归定义即可），
   头部位置 `headAt t`。**别用窗口**。
2. **局部性（验收 2，本卡核心）**：
   ```lean
   theorem cell_local (t i) : cellAt (t+1) i = f (cellAt t (i-1)) (cellAt t i) (cellAt t (i+1)) (headAt t = i) …
   ```
   即「下一时刻第 `i` 格只由上一时刻的三格 + 头是否在 `i` 决定」。**与半径无关，没有 `h`**。
   给 `f` 的显式定义（cases 头是否在 i、i±1）。
3. **DAG 规模（验收 3）**：按这个表述算每步每格的门数（应远小于 35），
   并给 `t` 步、`m` 格的总门数式。
4. **数字**：`#eval`：某个配置的 `cellAt`、每格门数、`t` 步总门数；证与 35、19 的差（若不同）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 若局部性也证不出（比如 `cellAt` 递归定义不好展开），**别硬编**，给出精确卡点

## 判据
两条命令 EXIT=0；`cell_local` 真证（或精确卡点）；至少一个 `≠`

## 报告（≤ 9 行）
时空图表述成没成（首句）｜局部性证了没｜每格门数 vs 19/35｜数字｜
commit｜行数｜EXIT｜公理表
