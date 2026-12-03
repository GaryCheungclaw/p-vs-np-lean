# CARD A19 · 无界带截断：`t` 步只可能影响头附近 `t` 格

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SpaceTimeTruncate.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SpaceTimeTruncate.lean`｜**25 分钟**

## 背景（语义半边最后一块）
- A18（commit `e845818`）已给无窗口版：`cellAt_one_eq_step` 无前提、`band_step_any` 唯一前提 `¬ halted`。
- 但带是无界的（`ℤ` 坐标），要接 DAG 规模就必须证明：**跑 `t` 步，离初始头位置超过 `t` 的格子根本没被动过**。
- 有了这条，才能把无界带截断成 `2t+1` 格的有限对象，规模公式才有意义。

## 只读这几个
- `PvsNP/SpaceTimeBand.lean`（`cellAt` / `headAt` / `cellAt_one_eq_step` / `band_step_any`）
- `PvsNP/SpaceTime.lean`（`cellAbs_step` 8 种情况 / `headAt` 的移动规则）

## 任务（110–160 行）

1. **可达半径（验收 1，核心）**：
   ```lean
   theorem beyond_reach (t p) (h : |p - headAt 0| > t) : cellAt t p = cellAt 0 p
   ```
   对 `t` 归纳（`t+1` 时用「邻居也没被碰过」）；`|·|` 用 `Int.natAbs` 或自定义距离。
2. **有限截断（验收 2）**：
   ```lean
   theorem truncate_ok (t) : 窗口 [headAt 0 - t, headAt 0 + t] 里的内容决定 cellAt t 的全部取值
   ```
   写成「任取 `p`，`cellAt t p` 只依赖初始带上 `|p' - headAt 0| ≤ t` 的那些格」。
3. **头位置界（验收 3）**：`|headAt t - headAt 0| ≤ t`，一条独立的简单引理，DAG 规模要用到。
4. **数字**：`#eval`：`t=3` 时受影响格数 `2·3+1 = 7`；证 `(7:ℕ) ≠ 3`、`(9:ℕ) ≠ 19`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- **不改任何已有文件**
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 归纳推不动就报「卡在 `t+1` 的哪一格、需要什么辅助引理」，不许用 `decide` 抽查几个点冒充任意 `t`

## 判据
两条命令 EXIT=0；`beyond_reach`（任意 `t`）或精确卡点；`7 ≠ 3`

## 报告（≤ 9 行）
截断定理成没成（首句）｜受影响格数公式｜头位置界｜卡在哪（若没成）｜数字｜
commit｜行数｜EXIT｜公理表
