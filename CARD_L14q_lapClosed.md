# CARD L14q · 最后一条边 `134` + 五条合起来的整圈等式

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchLapClosed.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchLapClosed.lean`｜**25 分钟**
- 背景：五条依赖边已成四条 —— 入口两段（L14m）、`129` 进位（L14n）、`130` 归位 + `137` rewind（L14p）。
  **只剩 `134` 判满**。本卡补它，然后把五条合起来，给出 L14m 缺的那条整圈等式：
  `run (lapCostW w k) (startKw w k) = startKw w (k+1)`，对**任意 `w`**。

## 只读这几个
- `PvsNP/SavitchRewindFold.lean`（`back_fold` / `rewind_fold` / `carry_back_composite` / `chainCost`）
- `PvsNP/SavitchCarryFold.lean`（`carry_fold` / `carry_len`）
- `PvsNP/SavitchLapSymbolic.lean`（`startKw` / 缺的那条等式 / 两条已成的入口引理）

## 任务（120–170 行）

1. **`134` 判满（验收 1）**：`qScan` 自环扫 `trailOnesW` 步，判「是否全 `z1`」。
   ```lean
   theorem scan_fold (w k) : 扫完 = (是否满) ∧ 步数 = trailOnesW w (k+1)（或实测值）
   ```
   对 `k` 或对 `w` 归纳，结构照 `carry_fold`。
2. **整圈等式（验收 2，本卡核心）**：
   ```lean
   theorem lap_closed (w k) (hk : k + 1 < 2^w) :
       run (lapCostW w k) (startKw w k) = startKw w (k+1)
   ```
   按段拼：入口 2 段 + `129`（`carry_fold`）+ `130`（`back_fold`）+ `134`（新）+ `137`（`rewind_fold`），
   用 `run_add` 逐段接。**步数式必须与实测逐点相等**，否则报差多少。
3. **接回多圈（验收 3）**：用 `lap_closed` 替换 `LapStepAll'` 的前提，给无条件 `multi_lap_all`（任意 `w`、`m < 2^w`）。
4. **数字**：`#eval`：`w = 5` 时 `lapCostW` 与逐段步数之和；证 `(5:ℕ) ≠ 4`、`(22:ℕ) ≠ 16`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件
- 编译一过立刻 commit（先 commit 再写报告）
- 🔴 段拼不齐就报「差几段、哪段步数对不上」，别把部分写成整圈

## 判据
两条命令 EXIT=0；`lap_closed`（或到断点 + 精确差项）；`5 ≠ 4`

## 报告（≤ 9 行）
整圈等式成没成（首句）｜`134` 步数公式｜差在哪段｜数字｜
commit｜行数｜EXIT｜公理表
