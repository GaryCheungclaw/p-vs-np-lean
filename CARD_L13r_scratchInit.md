# CARD L13r · 不变量落地第一步：入口跑完 `scratch` 前 `W n` 位 = 0

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchScratchInit.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchScratchInit.lean`｜**25 分钟**
- 背景：L13n 把 `w` 放进 `scratch`，空间账回到 `(k+1)·3W ≤ 预算`，
  但留了个只陈述未证的不变量 `ScratchHoldsW n sc w := sc.take (W n) = scratchW (W n) w`。
  本卡攻它的**第一个点**：入口跑完之后，`scratch` 前 `W n` 位确实是 `0`（即 `ScratchHoldsW n sc 0`）。

## 只读这几个
- `PvsNP/SavitchScratchW.lean`（`scratchW` / `readScratchW` / `ScratchHoldsW` / `readScratchW_of_invariant`）
- `PvsNP/SavitchEntrySeam.lean`（`realTM15t` 入口 12 步 / 全链 26 步 / `scratch` 的初值）
- `PvsNP/SavitchSpaceEntry15.lean`（`init15` 的 `scratch` 初值）

## 任务（110–160 行）

1. **入口初值（验收 1）**：从 `init15`（或入口链的起点）出发，证
   ```lean
   theorem init_scratch_zero (n : ℕ) : (init15 …).scratch.take (W n) = scratchW (W n) 0
   ```
   形态按源码定；若 `init15` 的 `scratch` 本来就空，就说明「空表 take = [] = scratchW … 0」为什么成立。
2. **入口 12 步保持（验收 2）**：
   ```lean
   theorem entry_scratch_zero (x) : (run delta15t 12 (init15 x)).scratch.take (W n) = scratchW (W n) 0
   ```
   即：入口段不破坏这个不变量。逐步或整除段证。
3. **接上 L13n（验收 3）**：`ScratchHoldsW` 在入口后成立 ⇒ `readScratchW` 读回 `some 0`
   （直接用 `readScratchW_of_invariant`）。
4. **数字**：`#eval`：入口前后 `scratch` 长度与前几位；证 `(0:ℕ) ≠ 1`、`(12:ℕ) ≠ 11`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件
- 编译一过立刻 commit
- 若入口段其实会清空/改写 `scratch`（不变量不成立），**如实报并给出反例**

## 判据
两条命令 EXIT=0；入口后不变量成立（或如实报反例）；`0 ≠ 1`

## 报告（≤ 9 行）
不变量第一点成没成（首句）｜入口段对 scratch 干了什么｜与 L13n 接上没｜数字｜
commit｜行数｜EXIT｜公理表
