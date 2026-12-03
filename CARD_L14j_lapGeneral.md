# CARD L14j · 一般 `n` 的多圈：把 `W n = 4` 的结果推广到符号 `W n`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchLapGeneral.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchLapGeneral.lean`｜**25 分钟**
- 背景：L14h 已证无条件版 —— `one_lap_all`（全部 14 个 `k`，一次 `decide` 全覆盖）、
  `lapCost k = 10 + 2*(t(k)+t(k+1))`、紧上界 16、`multi_lap_uncond` 对 `m ≤ 14` 无假设。
  **但全部锁死在 `W 4 = 4`**。本卡推符号 `n`。

## 只读这几个
- `PvsNP/SavitchLapStepAll.lean`（`lapCost` / `one_lap_fin : Fin 14` / `multi_lap_uncond` / `lapCost_le`）
- `PvsNP/SavitchPadCount.lean` 或 `SavitchPadExit.lean`（带面现状）
- `PvsNP/SavitchScratchW.lean`（`scratchW` / `W` 的定义）

## 任务（120–170 行）

1. **符号化目标（验收 1）**：
   ```lean
   theorem one_lap_sym (n) (k : ℕ) (hk : k + 1 < 2^(W n)) : ∃ N ≤ 2*W n + 12, …
   ```
   `decide` 在符号 `n` 上用不了，**必须归纳**：对 `k` 归纳 或 对 `W n` 归纳。
2. **圈长上界（验收 2）**：`lapCost_sym_le (n) (k) : lapCost n k ≤ 2*W n + 12`。
   为一般 `n` 定义 `lapCost n k`（尾部连续 1 数 + 常数），并证 `t ≤ W n`。
3. **多圈（验收 3）**：`multi_lap_sym (n) (m) (hm : m ≤ 2^(W n) - 1)`，无条件。
4. **卡点如实报**：符号化跑程最难的是「`decide` 换成归纳后，δ 表的逐格情况要手推」。
   推不动就退到「`n ≤ 6` 全部 `decide` 覆盖 + 一般 `n` 的精确差项」，并写清差哪条引理。
5. **数字**：`#eval`：`W 1..6`、`lapCost` 在 `n=1..3` 的取值；证 `(W 5:ℕ) ≠ W 4`（若真不等）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件
- 编译一过立刻 commit
- 🔴 `n ≤ 6` 全 `decide` 不许说成「任意 `n`」

## 判据
两条命令 EXIT=0；`lapCost_sym_le` 真证；至少一个 `≠`

## 报告（≤ 9 行）
符号化成了没（首句）｜圈长上界｜覆盖到哪｜数字｜
commit｜行数｜EXIT｜公理表
