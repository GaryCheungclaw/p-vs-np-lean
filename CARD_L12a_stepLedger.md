# CARD L12a · 装配台账 v1：已证各段的步数表 + 缺口清单

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchStepLedger.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchStepLedger.lean`｜**20 分钟**
- 背景：今天证了 20 来条分段定理，但没有一张「整圈怎么接」的总账。
  本卡只做**汇总与核对**：把每段的步数钉住，算出缺口在哪，不新证大定理。

## 只读这几个（只 `#check`，不重证）
- `PvsNP/SavitchEntryAligned.lean`（entry 步数）
- `PvsNP/SavitchSpaceEntry15.lean`（空间）
- `PvsNP/SavitchClearStackRun.lean`（清栈 4 步）
- `PvsNP/SavitchLoopBodyRun.lean`（圈体 k+4 / k+6）
- `PvsNP/SavitchAscendAlign.lean`（readParent 段）
- `PvsNP/SavitchMergeAudit.lean`（merge 循环）
- `PvsNP/SavitchHaltReach.lean`（若已存在；不存在就跳过）

## 任务（120–160 行）

1. **`#check` 汇编**：把各段主定理列一遍（每条一行 `#check`），按圈体顺序排：
   entry → push 循环 → postPush → popTst → 清栈 → merge → depth → 上升段 → 回落 pushRd。
2. **步数账（验收 1）**：写成定理形式的总账（纯算术，`omega`/`decide`）：
   ```lean
   theorem entry_steps (n : ℕ) : 2 * n + 5 + 1 = 2 * n + 6 := by omega
   theorem cell_round_trip (n k : ℕ) : (2 * n + 6) + 4 + (k + 4) = 2 * n + k + 14 := by omega
   ```
   （按实际段数改；每个数都必须来自某条已证定理的陈述，注释注明出处定理名。）
3. **缺口清单（验收 2）**：文末一块 `-- 缺口：` 注释，逐条列「哪段没有 run 定理 / 卡在什么未决问题」，
   至少覆盖：depthDec 减法是坏的（L11u2）、test 无深度判据（L11o）、halt 无入边（L11y，若成立）、
   enc13 的 popTst 口需补 `blankA :: scratch`（L11i）。
4. **数字（必须有 `≠`）**：`#eval`：n=1 时 entry 8 步；总账实例 `2*1+0+14 = 16`；
   证 `8 ≠ 16`、`(14:ℕ) ≠ 13`（±1 的敏感度）。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面列的模块（哪个没交就跳过，报告里注明）
- 不改任何已有文件；**台账数字必须与已证定理一致，不许我估**

## 判据
两条命令 EXIT=0；两条算术账定理；缺口清单 ≥4 条；`14 ≠ 13`

## 报告（≤ 9 行）
台账成没成（首句）｜总账公式｜缺口几条、哪几条有新证据｜数字｜
commit｜行数｜EXIT｜公理表
