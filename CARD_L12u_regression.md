# CARD L12u · 回归基准台：`|x| = 1/2/3` 的端到端步数与状态表

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchRegression.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchRegression.lean`｜**20 分钟**
- 背景：机器天天在改（15 → 15p → 16 → 15q），没有一份**固定的回归基准**，改完不知道有没有碰坏旧的。
  本卡把 `|x| = 1/2/3` 的端到端行为钉成表（步数 + 落点状态字 + 左带长），供以后每次改机对照。

## 只读这几个
- `PvsNP/SavitchPopAlignFix.lean`（`realTM15` / `realTM15p`）
- `PvsNP/SavitchSpaceEntry15.lean`（`init15` / `space_entry15_exact`，入口约定）

## 任务（110–160 行）

1. **基准表（验收 1）**：对 `x` 长度 1、2、3，各给：
   - `run n (init15 x)` 在 `n = 8 / 10 / 12`（入口 `2|x|+6`）时的状态字与左带长
   - 写成定理（`by decide` 或 `rfl`）：如 `reg1_state : (run 8 (init15 x1)).state.val = <实测>`，
     三个长度各 2 条（状态 + 左带长）+ 3 条步数定理。
2. **可比性（验收 2）**：同三个输入在 `realTM15p` 上跑同样步数，**逐条对比**：
   - 一致 → 写「15 与 15p 在这 3 个输入上前 N 步一致」的定理
   - 不一致 → 给出第一处分歧的步数与状态字（这就是回归信号）
3. **数字（必须有 `≠`）**：`#eval` 出 8/10/12；证 `(8:ℕ) ≠ 10`、`(10:ℕ) ≠ 12`、
   以及「三个输入落点不全相同」的实例化（如 `reg1_state ≠ reg3_state`）。
4. **文件头**：写清「这是回归基准，不是正确性证明；任何改机后先跑这份表」。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchPopAlignFix` + `PvsNP.SavitchSpaceEntry15`
- 不改任何已有文件；数值全以实测为准

## 判据
两条命令 EXIT=0；三个长度各 2 条落点定理；15 vs 15p 一致/分歧结论；`8 ≠ 10`

## 报告（≤ 9 行）
基准台成没成（首句）｜三组实测值｜15 vs 15p 一致还是分歧（第几步）｜数字｜
commit｜行数｜EXIT｜公理表
