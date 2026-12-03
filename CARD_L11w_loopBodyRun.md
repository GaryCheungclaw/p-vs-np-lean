# CARD L11w · 圈体合成：merge 出圈 → depthDec → back → bkShift → bkJoin

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchLoopBodyRun.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchLoopBodyRun.lean`｜**25 分钟**
- 背景：L11t 给了 merge 循环的 run 定理；L11m 给了清栈单步；L11p 给了深度四相。
  本卡把「合并完 → 深度减一 → 回父帧 → 落到 bkJoin」串成一条 run 定理，
  这是**一轮递归返回**的完整圈体。

## 只读这几个
- `PvsNP/SavitchMergeAudit.lean`（`mergeAll_run_postMerge` / `mergeAny_run_postMerge` / `postMerge_run_depthDec`）
- `PvsNP/SavitchClearStackAlign.lean`（`popRd→popMv→back→bkShift` 单步）
- `PvsNP/SavitchDepthAlign.lean`（depthDec/back 的形状）
- `PvsNP/SavitchDriverBackFix.lean`（`realTM15`）

## 任务（130–190 行）

1. **分段 run 定理（验收 1）**：
   ```
   merge 出圈 (k 步) → postMerge → depthDec → back → bkShift → bkJoin
   ```
   写 `loop_body_run`：给定 merge 起点与 k，给 `run (k + 4)` 的精确构型（照源码相位序）。
   若 k 依赖数据（如栈深），用 `mergeAll_cycle_run` 的形态做参数化。
2. **具体实例（验收 2）**：`n=4`、`stack=[z1,z0]`、`scratch=[z1]`、`carry=bl`
   - `#eval` 打每段后的状态字（merge 48/52、postMerge 72、depthDec 60、back 28、bkShift 100、bkJoin 104）
   - 给出总步数与终态
3. **账目表**：一行一段（段名 / 步数 / 起止状态字 / 带变化），写成文件头注释 + `#eval`
4. **数字（必须有 `≠`）**：`48 ≠ 72`、`60 ≠ 28`；另给「总步数」与「1 步」的差别（如 `总步数 ≠ 1`）

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchMergeAudit` + `PvsNP.SavitchClearStackAlign` + `PvsNP.SavitchDepthAlign`
- 不改任何已有文件；合成跑不通就降级具体实例 + 诚实标注

## 判据
两条命令 EXIT=0；`loop_body_run` 真证（或实例+标注）；`48 ≠ 72`

## 报告（≤ 9 行）
圈体合成成没成（首句）｜总步数｜账目表要点｜数字｜
commit｜行数｜EXIT｜公理表｜发现
