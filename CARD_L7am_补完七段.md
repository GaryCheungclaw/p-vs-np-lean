# CARD L7am · 补完 `StepFinal` 剩下七段（回首页 ×4 + 读状态/写头值/写状态）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（`StepFinal.lean` 只 import）｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬时限，每段一 commit
- 新文件 `PvsNP/StepFinal2.lean`

## 1. 弹药齐了（逐条核，缺了立刻报）
- `rewindV3_not_halted_before` + `rewindV3_run_go`（`32d61a9`）→ **rew2/3/4/5 四段解锁**
- `readHeadV3_not_halted_before` / `readStateV3_not_halted_before`（`bb11935`）
- `writeHeadV3_run_cfg` + `writeHeadV3_not_halted_before` / `writeStateV3_*`（`1781192`）
- `StepFinal.legH` / `leg_readH`（`c868095`）：已证的那段，照它的形状复制
- 全链步数（k=1、d=0）：`1+8+2+11+5+3+4+7+7 = 48`

## 2. 任务（250–400 行）
按 `leg_readH` 的形状，逐个构造另外七段的 `Leg`：
- `leg_rew2` / `leg_readS` / `leg_rew3` / `leg_writeH` / `leg_rew4` / `leg_writeS` / `leg_rew5`
- 最后用 `Chain` 串成无假设的 `stepV2_run`（k=1、单项表、d=0）

### 2.1 每段只做三件
1. 入口三件套（`left/head/right`）从上一段终点搬过来
2. `m` 与步数用该原语的精确公式
3. 「前 m 步不停」用对应的 `not_halted_before`

### 2.2 交不出全链就交这几段
按顺序尽量多做，每段一 commit。**不许 sorry。**

## 3. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；不改任何已有文件

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.StepFinal2` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 14 行）
首句：无假设 `stepV2_run` 成没成。然后：七段做了几个、哪段卡住、commit、行数、EXIT、公理表。
