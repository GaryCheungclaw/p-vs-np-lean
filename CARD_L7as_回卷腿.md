# CARD L7as · 补「回卷腿」+「命中前不碰 reject」不变式

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬时限
- 新文件 `PvsNP/ScanLoopLegs.lean`

## 1. 缺口原文（`340a6ed`）
> 没成 `scanLoop_round`（i→i+1）、`scanLoop_miss_all`。两条真缺口：
> ① 落空后 `matchScan` 读头停在项内，回标边只改状态不回头，缺**回卷腿**（把读头走回项末）；
> ② 连跑需要「命中前不碰 rejectS」的**中途不变式**，`matchScan_*` 只给终态。

## 2. 任务（150–250 行）
### 2.1 回卷腿（优先）
落空后读头在项内某处，要走到该项末 `sep`（下一轮跳段的起点）。
- 如果能用 `ReadBlkOut` / `seekHd` 之类现成机，就直接组合
- 若必须新建，就做一台最小的「右走到 `sep`」机，步数 ≤ `k+1`
- 定理：`rewindToSep_run`（步数 + 落点 + 带面不变）

### 2.2 中途不变式
`matchScan` 跑 `t` 步内不进 `rejectS`（只有最后一步才可能进）。
- 形状照 `ReadNotHalted` 的做法
- 定理：`matchScan_not_reject_before`

## 3. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；不改 `MatchScanFull` / `MatchScanOpen` / `ScanLoop`

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.ScanLoopLegs` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 10 行）
两条各成没成（首句必答）、回卷步数、commit、行数、EXIT、公理表。
