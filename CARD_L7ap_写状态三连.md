# CARD L7ap · 「写状态 → 回首页 → 挪头」三连（`writeStateRewindShift`）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬时限
- 新文件 `PvsNP/WriteStateTriple.lean`

## 1. 已有模板
`WriteRewindShift.lean`（`3e0d4ee`）和 `WriteRewindShiftL.lean`（`6902f6c`）就是同构的三连，只是头一段换成 `writeStateV3TM`。
`writeStateV3_run`（`79f3530`）+ `writeStateV3_run_cfg`（`1781192`）都在。

## 2. 任务（200–300 行）
```lean
def writeStateRewindShift (k s : ℕ) :=
  seqTM (seqTM (writeStateV3TM k s) rewindV3TM) (shiftRightV3TM k)
```
- 逐条核 `seqTM` 前提（两层各四条），**尤其 `inp` 那条**（前两轮都在这栽过）
- 桥：写状态机终点 → 回首页入口；回首页出口 → 右挪头入口
- 步数照模板相加

### 2.1 定理
1. `writeStateRewindShift_run`：步数 + 带面 = 「状态改成 s + 头位右移一格」
2. `writeStateRewindShift_cells_eq`
3. `decide` 小测：k=1, s=1

### 2.2 若 `inp` 不匹配
按前两轮的做法：全程走**显式配置**，不用 `init`，并把这件事写进文件头。

## 3. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；不改模板文件

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.WriteStateTriple` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 10 行）
四条前提结论（尤其 inp）、run 成没成、步数、commit、行数、EXIT、公理表。
