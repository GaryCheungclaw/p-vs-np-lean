# CARD L7av · 块 A：表循环通用 m（`i → i+1` 归纳 + `miss_all`）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟硬限，分段提交｜新文件 `PvsNP/ScanLoopFull.lean`

## 弹药（全证过，别重证）
- `ScanMatchV3.round_*`（`5a484fc`）+ `scanTable_round_succ`（(c,0)→(c+1,0)，读头下一项首，带面推进 N 格还原）
- `MatchScanOpen`（`69b052f`）：三条开世界版 + 帧引理 `run_state_frame`
- `ScanLoopLegs.rewindToSep_run`（`6c9962e`）：回卷腿，`p.length+2` 步
- `ScanLoopLegs.matchScan_not_reject_before` / `_full`
- `ScanTableV3.scanTable_reject_full`（`78e267b`）：`m*(N+1)` 步

## 任务（200–300 行）
1. `roundFull`：一轮 = 跳项 + 比对 + （落空则）回卷，给出**一轮总步数**
   - 命中 `N+1+(2k+3)`；第一块不符 `N+1+(k+2)+(回卷)`；第二块不符 `N+1+(2k+3)+(回卷)`
2. `scanLoop_round`：对项数 `i` 归纳，第 i 轮后 `(i,0)` 在下一项首
3. `scanLoop_miss_all`：m 轮全不符 ⇒ reject，步数实算，不化简
4. （够时间）`decide` 小测 m=2, k=1

## 判据
单文件 `lake env lean` + `lake build PvsNP.ScanLoopFull` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
`scanLoop_round` 成没成（首句）、`miss_all` 成没成、一轮步数、commit、行数、EXIT、公理表。
