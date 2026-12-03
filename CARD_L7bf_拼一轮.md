# CARD L7bf · 用归一机把 `roundFull` 拼上（一轮完整 = 跳项 + 比对 + 归一 + 回卷）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟硬限｜新文件 `PvsNP/RoundFull.lean`

## 全部零件已齐
| 零件 | 出处 |
|---|---|
| 跳项 + 比对（一轮） | `ScanMatchV3.round_*`（`5a484fc`） |
| 落空归一机（两路出口统一 `haltS`） | `RewindNormalize.rewindNorm_unified`（`2e3789f`，左 `k+1` 步 / 右 2 步） |
| 回卷机（sep 在左） | `ScanLoopLegs.rewindToSep_run`（`6c9962e`） |
| 反向回卷机（sep 在右） | `RoundFullBridge.rewindRTM`（`7b5f682`，2 步） |
| 不碰 reject | `ScanLoopLegs.matchScan_not_reject_before*` |

## 任务（200–300 行）
拼一轮完整：
```
roundTM → rewindNormTM → rewindToSepTM（或拿归一机出口直接算完）
```

### 定理
1. `roundFull_miss_q`：第一块不符，一轮总步数，出口 = 下一项起点
2. `roundFull_miss_a`：第二块不符，同上
3. `roundFull_hit`：命中，total 步数到 accept
4. `decide` 小测：k=1, m=1

### 硬要求
- **先只做 `roundFull_miss_q` 一条**（归一机在中间那步先不接）
- 步数写成各段相加，别化简
- 归一机的出口已经是「头在 sep」，也许根本不用再接回卷机 —— **先看清楚再拼**，别照抄我上面的图

## 判据
单文件 `lake env lean` + `lake build PvsNP.RoundFull` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
`roundFull_miss_q` 成没成（首句）、归一机出口是否已够、步数、commit、行数、EXIT、公理表。
