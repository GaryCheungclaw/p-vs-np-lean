# CARD L7bj · `roundFull_miss_a`（第二块不符，sep 在右）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls PvsNP/<名字>.lean` 确认没人占用**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限｜新文件 `PvsNP/RoundFullMissA.lean`

## ⚠️ 上一线的事故（教训）
`roundFull_miss_q` 那条线按卡写了 `PvsNP/RoundFull.lean`，**覆盖了 P22 的 311 行同名文件**，事后恢复（`81f3cfc`）。
**所以你写文件前必须先 `ls`，名字冲突就换名。**

## 现状
- ✅ `RoundFullMissQ.roundFull_miss_q`（`81f3cfc`，89 行）：第一块不符，`roundTM(wN+1+(k+2))` + 归一机 `k+1`，落 `⟨haltS, [], sep, 整项在右⟩`
- ⬜ 第二块不符：走的是 `round_miss_a`，落空后 `sep` 在**右**（`RoundFullBridge.rewindRTM`，2 步）

## 任务（100–180 行）
照 `RoundFullMissQ.lean` 的形状做 `roundFull_miss_a`：
1. `roundTM` 走 `wN + (2k+3)` 到第二块不符
2. 接 `rewindNormTM`（`RewindNormalize`，右路 2 步）
3. 出口与 `roundFull_miss_q` 的出口**逐字相同**（这是循环归纳的关键）

### 硬要求
- 出口必须跟 `miss_q` 完全一致，不一致就明说不一致在哪
- 步数两段相加

## 判据
单文件 `lake env lean` + `lake build PvsNP.RoundFullMissA` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
成没成（首句）、出口是否与 miss_q 逐字一致、步数、commit、行数、EXIT、公理表。
