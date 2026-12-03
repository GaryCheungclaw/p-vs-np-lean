# CARD L7az · 把 `roundFull` 的组合机拼上（朝向桥）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟硬限｜新文件 `PvsNP/RoundFullBridge.lean`

## 缺口原文（`131ef70`）
> `roundFull` 的**组合机**未拼——`roundTM` 落空收在项内（sep 在左侧），
> `rewindTM` 入口朝向相反，需先证「reject 配置 ⇄ 回卷入口」桥接条。

## 任务（120–200 行）
1. 读 `ScanMatchV3.roundTM` 落空后的精确配置（读头在哪、左带是什么、状态是 `rejectS` 系列哪个）
2. 读 `ScanLoopLegs.rewindToSep_run` 的入口要求（头在项内、左边 `p ++ sep :: rest`）
3. 证一条桥：`roundTM` 落空配置 ⇒ `rewindTM` 入口形态（逐字，别近似）
   - 若朝向真相反（sep 在左 vs 在右），就**明说**，并给出「需要一台反向回卷机」的结论 + 那台机的规格（状态数、步数、落点）
   - **不要为了拼上而改机器定义**
4. 桥通了就拼 `roundFull = seqTM (seqTM roundTM rewindTM) …`，给出步数

## 判据
单文件 `lake env lean` + `lake build PvsNP.RoundFullBridge` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
桥通没通（首句）、朝向是否真相反、若相反给出反向机规格、commit、行数、EXIT、公理表。
