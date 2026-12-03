# CARD L7aw · 读机出口 → 写机入口 的转接桥

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟硬限｜新文件 `PvsNP/ReadToWriteBridge.lean`

## 缺口原文（`23200c6`）
> 读机出口状态 `QF 1` + 原始 V3 zipper（头停 `sep`）；写机入口 `Sum.inl` 三连起始态 + `initCfg`（头停最左 `start`）。
> 类型与带面形态均不通，`seqTM` 交接前提不成立。

## 任务（150–250 行）
**不要改任何机器。** 只做两条可组合的桥：

### 1. 状态编码桥
证明 `QF 1` 的三个分量（`q'`、`a'`、`d`）能逐字映到写机的 `Sum.inl` 起始态三连。
- 给 `def` 映射 + `theorem` 逐分量相等
- 若写机的起始态要求「值已在状态里」，就用 `read3Fixed_full` 给的末态直接填

### 2. 带面桥
读机出口带面 vs 写机入口带面（`initCfg`）：
- 用 `ShiftLeftV3TM.mkCfg_cons` / `emb` 一类现成引理
- 目标：一条 `theorem`，左边 = 读机出口带面，右边 = 写机入口带面，或给出两者差一个已知小机的说法

### 3. （若 1、2 都通）给一条 `Leg`-形定理，明说交接点停在哪
- 做不完就交 1 或 2 的哪条成，缺口写清

## 判据
单文件 `lake env lean` + `lake build PvsNP.ReadToWriteBridge` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
桥 1 成没成（首句）、桥 2 成没成、交接点在哪、commit、行数、EXIT、公理表。
