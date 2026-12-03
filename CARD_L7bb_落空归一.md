# CARD L7bb · 落空归一机（看头决定往哪边回卷）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（`RoundFullBridge.lean` 只 import）｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟硬限｜新文件 `PvsNP/RewindNormalize.lean`

## 上一线的铁结论（`7b5f682`，直接吃）
- q 块不符：落空头在 `a` 块首格、`sep` 在**左**，`rewindToSep_run` 可接，`k+1` 步
- a 块不符：落空是 `⟨rejectS k, l, none, sep :: …⟩`，`sep` 在**右**，已建 `rewindRTM`（2 态，2 步）
- **两处状态同为 `rejectS k`**，组合机无法分辨 ⇒ 需要首步看头的归一机

## 任务（150–250 行）
做一台 **2–3 态归一机** `rewindNormTM`：
- 入口：`rejectS k` + 头在空白格（不是 sep），左右哪边有东西不定
- 首步看头符号：若不是 sep，就按方向找最近的 sep（左或右）
- 出口：头停在项首 `sep`，状态统一

### 定理
1. `rewindNorm_left`：sep 在左 ⇒ `k+1` 步
2. `rewindNorm_right`：sep 在右 ⇒ 2 步
3. `rewindNorm_unified`：两路的出口**状态与带面逐字相同**（这才是组合机需要的）

### 硬要求
- 出口必须统一，否则等于没做
- 做不完就交 left/right 两条 + 缺口，别硬凑

## 判据
单文件 `lake env lean` + `lake build PvsNP.RewindNormalize` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
`unified` 成没成（首句）、两路步数、状态数、commit、行数、EXIT、公理表。
