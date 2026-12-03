# CARD L7bc · 48 → 9 的状态嵌入（把 `stepV2_run2` 与 `stepV2Shift_run` 合成一条 57 步）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟硬限｜新文件 `PvsNP/StepV2Compose.lean`

## 现状
- `StepFinal2.stepV2_run2`（`2e57e14`）：48 步，出口 `runSt Ph.rew5 RewindV3TM.start`
- `StepV2Shift.stepV2Shift_run`（`f6bbe3c`）：从 48 步出口态起跑 9 步，落 `⟨phShift, go⟩`
- **缺口（上一线原文）**：48→9 的状态嵌入拼接未证（`P` 类型不同）

## 任务（150–250 行）
把两段接成**一条 57 步的 run**。

### 关键点（上一线的发现）
`PhS = base Ph + phShift`，`nextS` 把 `rew5 ↦ phShift`。所以：
- 嵌入映射：`Ph` 的相位 → `PhS` 的相位（`base` 那半边）
- 状态：`runSt Ph.rew5 x` ↦ `runSt PhS.rew5 x`（或 `runStS` 对应构造）
- 前 48 步在这个嵌入下**逐字模拟**（照 `StepV2Shift` 里的 `pdelta` 口径）

### 定理
1. `embed_sim`：前 48 步在嵌入下状态逐字相同
2. `stepV2_shift_right_run`：**57 步**，落 accept，带面 = 头右移一格
3. `decide` 小测一条

### 硬要求
- 只做右向
- 做不完就交 `embed_sim` + 缺口，别硬凑

## 判据
单文件 `lake env lean` + `lake build PvsNP.StepV2Compose` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
57 步成没成（首句）、`embed_sim` 成没成、commit、行数、EXIT、公理表、缺口。
