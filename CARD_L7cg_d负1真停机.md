# CARD L7cg · d=−1 那条也真停机（71+1=72 步）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限｜新文件 `PvsNP/StepV2DecideLeft.lean`

## 现状（`575a4ae`，228 行）
d=1 已收：`stepV2DecideShift_run`，**48+9+1 = 58 步真停机**，59 步稳定。
- `PhE = PhD + phShift`；`nextE`：`base rew5 ↦ phShift`、`phShift ↦ base phAcc`；`pdeltaE` 加终结分支
- **踩坑（必须记住）**：`pdelta` 的类型必须写成展开的 `PhE ⊕ (Σ p : PhE, QphE p)`；写成 `St (…)` 会让模式变量 `p` 类型留成元变量，`Decidable (p = …)` 合成失败

## 任务（200–300 行）
照 `StepV2DecideShift` 的模式做 d=−1：
1. `PhL = PhD + phL1 + phL2`（两腿：翻带 9 步 + 左挪 14 步，见 `TapeMirror` / `StepV2ShiftL`）
2. `nextL`：`base rew5 ↦ phL1`、`phL1 ↦ phL2`、`phL2 ↦ base phAcc`
3. `stepV2DecideLeft_run`：48 + 9 + 14 + 1 = **72 步**真停机
4. 若实际不是 72，写实际值 + 原因

### 硬要求
- **照抄 d=1 的结构**，只换中间两腿
- `pdelta` 类型按上面踩坑记录写展开形式，别图省事
- 做不完交第 1、2 条 + 缺口

## 判据
单文件 `lake env lean` + `lake build PvsNP.StepV2DecideLeft` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
72 步成没成（首句）、实际步数、出口构型、commit、行数、EXIT、公理表。
