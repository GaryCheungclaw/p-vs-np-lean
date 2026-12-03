# CARD L7cd · 57 步那条也要真停机（`PhD` 加挪头相位）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限，分段提交｜新文件 `PvsNP/StepV2DecideShift.lean`

## 现状（`4674f74`，127 行）
- ✅ `stepV2Decide_48`：48 步落 `⟨phAcc, unit⟩`，**49 步真停机**（`stepV2Decide_48_halt`）
- ✅ `base_sim47`：前 47 步逐字相同
- ✅ 关键订正：48 步末端正是 `rew5` 子机 accept 那一步；老系统 `next rew5 = rew5` 自环，接线系统直接跃迁 ⇒ **48+1 不是 48+2**
- ✅ `exitCfg_not_on_path`：`StepV2DecideWire.stepV2Decide_full` 的前提**实际不成立**（要订正）
- ⬜ **57 步差异**：`stepV2Shift` 用 `PhS`（九相位 + `phShift`），`phShift` 在 `PhD` 里没有对应物；要表达 48+9 得给 `PhD` 加相位并重证接线

## 任务（200–300 行）
给 `PhD` 加挪头相位，让 d=1 那条也能真停机：
1. `PhE = PhD + phShift`（照 `StepV2Shift` 的 `PhS` 写法）
2. `nextE`：`base rew5 ↦ phShift`（挪头），`phShift` 完成 ↦ `phAcc`
3. `stepV2DecideShift_run`：57 + 1 = **58 步**真停机
4. 若实际步数不是 58，写实际值 + 原因

### 硬要求
- **先只做 d=1 一条**
- `phShift` 的子机直接用 `ShiftRightV3TM.tm`，别新造
- 做不完交第 1、2 条 + 缺口
- 顺手把 `StepV2DecideWire` 那条前提不成立的 `stepV2Decide_full` 记进文件头（**不改那个文件**）

## 判据
单文件 `lake env lean` + `lake build PvsNP.StepV2DecideShift` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
58 步成没成（首句）、实际步数、出口构型、commit、行数、EXIT、公理表。
