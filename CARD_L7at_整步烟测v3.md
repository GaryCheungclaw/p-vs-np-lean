# CARD L7at · 整步烟测 v3（读三字段 → 写头值三连 → 写状态三连）

## 0. 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 **12 分钟硬时限**（12:46 必须停手），每段一 commit
- 新文件 `PvsNP/StepSmokeV3.lean`

## 1. 弹药（都证过）
- `Read3Fixed.read3Fixed_full`（`19b96b3`）：三段读完 `q'`/`a'`/`d`，`7k+10` 步
- `WriteRewindShift.writeRewindShift_run`（`3e0d4ee`）：写头值 + 右挪头
- `WriteStateTriple.writeStateRewindShift_run`（`1b438b2`）：写状态 + 右挪头
- `SpaceLedgerV3.tapeLen`：空间账

## 2. 任务（150–250 行）
只做 k=1 的**一条烟测链**：
```lean
def stepSmoke := seqTM (seqTM read3Fixed writeRewindShift) writeStateRewindShift
```
（形态按实际状态编码调；接不上就退回「两两组合」。）
- 逐条核 `seqTM` 前提，**inp 必答**
- 主定理 `stepSmoke_run`：恰 N 步后带面 = 「头值 a'、状态 q'」，格数不变
- 步数写成四段相加，不化简
- `decide` 小测一条

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.StepSmokeV3` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 10 行）
串上没有（首句必答）、inp 结论、步数、commit、行数、EXIT、公理表。
