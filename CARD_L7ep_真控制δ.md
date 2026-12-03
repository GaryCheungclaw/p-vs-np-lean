# CARD L7ep · 控制图落到真 δ：`init→test` 等三条边要真单步，不是设计层

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `9bed406`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜20 分钟额度｜新文件 `PvsNP/SavitchRealControl.lean`
- 🔴 改 .lean 用整文件 write
- 🔴 **8 分钟没进展就先提交能编译的部分**

## 现状（`9bed406`，292 行）
- ✅ **死点 0 个**（除 `halt`）：`init→test→descend→pushRd` 真转发、`back→mergeAll/Any` 按 τ 选、`popRd→base`、`backOpen→readParent→depthInc→pushRd`、`mergeAll/Any→depthDec→back`
- ✅ `control_complete`（16 相位每个给前驱 + `rfl`）、`no_dead_point`、`control_graph_complete`
- ✅ 状态数 64，不随 n 变
- 🔴 **诚实边界：这是设计层控制图（`stepK8`）**；`init/test/descend` 三条边 `enc` 形状相同，**真 δ 单步**与其余 6 条**跨帧边**仍待做

## 任务（200–280 行）
1. **三条边真 δ**：`init→test`、`test→descend`、`descend→pushRd` 各自一步真转移（**符号相关**，不是恒等），给 `step_eq_ctrl` 逐字
2. **跨帧边真 δ**：`back→mergeAll/Any`、`popRd→base`、`merge→depthDec`、`backOpen→readParent`、`depthInc→pushRd`、`popMv→back` 至少做 3 条
3. **`start_moves`**：`realTM8.run 1 start ≠ start`（这条是本卡验收，证明从起点真的动起来）
4. 若某条边在单带上一步做不到（要跨帧读写），**指出是哪条、需要几相**

### 硬要求
- **第 3 条是唯一验收**：`run 1 start ≠ start`，且给出动到哪里
- 每条边都要 `step_eq` 逐字，不许「语义上如此」
- 做不完按 1→2→3 顺序交，并写明还剩几条边没落地

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchRealControl` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
起点动起来没（首句 + 动到哪）、连了几条真边、单带做不到的有哪几条、状态数、commit、行数、EXIT、公理表。
