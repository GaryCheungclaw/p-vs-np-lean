# CARD L7em · 补 4 个恒等相位：`popE` / `merge` / `depthInc` / `depthDec` 真 δ

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `dad7e7d`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜20 分钟额度｜新文件 `PvsNP/SavitchRealTQBF2.lean`
- 🔴 改 .lean 用整文件 write
- 🔴 **8 分钟没进展就先提交能编译的部分**

## 现状（`dad7e7d`，515 行）
- ✅ `realTM6 : TM (Fin 52) (Fin 5)`，状态字面 52，`step_eq` 逐字覆盖 4 活动相 + 9 恒等相
- ✅ 空间界**重证**：峰值 `d(3W+2)+1`，比旧账多 `d` 格（`spacePeakT_eq_old_add`），满深仍 ≤ `4(log₂n+2)²`（常数 4 未变但经预算重证）
- 🔴 **诚实标注：`popE` / `merge` / `depthInc` / `depthDec` 单带一步实现不了，δ 按恒等**（设计层语义在 `SavitchAlternation`）

## 任务（240–320 行）
1. **`popE` 真 δ**：照 `L7eb`（`SavitchRealTMPop.lean`）的两相解法（`popRd` 写空白 `stay` → `popMv` 移），帧变宽了要重算偏移
2. **`merge` 真 δ**：父帧累加位与子结果位相合（∨ 或 ∧ 按 τ 位选），写出后转 `back`
3. **`depthInc` / `depthDec` 真 δ**：在 c 字段上加一/减一（一元则逐格搬，二进制则进位链，自己选并说明）
4. 更新状态数（字面数，自己算），`step_eq` 覆盖新相位

### 硬要求
- **第 2 条是验收**：`merge` 必须**按 τ 位选** ∨/∧，两条支路结果不同（给见证）
- 第 3 条若选一元，说明步数代价；选二进制说明状态数代价。**二选一，写理由**
- 状态数不随 n 变

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchRealTQBF2` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
四个各成没（首句）、`merge` 两分支见证、计数制选择与代价、新状态数、commit、行数、EXIT、公理表。
