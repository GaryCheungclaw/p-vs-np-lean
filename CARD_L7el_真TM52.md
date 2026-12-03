# CARD L7el · 52 态打成真 `TM`，并重算空间界（帧从 `3W+1` 变 `3W+2`）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `18db78c`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜20 分钟额度｜新文件 `PvsNP/SavitchRealTQBF.lean`
- 🔴 改 .lean 用整文件 write
- 🔴 **8 分钟没进展就先提交能编译的部分**

## 现状（`18db78c`，531 行）
- ✅ 帧变 `3W+2`（多一格量词类型，τ 独立格：`z1`=∀ / `z0`=∃），`frameWidthT = frameWidth+1`
- ✅ `readParentAcc` 步数 `2W+3`，`peekN_frame_acc` 证父帧 c 首格 = `accBit c`
- ✅ `baseWrite` 不再 halt：结果位压栈顶 + 转 `back`（`baseWrite_not_halt`）
- ✅ 深度计数器 `W+2` 步，`atBase c = (c==0)`
- ✅ **状态数 52 字面**（13 相位 × 4 进位），不随 n 变
- ✅ `twoLevel_forall_exists`：∀∃ 端到端实例，接受/拒绝两例本体跑出
- 🔴 **还没打成 `TM (Fin 52)` 实例**（现在还是单步函数层）

## 任务（200–280 行）
1. **`realTM6 : TM (Fin 52) (Fin 5)`**：δ 表逐相位写死，内容无关，状态字面 52
2. **`step_eq`**：`realTM6.step (enc s) = enc (一步设计函数 s)` 逐字（**验收**，覆盖 `readParentAcc` 与 `baseWrite` 两相）
3. **重算空间界**：帧从 `3W+1` 变 `3W+2`，`d*(3W+2)+1` 与 `doublingSpace (doublingDepth n) n` 的关系重证一遍，**常数变了就照实写新常数**
4. 若第 3 条的旧界 `4(log₂n+2)²` 不再够（因为每帧多一格），**给出新的界并证明**

### 硬要求
- **第 2 条是验收**：逐字，不是等价
- 第 3 条不许照抄旧常数，必须重算
- 状态数字面写死

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchRealTQBF` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
实例成没（首句）、`step_eq` 覆盖哪几相、新空间界常数、commit、行数、EXIT、公理表。
