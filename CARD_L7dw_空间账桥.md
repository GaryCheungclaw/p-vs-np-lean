# CARD L7dw · Savitch 第三刀：`Cfg.space → doublingSpace` 的位到带格桥

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `24cfdbd`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜15 分钟硬限｜新文件 `PvsNP/SavitchSpaceBridge.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 现状（`24cfdbd`，323 行）
- ✅ 栈编码：单带 zipper（栈面 + 草稿 + 待写队列 `pend`）
- ✅ 帧布局写死：**`3W+1` 格/帧**，`W = log₂ n + 2`（帧标 + 左端 W + 右端 W + 计数器 W），`frame_length = frameBits n + 1`
- ✅ `push_run` / `pop_run` / `pop_push`（互逆）/ `downRun_stack` / `downRun_cells`（`d*(frameBits n+1)`）
- ✅ `downRun_cells_le_budget`：深度 `doublingDepth n` 处 ≤ `doublingSpace`
- 🔴 边界：交付到「单步函数」层，**没造 `TM` 实例**（`pend` 要编码进有限状态）
- 🔴 参照点：`OpenGaps.lean:69`（`Cfg.space → doublingSpace` 的桥）

## 任务（150–230 行）
1. **`spaceOfStack`**：把栈带面的格数**换算成 `Cfg.space`**（读 `OpenGaps.lean:69` 看 `Cfg.space` 到底数什么）
2. **`space_le_doubling`**：栈机在任意深度下的 `Cfg.space` ≤ `doublingSpace n`（这是 Savitch 的 `O(log²n)` 内容）
3. **`savitch_space_bound`**：把 `depthLoop` 整条路的空间上界写成一条定理
4. 若 `Cfg.space` 的口径对不上（例如它数的是整条带而不是左带+右带），**写清差在哪，给出换算公式**

### 硬要求
- **第 2 条是验收**：`Cfg.space ≤ doublingSpace`
- 必须真的读 `OpenGaps.lean:69` 与 `Cfg.space` 的定义，不许假设
- 口径对不上就列差，别硬凑

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchSpaceBridge` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
桥成了没（首句）、`Cfg.space` 数的是什么、换算公式、差在哪（若有）、commit、行数、EXIT、公理表。
