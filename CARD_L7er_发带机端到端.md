# CARD L7er · 发带机端到端：用真旋转把编码 → 解释器接成一条

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜20 分钟额度｜新文件 `PvsNP/EmitUniversalEnd.lean`
- 🔴 改 .lean 用整文件 write
- 🔴 **8 分钟没进展就先提交能编译的部分**

## 三块料都齐了
1. **编码机整机**：`emit_acc_run`（`3c90279`）`18k+26` 步到 `eAcc`，出口带面逐字等于 `emitFrame`
2. **真旋转**：`rotPass` / `rotPass_iter`（`d89e954`）内容无关，`rotate_state_indep` 证转移表不含块内容参数；单趟 `2|V|+1`，`r+1` 趟 `(r+1)(2|V|+1)`
3. **解释器**：`universal_run_entry`（`6c6c7f9`）从编码帧起步**一条 `TM.run (12k+36)`** 落 `rew5`；`emitFrame k [] h [] s []` 与解释器入口 `rfl` 级相等
4. 🔴 旧 `queueMove`（`0c0eeb3`）**是参数化的假机器**，已作废，不许再用

## 任务（180–260 行）
1. **`rotate3blocks`**：用 `rotPass` 那套真旋转，把 `start` 后 3 块（`3(k+1)` 符号）搬到 `endSt` 之后，**内容无关**
2. **`rotate3_run`**：步数闭式（按 `rotPass_iter` 的式子推），出口带面**逐字** = 目标
3. **`emit_then_interp`**：`emit_acc_run` → 清尾部 → 落成 `emitFrame` 空前缀形态 → 套 `universal_run_entry`，给总步数
4. 若第 1 条做不到内容无关（例如旋转方向要按块内容定），**指出为什么，别退回参数化**

### 硬要求
- **第 2 条是验收**：带面逐字
- 步数闭式
- 不许调用任何接受内容参数的「机器」
- 做不完按 1→2 顺序交

## 判据
单文件 `lake env lean` + `lake build PvsNP.EmitUniversalEnd` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
旋转搬成没（首句）、步数闭式、端到端总步数、做不到的话卡在哪、commit、行数、EXIT、公理表。
