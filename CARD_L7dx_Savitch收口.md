# CARD L7dx · 收口 Savitch：把 `savitch_space_bound` 接回 `SliceGapFor`，算出 δ 表还差多少

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `ebea94b`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜15 分钟硬限｜新文件 `PvsNP/SavitchGapClose.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 现状（三件已齐，Savitch 的数学内容全在）
- ✅ 计数器 `24deea8`（`List.range` 已被机器可算的计数器替代，两轴逐点一致）
- ✅ 栈 `24cfdbd`（每帧 `3W+1` 格，`W=log₂n+2`，`push`/`pop`/`pop_push`/`downRun_*`）
- ✅ **空间桥 `ebea94b`**：`Cfg.space = left.len+1+right.len`（`SpaceSim.lean:24`）；`spaceOfStack_eq` 是 `rfl` 级；`downRun_space_closed` 给 `d*(frameBits n+1)+1`；**`space_le_doubling` 与 `savitch_space_bound`（≤ `4(log₂n+2)²`）都成立**
- 🔴 只差：`push`/`pop`/`down` 到目前是「单步函数」层，**没打成一台 `TM` 的 δ 表**（`pend` 队列要编码进有限状态）

## 任务（150–230 行）
1. **读 `SliceGapFor codeOracle2`**（`TqbfRoute.lean:130`）的定义，列出它要求哪几项（空间界？判定正确性？停机？）
2. **逐项对照**：哪几项已经被 `24deea8`/`24cfdbd`/`ebea94b` 覆盖，**给定理名**
3. **`savitch_machine_gap`**：把「只差 δ 表」这件事写成一条明确定理或明确注记（能形式化就形式化，不能再注明）
4. **δ 表缺口清单**：要哪几个相位、每个相位做什么、`pend` 编码进状态需要多少比特（给数，不许「若干」）

### 硬要求
- **第 2 条是验收**：逐项给定理名，不许「大致覆盖」
- 第 4 条必须给具体数字
- 若 `SliceGapFor` 要求的某项**根本没做**，明说，别拿别的项凑

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchGapClose` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
`SliceGapFor` 要求几项、已覆盖几项（给名）、δ 还差几相位 + 多少比特、commit、行数、EXIT、公理表。
