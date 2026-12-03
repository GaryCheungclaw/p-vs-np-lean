# CARD L7ek · 补四条：量词类型进帧 + 父值读回 + base 写回 + 深度计数器

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`（应含 `b598f4b`）；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜提交前 `git status` 看清暂存区
- 🔴 只 `git add` 自己文件（**严禁 `git add -A`**）｜20 分钟额度｜新文件 `PvsNP/SavitchAlternation.lean`
- 🔴 改 .lean 用整文件 write
- 🔴 **8 分钟没进展就先提交能编译的部分**

## 现状（`b598f4b`，284 行）
- ✅ `twoLevel` 本体跑出：栈 `[]`、`scratch []`、`ph pushRd`，构型逐字
- ✅ 步数闭式：`popMerge = fw+1`、`childRound = 3fw+1`、`twoLevel = 6fw+2`
- ✅ 合并语义：存在型 `orr`、全称型 `acc`
- 🔴 **`missingForAlternation`（长度 4）已写死**：
  1. 量词类型要**随帧存**（frame 只有 l/r/c，无类型位）
  2. 父累加值要从**父帧 c 字段读回**（现在按参数传入）
  3. base 出口的 `test` 直接 halt，得改成「写结果位进栈顶 + back」
  4. **缺深度计数器**

## 任务（220–300 行）
1. **帧加类型位**：`frame` 从 `3W+1` 变成 `3W+2`（或把类型塞进 c 字段高位，自己选，说明理由），`frame_length` 更新
2. **父值读回**：`readParentAcc` 相位，从父帧读回累加值，`readParent_run` 逐字
3. **base 写回**：`test` 命中 base 时**不 halt**，改成「写结果位进栈顶 + 转 back」，`base_run` 逐字
4. **深度计数器**：随帧存深度，`depthInc` / `depthDec` 各几步
5. 做完 4 条若还有额度，给一个 **2 量词交替（∀x∃y）** 的端到端实例

### 硬要求
- **第 1、3 条是验收**：帧长度更新（给具体数）、base 不再直接 halt 而是写回
- 每条都要给步数闭式
- 状态数字面，不随 n 变
- 做不完按 1→2→3→4 顺序交

## 判据
单文件 `lake env lean` + `lake build PvsNP.SavitchAlternation` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
四条各成没（首句）、新帧长、base 写回成没、步数、状态数、commit、行数、EXIT、公理表。
