# CARD L7cp · `eFwdWrite` 形式化（6 模式移位环 + 不变式）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（只 import）｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`／`.`**）
- 🔴 15 分钟硬限，分段提交｜新文件 `PvsNP/EmitRunWrite.lean`
- 🔴 改 `.lean` 用整文件 `write`（`edit` 会破坏 `ℕ`）

## 现状（`60cb67f`，240 行）
- ✅ `eFwd_run` 恰 `3(k+1)` 步；出口 `⟨eFwdWrite,0,0⟩`，`left = (start :: cellm na ++ cellm nq' ++ cellm na').reverse`
- 🔴 **订正**：出口读头是 `cellm nd` 首格（δ 在项尾 `sep` 上写回并右移），不是「项尾 `sep`」
- ⬜ `eFwdWrite` 未形式化；预研数字 `5k+8` **错**，实际 **`5k+7`**（mode0 `k+2` + 移位 `4(k+1)` + 收尾 mode5 一步）
- ⬜ 出口应为 `⟨eTail,0,0⟩`，带面 `start :: cellm na ++ cellm nq' ++ cellm na' ++ hd :: cellm nd`

## 任务（250–350 行，分段）
1. **不变式先行**：写清移位环里「已搬 `t` 个符号、状态 mode `t`」的完整不变式（带面 + 左带 + 读头）
2. `eFwdWrite_shift`：对 `t ≤ k` 归纳，`t` 个符号搬完
3. `eFwdWrite_run`：`5k+7` 步落 `eTail`
4. 若实际不是 `5k+7`，写实际值 + 原因

### 硬要求
- **不变式写不对就别硬证**，先把不变式单独成定理交上来
- 分段：不变式 → 移位环 → 收尾
- 做不完交第 1 条

## 判据
单文件 `lake env lean` + `lake build PvsNP.EmitRunWrite` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
段到第几（首句）、不变式长什么样、步数、commit、行数、EXIT、公理表。
