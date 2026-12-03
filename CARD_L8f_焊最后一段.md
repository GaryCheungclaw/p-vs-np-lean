# CARD L8f · 焊最后一段：eval 出口 → 拷贝成帧 → postPush → test → descend

## 接卡
- 目录 `.../p-vs-np-lean/`，`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`（应含 `3e4a7ce`）
- 🔴 不跑全库｜不通读仓库｜**不改已有文件**｜写文件前先 `ls`｜提交前 `git status`
- 🔴 只 `git add` 自己文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchWeld.lean`｜30 分钟｜**10 分钟没进展先提交能编译的部分**

## 三段料都在，缺焊点
1. `SavitchEnterStack.lean`（`3e4a7ce`）：`eval` 出口 → **`pushRd` 入口面**，`frameWidth n + 1` 步，`enterStack_face` 逐字
2. `SavitchRound96.lean`（`ab3c89b`）：`pushLoop_run` 从 `pushRd` 入口把整帧搬完，`2·|L|` 步，出口逐字
3. `SavitchPushExit.lean`（`c0e10eb`）：`pushRd` 空白支 → `postPush` → `test`，`2·|L|+2` 步，`¬ halted`
- 🔴 **缺的是**：把这三段接成**一条连续 run**，不是三段各自成立

## 任务（200–300 行）
1. **`weld_run`（唯一验收）**：从 `eval` 出口构型 `⟨halt c, L, blank, []⟩` 起，一条 `TM.run` 连续走到 `descend`（或 `test` 之后的第一步），**中间不许分段包装**
2. **`weld_face`**：终点带面**逐字**等于 `descend` 入口要求
3. **步数闭式**：`(frameWidth n + 1) + 2·|L| + 2 + 1`，自己核，别照抄我这行
4. **`weld_not_halted`**：终点 `≠ halt` 的显式证据（给一个 `≠`）
5. **状态机**：如需新状态，自己算 `Fin N` 字面，不随 n 变

## 硬要求
- **第 1 条是唯一验收**：一条 run，不是 `run_add` 拼
- 三段的状态类型不同（`Fin 96` / `Fin 100` / `Fin (96⊕...)`）→ 允许在带面级焊，但**必须明确写出「状态怎么嵌入」**（哪一段用 `Sum.inl`、哪段 `Sum.inr`）
- 断在哪就指出来，不许绕

## 判据
`lake env lean` + `lake build PvsNP.SavitchWeld` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
连续跑通没（首句）、总步数、终点是不是 descend、`≠` 证据、状态嵌入怎么写的、commit、行数、EXIT、公理表。
