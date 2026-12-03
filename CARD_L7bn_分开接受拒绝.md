# CARD L7bn · 路 A：把 `accP` 和 `badP` 分开（修语义塌陷）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（`StepTMV2.lean` 只 import）｜**写文件前先 `ls`**｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬限，分段提交｜新文件 `PvsNP/StepV2Decide.lean`

## 为什么必须做（`f90dbee` 审计）
> `stepV2` 与 `stepV2Shift` 都设 `accP=badP` ⇒ `accept=reject`（`StepAccept.lean:50`）。
> `Sum.inl` 只能由 reject 支写出。⇒ **不能判定任何语言**，是真语义塌陷。
> 修法路 A：改 `pdelta` 加终结相位 + `accP≠badP`（3–4 条线，核心引理重证）。

## 任务（250–350 行）
**在新文件里**定义 `stepV2Decide`（不改 `stepV2`）：
1. `Ph` 加终结相位 `phAcc` / `phBad`（或一个 `phHalt : Bool`）
2. `accP := phAcc`、`badP := phBad`，**证 `accP ≠ badP`**
3. 停机态真存在：`halted cfg := cfg.state ∈ {runSt phAcc x, runSt phBad x}`
4. 核心：`stepV2Decide_run`（照 `stepV2_shift_right_run` 的 57 步）/ `stepV2Decide_halted`（到点真停）

### 分段（每段一 commit）
- **段 1**：`Ph` 扩展 + `accP≠badP` + `halted` 定义（最容易，先落）
- **段 2**：转移表改完，`phaseTM` 层面能跑（不必 57 步）
- **段 3**：57 步 + 真落 `phAcc`

### 硬要求
- **段 1 先交**，别一口气做 350 行
- 若发现 `pdelta` 的接受支必须改结构（`Sum.inl` 只从 reject 出），**明说改法**，不要绕
- 做不完就交段 1 + 缺口

## 判据
单文件 `lake env lean` + `lake build PvsNP.StepV2Decide` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
段到第几（首句）、`accP≠badP` 证了没、`halted` 定义、步数、commit、行数、EXIT、公理表。
