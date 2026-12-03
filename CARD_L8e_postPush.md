# CARD L8e · 补 `postPush`：压完帧转 `test`（L8b 断点）

## 接卡
- 目录 `.../p-vs-np-lean/`，`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`（应含 `ab3c89b`）
- 🔴 不跑全库｜不通读仓库｜**不改已有文件**｜写文件前先 `ls`｜提交前 `git status`
- 🔴 只 `git add` 自己文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchPushExit.lean`｜20 分钟

## 断点（`ab3c89b` 已证）
- `pushRd` 压完帧后空白支**直接转 `halt`**，`halt` 是死点（`halt_run_stuck`）
- ⇒ `test` / `descend` / 后续全相位**永不可达**（`round_never_test`）
- 修法：插一个 `postPush` 转接相，`pushRd` 空白支改写 `postPush`+右移，`postPush` 转 `test`

## 任务（120–200 行）
1. **`postPush` 相**：δ 一条，`postPush → test`，状态字真变
2. **改 `pushRd` 的空白支出边**：指向 `postPush`（**在你自己文件里重定义 `realTM11`，不要改 `SavitchRound96.lean`**）
3. **`edge_push_post`**：`pushRd` 压完后 1 步到 `postPush`，带面逐字
4. **`edge_post_test`**：`postPush` 1 步到 `test`，带面逐字
5. **`push_then_test`**（唯一验收）：从 `pushRd` 入口起，压帧 + 转接后**落到 `test` 且带面 = `test` 入口要求**，步数闭式
6. **`stateCount11`**：96 + 4 相 = **`Fin 100`**，字面写

## 硬要求
- **第 5 条是唯一验收**：真落到 `test`，且 `¬ (halt)`（给一条 `≠`）
- 不许改 `SavitchRound96.lean`
- 状态数字面

## 判据
`lake env lean` + `lake build PvsNP.SavitchPushExit` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 10 行）
落到 test 没（首句）、步数、状态数、commit、行数、EXIT、公理表。
