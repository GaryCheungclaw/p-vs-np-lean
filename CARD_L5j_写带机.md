# CARD L5j · 写带机 `writeTM`

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，HEAD `b2b3d13`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己的文件（严禁 `git commit -a`）
- 新文件 `PvsNP/WriteTM.lean`

## 1. 依赖
`TuringMachine.lean`（TM/Cfg/run）、`TapeL5g.lean`（LSym）、`SeqTM.lean`（想用就用）

## 2. 任务（250–400 行）
造真 TM `writeTM (a : LSym)`：把读头格改写成 `a`（其余带子不动），然后进 accept。
- `Γ = Option LSym` 或等价；状态尽量少（3–4 个）
- 1 步完成（写 + 交接），若你的 `move` 需要移动就写清「先写再 stay」

### 2.1 定理
- `writeTM_run`：从任意 `Cfg` 起，1 步后 `head = some a`，`left`/`right` 逐字不变
- `writeTM_cells`：`cells` 完全不变
- `writeTM_idempotent`：连写两次 = 一次
- `writeTM_seq`（可选）：与 `seqTM` 接一段，展示能拼

### 2.2 禁止
不引新 axiom；不用 `native_decide`（小测 `decide`）

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.WriteTM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
每 10 分钟 commit（只 add 自己文件）

## 5. 报告（≤ 20 行）
Γ/Q、步数、定理名、commit、行数、EXIT、公理表。
