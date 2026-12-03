# CARD L5w · 真 TM 版挪头机 `shiftLTM` / `shiftRTM`（建在 V2 布局上）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（`TapeV2.lean` 只读；`WriteStateTM.lean` 绝对不碰）｜只 `git add` 自己文件（严禁 `git commit -a`）
- 新文件 `PvsNP/ShiftTM.lean`

## 1. 依赖
`TapeV2.lean`（已机检 576 行）：`V2Sym`、`encodeV2`、`decodeV2`、`shiftLeftCells`、`shiftRightCells`、
`shiftLeft_cells`、`shiftRight_cells`、`shiftLeft_cells_semantics`、`encodeV2_length`

## 2. 任务（300–450 行）

把 `shiftLeftCells` / `shiftRightCells` 的**纯列表改写**变成**真机器**。

### 2.1 机器
- `Γ = Option V2Sym`，状态少而清楚（建议：`toL | toH | backL | done | bad`，或你更省的方案）
- 从左端 `start` 起右扫，找到 `hd x` 及其右邻 `d y`，就地改写成 `d x` 与 `hd y`（左移）
- 右移对称：`hd x` 与右邻 `d y` → `d x` / `hd y`（方向按 `TapeV2` 的定义对齐，别搞反）

### 2.2 定理
- `shiftLTM_run`：对 `encodeV2 c` 形态的带子，恰当步数后带子 = `encodeV2 (shiftLeftCfg c)`，状态进 accept
- `shiftRTM_run`：对称
- `shiftLTM_steps_le`：步数 ≤ `头位置距离 + 常数`（常数写清）
- `shiftLTM_cells_eq`：cells 完全不变（用 `encodeV2_length`）
- `shiftLTM_wf` / `shiftRTM_wf`：`SeqTM.WF`
- 边界：头在最左（无左邻）/最右（无右邻）⇒ reject，带子不变

### 2.3 禁止
不引新 axiom；不用 `native_decide`（小测 `decide`）

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.ShiftTM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
每 10 分钟 commit（只 add 自己文件）

## 5. 报告（≤ 20 行）
状态数、`shiftLTM_run` 前提形式（是否要求带子恰为某 `encodeV2 c`）、步数常数、边界行为、commit、行数、EXIT、公理表。
