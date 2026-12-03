# CARD L5o · 状态区改写机 `writeSt`（定宽，只覆盖、不挪格）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3` 确认真实 HEAD
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己的文件（严禁 `git commit -a`）
- 新文件 `PvsNP/WriteStateTM.lean`

## 1. 依赖
`TuringMachine.lean`、`TapeL5g.lean`（`LSym`、`st n`）、`CmpStateTM.lean`（写法参考）

## 2. 任务（300–450 行）
造真机器 `writeSt (target : List LSym)`，**定宽语义**：
- 前提：带子尾部是 `markS :: old ++ rest`，且 `old.length = target.length`（宽度相等，用显式前提钉住）
- 行为：从 `markS` 右邻开始，逐格写入 `target` 的对应元素；写完 stay → accept
- 若中途撞空白或宽度对不上 → reject，且**此时什么都不能写**（先验证再写，或写失败时恢复原状；二选一，文件头说明选哪个）
- 其余带子一字不动

### 2.1 定理
- `writeSt_accept`：前提成立 ⇒ 恰当步数后 accept，且尾部变 `markS :: target ++ rest`
- `writeSt_reject`：宽度不符 / 撞空白 ⇒ reject 且带子**逐字不变**
- `writeSt_steps_le`：步数 ≤ `扫描距离 + target.length + 常数`
- `writeSt_cells_eq`：cells 完全不变（定宽，不开新格）
- `writeSt_wf`：`SeqTM.WF writeSt`

### 2.2 禁止
不引新 axiom；不用 `native_decide`（小测 `decide`）

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.WriteStateTM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
每 10 分钟 commit（只 add 自己文件）

## 5. 报告（≤ 20 行）
选了「先验证后写」还是「失败回滚」、状态数、前提形式、步数常数、commit、行数、EXIT、公理表。
