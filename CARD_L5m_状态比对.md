# CARD L5m · 状态区比对机 `cmpSt`

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，HEAD `bf671a6`（L5l 可能已在 HEAD 之后提交，先 `git log --oneline -3` 看）
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己的文件（严禁 `git commit -a`）
- 新文件 `PvsNP/CmpStateTM.lean`

## 1. 依赖
`TuringMachine.lean`、`TapeL5g.lean`（`LSym`、`encode` 的 `markS · st 状态` 尾部）、`FindHeadTM.lean` / `SeekTM.lean`（写法参考，不改）

## 2. 任务（300–450 行）
造真机器 `cmpSt (target : List LSym) : TM …`：
1. 从当前读头向右扫，找到 `markS`
2. 从 `markS` 右边开始，逐格与 `target` 比对（`target = []` 时要求 `markS` 右邻不是 `st _`）
3. 全等 → accept；不等 / 撞空白 / 越出 → reject
4. **带子一字不改**（只动读头）

### 2.1 定理
- `cmpSt_accept`：带子尾部为 `markS :: target ++ rest` ⇒ 恰当步数后 accept
- `cmpSt_reject`：尾部与 `target` 不符 ⇒ reject 且带子不变
- `cmpSt_steps_le`：步数 ≤ `扫描距离 + target.length + 常数`（常数写清）
- `cmpSt_tape_eq`：左右带逐字不变
- `cmpSt_wf`：`SeqTM.WF cmpSt`（能当 `seqTM` 第二台）

### 2.2 禁止
不引新 axiom；不用 `native_decide`（小测 `decide`）

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.CmpStateTM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
每 10 分钟 commit（只 add 自己文件）

## 5. 报告（≤ 20 行）
状态数、`cmpSt_accept/reject` 的前提形式、步数常数、commit、行数、EXIT、公理表。
