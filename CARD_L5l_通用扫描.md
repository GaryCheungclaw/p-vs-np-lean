# CARD L5l · 通用扫描机 `seekTM`（只在带子上走，不改一个字符）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，HEAD `a8f2e52`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己的文件（严禁 `git commit -a`）
- 新文件 `PvsNP/SeekTM.lean`

## 1. 依赖
`TuringMachine.lean`（TM/Cfg/run）、`TapeL5g.lean`（LSym）、`WriteTM.lean`（写法参考，别改）

## 2. 任务（250–400 行）
造一台**参数化**的扫描机 `seekTM (P : LSym → Bool)`（只向右走）：
- 读头符号满足 `P` → 停 accept；不满足 → 右移一格继续
- 撞 `none`（空白）或到达指定左端记号 → reject
- **带子一字不变**

### 2.1 定理（形式要通用，别写死成 markH）
- `seek_run`：右方距离 `d` 处首个满足 `P` 的符号 ⇒ 恰 `d+1` 步后 accept，读头落在它上面
- `seek_cells_le`：空间 ≤ 起点 cells + 1
- `seek_tape_eq`：`left`/`right` 逐字不变
- `seek_reject`：中途撞空白 ⇒ reject、带子不变
- **实例化成 L5i**：用 `seekTM (· == markH)` 复现 `findH`，一行 `example`/`theorem` 说明通用版覆盖了专项版

### 2.2 禁止
不引新 axiom；不用 `native_decide`（小测 `decide`）

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.SeekTM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
每 10 分钟 commit（只 add 自己文件）

## 5. 报告（≤ 20 行）
`seekTM` 签名、状态数、`seek_run` 前提形式、实例化怎么接、commit、行数、EXIT、公理表。
