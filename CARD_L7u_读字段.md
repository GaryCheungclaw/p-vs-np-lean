# CARD L7u · 表项字段读取机 `readFieldV3TM`（读第 j 块，j 为机器参数）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/ReadFieldV3TM.lean`

## 1. 用途
`TableOnTape.entTape`：一项 = 5 格连排（q, a, q', a', d），每格 `cell k _`，宽 `k+1`，低位在前。
命中之后要读 `q'`、`a'`、`d` 三项（第 3、4、5 块）。本卡做一台通用机：**跳 j 格，再读 k 位**。

## 2. 任务（250–350 行）

```lean
def readFieldV3TM (k j : ℕ) : TM (Fin (…) ) (Option V3Sym)
```
- `j` 是机器参数（编译期常量，`j ≤ 5`）
- 起点：项首格（或 `sep`，按 `entTape` 真实形态 grep 确认后写清）
- 右移 `j` 格（每格 `k+1` 宽）
- 用 `ReadBlockTM` 那套左走 Horner 读回值（低位在前，与 `HornerLemmas` 一致）
- accept 时状态 = 该字段值；带子不变

### 2.1 定理
1. `readFieldV3_find`：跳 `j` 格的步数与落点
2. `readFieldV3_run`：值与步数（精确）
3. `readFieldV3_tape_eq`
4. `readFieldV3_reject`（撞表尾 `endT`/空白）
5. `readFieldV3_wf`
6. `decide` 小测：**k=2, j=2（读 q'）**，值取非回文

### 2.2 禁止
不引新 axiom；不用 `native_decide`；状态不许 List

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.ReadFieldV3TM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 12 行）
项首格真实形态（首句必答）、状态类型、步数、commit、行数、EXIT、公理表。
