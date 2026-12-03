# CARD L7au · 「写状态 → 回首页 → 左挪头」三连（对称版）

## 0. 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 **12 分钟硬时限**（12:46 停手）
- 新文件 `PvsNP/WriteStateTripleL.lean`

## 1. 照抄模板
`WriteStateTriple.lean`（`1b438b2`，470 行）就是右向版，`WriteRewindShiftL.lean`（`6902f6c`）是写头值左向版。
两个模板都在，只把最后一段换成 `shiftLeftV3TM`。

## 2. 任务（200–300 行）
```lean
def writeStateRewindShiftL (k s : ℕ) :=
  seqTM (seqTM (writeStateV3TM k s) rewindV3TM) (shiftLeftV3TM k)
```
- 四条前提逐条核（`inp` 必答，前几轮都不匹配，按显式配置处理）
- `run`：步数四段相加；带面 = 「状态 s + 头位左移一格」
- `cells_eq`、`reject`（已在带首）
- `decide` 小测 k=1, s=1

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.WriteStateTripleL` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 10 行）
inp 结论（首句）、run 成没成、步数、commit、行数、EXIT、公理表。
