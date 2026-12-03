# CARD L7ad · 表项回写机 `writeEntryV3TM`（把第 j 格改成新值）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 15 分钟硬时限，分段提交
- 新文件 `PvsNP/WriteEntryV3TM.lean`

## 1. 缺口
读字段有了（L7ac 在做拼装），但**写回**没有：命中表项后要把该行的 `q'`（第 3 格）就地改成新状态。
已经有 `WriteHeadV3TM`（写头值格）和 `WriteStateV3TM`（写状态格），但不写表项中间的格。

## 2. 任务（250–350 行）

```lean
def writeEntryV3TM (k j v : ℕ) : TM (Fin (…)) (Option V3Sym)
```
- 起点：项首格
- 跳 `j` 格（用 `SkipN.skipTM`，`N = j*(k+1)+k` 落到第 j 格尾 `sep`）
- 左走覆盖 k 位写 `v`（可复用 `WriteHeadV3TM` 的写法）
- 结束时读头回到项首（或写清停在哪儿）
- 带面长度不变

### 2.1 定理
1. `writeEntryV3_run`：步数精确 + 带面 = 该项第 j 格改成 v、其余不动
2. `writeEntryV3_cells_eq`
3. `writeEntryV3_reject`（撞表尾）
4. `decide` 小测：k=2, j=2, v=1（非回文）

### 2.2 硬要求
- **只改第 j 格**，前后格必须逐字不变（证明里要显式给 `take`/`drop` 的分解）
- 串不上就写清原因，不许 sorry

## 3. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；状态不许 `List`

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.WriteEntryV3TM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 12 行）
`run` 成没成（首句必答）、步数、只改一格有没有证到、commit、行数、EXIT、公理表。
