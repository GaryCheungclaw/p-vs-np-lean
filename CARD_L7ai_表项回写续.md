# CARD L7ai · 续证 `writeTM_sep_run`（表项回写的整段定理，接 L7ad 的交接点）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（`WriteEntryV3TM.lean` 只 import）｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬时限，分段提交
- 新文件 `PvsNP/WriteEntryRun.lean`

## 1. 上一轮交接（`20548a2`）
> 写段整段归纳卡在 `take (m+1) = take m ++ [l[m]]`（`take_succ_last`）
> 与 `headOpt`/`tail` 的对齐上。交接点 `writeTM_sep_run`（从第 j 格 `sep` 起、`k+1` 步、
> 带面 = `前段 ++ cell k v ++ 后段`）+ `SkipN.skipN_run` + `seqTM_run` 已列明。

## 2. 任务（200–300 行）

1. **先补那条卡住的算术引理**：`take_succ_last` 的可用形式，或自己证 `take_succ_last'`
2. `writeTM_sep_run`：从第 j 格 `sep` 起、恰 `k+1` 步、带面 = 前段 `++ cell k v ++` 后段
3. `writeEntryV3_run`：`(N+1) + 1 + (k+1)` 步，`fieldTape_setAt` 形态
4. `decide` 小测复用 L7ad 的 k=2/j=2/v=1（13 步）

### 2.1 硬要求
- 结论用 `fieldTape_setAt` 的 take/drop 三段式，**前后段逐字不变**
- 证不出来就只交第 1 步 + 瓶颈，别硬凑

## 3. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.WriteEntryRun` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 12 行）
`writeTM_sep_run` 成没成（首句必答）、`writeEntryV3_run` 成没成、commit、行数、EXIT、公理表、瓶颈。
