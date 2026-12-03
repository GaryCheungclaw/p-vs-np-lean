# CARD L10i · 五条控制边总账：同一台 `realTM13` 上全部闭合

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add` 自己那一个文件，**严禁 `git add -A`**
- 🔴 新文件 `PvsNP/SavitchControlEdgesLedger.lean`｜**40 分钟**
- 🔴 只读下面 4 个

## 只读这四个
- `PvsNP/SavitchBackMerge.lean`（第 1 条边 `back→merge*`，`realTM13`，3 步）
- `PvsNP/SavitchBackOpenReadParent.lean`（第 2 条边 `backOpen→readParent`，`realTM13`，`readParentSteps n` 步）
- `PvsNP/SavitchFinalLoop.lean`（`Ph10` 里第 3–5 条边的相位：`popTst` / `postInc` / `postMerge`）
- `PvsNP/SavitchEdgePlan.lean`（五条边的 `plan_table` 与第 3–5 条边的定理名）

## 任务（250–350 行）
把五条边全部落到**同一台** `realTM13` 上，做一份可机检的总账（不是再新造机器）。

1. **`edge_popTst_base13`**：`popTst` 入口 1 步到 `base`（空栈支），带面逐字
2. **`edge_depthInc_pushRd13`**：`depthInc` 入口 2 步到 `pushRd`（经 `postInc`），带面逐字
3. **`edge_merge_depthDec13`**：`mergeAll/mergeAny` 入口 2 步到 `depthDec`（经 `postMerge`），带面逐字
4. **`edge_back_merge13`**：引用 `SavitchBackMerge` 的 3 步结果（不重证）
5. **`edge_backOpen_readParent13`**：引用 `SavitchBackOpenReadParent` 的 `readParentSteps n` 结果（不重证）
6. **`five_edges_complete`（唯一验收）**：五条边的 `∧` 总账，每条带**精确步数**；
   另给 `edgeNames : List String`（5 个名字）与 `edgeNames_length = 5`
7. **`≠` 证据**：`back→merge` 3≠1、`backOpen→readParent` `2W+3≠1`、两条 2≠1；
   `popTst→base` 本来就是 1，注明「唯一真 1 步的边」
8. **诚实边界**：如果某条边在 `realTM13` 的 `delta13` 上接不通（委托链断了），
   不要硬凑，列出是哪条、卡在哪个相位，其余照交

## 硬要求
- 全部用 `realTM13` 的 `delta13`（真 δ），不许换机器
- 五条边一条都不能少；少一条就不算 `five_edges_complete`
- 零 `sorry` / `admit` / 新 `axiom`

## 判据
`lake env lean PvsNP/SavitchControlEdgesLedger.lean` 与
`lake build PvsNP.SavitchControlEdgesLedger` 均 EXIT=0；零 error / 零 warning；
公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 14 行）
`five_edges_complete` 成了没（首句）｜五条边各自步数｜哪条没接上｜`≠` 的数｜commit｜行数｜EXIT｜公理表
