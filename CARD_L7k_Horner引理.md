# CARD L7k · Horner 一般 k 引理（给匹配机补地基，小活但关键）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/HornerLemmas.lean`

## 1. 为什么
`MatchScanTM`（`3309e2f`）机器本体通了、4 条 decide 实测过，但**一般 k 的定理全卡在同一处**：
「逐位 Horner 跑 k 步」的归纳。

上轮自己给的路线：
> 先证 `valList ((bits k n).reverse) = n % 2^k`
> （可复用 `ReadBlockTM.valList_stateBlock_rev` + `stateBlock` 换壳）

## 2. 任务（只做引理层，不碰机器）

1. `valList_rev_bits`：`valList ((bits k n).reverse) = n % 2^k`
2. `horner_step`：左走一步的数值关系（`acc' = 2*acc + b` 与位串的关系）
3. `horner_k_steps`：逐位读 k 步后累加值 = 目标值（**这是核心**，用 `List` 分解 + `omega`，非线性项拆开处理）
4. 前缀界：读 m 步（`m ≤ k`）后累加值 `< 2^m`（给 `omega` 用的关键前提）
5. `decide` 小测：k=3 时 n=5 的逐步值

### 2.1 若卡住
写明卡在哪一条、`omega` 报什么，**不许留 sorry**，做不到就不写那条。

## 3. 禁止
不引新 axiom；不用 `native_decide`；不改任何已有文件

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.HornerLemmas` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 12 行）
四条引理各自通没通、`horner_k_steps` 用了什么技巧、commit、行数、EXIT、公理表。
