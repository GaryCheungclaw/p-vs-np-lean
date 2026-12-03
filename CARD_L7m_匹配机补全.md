# CARD L7m · 补 `matchScan` 一般 k 定理（地基已就位）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜**不改 `PvsNP/MatchScanTM.lean`**（只 import）｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/MatchScanFull.lean`

## 1. 地基已就位（`20ea345`，`HornerLemmas.lean`）
- `valList_rev_bits : valList ((bits k n).reverse) = n % 2^k`
- `horner_step : walkVal acc (b::l) = walkVal (acc*2+b) l`
- `horner_k_steps`：仿射分解 `q·2^|l| + valList l`，`ring` 把 `2^|l|` 当原子，末尾 `omega`
- 前缀界：`valList_le`、`valList_take_lt`
- ⇒ 上轮卡住的「逐位 Horner 跑 k 步」已经有现成引理

## 2. 任务（250–350 行）

复用 `MatchScanTM.matchScanTM k`（只 import），补一般 k 的定理：
1. `matchScan_accept`：键匹配 ⇒ 步数精确（上轮估计 `2k+3`，按实际算）、accept
2. `matchScan_reject_q`：q 块不等 ⇒ 精确步数、reject
3. `matchScan_reject_a`：a 块不等 ⇒ 同上
4. `matchScan_tape_eq`：带子逐字不变（注意 accept 那一步可能踩到空白，照上轮 `flat` 的经验处理）
5. `matchScan_wf`
6. `decide` 小测沿用 k=2,q=1,a=2（非回文）

### 2.1 技巧
- 相位位 `ph` 切块那条逻辑照机器实际 δ 抄，不要重设计
- 状态类型里的庞大因子（`4^k·2^(k+1)`）不要展开，用 `abbrev`/`show` 局部处理，避免 `Fin` motive 崩

## 3. 禁止
不引新 axiom；不用 `native_decide`；不改 `MatchScanTM.lean` / `HornerLemmas.lean`

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.MatchScanFull` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 15 行）
五条各自通没通、accept 步数、commit、行数、EXIT、公理表、卡点。
