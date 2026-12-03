# CARD L7aq · 把 `MatchScan` 三条推广到「开世界」（真 5 格项）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（`MatchScanFull.lean` 只 import）｜只 `git add` 自己文件（严禁 git commit -a）
- 🔴 15 分钟硬时限
- 新文件 `PvsNP/MatchScanOpen.lean`

## 1. 缺口原文（`5a484fc`）
> `MatchScanFull` 的三条定理把世界钉死成 `zc (entry) []`（左恰 `2k+2`、右空），
> 真实 5 格项走完左侧是 `5k+4`、右侧是余表。所以 `round_hit/miss` 是「闭世界」版；
> 归纳需要的形状：把三条推广成 `run t ⟨keyS, rest ++ (entry…).tail, sep, acc⟩`
> （机器不读窗口外，桥不改机器）。

## 2. 任务（150–250 行）
**不改机器**，只把结论从闭世界推广到开世界：

1. `matchScan_open`：把左侧从 `zc` 的固定形改成 `rest ++ …` 的一般形
2. 证明「机器不读窗口外」的桥：跑 `t` 步内读头始终在窗口内（用位置界）
3. 三条（命中 / 第一块不符 / 第二块不符）各给一条开世界版本

### 2.1 关键技巧
`CfgNormalize` 的 `walkLeft` / `run_eq_walkLeft` 可能有现成的；开世界 = 「左带多一段 `rest`，机器看不见」
⇒ 先证「多出来的左带不影响前 t 步」（模拟引理，形状与 `Read3Run.emb1` 类似）。

## 3. 禁止
不引新 axiom；不用 `native_decide`；不许 sorry；不改 `MatchScanFull.lean`

## 4. 判据
单文件 `lake env lean` + `lake build PvsNP.MatchScanOpen` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 5. 报告（≤ 12 行）
三条开世界版成没成（逐条）、用的什么桥、commit、行数、EXIT、公理表。
