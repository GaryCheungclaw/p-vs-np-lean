# CARD L2b · 表段机续：`backIter` + `innerRun`

## 0. 交接卡

- 工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- HEAD：先 `git log --oneline -5`（L2 最后一次提交在 `consume3` 那条之后）
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`
- 🔴 不许跑全库 `lake build`；🔴 不许通读仓库；🔴 不改已存在文件
- 新文件：`PvsNP/TableDeckIter.lean`（import `PvsNP.InlineSimInstance` 与 `PvsNP.TableDeckTM`）

## 1. 前情（已机检，直接复用，别重做）

`PvsNP/InlineSimInstance.lean`（387 行）已交：
- 布局词表 `mid6 / deckTape / startCfg / kBlk / mBlk / tailRegion / C3cfg / Scfg`、工具 `ND` / `AllNe`
- `start_phase`：起始配置 → 状态 3 干净布局，步数精确 `|V|+3`
- **`consume3`**：状态 5 第 `j` 个未消费 `o` → 状态 11，恰好消费三项，步数精确
  `(|midTail|+2)+(|P|+1)+Σ(tᵢ+1)`，左带只经 `gM :: L`
- `tabOK` 系列：`chunk3_length`、`tabOK_true`、`tabOK_of_forall`、`WF_chunk3_length`、`WF_chunk3_bounds`、`WF_tabAt_bounds`

`PvsNP/TableDeckTM.lean` 有 `walk3/6/7/11/12`、`itemZ/itemGen/itemAny/item3`、`tblTM_support`。

## 2. 任务（只做 ① ②，300–500 行）

### ① `backIter`（回程）
状态 11/12 → 5，**两个分支必须分开证**（步数不同）：
- `j = 0`：走 `12` 的 `d12_x` 分支
- `j ≥ 1`：走 `walk12`
交付：`backIter_j0`、`backIter_pos`，各自步数精确式 + 「左带不变」引理。

### ② `innerRun`（对 `j` 归纳）
用 `consume3` + `backIter` 拼出「内层 m 次消费」的归纳定理：
`innerRun j`：从第 j 个未消费位置起，走完剩余 m−j 项，步数与 `Σᵢ(|D|+…+tᵢ)` 相符。
要求：**步数是精确式或两侧界**，别只给「有限」。

### 不做
- 🔴 不做 `outerRun` / `finish` / 二次总界（下一张卡）
- 🔴 不碰 `InlineSimSpec` 实例（库缺通用机，另线处理）
- 🔴 不用 axiom / opaque 补洞

## 3. 判据
- 单文件 EXIT=0，零 error / 零 warning；零 sorry/admit/新 axiom/native_decide
- 公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
- **每 10 分钟 commit**（这条线上次吃掉 1.7M token，务必勤提交，别憋大段）
- 只 add 自己的新文件；不要 `git add -A`

## 5. 报告（≤ 25 行）
commit、行数、定理名、步数式、EXIT、公理表、②还差什么。
