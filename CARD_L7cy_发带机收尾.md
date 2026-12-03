# CARD L7cy · 发带机收尾：`eTail` + `eHome`（最后两段）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件（只 import）｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 15 分钟硬限，分段提交｜新文件 `PvsNP/EmitRunTail.lean`
- 🔴 改 `.lean` 用整文件 `write`（`edit` 会把 `ℕ` 变成 `N`）

## 现状（`a87638e`，370 行，段 C 全证）
- ✅ `eBack_run` `3(k+1)`、`eBackWrite_run` 1
- ✅ `eFwd_run` `3(k+1)`
- ✅ `eFwdWrite_run` 恰 `5k+7` 步落 `eTail`
- ✅ 出口带面 `start :: cellm na ++ cellm nq' ++ cellm na' ++ hd :: cellm nd`，头 = `cellm nd` 首格
- 🔴 **实测订正**：出口带面**必须含 `start`**（预研卡漏写）

## 任务（200–300 行）
1. `eTail_run`：补尾 `endCfg · cellm s · endSt`（注意 `s` 是烘进 δ 的，不是带上读出来的）
2. `eHome_run`：走回带首（`start`）
3. `emit_full_run`：六段串起来，总步数给显式式
4. 出口带面必须**逐字等于** `emitFrame`（若不等，列出逐字差）

### 硬要求
- **段 D、E 分开 commit**
- `eHome` 走回时**数步不探空**（今天栽过两次）
- 总步数若不等于「2·带长+k+O(1)」，写实际值 + 原因

## 判据
单文件 `lake env lean` + `lake build PvsNP.EmitRunTail` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
段到第几（首句）、总步数、出口带面是否逐字等于 `emitFrame`、commit、行数、EXIT、公理表。
