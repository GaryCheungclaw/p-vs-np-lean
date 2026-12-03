# CARD L6n · 写状态机 `writeStateTM`（高位在前，定宽覆盖，有限控制）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完一条定理立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/WriteStateTM2.lean`

## 1. 背景
- `ReadStateTM`（`292856f`）：扫到 `endCfg`，用 Horner 正向读，**块高位在前**
- `StateBlockR`（`362da56`）：`stateBlockR k n = (stateBlock k n).reverse`，即高位在前
- 现在补写的一侧：把状态写回成高位在前的定宽块

## 2. 任务（200–300 行）

```lean
def writeStateTM (k n : ℕ) : TM (Fin (k + 3)) (Option LSym)
```
- 相位 1：右扫到 `endCfg`（`0` = 扫描态）
- 相位 2：进入写块，逐格写 `stateBlockR k n` 的第 i 位（高位在前），`k` 步写完
- 写完 → accept；若块区不足 k 格 → reject（部分写语义照前几台）
- 带子长度不变（只覆盖）

### 2.1 定理
1. `writeState_run`：带子 = `… endCfg :: (原 k 格) ++ rest`、原 k 格非空白 ⇒ 恰 `扫描距离 + 1 + k` 步后这 k 格 = `stateBlockR k n`、accept
2. `writeState_cells_eq`：cells 不变
3. `writeState_align`：与 `ReadStateTM.readState_run` **往返**——写 n 之后再读，读回 n（这是本卡最有价值的一条）
4. `writeState_reject`：写区不足 ⇒ reject、前缀保留
5. `writeState_wf`：`SeqTM.WF`
6. `decide` 小测：k=3, n=6（非回文）写后读回 6

### 2.2 禁止
不引新 axiom；不用 `native_decide`；状态里不许出现 List

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.WriteStateTM2` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 15 行）
状态类型、往返定理怎么接的、commit、行数、EXIT、公理表、卡点。
