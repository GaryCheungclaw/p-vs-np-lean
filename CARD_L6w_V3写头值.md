# CARD L6w · V3 上的写头值机 `writeHeadV3TM`

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；15 分钟硬时限
- 新文件 `PvsNP/WriteHeadV3TM.lean`

## 1. 背景
`TapeV3`：`… hd · cell k c.head · …`，头值格宽 `k+1`（k 位 + sep）。
`ReadHeadV3TM`（可能仍在跑）读它；本卡写它 —— 这是「执行 δ 的输出」必需的一步（`a'` 写回头格）。

## 2. 任务（200–300 行）

```lean
def writeHeadV3TM (k v : ℕ) : TM (Fin (k + 3)) (Option V3Sym)
```
- 相位 1：右扫到 `hd`（`0` = 扫描）
- 相位 2：进入头值格，逐位写 `v` 的 k 位（**位序照 `TapeV3` 里 `cell` 的真实位序**，先 grep 确认，报告首句要答）
- **只覆盖这 k 格，不动分隔符，不动 `hd`，长度不变**
- 写区不足/坏结构 ⇒ reject（部分写语义照前几台：已写前缀保留）

### 2.1 定理
1. `writeHeadV3_run`：扫描距离 + k 步后头值格 = 新值、accept
2. `writeHeadV3_cells_eq`：cells 不变
3. `writeHeadV3_align`：写 v 再用 `ReadHeadV3TM` 读 ⇒ 读回 v（若该机已存在；不存在就跳过并说明）
4. `writeHeadV3_wf`
5. `decide` 小测：k=2, v=3

### 2.2 禁止
不引新 axiom；不用 `native_decide`；状态不许塞 List

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.WriteHeadV3TM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 15 行）
V3 头值格位序（首句必答）、状态类型、步数、commit、行数、EXIT、公理表。
