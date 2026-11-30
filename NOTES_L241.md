# L241 · `compactTM`：4 格块 → 1 格的左移压实写带机本体

**文件**：`PvsNP/MvFrontCompact.lean`（新；**不改任何已存在 `.lean`**）

gate：`lake env lean PvsNP/MvFrontCompact.lean` → **EXIT=0**；零 `sorry` / 零 `admit`；
六条 `#print axioms` 全部 ⊆ `{propext, Classical.choice, Quot.sound}`（`round_cost` 用 `nlinarith`
带 `Classical.choice`，其余纯 `propext`）。

> 首跑缺 `MvFrontDec.olean` → 按铁律先编：
> `lake env lean -o .lake/build/lib/lean/PvsNP/MvFrontDec.olean -i .lake/build/lib/lean/PvsNP/MvFrontDec.ilean PvsNP/MvFrontDec.lean`（EXIT=0，2.7s）。

## 1. 交付

| # | 定理 / 定义 | 内容 | 公理 |
|---|---|---|---|
| 1 | **`compactTM`** | `TM CSt (Option Bool)`：6 相位（`pre/up0/up/back/scan/done`）+ 3 格延迟线 `(d0,d1,d2)`；空白 `none`。**无计数器、无额外字母表**，只用 `none` 当界标 | — |
| 2 | `cmp_not_halted` | `done` 以外任何相位**不停机**（`Station.safe` 的原料） | propext |
| 3 | `cmp_pre` / `cmp_up0` / `cmp_up_right` / `cmp_up_stop` / `cmp_up_nil` / `cmp_back` / `cmp_scan_right` / `cmp_scan_stop` / `cmp_done_fix` | 逐相位**单步语义**（全部 `rfl` 级闭式） | — |
| 4 | **`up_run`** | `up` 相：`\|R\|+1` 步右移到行尾空白，左带 `R.reverse ++ (g::L)` | propext |
| 5 | **`scan_go`** | **左移压实核心**：`\|A\|+2` 步向左扫（3 格延迟线 + 底界标），左带清空、读头停回界标（行首）、出口延迟线清空（= `accept`）；右带 = `scanRight A g d0 d1 d2 r`、头值 = `scanHead …` | propext |
| 6 | **`core_run`** | **整轮核心**：`\|A\|+5` 步把整行左移 3 格（`up` → `back` → 向左压实扫），出口态恰为 `accept`、左带空、读头回行首 | propext |
| 7 | `pre_up0_run` | 行首起跑前两步：写界标 + 进 `up` 相 | propext |
| 8 | `core_cost` / `round_cost` | 步数账：核心 `L+5 ≤ 2(L+2)²`；每轮 `≤ 2(L+4)²` ⇒ `L` 轮求和落在 **`O(L²)`** | propext(+choice) |

## 2. 算法（每轮，无计数器）

轮起始读头停在行首 `j`（前缀 `0..j-1` 已压实、不再碰）：

1. `pre`：就地写 `none`（**界标**）。位置 `j` 的原值本就要被丢弃（左移 3 会丢掉前 3 格）⇒ 覆盖无害。
2. `up0` 右移一格；`up` 一路右移到第一个 `none`（行尾空白）——数据段内无 `none`。
3. `back` 左移一格（回到行尾数据格）。
4. `scan` **向左**扫：每格写出延迟线最老一格 `d2`，延迟线推入读到的 `g`。
   遇界标 `none` 写 `d2` 并转 `done`（同时清空延迟线 ⇒ 出口态**恰为** `accept`）。

左带在界标处恰好耗尽 ⇒ 出口左带为空、读头回行首 —— 正好是下一轮的入口。

## 3. 关键点

- **左移需要"未来"值 ⇒ 只能向左扫**：`pos p ← o(p+3)`；向右走时 `o(p+3)` 还没读到，
  向左走时它已在延迟线里（`d2`）。L234 `ins1TM` 是反过来的（右移 + 1 格延迟线），本机是其镜像推广（3 格）。
- **界标 = `none`，且不冲突**：块编码 `encBlk g` 全格是 `some _`（见 `MulVarBits` §1：`none` 只留作空白），
  所以数据段内 `none` 唯一出现位置就是行尾空白 / 我们写的界标。
- **出口 = `accept` 是刻意的**：`scan` 收尾一步同时写 `d2` 且把状态置为 `⟨done,none,none,none⟩`
  —— 免得 `Station.exit` 要解释"带垃圾延迟线的停机态"。
- **步数是 `O(L²)` 不是 `O(L)`**：每轮都把"剩余整行"重扫一遍（`up` 到行尾 + 向左压实扫各一遍），
  `m` 块共 `Σ_j 2(4m-3j) ≈ 4m²`，落在 `polyEval` 预算内（L238 的 `DecFamily.cost_poly` 只要"存在多项式"）。

## 4. 🔴 诚实口径：**外层逐块轮转的归纳 `compact_run` 未写**

本文件机检的是**单轮本体**（L238 §3 缺的写带机）与它的 `run` 闭式。仍然缺的胶水（都不难，但要时间）：

1. **行首到核心的接驳**：`pre ▸ up0 ▸ up_run` 之后要落在 `core_run` 的入口形状
   （`⟨up,none³⟩, A ++ [none], g, []⟩`）。需要一条 `List.reverse` 的记账
   （`(y::R').reverse = R'.reverse ++ [y]` 的 head/tail 拆分），本卡因为时间没写。
2. **逐块归纳 `compact_run`**：`m` 轮，每轮吃 4 格吐 1 格；轮末判"剩料是否为空"（写界标后右看一格是否 `none`）
   —— 这正是 `pre`/`up0` 已经具备的判据，但归纳本体（`m` 轮的 `run` 拼接 + 出口带形态）未写。
3. **接到 `decIn`**：出口带 `scanHead/scanRight` 与 `1^m`（`some true` 全真）要对上 —— 需要
   `encBlk hw` 的具体 4 格（`decide` 级）与 `blkCell (encBlk hw) = some true` 的引理。
4. **`Station.safe`**：`cmp_not_halted` 已给出"任何非 `done` 相位不停机"，但 `Station.safe` 还要
   "`run j` 的状态 ≠ accept/reject"——需要"`j` 步内不会进 `done`"的**步数上界**（每轮 `L+5`，
   多轮之间也不会提前停）——即 (2) 的一部分。

## 5. 判据

- 零 `sorry` / 零 `admit`；未改任何已存在 `.lean`（只 `git add` 本文件 + 本 NOTES）。
- 只新增 `PvsNP/MvFrontCompact.lean` 与 `NOTES_L241.md`（`MvFrontDec.olean/.ilean` 是 gate 需要的产物）。
- 时间预算 45 min：写带机本体 + 单轮闭式 + 步数账已机检；外层归纳如实交接。
