# diff_A —— 第四处几何缺口：先比对已有走位机（A 线，2026-11-29 10:40）

起点 `acc47a7`。本文件按 Gary 要求：**先比对再动手**。结论先说：

> **② 模拟区 → 墙 = 已有 `WallRoundH.retWalk` 逐字（零新内容，直接引用）；**
> **① 的右扫段 = 已有通用 `ApplyTMWalk.walkHit` 的实例（零新内容）；**
> **真缺的只有 ① 的「解块体」一相位**（从 `hhd` 左行解 `cbody a` 回到 `cell a` 首格）。

## 1. 已有走位机清单（全部真机真跑、带闭式步数）

| 机（定理） | 入口带形 | 出口 | 步数 | 写？ | 出处 |
|---|---|---|---|---|---|
| `wpTM` / `walkToBlock_run` | 头在墙 `hs`，右 = `cells ++ hm :: (hw^W ho ho^g' ho hw^{q''} :: …)`（pRegion 嵌套形） | 停在**参数区计数块首 `hw`**，并把 `hw^{q''}` 标成 `hj^{q''}`；左带 `readyLeft W g' cells (hs::L)` | `|cells| + W + g' + 5` | **写**（打 `hj` 标） | `WalkPosH` |
| `wpTM` / `walkBack_run`（块尾→墙） | 头在块尾 `ho`，左带 `hj^{q''} ++ readyLeft` | 回到墙 `hs`，块**被复原成** `hw^{q''}` | `|cells|+W+g'+q''+6` | **写**（复原 `hj→hw`） | `WalkPosH` |
| `retTM` / `retWalk` | 头在任意非 `hs` 符号 `a0`，左 = `A ++ hs :: L` | 头回到 `hs`，左 = `L`，右 = `A.reverse ++ a0 :: t` | `|A| + 2` | **不写** | `WallRoundH` |
| `walkRTM` / `walkR_run`（+`walkR_safe`） | 头在墙 `hs`，右 = `A ++ hs :: t` | 撞区间内下一道 `hs` | `|A| + 2` | 不写 | `RoundTM2` |
| `walkLTM` / `walkL_run`（+`walkL_safe`） | 头在墙 `hs`，左 = `A ++ hs :: L` | 撞左一道 `hs` | `|A| + 2` | 不写 | `RoundTM2` |
| `walkHit`（**通用**，`M` 为参数） | 头在 `x ≠ μ`，右 = `A ++ μ :: t` | 撞 `μ` 后按给定 `(s',a',dd)` 走一步 | `|A| + 2` | 由调用方 δ 定 | `ApplyTMWalk` |
| `walkHomeL`（**通用**） | 头在 `x ≠ σ`，左 = `A ++ σ :: L` | 撞 `σ` 停（`s0`） | `|A| + 2` | 不写 | `ApplyTMWalk` |
| `stepOf` / `mvLeft` / `mvRight` / `mvStay`（通用单步/移位形状） | — | — | 1 | — | `ApplyTMWalk` |

回合五段（`RoundTM2`/`RoundDyn`）：`setStateTMR`（改状态段）→ `walkRTM`（右行撞分隔墙）→ `applyTM`（改表格）→ `walkLTM`（左行回墙）→ 收尾。

## 2. 我要建的两条腿 vs 上面这些

### ② 模拟区首格 → 墙：**已有，不用建**

我要的：`⟨hhd, (cellsOf vsL).reverse ++ hs :: L, T⟩ → ⟨hs, L, cellsOf vsL ++ hhd :: T⟩`，`|cellsOf vsL| + 2` 步，一字不写。

这就是 `retWalk`（`A := (cellsOf vsL).reverse`、`a0 := hhd`、`a0 ≠ hs` 由 `hhd_ne_hs`）。
→ 新文件里只写**一个 corollary**（`simRegion_to_wall`，`A := (cellsOf vsL).reverse` + `List.reverse_reverse`），
5 行，零归纳。`walkBack_run` **不可用**（它会把 `hj` 复原成 `hw`，且入口是块尾不是块首）。

### ① 墙 → 模拟区首格：**两段，只有第二段是真缺**

我要的：`⟨hs, L, cellsOf vsL ++ cell a ++ headcell u ++ rest⟩ → ⟨hz, (cellsOf vsL).reverse ++ hs :: L, cbody a ++ hhd :: (cbody u ++ rest)⟩`，`|cellsOf vsL| + 2W + 2` 步。

* 第 1 段（右扫撞 `hhd`）：**已有一模一样的通用件** —— `walkHit`，`μ := hhd`、`(s',a',dd) := (dec1, hhd, left)`，
  `|P| + 2` 步（`P = cellsOf vsL ++ cell a`），出口 `TM.move dec1 (P.reverse ++ hs :: L) hhd T left`。
  ⇒ 新文件里**只调用**，不重写归纳（我已删掉自己原来写的 30 行右扫归纳）。
  `walkToBlock_run` **不可用**：它的目标不是区首而是**参数区计数块首**（要穿过 `hm`、走 `hw^W ho ho^g' ho hw^{q''}` 这段结构化前缀），
  而且它**写**（打 `hj`）——与「搬标记入口要求一字不写地站在 `cell a` 首格」冲突。
* 第 2 段（解块体）：**真缺**。已有机全部是「从块首往右」的走位（`wpTM` 从块首标块、
  `applyDynTM` 从块首扫块），**没有**「站在 `hhd`（块 `b` 首格）、左行解 `cbody a = ho^{a+1} ++ hz^{W-a-2}`、
  退回 `cell a` 首格 `hz`」这条腿。这段是一个 3 态小机（`dec1` 左扫 `hz` 串 → `dec2` 左扫 `ho` 串 → `done`），
  步数闭式 `W + 1`（`k = W-a-2` 个 `hz` 加 `a+1` 个 `ho`，合计 `W` 步再读 `hz` 停一步），
  与 `W`/`a` 都不进状态（靠符号走），是真的新内容。

### 合并后 ① 的闭式

`|cellsOf vsL| + W + 2`（右扫，含撞 `hhd` 那一步）+ `W + 1`（解块体）= **`|cellsOf vsL| + 2W + 2`**
（与 `mswapSteps W = 2W + 2` 同值，只差前缀长度）。

## 3. 因此新文件的实际内容

* `PvsNP/WallHeadH.lean`
  * 新：`wh1TM`（3 条 decode 相位）+ `wh1_dec_hz_aux`/`wh1_dec_ho_aux`（解块体，含「沿途不停机」conjunct）；
  * 引用：`wh1_scan := ApplyTMWalk.walkHit …`（右扫）；`simRegion_to_wall := WallRoundH.retWalk …`（②）；
  * 主定理 `wh1_run`（① 全程，`k = W-a-2` 分 `k = 0`/`k ≥ 1` 两支）+ `wh1_tapeStr`（整条带子逐字不变）+ `wh1_noWrite`（δ 从不改符号）。
* `PvsNP/RoundLoopFull.lean`
  * `swapRigTM := wh1TM.seq (mswapTM.seq retTM)`（`retTM` 直接复用，不新建回墙机）；
  * `swapRig_run`：墙 → 墙、把 `cell a ++ headcell b` 换成 `headcell a ++ cell b`，闭式 `2|vsL| + 4W + 8`；
  * `roundLoop_run`：吃 `RoundIterate.roundIterate_run` 的 `hR` 槽位，k 圈迭代回入口族。

**没被重造的已有件**：`wpTM`（标块）、`walkBack`、`retTM`/`retWalk`、`walkRTM`、`walkLTM`、`walkHit`、`walkHomeL`、`stepOf`、`mvLeft/Right`。
