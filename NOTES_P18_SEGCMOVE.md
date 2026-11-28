# P18 第五棒：`SegCMoveH`（`cMoveTM`，prep 出口左带三块 → 右带；`hs → c0`）

起点 `ba23156`（P18D+ `wall_noHalt` + `wall_mid`，全绿）→ 本轮新增 `PvsNP/SegCMoveH.lean`，
全量 3466 jobs 绿。零 `sorry`、零 `admit`；未改任何已绿件（除 `PvsNP.lean` 一行 import、
`Audit.lean` 加 P18 第五棒段）。

## 0. 缺口与几何（一句话）

`PrepSeqH.prepRun_run` 出口 = `⟨·, S.reverse ++ hz^N ++ L0, hs, hm :: T⟩`；
`CntRefill3H` 链入口 `c3In q m g T` = `⟨1, [], hw, hw^q ho hw^m ho hw^g ho T⟩`。
`S = hw^q ho hw^m ho hw^g ho`（自然序）被 `revTM` 倒到左带 ⇒ 左带（最近优先）读作
`ho hw^g ho hw^m ho hw^q`，**正好是倒序三块**。

## 1. 关键观察（本轮省掉一台搬运机的全部复杂度）

TM 的 `move` 语义：左走一步 = 把「原读头格（原样写回）」推进**右带最前**。所以

> **左走一趟本身就是一次「倒序搬运」**：走 k 格就把左带首 k 格原样搬到右带（再倒一次 ⇒ 恢复顺序）。

三块（都是 `ho`/`hw` 同符号串）不需要逐块算长度、不需要缓冲、不需要乘：
左走 `q+m+g+3` 格，右带自然变成 `hw^q ho hw^m ho hw^g ho`。**唯一的额外动作是**
`hs` 那格（读头起的格子）不是块格 —— 起步那一步把它改写成 `c0` 再左移，它就成了
右带**最深端**的 `c0`（与 `ApplyCompose.cfgWalk` 里 `c0` 落在最深端是同一约定）。

## 2. 机器 `cMoveTM`（3 状态 + 停机）

| 状态 | 读 | 动作 |
|---|---|---|
| 1 | `hs` | 写 `c0`、左移、转 2 |
| 2 | `ho` / `hw` | 原样写回、左移 |
| 2 | `hz` / 其它 | 停机（`0`）|

`blank = hz`、`accept = reject = 0`（`halted ↔ state = 0`，`cMove_halted_iff`）。

## 3. 交付（零 sorry）

| # | 定理 | 内容 |
|---|---|---|
| 形 | `blk` / `blkRev` | `hw^q ho hw^m ho hw^g ho` / `ho hw^g ho hw^m ho hw^q` |
| 形 | `blkRev_eq` | `blkRev = blk.reverse`；`blkRev_reverse`：`blkRev.reverse = blk` |
| 单步 | `cMove_seed` / `cMove_ho` / `cMove_hw` / `cMove_halt` | 四类转移各一条 |
| 走段 | **`cMove_walkHalt`** | `run (C.length+2) ⟨2, C ++ (hz::B), d, R⟩ = ⟨0, B, hz, C.reverse ++ d :: R⟩`（`C` 全 `ho/hw`、`d` 全 `ho/hw`）|
| ① | **`cMove1_run`** | 单块：`run (n+3) ⟨2, ho :: hw^n ++ (hz::B), d, R⟩ = ⟨0, B, hz, hw^n ++ ho :: d :: R⟩` |
| ① | `cMove1_space` / `demo1` | 带长净 +0 / `decide` |
| ② | **`cMove3_run`** | `run (q+m+g+5) ⟨1, blkRev ++ (hz::B), hs, hm::T⟩ = ⟨0, B, hz, blk ++ c0 :: hm :: T⟩` |
| ② | `cMove3_final`（`B = []`）/ `cMove3Out` | 入口左带 `blkRev ++ [hz]` |
| 接 | `cMove3_skeleton` | 出口左带空、头压 `hz` —— 与 `c3Out` 逐字同骨架（`cfgIn` 入口的对偶形）|
| 接 | **`cMove3_right_vs_c3In`** | `(cMove3Out q m g T).right = hw :: (c3In q m g (c0 :: hm :: T)).right`（`1 ≤ q`）|
| ② | `cMove3_space` / `demo3` | 净 +0 / `decide`（q=m=g=1，8 步）|

## 4. 与下游的差（下一棒要做的两件小事）

1. **读头停位**：本机停在 `hz`（左带剩 `B`）；`mulTape.entry` 压在第一格 `hw` 上、左带空
   （`c3In` 的 `hw^(q-1)` 就是那一格在头上）。`cMove3_right_vs_c3In` 把右带逐字钉住了：
   踢一步（右移）就能把 `hz|hw…` 变成 `hz :: [] | hw…`，只差左带多一格 `hz`。
   ⇒ 要么给 `mulTape` 加一条「左带非空也能跑」的稳健性引理，要么在这台后面接一步 `srTM` 式清场。
2. **弃置区**：`hz^N` 落在左带（`B = hz^(N-1) ++ L0`），本机**不碰**它（只停在首格 `hz`）——
   这正是 `prep` 想要的「涂掉不回收」。若下游要求左带空，需再一台左走清场机（`lwTM` 已是现成的，
   方向相反，别混）。
3. **步数账**：`q+m+g+5`，线性；整条 `prep ▸ cMove ▸ cntRefill3 ▸ wall ▸ count` 仍是多项式
   （`cMove` 这段从 `O(N^2)` 的朴素搬运降到 `O(N)`）。
4. 尚无 `NoHalt cMoveTM`（本机沿途状态只有 1/2，加它很容易：状态非 0 即可），
   `seq` 串接前补一条即可。

## 5. 坑（下次照抄）

1. `if` 条件里的 `hw = ho` 这类**地面符号相等**：`simp [cMoveδ]` **不会**自动判掉（要显式给
   `hw_ne_ho`）；但 `hz` 的两种情形它自己会判（给了反而报 `unused simp argument`）——按需给。
2. `induction C generalizing d R`：`R` 也必须 `generalizing`，否则 `ih` 的 `R` 被固定、
   `rw [ih ...]` 里外层 `d :: R` 吃不上。
3. `C ++ (hz :: B)` 与 `(a :: C) ++ (hz :: B)` 是**不同项**：要 `rw [List.cons_append]` 才能把
   `ho :: (X ++ Y)` 变成 `(ho :: X) ++ Y` 去套引理（否则报 pattern not found）。
4. `List.reverse_cons` 是 `(a :: l).reverse = l.reverse ++ [a]`；目标若是反方向要 `.symm`。
   `List.reverse_replicate` 存在（`(replicate n a).reverse = replicate n a`）。
5. `c0` 取 `(6 : ΓH)`（`ΓH = Fin 10` 唯一空位；`hj` 在 `HeadTM3` 里已占用同一数值，
   本文件没用 `hj` 名，只用数值）。
