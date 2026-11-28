# P14 对账：`stepHTM` 出口 → 下一回合入口（起点 787141d，全绿 3444）

出口（`InterpRound.interpRound_run` 右端）：
`⟨inr(inr(inr halt)), reverse(hz^(c+q−q') ++ ho^(q'+1) ++ [hz]), hs, 格区L ++ cell g' ++ headcell u ++ 格区R ++ hm :: (trace.reverse ++ hd :: rest)⟩`
入口（`cfgIn`，`inl(inl(inl 1))`）：
`⟨scan, cntRev q m g ++ (hctr :: c0 :: C ++ hs :: L1), hz, segsH (pre++[a,b,c]) ++ (blk sg ++ hd :: rest)⟩`

| # | 缺口 | 谁负责 | 状态 |
|---|---|---|---|
| 1 | 相位：`inr(inr(inr halt))` → `inl(inl(inl 1))` | 自写 1 步 `phaseTM`（改写状态，头不动） | 待写 |
| 2 | 弃置区 `trace.reverse ++ hd :: rest` → 跳过 | 现成 `CarrierH.skipTraceTM`（`hm::trace.reverse++hd::rest → hd::rest`） | 现成 |
| 3 | 格串搬到左带 | 现成 `RevCellsH.walk_swap`/`revCells_run`；出口 head `hs` 即标记，另需「hs 换 c0」小步 | 现成+小步 |
| 4 | 状态格/预算块 | P10 判「白送」：`blkState_next` + `interpRound_budget_next` 已给 | 已绿 |
| 5 | 计数器重灌 `q',m,g` → `hw^(q'*m+g)` | `mulTape`（乘）+ **`addTape`（本文件新造）** 串成 `cntRefill2` | 本卡 |

## addTape 的关键发现（省掉整台 swap 机）

`hw^a ho hw^b` → `hw^(a+b)` 不需要相邻交换/搬块：**把间隔 `ho` 改写成 `hw`（+1），
再把 b 块末格的 `hw` 改写成 `hz`（−1）**，块就自动连成 `hw^(a+b) hz`（hz 是新的空位，
不破坏连通性）。四相：① 右移一步进块；② 扫 a 块，见 `ho` 写 `hw` 右移；③ 扫 b 块，
见 `ho` 左移；④ 在 b 块末格写 `hz` 停机。步数 `a+b+4`，无 carry ⇒ 状态用 `ℕ`。

## 剩余风险（写实）

- `cntRefill2`：`mulTape` 出口是 `hz hw^(q*m) hx hw^q ho hw^m ho T`（产物与原件之间隔 `hx`），
  要喂给 `addTape` 还需一次「产物块与 g 块接上」的搬运（`walk_swap` 可做，但接口未对）。
- `prepTM` 本身 = 上面 5 段的 `seq` 串联；`seq` 要求前段**接受**，而 `skipTraceTM`/`revTM`
  都是「跑到某格局但不 halt」⇒ 必须补 `_noHalt`（`revCellsH` §7 有配方）。这是主要工作量。
- `interp2_g`：对 `g` 归纳要用「一台机器跑 `g` 步 = run 复合」+ 每回合出口=入口的引理，
  依赖 `prepTM` 全绿。
