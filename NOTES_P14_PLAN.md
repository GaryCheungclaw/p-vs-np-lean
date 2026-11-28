# P14 对账 + 进度：`stepHTM` 出口 → 下一回合入口（起点 787141d，全绿 3444）

出口（`InterpRound.interpRound_run` 右端）：
`⟨inr(inr(inr halt)), reverse(hz^c ++ ho^(q'+1) ++ [hz]), hs, 格区L ++ cell g' ++ headcell u ++ 格区R ++ hm :: (trace.reverse ++ hd :: rest)⟩`
入口（`cfgIn`）：`⟨inl(inl(inl 1)), cntRev q m g ++ (hctr :: c0 :: C ++ hs :: L1), hz, segsH (pre++[a,b,c]) ++ (blk sg ++ hd::rest)⟩`
两侧**状态类型相同**（`((ℕ⊕ℕ)⊕ℕ) ⊕ (ℕ⊕(ApplyTM.St⊕SetStateTM.St))`）。

| # | 缺口 | 谁负责 | 状态 |
|---|---|---|---|
| 1 | 相位改名 `inr(inr(inr halt))` → `inl(inl(inl 1))` | `RoundH.phaseTM`（1 步，带子逐字不动，停在 accept=入口态 ⇒ 直接给 `seq` 交接） | ✅ 绿 |
| 2 | 弃置区 `trace.reverse ++ hd :: rest` → `hd :: rest` | `CarrierH.skipTraceTM` / `skipTrace_noHalt` / `skipTrace_space` | 现成，待串 |
| 3 | 格串搬左（右带格区 → 左带） | `RevCellsH.walk_swap`（标记 `hs`、终点 `hm`，4/符号）；出口 head 已是 `hs`，末段「hs→c0 + 走到状态块」未写 | 现成 + 小尾段 |
| 4 | 状态格 / 预算块 | `InterpRound.blkState_next` + `interpRound_budget_next`（纯 `hz` 接力） | ✅ 已绿（P10） |
| 5 | 计数器重灌：`q,m,g` → `hw^(q*m+g)` | `mulTape`（乘）✅ + **`RoundH.addTM`（加，本卡新造）✅** + 缺「把 g 块搬到乘积块旁边」的搬运段 | 两块绿，缺串接 |

## addTM（已绿）

`hw^a ho hw^b → hw^(a+b)`，**不需要 swap**：间隔 `ho` 改写成 `hw`（+1）、b 块末格 `hw`
改写成 `hz`（−1），块自动连通。入口 `⟨2, L, hw, hw^(a−1) ho hw^b ho T⟩`，`a+b+3` 步，
出口 `⟨0, hw^(a+b) ++ L, hz, ho :: T⟩`；`addTM_space`（通用 `totalLen` 界）；两例 `decide`。

## cntRefill2 的确切缺口（下一步就干这个）

`mulTape` 出口：`⟨0, [], hz, hw^(q*m) hx hw^q ho hw^m ho T⟩`（乘积块后跟 `hx`，原件保住）。
`addTM` 入口要求两块**相邻**（中间只有一个分隔符）。所以 `cntRefill2` 还差一台
「搬运段」：把 `T` 里的 `hw^g` 块搬到乘积块右边、`hx` 改成分隔符。
- 物理变换 = `… hw^(q*m) hx ⟨块 q, m 保留⟩ ho hw^g …` → `… hw^(q*m) ho hw^g hx ⟨块 q,m⟩ …`
- 工具：`walk_swap` 只能搬「标记右边整串」，搬单块需要一台「跨块搬运」机
  （状态里记「跳过块数」，每块以 `ho` 分隔）；或改 `mulTape` 收尾把 `hx` 换成 `ho`
  并把 g 块直接放在 b 块后（改 `mulTape` 的 `exit` 布局，代价：重证 `chain`）。
- 之后 `cntRefill2_run` 步数 = `mulTape_steps + 搬运 + addTM`，`_space` 用 `totalLen` 加性界。

## prepTM / interp2 的顺序（对账结论）

`interp2 := 相位/搬串链 ▸ stepHTM`，每回合：
`stepHTM` 出口 → (a) `skipTraceTM` 跳弃置区 → (b) `walk_swap` 把格区搬到 `hs` 左边
→ (c) `hs→c0`、走到状态块 → (d) `cntRefill2` 重灌 → (e) `phaseTM` 回到入口态。
**卡点**：`seq` 要求前段 halt/accept，`skipTraceTM`、`revTM` 都是「跑到某格局但不停」
⇒ 每个接口都要 `_noHalt`（`skipTrace_noHalt` 有；`revTM` 的配方见 `RevCellsH` §7；
`stepHTM` 的 `_noHalt` 目前只内嵌在 `stepHTM_run` 的证明里，**未导出**）。
`interp2_g` 对 `g` 归纳还需要先有 `interp2_run`（一步闭式）。
