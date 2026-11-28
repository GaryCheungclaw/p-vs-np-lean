# P18 第三棒：`PrepSeqH`（revCells 不停机 + `cntRefill3Seq_run` + prep 前三段真串）

起点 `94c1dda`（3455 jobs 全绿）→ 本文件全绿 **3458 jobs**；gate 三项全过（1059 条定理，公理审计干净）。
零 `sorry`、零 `admit`；新文件 `PvsNP/PrepSeqH.lean`，未改任何已绿件（除 `PvsNP.lean` 加一行 import）。

## 交付

| # | 定理 | 内容 |
|---|---|---|
| ① | `swap4_nh` | `revTM` 一次相邻交换的 4 步内状态恒 `≠ none` |
| ① | `walk_swap_nh` | 横扫 `4·|S|` 步内不停机（`S` 不含 `hs`） |
| ① | `rev_halt_step` / `rev_halt_step_nh` | 出口 `some(0,hz)` 读 `hm` 再一步落到 `none`（`seq` 交接用） |
| ① | `revCells_noHalt` | 整串版（`ApplyTM.hs_notMem_cellsOf` 自带 `hs ∉ cellsOf`） |
| ② | `lw_nh` / `moveBlk_noHalt_pretty` | `lwTM` 不停机；`moveBlk` 的 pretty 入口形不停机（`∃ N`） |
| ② | `seq_run_nh` | 两段 `seq`：`run` + `NoHaltG` 一起给（`Sum.inl` 态永不 halt、`Sum.inr` 态查 `N.accept/reject`） |
| ② | `cntRefill3Seq_run` | `mulTape ▸ srTM ▸ moveBlk ▸ lwTM`，出口带子 = `c3Out` 逐字，状态 `inr(inr(inr 0))` |
| ③ | `prepRun_run` | `phaseTM ▸ skipTraceTM ▸ revTM`，出口 `⟨·, S.reverse ++ hz^N ++ L0, hs, hm :: T⟩` |

## 关键写法（下次照抄）

1. `NoHalt`（`NoHaltExtra`）只对 `TM ℕ ΓH` 写；本文件定义 `NoHaltG`（任意 `Q`，带
   `[DecidableEq Q]`——`TM.step` 需要它）。`NoHalt` 的值直接当 `NoHaltG` 用（同一定义）。
2. **实例搜索会爆**：`DecidableEq (RoundH.QT ⊕ (ℕ ⊕ RevCellsH.QH))` 在默认
   `synthInstance.maxSize = 32` 下搜不到（不是没实例，是搜索太大）。文件头加
   `set_option synthInstance.maxSize 4096` 即过。
3. `moveBlk_noHalt` 只给 `∃ N`（长度），**不能**推出「恰好 `moveBlkSteps` 步内不停机」
   （`N` 可以比 `moveBlkSteps` 更早/更晚落地，只有 `run N = exit` 是已知的）。所以
   `moveBlk_noHalt_pretty` 也交 `∃ N`，整条 `cntRefill3Seq_run` 的步数就是存在量词。
4. `TM.seq` 的交接是 `M.accept` 态**原地**换状态（`Dir.stay`），所以 `revTM`
   （`accept = none`）要接下一段时，得先跑那一步 `rev_halt_step`（`some(0,hz)` 读 `hm` → `none`）。
5. `walk_swap` 的左带结果是 `S.reverse ++ (L)` 的右结合形态：传 `L = hz^n ++ L0` 时，
   目标里必须写 `S.reverse ++ (hz^n ++ L0)`，写成 `S.reverse ++ hz^n ++ L0` 会因结合律不同而失败。
6. `skipTrace_noHalt` 的界是 `(hm :: trace.reverse).length`；直接用这个数当 `N`
   （`prepRunTM (hm :: trace.reverse).length`）可免掉 `skipTraceSteps` 的重写
   （两者相等见 `prepRun_steps`）。

## ③ 的缺口（下一棒必读）

`cntRefill3Seq`（②）的入口是 `⟨1, [], hw, …⟩`（左带空、头压 `hw`），而 `prepRun_run` 的出口是
`⟨·, S.reverse ++ hz^N ++ L0, hs, hm :: T⟩`（左带非空、头压 `hs`）。**两侧带子不连续**，
`TM.seq` 接不上。缺的两件：

1. 「`hs → c0` + 沿左带走到状态块/计数器位」的搬移段（P14 对账里的 (c) 段）；
2. 计数器落位：`cntRefill3` 把计数器放**右带**（`hw^N ++ hz :: …`），`cfgIn` 要放**左带**
   （`cntRev q m g ++ hctr :: …`），且格子数不同（`q*m+g` vs `g+1+q*(m+1)`）——
   `CntRefillH.stamp_countRun` / `cntRefill_count_matches` 是给这件事留的接口。
   另一条路（NOTES_P16_CNTREFILL3 §2.2）：停在 `moveBlk` 出口，把 `hw^N` 留在左带，
   形状已接近 `skipDyn` 的计数相（`hz` 墙 `skipMul` 也认），代价是整机步数不能照抄
   `cntSteps`。

## 给下游的接口（可直接用）

* `cntRefill3Seq_run q m g (1≤q) (1≤m) (1≤g) (T)`：`∃ t`，复合机 `cntSeqTM` 从 `c3In` 的带子跑到
  `c3Out` 的带子，状态 `inr(inr(inr 0))`。
* `prepRun_run trace L0 S T (hs ∉ S)`：`∃ t`，`prepRunTM (hm :: trace.reverse).length` 从
  `⟨inl stExit, L0, hm, trace.reverse ++ hs :: (S ++ hm :: T)⟩` 跑到
  `⟨inr(inr (some (0,hz))), S.reverse ++ (hz^N ++ L0), hs, hm :: T⟩`，同时给 `NoHaltG`。
