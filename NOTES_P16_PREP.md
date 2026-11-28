# P16（第三棒）交接：`moveBlk_run` 收尾 ✅ + `cntRefill2` 定案 + prep 链侦察

> 🔴 **2026-11-28 更正（第二棒）**：下面 ② 的结论「`N = q*m+g` 直接写进 `start`、
> 乘法不必上带」**作废**。`q`（状态数）、`m`（带数）、`g`（头位置）是从查询串里
> 解出来的（`CodeOracleRoute.lean:99` / `codeQuery`），随输入变化 ⇒ 不能当状态参数，
> 一致性是硬要求。`stampTM (q*m+g+1)` 不许用；乘法必须上带（`mulTape` 那条路要
> 走完）。最新进展见 `NOTES_P16_CNTREFILL3.md`（`lwTM` + `addG_run` + `cntRefill3_run`）。
> 仍然可用的：`stamp_countRun` / `cntRefill_count_matches`（「冲压块可替换 `cntRev`」
> 的接口引理）。

起点 `bdb1097` → 终点 commit 见 git log。`lake build PvsNP.MoveBlkH` ✅ 零 sorry。

## ① `moveBlk_run` 已完成（`PvsNP/MoveBlkH.lean`，绿）

```
moveBlk_run (p q m g) (1≤p) (1≤q) (1≤m) (1≤g) (L0 T) :
  moveBlk.run (p + 2q + 2m + 3g + 7)
    ⟨1, L0, hw, hw^(p-1) hx hw^q ho hw^m ho hw^g ho T⟩
  = ⟨0, hw^(p+g) ++ L0, hz, hz^(q+m+2) ho T⟩
```
外加 `moveBlk_run_pretty`（入口写成自然块形 `hw^(p-1) | hx | hw^q ho …`，q/m/g 用
`replicate k` 而不是 `hw :: replicate (k-1)`）。`#print axioms`：`propext, Quot.sound`。

### 三条书写形状经验（下次照抄，别再踩）

1. **单步段必须先进 `run 1`**：`step_R / step_L / step_S / step_R_hz` 都是 `moveBlk.step`
   的等式，`rw [TM.run_add, moveBlk_run_one, step_R …]`。
   顺序有讲究：若剩余步数是 `k + 1`，`rw [TM.run_add, moveBlk_run_one]` 会把
   **外层** `run 1` 改成 `step`（错位）；正确是 `rw [TM.run_add, <多步件>, moveBlk_run_one]`
   或把 `moveBlk_run_one` 放在多步件之后。
2. **`replicate (k+1) x` 不能直接被 `a :: L` 模式匹配**（`rw` 按 head 常量选键，
   `List.append` vs `List.cons` 不同键）⇒ 先 `rw [List.replicate_succ, List.cons_append]`
   （后者必须跟，否则得 `(x :: replicate …) ++ rest` 仍不是 `x :: (…)`）。
3. **`eraseMix` 只有右结合三段形才好用** ⇒ 新增 `eraseMix3`（`A ++ (ho :: (B ++ (hx :: L)))`）
   由 `eraseMix` 加 `simpa [List.append_assoc, List.cons_append]` 导出；
   步数从 `(replicate ..).length` 归一到算式要 `simpa [List.length_replicate]`。
   两块 `hz` 换序用新增的 `rep_hz_comm`（`replicate_shift` + `Nat.add_comm`）。

### 与旧账的差异（重要）

分段是 **15 段**，不是 14：`hs` 擦到最后一格后还要一步 `dst_ho`（把 m 块前的 `ho`
擦掉）才落进 `eraseMix` 的入口形状 `⟨s, Z, a, R⟩`（`a` 必须是被擦的格子，不能是分隔符）。
总步数仍恰好 `p+2q+2m+3g+7`（`decide` 实例 `moveBlk_demo_2113` 早已核过 22 步）。

## ② `cntRefill2` 定案：**不要 `mulTape` + `moveBlk`，直接用 `cntRefillH`**

`grep` 坐实三条契约：

| 件 | 契约 |
|---|---|
| `cntRefillH q m g = stampTM (q*m+g+1)` | 入口 `⟨N, [], a₀, T⟩`：**左带必须空、读头在带子最左格**；每步「写 `hw`、左移」⇒ 会逐格吃掉左带 |
| `stamp_run N hN a₀ T` | 对**任意右带 `T`** 成立 ⇒ 出口 `hw^N ++ T` |
| `cntRefill_count_matches` | `skipMulTM` 计数相只认 `hw` 格数 `= q*m+g`，且入口是 `hw^N ++ (hm :: L0)`（`hctr = hm`，`SkipDynTM.lean:67`） |
| `mulOnTape_run` | 出口 `⟨0, [], hz, hw^(q*m) ++ (hw^q ho hw^m ho hw^g ++ rest)⟩`：乘积块与 q 块**连成一片**（都 `hw`，无分隔符） |

**结论**：`q,m,g` 是定理参数（证明期常量）⇒ `q*m+g` 可以**直接写进 `start`**，
乘法根本不必上带（这正是 P11 的设计：`N` 只进 `start`）。所以：

* `cntRefill2 := cntRefillH q m g`，`cntRefill2_run` / `cntRefill2_space` **已存在**
  （`cntRefill_run` / `cntRefill_space`，`CntRefillH.lean:216/264`）——**不需要新机器**。
* `mulTape` + `moveBlk` 路线**不可行也不必要**：mulTape 出口的乘积块与 q 块同符号连片，
  没有可下拆的边界；`stampTM` 又要求左带空、头在最左格，擦格不删格 ⇒ 无论怎么擦都会在
  计数器块左边留下 `hz^(q*m+1)` 前缀，破坏「`hw^N` 紧跟 `hm`」的计数入口。

**唯一遗留的真活（`dropBlocksTM` 型，约 moveBlk 规模）**：`cntRefill_run` 的出口保留了
`hw^q ho hw^m ho hw^g`（合法且必要——原件是下回合要用的），但 `skipMul` 计数入口要求
`hw^N ++ hm :: …`。所以还缺一段「把三个原件块（或 `hw^q ho hw^m ho` 两块）擦成**一个
`hm`**」，入口 `⟨?, L, hw, hw^(q-1) ho hw^m ho hw^g rest⟩`、出口 `hm :: rest`。
它的形状与 `moveBlk_run` 的擦除相完全同构（mark → eraseHS/eraseMix → 写单个 `hm`），
直接抄本文件的 15 段链，把「写 `hw` 的 `writeHW`」换成「写一格 `hm`」。
⚠️ 若下回合布局允许 `hz` 当分隔符（`skipMul` 的 `z` 位白擦成 `hx`，见 NOTES_P11_PLAN），
这段也可省——**开工前先确认 `skipMul` 入口到底要 `hm` 还是任意非 `hw`**。

## ③ prep 链前三段（`phaseTM → skipTraceTM → revTM`）侦察结论

三段的状态类型**互不相同**，`seq` 会逐层加 `Sum`（`SeqTM.lean:55`
`seq : TM Q1 Γ → TM Q2 Γ → TM (Q1 ⊕ Q2) Γ`）：

| 段 | 机器 | 状态类型 | 关键引理 |
|---|---|---|---|
| ① rename | `RoundH.phaseTM` | `QT`（`((ℕ⊕ℕ)⊕ℕ)⊕(ℕ⊕(ApplyTM.St⊕SetStateTM.St))`） | `phaseTM_run`：`run 1 ⟨stExit,L,g,R⟩ = ⟨stEntry,L,g,R⟩`（带子逐字不动，`accept = stEntry`） |
| ② 跳弃置区 | `CarrierH.skipTraceTM N` | `ℕ`（`start = N`） | `skipTrace_run` / `skipTrace_noHalt` / `skipTrace_space` |
| ③ 格串搬左 | `RevCellsH.revTM` | `QH = Option (ℕ × ΓH)` | `walk_swap`：`run (4*|S|) ⟨some (0,hz), L, hs, S ++ hm::T⟩ = ⟨some (0,hz), S.reverse ++ L, hs, hm :: T⟩`；`walk_swap_noHalt` §7 |

串接要点（与 `PrepClose.stepHTM_noHalt` 同一套手法）：
* 组合体状态是 `((QT ⊕ ℕ) ⊕ QH)`；每层 `seq` 要 `blank` 一致（三者都 `blank = hz`，可 `rfl`）
  和「前段在自己的步数内不停机」（① 需要新证 `1` 步内不停机：`stExit ≠ accept/reject`，
  一行 `by decide`；② 现成 `skipTrace_noHalt`）。
* 入口/出口的**状态注入**要显式写（`⟨Sum.inl stExit, …⟩`、`⟨Sum.inr N, …⟩`、
  `⟨Sum.inr (some (0,hz)), …⟩`），形状照 `PrepClose` 里 `hE1eta/hE2seta` 那种
  `⟨state, c.left, c.head, c.right⟩` eta 展开——这是纯书写量，不是数学。
* 三段之间还差一处：`skipTraceTM` 的出口格与 `revTM` 的入口要求
  `head = hs` 且右带 `S ++ hm :: T`（`S` = 格区、`hm` = 端标记）——**下一个卡点就在这**，
  先 `#check` 两边出口/入口，再决定要不要一段「落位」小段。

## ⚠️ 命名坑

`prepTM` **已被占**：`PvsNP/PrepTM.lean:27` 的 `prepTM : TM (Fin 4) Γ₅`（老链 Chain2 在用）。
新回合链请另起名（建议 `roundPrepTM` / `interp2PrepTM`），别覆盖。

## 状态

* `lake build PvsNP.MoveBlkH` ✅（3302 jobs；零 sorry；`PvsNP.lean` 无需改，已挂）
* 未做：`dropBlocksTM`（②的唯一真活）、`moveBlk_space` 的 `totalLen` 细界（现为通用 `+T`）、
  ③ 的四机器串接。
