# NOTES_SESSION_20261202 · 单带模拟链收口（L5x → L6g）

> 只读盘点：`git log`（今日 60 个 commit，08:11–09:56）+ `grep` 签名 + `ls PvsNP/`。
> 未写 `.lean`、未 build、未 commit。名字均 grep 过；查不到的标「待核」。
> 总账：33 个新文件、13,333 行；外加 `InlineSimInstance.lean` 属改（非新增）。

## 1. 今天新增的模块（按提交顺序）

### 1a. 前置层（08:11–08:52，11 件）

| 文件 | 行 | 一句话作用 | 状态 | Fintype |
|---|---|---|---|---|
| `SpaceBoundedTM` | 405 | `SpaceBounded` + 帧推进不变式；`haltRejectTM : TM (Fin 2) (Fin 2)` | 部分有限 | `Fin 2` 有 |
| `SliceNTMLimit` | 159 | 给 `SliceNTM` 立界限：它只是「猜测 + 语义挂钩」的壳，不是判定机 | — | — |
| `TableLookup` | 288 | 纯函数层 `lookup` + `lookup_some_iff`/`lookup_none_iff`/`lookup_det` | — | — |
| `TableDeckIter` | 328 | 表段机迭代 `backIter`/`innerRun`（状态 5 → 11，消费三项） | 有限 | 未 derive |
| `SimStep` | 341 | 表驱动执行器纯函数层 `simStep`/`simRun` | — | — |
| `SimStepCorrect` | 403 | `simStep_encodes`（带 `Safe` 前提） | — | — |
| `SimStepExact` | 383 | `XTM`/`xstep`/`xrun`，零墙前提，只要求 `¬ halted` | — | — |
| `EnumTM` | 698 | 二进制进位机 `incTM`（`IncSt` 4 态） | 有限 4 | 未 derive |
| `SeqTM` | 480 | `seqTM` 顺序组合（状态 `Q₁ ⊕ Q₂`）+ `WF` | 有限（和型） | 和型有 |
| `TapeL5g` | 303 | 布局 v1 的 `encode`/`decode`（**已弃用**，见 §2） | — | — |
| `XCfgSize` | 366 | `XCfg.cells/size`：单步 ≤ +1、t 步 ≤ +t、永不缩 | — | — |

### 1b. 机器链（08:55–09:56，22 件）

| 文件 | 行 | 一句话作用 | 状态 | Fintype |
|---|---|---|---|---|
| `WriteTM` | 258 | `writeTM`：1 步写一格再交接 | 有限 3 | 未 derive |
| `FindHeadTM` | 344 | `findH`：右扫到 `markH`，带子逐字不动 | 有限 3 | 未 derive |
| `SeekTM` | 372 | `seekTM (P)` 参数化扫描，可实例化 `findH` | 有限 3 | 未 derive |
| `LayoutInv` | 313 | `WF l := (decode l).isSome` + `wf_encode` | — | — |
| `CmpStateTM` | 575 | `cmpSt`：与常量 `target` 逐格比（`FS.cmp` 带 `List`） | **无限** | 否 |
| `TableLayout` | 306 | 表 v1：一项一格 `TSym.e`（**读不了**，见 §2） | — | — |
| `MachineLayout` | 403 | `encodeUniv`：edge·表区·edge·配置区 整机布局 | — | — |
| `Unary` | 264 | 一元编码 `un`/`unT` + `cmpSt_accept_un` 桥 | — | — |
| `Code` | 272 | 定长二进制 `code`/`codeVal`（低位在前）+ `codeVal_code` | — | — |
| `TapeV2` | 576 | 布局 v2 `encodeV2` + 挪头核心 `shiftLeft_cells`/`shiftRight_cells` | — | — |
| `SpaceBudget` | 244 | `univTapeLen`/`budget`/`spaceBound` + `univTapeLen_encTM_le` | — | — |
| `WriteStateTM` | 1086 | `writeSt` 定宽状态区覆盖（`FS.go` 带 `List`） | **无限** | 否 |
| `OverwriteTM` | 245 | `overwriteTM` 覆盖（状态 `Option (List LSym)`） | **无限** | 否 |
| `StateBlock` | 486 | `stateBlock k n` 定长状态块 + `encodeSt_v3`/`decodeSt_v3` | — | — |
| `TableV3` | 372 | 表 v3：五字段各 k 位定长块（`encodeTable3`/`decodeTable3`） | — | — |
| `ShiftV2TM` | 696 | `shiftLTM`/`shiftRTM` 真 TM 挪头（V2 布局，6 态/台） | 有限 6 | 未 derive |
| `RewindTM` | 256 | `rewindTM`：左扫回 `start`（3 态） | 有限 3 | 未 derive |
| `OverwriteFin` | 306 | `owFin` 有限状态覆盖（L5y 的重做版） | 有限 `Fin (len+2)` | **有** |
| `ReadBlockTM` | 637 | 读块机，状态里存累加器 `q < 2^k` | 有限 `Fin (2^k+2)` | **有** |
| `PhaseDemo` | 406 | `shiftThenRewind` 相位串接实战（四条前提逐条核） | 有限（和型） | 和型有 |
| `WriteBlkTM` | 395 | 写块机：k 步覆盖 `stateBlock k n` | 有限 `Fin (k+2)` | **有** |
| `CmpBlkTM` | 367 | 块比对机：带子不动，只右移 | 有限 `Fin (k+2)` | **有** |

## 2. 表示决策（后面所有人都会踩）

- **布局 v1（`TapeL5g.encode`）→ 弃用**：`markL · left 近→远 · markH · data头 · markR · right · markS · st`。
  头右移要把全新近端插到 `markL` 后，整段 `left` 右移 ⇒ **挪头 Θ(n)**（`PLAN_UNIV.md` §4 已论证）。
  注意：**弃用的是它的 `encode/decode` 布局，不是整个文件** —— `LSym` 符号层仍被全部机器 import。
- **布局 v2（`TapeV2.encodeV2`）→ 采用**：`markL · 左带反序（远→近）· hd头 · right · markS · st`。
  挪头 = 旧格 `hd n→data n`、邻格 `data m→hd m` 两次同格改写，**O(1)**，见 `shiftLeft_cells`/`shiftRight_cells`。
- **表 v1（`TableLayout.encodeTable`）→ 机器读不了**：一项只吐一个 `TSym.e q a q' a' d`，
  五个 `ℕ` 是**载荷**不进带子；δ 一次只看一格 ⇒ 读不出也搬不动（`SPEC_MATCH.md` §1 两条理由）。
- **表 v3（`TableV3.encodeTable3`）→ 采用**：五字段各 `k` 位定长块，项宽 `5k+1`，
  全表 `|T|·(5k+1)+1`（`encodeTable3_length`）；`encodeTable3_k1` 记了与 v1 的 `2|T|` 之差。
- **状态区 v1 → v3**：单符号 `st n` → `stateBlock k n`（`k` 个 `st 0/1` 格，低位在前），
  位序 = `Code.code`（`stateBlock_eq_map_code`）；**k=1 时退化为 `[st n]`**（`stateBlock_k1`，需 `n<2`），两套表示一致。

## 3. 已知的正确性陷阱（逐条）

1. **`δ` 在当前格执行，读下一格要多一步** ⇒ 步数是 `d+2` 不是 `d+1`：`findH_run`/`seek_run`/`rewind_run` 全按此写；`PLAN_UNIV.md` §6 已记这张卡写错过一次。
2. **`Fin (k+2)` 的槽位要单独数**：`writeBlkTM`/`cmpBlkTM` 都是 `0..k-1` 计数、`k`=accept、`k+1`=reject，**accept 放 `k+1` 就没 reject 位**。累加器型（`readBlockTM`）需要 `2^k+2` 而不是 `k+2`。
3. **状态里塞 `List` = 控制无限**：`OverwriteTM.owTM : TM (Option (List LSym)) _`、`WriteStateTM.FS.go (t : List LSym) (hist : List ℕ)`、`CmpStateTM.FS.cmp (t : List LSym)` 都属此类，`Fintype Q` 拿不到 ⇒ **不能用于空间论证**；`OverwriteFin` 才是 L5y 的合法重做（`Fin (w.length+2)`）。
4. **固定 accept 态下「state = n 且 accept」不可能**：`readBlockTM` 因此拆成 `readBlock_val`（k 步状态=⟨n,_⟩）+ `readBlock_run`（k+1 步 accept），不能一条定理同时说两件事。
5. **`++` 左结合**：拼带子时别乱用 `append_assoc` 正常化（L6a 施工经验；库内无对应定理名，**待核**）。

## 4. 成本记录

| 段 | label | runtime（commit 跨度） | token |
|---|---|---|---|
| 1a | 前置层 11 件 | 08:11 → 08:52，41 min | 报告无记录，**待核** |
| 1b | 布局/表的静态层（TapeV2、Code、TableLayout、MachineLayout、SpaceBudget） | 09:00 → 09:20，20 min | **待核** |
| 1b | 机器件（WriteTM…CmpBlkTM） | 08:55 → 09:56，61 min | **待核** |

- 今天的两份报告（`DAILY_REPORT_20261202.md`、`MORNING_REPORT_20261202.md`）**都没有 token 数**；`memory/2026-12-02.md` 里唯一的 token 记录是 02:10 前 I118/I119 那批（累计约 4.5M），**不属于本轮**。
- **最贵三条**（按行数 × commit 数，非 token）：`WriteStateTM` 1086 行/6 commit（且最终被 `OverwriteFin` 取代，返工最贵）；`ReadBlockTM` 637 行/4 commit；`CmpStateTM` 575 行/4 commit（3 条是收口补丁）。

## 5. 还缺什么（对齐 `SPEC_MATCH.md` §4 与 `PLAN_UNIV.md` §3，按依赖顺序）

1. `matchEntTM (k)` —— 相位式匹配机；签名/不变量 I1–I4/步数 `≤ 2|T|·(5k+1)+4k+c₁` 已在 `SPEC_MATCH.md` 给全，**未落盘**（全仓 grep 零命中）。
2. `applyEntryTM` —— 写 `a'` 到头格、按 `d` 挪标记、`q'` 写回状态块。
3. `univStepTM` —— `seek → match → apply` 整段流水线。
4. `univTM` —— 迭代外壳 + 终态判定。
5. **空间账重推**：`univTapeLen_explicit = 2|T|+cells+7` 依赖「一项一格」；v3 一成立，`budget`/`spaceBound` 常数全要按 `|T|·(5k+1)` 重推。
6. `decodeTable3` 的 `k` 前提桥：从 `encTM` 的 `[Fintype Q][Fintype Γ]` 解出 `∀ e ∈ T, field < 2^k`（不免费）。
7. **Fintype 实例**：`St`/`FS`/`WQ`/`SS`/`IncSt` 等 inductive 一律只 derive `DecidableEq, Repr`，做时间/空间界前要补。
8. `tblTM_spec` 本体（`CARD_L2_机器链收口.md` 记的缺口，`InlineSimInstance` 里仍只有脚手架）。

## 6. 明天开工建议（3 条）

1. **先落 `matchEntTM`**：它是整条链唯一卡死的机器，`SPEC_MATCH.md` 的签名与不变量可直接照抄，别重新设计。
2. **同一天把 Fintype + 空间常数账补上**：否则整机做完接不进 `SpaceBudget`，等于白做一遍。
3. **新机器一律 `Fin` 状态 + `stateBlock`**：今天的 1086 行 `WriteStateTM` 只因状态带 `List` 就整份作废，`OverwriteFin` 306 行才是正解。
