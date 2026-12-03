# BITORDER_DECISION · 全局位序定案

> L7a 产出。判据：下列引文均 `grep -nE` / `sed -n` 实测存在（文件:行号），未写 `.lean`、未 build、未 commit。
> 2026-12-02。**此后所有卡以 §4 为准；§0 是结论。**

## 0. 定案

**全局统一「低位在前」（LSB-first，`b₀ = n % 2` 在最左）。**
唯一保留的高位在前物是 `StateBlockR.stateBlockR`，它只作「反序视图」，**不得**当带上格串。

## 1. 定低位在前 · 三条理由

**① 上游与输入层已经是低位在前，而且它就是「问题怎么编码」本身。**
`Code.code`（`PvsNP/Code.lean:60`，头注 `:12,:20`）、`StateBlock.stateBlock`（`PvsNP/StateBlock.lean:53`）、
`TapeV3.blk` / `TapeV3.cell`（`PvsNP/TapeV3.lean:80,116`，头注 `:21,:65`）三者逐位同形。
改高位在前，第一步就得改 `Code.code` —— 那不是重证，是改输入编码的定义。这一层压着 **342** 条定理（§3）。

**② 下一步施工方向（V3）整条都是低位在前。**
`DESIGN_STEP_TM.md` 的 9 台机全部落在 V3；V3 现有的 188 条定理
（TapeV3 44 / ReadHeadV3TM 56 / WriteHeadV3TM 32 / BitsRoundTrip 8 / AlphabetEmbed 17 / EntryWidth 15 / TapeV3Sound 16）
全按低位在前证成（`ReadHeadV3TM.lean:17`、`WriteHeadV3TM.lean:12`）。选高位在前＝把要盖楼的地翻掉。

**③「低位在前必须多相位 / 2^k+3 态」是设计选择，不是定理。**
`ReadStateTM.lean:32-34` 断言低位在前要么读出位反转、要么状态变 `2^k+3`；但
`ReadBlockTM`（`ReadBlockTM.lean:14`，`readBlock_run` 在 `:422`）已用 `Q = Fin(2^k+2)` 从块**末格向左**走
Horner，把低位在前块读对；`WriteBlkTM`（`WriteBlkTM.lean:12`）也已是低位在前写。
⇒ 低位在前在块读写上都有现成样板，**零新状态**。

## 2. 定了之后，谁要改

| 文件 | 名字 | 动作 |
|---|---|---|
| `ReadStateTM.lean` | `readStateTM`/`initCfg`/`readState_run`/`_find`/`_tape_eq`/`_reject_*`（**36 定理**） | **改定义 + 重证**：改「左走读」（抄 `ReadBlockTM` 路线，`Q=Fin(2^k+2)` 不变）；或整台退役、由 F2 `readKeyTM` 接（`DESIGN_STEP_TM.md:78` 本就要新写） |
| `StateBlockR.lean` | `stateBlockR` 等 8 定理 | **不用动**：降级为反序视图，只许出现在证明里 |
| `WriteStateTM2.lean`/`WriteStateRun.lean`/`WriteStateFull.lean` | 17+6+5 定理 | **不用动，冻结**：V2 高位写机，不进链（V3 用 `WriteBlkTM`；F4b 用新 `writeStateV3TM`，`DESIGN_STEP_TM.md:81`） |
| `ReadHeadV3TM.lean` | 56 定理 | **不用动**：L6u（`4ae3606`）已是低位在前＋左走，本来就合规 —— 卡面「两台读机都要改」不成立，**只有 `ReadStateTM` 一台** |
| `Code`/`StateBlock`/`TapeV3`/`TableV3`/`BitsRoundTrip`/`ReadBlockTM`/`WriteBlkTM`/`CmpBlkTM`/`MatchKeyTM`/`WriteHeadV3TM`/`AlphabetEmbed`/`EntryWidth`/`TapeV3Sound`/`SkipEntryTM` | — | **不用动** |

**要改的台数：1 台（`readStateTM`）；若直接冻结改由新 F2 机接，则 0 台。**

## 3. 代价对比

| 方案 | 要改的范围 | 要重证定理 | 文件数 |
|---|---|---|---|
| **留低位在前** | `readStateTM` 的读向 | **36** | 1 |
| 改高位在前 | 从 `Code.code` 起（含输入编码定义） | **342** | 15 |

比例 ≈ **1 : 9.5**；且高位在前那条还要动 `Code.code` 的语义，不只是证明成本。

实测计数（`grep -cE '^ *theorem '`，2026-12-02）：
- 低位在前侧 **342** = Code 14 + StateBlock 25 + TapeV3 44 + BitsRoundTrip 8 + TableV3 19 + ReadBlockTM 26
  + WriteBlkTM 21 + CmpBlkTM 20 + MatchKeyTM 16 + ReadHeadV3TM 56 + WriteHeadV3TM 32 + AlphabetEmbed 17
  + EntryWidth 15 + TapeV3Sound 16 + SkipEntryTM 13
- 高位在前侧 **72** = ReadStateTM 36 + StateBlockR 8 + WriteStateTM2 17 + WriteStateRun 6 + WriteStateFull 5

## 4. 防错约定（后续所有卡强制）

1. 每台新机的文件头第一段必须写一行 **「位序：低位在前（`b₀ = n % 2` 在最左）」** 或「高位在前」；缺这行卡不算完成。
2. 每个读/写位的相位必须配 `decide` 小测钉**非回文值**：`k = 2, n = 1`（低位在前 `[1,0]`，高位在前 `[0,1]`）。
   `n = 0` 或 `3` 会骗过你（`3` 的两位都是 1）。
3. 跨位序读取必须在定理陈述里**显式出现 `reverse`** 并在注释里写理由；禁止隐式默认。
4. `StateBlockR.stateBlockR` 只作视图；`TapeV3.cell` 的格串只能是 `stateBlock` 序（`TapeV3.lean:65,79`）。
5. 表条目宽/块宽的账只许引用 `stateBlock_length`（`StateBlock.lean:89`）与 `cell_length`（`TapeV3.lean:120`），
   不许重推位串长度——位序一混，长度式先崩。
