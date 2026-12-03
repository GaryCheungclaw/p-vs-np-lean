# DIGITS.md — 全库数字的单一事实来源

> 立表原因（2026-12-03 夜，连续三次数字串台）：A46 的 `2 ≠ 1` 被记成 `3 ≠ 2`；A46/L15ak 的 "EXIT=0" 是管道吃退出码的假绿；P6 发现 417/424 方向说反。**从今以后卡、论文、报告只准引用本表的数**，引不到本表就先补表。

## 口径（三者可信度不同，不许混用）

| 标记 | 含义 | 可信度 |
|---|---|---|
| **定理结论** | `PvsNP/*.lean` 里有 `theorem`，`decide`/`norm_num`/`omega` 收口 | 最高（机检） |
| **#eval 实测** | 只有 `#eval` 或注释里的跑数，无定理 | 中（可复跑，但没进证明） |
| **卡面文字** | 卡片/表头/commit message 里的数，无 Lean 出处 | 最低（本表只作记录，不作依据） |

- `commit` 栏口径：**最后改动该文件的 commit**（`git log -1 --format=%h -- <file>`）；行号以当前工作区为准，文件改动后需复核。
- 本表**只核对出处，不复跑编译**；不声称任何文件的 `lake build` / `lake env lean` 状态（今晚的假绿就是这么来的）。
- 本表不涉及 P 与 NP 两个类是否相等的任何断言；本库形式化的内容按 `PAPER_OUTLINE.md` §9 的措辞写。

## 一、数字总账

| 数字 | 含义 | 机检定理 / 位置 | commit | 谁在用（论文/卡） | 备注（松紧/口径） |
|---|---|---|---|---|---|
| 15 ≠ 16 | 4 位块最大写 15，写不下 16 | 定理结论 `SavitchBlockCapacity.fifteen_ne_sixteen`（:142）；同款 `BlockWidthBound.fifteen_ne_sixteen`（:138） | b5399c7 / 544cfe0 | 卡 A45/A46；论文未直接引 | 数字本身是平凡算术，语义在 `block_not_holds_sixteen`（16 不 < 2^4） |
| 31 | 5 位块天花板 2^5−1 | 定理结论 `CapstoneW5.ceilings`（:218，`2^4−1=15 ∧ 2^5−1=31`）；`BlockCeiling.cap_five`（:445） | 2a2a0b3 / f5fbf56 | 卡 A45/L15ab | 与 `BlockCeiling.caps_pairwise`（:449，15≠31≠63）配套；纯 `norm_num` |
| 2^w − 1 | 前缀账端点圈索引（`k = 2^w−1` 是"顶"） | 定理结论 `StepLedgerGap.prefixCost_penultimate_step`（:249）；`BlockWidthBound.counts_iff_le_max`（:39，`k < 2^w ↔ k ≤ 2^w−1`） | fe8dd9c / 544cfe0 | 论文 v2 §5；卡 A50 | 参数式，非具体数；`SavitchIncrW.incScan_allOnes`（:64）是全 1 扫描停点 |
| 110 ≠ 116 | 扫描入口段两个状态码不同 | 定理结论 `SavitchScanEntrySeam.z116_ne_110`（:192，**定理写作 116 ≠ 110**） | 932056a | 卡 L11v / L13z | 方向以定理为准（116≠110），卡面写 110≠116 是同一命题换序 |
| 84 ≠ 127 | 主表落点状态码 84 ≠ 圈起点 127 | 定理结论 `MainTableW5.eighty_four_ne_127`（:178）；配套 `:186`（32≠116 ∧ 84≠116） | 56df772 | 卡 L15ag | `85/86` 同串 `116→110→…→84`，84 是落点不是起点 |
| 424 ≠ 417 | 天真全圈和 424 vs 实测交账 417，差 7 | 定理结论 `StepLedgerGap.naive_ne_actual`（:215）、`gap_is_seven`（:218）、`ledger_424`（:208，`417+6+1`）；`CapstoneW5.edge_gap`（:178） | fe8dd9c | 论文 v2 §5（:125）与附录（:217–219）；paper_v1 :96 + 勘误 :213（P8 已改对） | 424 = 公式累加（`prefixCost 5 31`），417 = 实测（`404+13`）；**417 比 424 小 7，417 不是上界** |
| 10 / 19 | `extraPerRound w k = w+1+k`：w=4,k=5→10；w=5,k=13→19 | 定理结论 `SavitchEdgeClose.extraPerRound_form`（:475）、`extra_vals`（:482） | 707f487 | 卡 A47 | 两者不等见 `DagCompile.ten_ne_nineteen`（:551）；口径=每圈额外步数 |
| 1 ≠ 11/13 | 新边 1 个真 δ 步 vs 走格边 `2W+3`（w4→11、w5→13） | 定理结论 `SavitchBackPopTst.phases_ne_walk`（:260）、`cmp_table`（:272，`(1,1,11,13)`）、`walk_steps_w4`（:250） | 0e94e24 | 卡 A51 | `steps_lt_walk`（:266）给任意 n 的严格不等式 |
| +1 ≠ 0 | 落点口右带多一格（诚实登记的代价） | 定理结论 `SavitchBackPopTst.right_len_shift`（:280）、`enc10_popTst_ne_enc9`（:284）、`shifted_scratch_nonempty`（:292） | 0e94e24 | 卡 A51 | 口径=带长差，不是读数差；意味着 `enc10` 与 `enc9` 非逐字相等 |
| 212 | 每层门数 = 2×106 | 定理结论 `SavitchDag.savLayer_length`（:92）、`savitchAsDag_size`（:98，`= 212·w`） | 8860719 | 论文 v2 §5（:145）、附录（:222）；卡 A45 | 常数 `C = 212 = 2·106`；`twoOneTwo_ne_oneTwoSix`（:477） |
| 848 ≠ 424 | w=4 的 DAG 门数 848 ≠ 106·4 | 定理结论 `SavitchDag.size_four_ne`（:480）、`size_four`（:482） | 8860719 | 论文 v2 §5/附录；卡 A45 | 848 = 212·4；424 = 106·4（"每层一个块"的错算法） |
| 318 | 平方规模界系数：`dagCost ≤ 318·t²` | 定理结论 `DagEndToEnd.dag_poly_size`（:52）；`threeOneEight_ne_oneTwoSix`（:156） | 24c5b03 | 卡 A43；论文 §5 口径 | **松界**：由 `2t+1 ≤ 3t` 放大而来，仅 t=1 取等（见 1060≠1272 行） |
| 270 + 48 + 0 = 318 | A50 拆账 `C_main + C_wire + C_entry` | 定理结论 `DagCostLedger.const_sum`（:117）、`const_sum_from_block`（:120，`3·16+3·90`）、`const_sum_columns`（:123，`212+106+0`） | 5234029 | 卡 A50 | 与 A43 的 318 **同值不同源**（此处是按门型拆的常数，不是同一个证明对象） |
| 1060 ≠ 1272 | t=2 实际门数 1060 vs 界 `318·2²` | 定理结论 `DagCostLedger.cost_two_ne_bound`（:167）、`diffs_values`（:172）；`#eval` 实测注释 `DagEndToEnd:140` | 5234029 | 卡 A43/A50 | 差 212 = `106·2·1`；**证明 318 只在 t=1 取等**（`cost_one`，:163） |
| 106·t·(t−1) | 余量闭式（`318t² − 106t(2t+1)`，t ≥ 1） | 定理结论 `DagEndToEnd.poly_size_slack`（:62）；同式 `DagCostLedger`（:153） | 24c5b03 / 5234029 | 论文 §5 | 余量 `0 / 212 / 636 / 1272`（`diffs_values`、`diffs_strict_mono`，:180）严格递增 |
| 11 ≠ 10 | `offW 11 1023 = 11 > 10`：`ReadsWithin` 一般形式假 | 定理结论 `ReadsWithinTheorem.counter_value`（:162）、`counter_not_within`（:183） | d884508（⚠️ 见 C4：`2f39fbb` 已删该文件） | paper_v1 §7 与附录（:136、:190）；卡 L15ak | **出处不在 HEAD**（工作区副本 untracked）；只覆盖"加一/回扫"一圈，不含 35 步写回圈 |
| widthMax 10 = 10 | 阈值紧：`w=10,k=511` 恰好取到 10 | 定理结论 `ReadsWithinTheorem.threshold_tight`（:252）、`within_ten_of_w_le_ten`（:198） | d884508（⚠️ 同 C4） | paper_v1 §7；卡 L15ak | 与 `widthMax` 表（:249，`[0,0,2,…,10]`）配套；w≤10 是穷举 `decide`，非结构归纳 |
| 2 ≠ 1 | 带长非不变量：跑前总格数 1、跑后 2 | 定理结论 `SavitchCellStep.tape_before`（:482，`= 1`）、`tape_grows`（:475，`= 2`）、`tape_len_not_invariant`（:488） | f4530a4（原 0afa5c6；`2f39fbb` 曾删、A52 补回） | 卡 A46/A48；P6 稿 | **文件头 :12 仍写 `3 ≠ 2` → 见 C2**；以定理 `2 ≠ 1` 为准 |
| 34 ≠ 12 | Q24 34 步 vs Q18 12 步（k=13，差 22） | 定理结论 `TwoLinesBridge.steps_13`（:169）、`steps_ne_13`（:173）、`step_gap`（:166，差恒 22） | 1d66d54 | 论文 v2 §4（:133）、附录（:216，另引 `BandAnyWidth.run34_C0`:517）；卡 A49/L15aj | 34 = 12 + 22；总差是 `21 + 22k`（一次性 21 另计，`Q24Extra22:101`） |
| 128 ≠ 2000 | 单圈第 1 步状态码：Q18=128，Q24=2000 | 定理结论 `TwoLinesBridge.state_codes_first_step_vals`（:150）、`state_codes_differ_first_step`（:157） | 1d66d54 | 卡 A49 | 2000 = `q23Code` 写回相基址；同型不同机（Q18 vs Q24） |
| some 14 | `k=13` 时块读回 `some (k+1) = some 14` | 定理结论 `Round15Stuck:108`（`blk24 … = some 14`）、`SavitchK14:101` | 3a0dcb9 / e7c2063 | 卡 L15r/K14；论文 §4 | `some` 层面相等（值 14），不是 `14 = 14` 的裸数相等 |
| 96 ≠ 53 | 论文定理计数：按 §9 表格逐行重数 96 已证 vs 旧表头 53 | 卡面文字 `PAPER_OUTLINE.md:588`（96/50/2/1 = 149 行） | 1dd06fe | paper_v1 §7.6（:144）、paper_v2 §7.6（:168） | 不是定理：表格行数计数；`HEADLINES.md` 另一口径 41 文件/427 行，不可比 |
| 21 ≠ 3 | 审计"数字核 21 个（13 主 + 8 补），错 2、无出处 1" | 卡面文字 `AUDIT_paper_v1.md:131` | 6b3f079 | 卡 P5/P6 | 3 = 错 2 + 无出处 1，**不是"稿子 limitation 条数"**；卡面 gloss 与审计原文不符 → 见 C5 |
| 421 ≠ 160 | `\|Q24\|` vs `\|Q18\|` | 🔴 **无定理**：仅 `Q24VsQ18.lean:39` 文件头注释 | （随文件，见 `git log -1 -- Q24VsQ18.lean`） | paper_v1 §4、§7.4；v2 已改引 `codes_disjoint`（3000 vs <160） | 见 C6：稿子曾把它写成已核事实；`grep` 全库无 `Fintype.card Q24 = 421` |

## 二、矛盾与口径冲突（显式列出，不和稀泥）

**C1（不是矛盾，是松界）`318·t²` vs 实测 `106t(2t+1)`。** t=2 时界 `1272`、实测 `1060`，差 `212 = 106·t·(t−1)`；只有 t=1 取等（`DagCostLedger.cost_one`）。因此 318 是"够用但松"的常数，任何"紧界"措辞都不许用。

**C2（真矛盾）A46 带长差：`3 ≠ 2` vs `2 ≠ 1`。** 机检定理是 `tape_before = 1`、`tape_grows = 2`、`tape_len_not_invariant : 2 ≠ 1`；但同一文件头 `SavitchCellStep.lean:12`、commit `0afa5c6` message、`CARD_P6_fixByAudit.md:11/:18` 都写 `3 ≠ 2`。**以定理为准 = `2 ≠ 1`**；`3 ≠ 2` 是上一版构型的残留（`SavitchBridgeK0Uncond:115` 另有 `3 ≠ 2`，那是符号差 `symOf z1 ≠ symOf z0`，与带长无关，别混）。

**C3（旧错已修，留档待查）417/424 方向。** `AUDIT_paper_v1.md:39`（致命第 5 条）记录旧稿把 417 叫 "refined upper bound"、说实际跑比它"长 7 步"。当前 `paper_v1.md:96` 已写成正确方向（417 实测、424 公式多算 7），且 `paper_v1.md:213` 留了勘误条目（P8 `f740524` 改的）；`paper_v2.md:125` 同样正确。**现在库里没有"417 方向写反"的正文**，错的是历史版本；但 paper_v1 仍带着两处真问题：`421 ≠ 160` 无定理（C6）、引用已被删除的 `ReadsWithinTheorem`（C4）。

**C4（出处悬空）`11 ≠ 10` / `widthMax` 的文件不在 HEAD。** `ReadsWithinTheorem.lean` 在 `2f39fbb` 被整文件删除（`decide` 合成失败，1 处），之后**没有**再入库；当前 `PvsNP/ReadsWithinTheorem.lean` 是工作区 untracked 副本（`git cat-file -e HEAD:…` → MISSING）。后果：clean clone 里这条"机检定理"查不到，paper_v1 的两行引用（:136、:190）在任何干净检出上都是悬空引用。要么修好重新入库，要么把这条降级为"仅工作区实测"。

**C5（释义不符）`21 ≠ 3`。** 审计原文是"数字核 21 个（13 主 + 8 补），错 2、无出处 1"（`AUDIT_paper_v1.md:131`），即 21 个被核的数里 3 个有问题；卡面 gloss 写成"审计问题数 vs 稿子 limitation 数"，与原文不符。以审计原文为准。

**C6（假"已核"）`421 ≠ 160` 无定理。** 只在 `Q24VsQ18.lean:39` 注释里出现，全库无对应 `theorem`/`Fintype.card` 结论；P5 审计列为重要第 6 条。v2 改用 `codes_disjoint`（3000 vs `< 160`）是对的，421 不许再当已核数字引用。

## 三、查不到出处的数（未收录进表）

- `2^w − 3`：全库（`PvsNP/*.lean` 与根目录 `*.md`）无此式；实际定理用的是 `2^w − 2`（`ParamBlockMachine.one_lap_w:93`、`StepLedgerGap.lapCostW_penultimate:233`）。P7 卡把它列进 Savitch 线，但**没有出处，故不写入总账**；若确实需要 `2^w−3`，先补定理再补表。

---
_本文件由 P7 卡建立：只新增本文件，未改任何 `.lean`、未改 `paper_v1.md` / `paper_v2.md` / `PAPER_OUTLINE.md`。_
