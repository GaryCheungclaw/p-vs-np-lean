# 第二步剩余真缺口普查（2026-12-02，只查不证）

HEAD `c62c77e`（本表初稿写于 `0b3cc11`，其后 `c51c658` 与 Savitch 机器化继续推进）。以下每条都给文件:行号或定理名；未核实的会明说。

| 缺口 | 现状 | 缺的零件 | 依赖文件:行 | 优先级 |
|---|---|---|---|---|
| ① Savitch 机器版 | 图论核心、函数版、NTM 语法、证书猜测机都已机检；傍晚又补上计数器、显式栈、空间桥、真控制 δ | 仅剩 5 条单带一步做不到的控制边（`SavitchRealControl.lean:29-46`） | `SavitchCore.lean:237,314,376`；`SavitchLift.lean:76,267`；`NondetTM.lean:64`；`SliceNTM.lean:68,324`；`SavitchStack.lean:46`；`SavitchStackTM.lean:134`；`SavitchSpaceBridge.lean:130`；`SavitchRealControl.lean:71,205,271` | P0 |
| ② 自然证明 λ | L7dl（`0b3cc11`）与 L7do 混合口径（`c51c658`）都停在 `λ > 1-ε`，阈值逐字同形未降 | 无 Lean 缺口；已确认是负结果，不是待补引理 | `UsefulnessWeak.lean:62,116,128,170`；`AdvantageMix.lean:53,155`（`c51c658`）；`PRFLayer.lean:104` | P3 停 |
| ③ 代数化 | 条件式已证，且与「存在正位宽代数坍缩世界」等价 | 造出那个世界；查询下界另需新数学 | `SecondStepLedger.lean:149`；`AlgBarrierConditional.lean:251`；`ALGEBRAIZATION.md:49` | P1，但非工程 |
| ④ `PSPACE ⊆ OracleP codeOracle2` | 无条件已证，`d=0,1,2,≥3` 四类穷尽 | 无 | `CollapseExactD0Final.lean:388`；`CollapseExactBigDSmall.lean:760,775`；`CodeOracleRoute.lean:99` | 已闭 |

## ① Savitch 机器版到底差哪一步

已有，不要再做：

· 图论核心：`SavitchCore.lean:237 reachable_iff_doubling`，`:314` 的 `log₂ n+1` 版，`:350/:359` 的 `log²` 界，`:369 stack_bits_le`，`:376 savitch_graph_space`。
· 决策函数与位账：`SavitchLift.lean:76 reachDecide`，`:89` 正确性，`:206` 外层 `∃`，`:243` 常数 5。
· 非确定语法与真机：`NondetTM.lean:64 NTM`，`:249 cfgAdj`；`SliceNTM.lean:68 guessTM`，`:324 guessTM_accepts_iff`，`:505 sliceSpaceBudget`。

真正缺的五件（2026-12-02 傍晚按 `c62c77e` 复核）：

1. `SavitchLift.lean:267 SavitchLiftMachineOpen` 仍是 `def`，没有定理。显式栈的零件已单独落地（`SavitchStackTM.lean:134/159/200`，`24cfdbd`：帧布局、push/pop 互逆、`downRun` 带面轨迹），但还没和 `SavitchLiftMachineOpen` 接上。
2. 单带 `TM` 没有「调用子机」字段。忠实嵌入的验证相被机检否掉：`CertSearchAssemble.lean:221 no_clean_tape_for_verify`；而且嵌入后的验证相判的是大机输入 `x`，不是候选（同文件 §1.4）。所以「枚举证书再跑验证机」这条捷径不成立，只能手写解释器。
3. ~~空间账桥~~ **已补**：`SavitchSpaceBridge.lean:67 spaceOfStack`、`:73 spaceOfStack_eq`（逐字等于 `Cfg.space`）、`:130 savitch_space_bound`（`ebea94b`）。`OpenGaps.lean:69` 的 `def` 仍未改，但两侧已有逐字对齐定理。
4. ~~计数器~~ **已补**：`SavitchStack.lean:46 structure Counter`、`:256 depthLoop_at_log_depth`（`24deea8`）。`cfgAdj` 仍未编译成 TM（`NondetTM.lean:249` 仍是 `def`）。
5. `SliceNTM.lean:360 RunOracleUnderTM` 是谓词，`:367 link` 是结构字段，不是定理；`codeOracle2` 查询的空间受控回答也没做。缝在 `CodeOracleRoute.lean:84 codeQuery_budget_lt_length`（预算小于查询长度）。

傍晚新增（`9bed406`、`c62c77e`）：控制图 `SavitchControl.lean:155 control_complete`、`:176 no_dead_point`、`:197 control_graph_complete`；真机器 `SavitchRealControl.lean:71 realTM8`（`Fin 64`）、`:205 step_eq_ctrl`（全 16 相位逐字）、`:271 start_moves`（从 `start` 一步真动）。单带一步做不到的只剩 5 条边（`SavitchRealControl.lean:29-46`）：`back→merge*(≥2相)`、`backOpen→readParent(≥2W+3相)`、`popRd→base(需测空 1 相)`、`depthInc→pushRd`、`merge*→depthDec`（后两条各差 1 相）。

判词（更新）：调用栈、计数器、空间账、16 相位控制图都已落地；差的只剩 5 条单带一步走不完的控制边，其中 3 条是「差 1 相」。

## ② 自然证明 λ（L7dl `0b3cc11` + L7do `c51c658`，只看依赖）

· 已提交（不在当前 HEAD，在 `0b3cc11`）。`UsefulnessWeak.lean:62 KeyMassOutside`，`:96 advKey 下界`，`:116 keyMassOutside_beats_prf`，`:128 gap_iff_lambda`，`:145 no_gap_of_small_eps`，`:150 half_lambda_not_enough`，`:170 full_lambda_works`。
· 依赖：`UsefulnessMass.lean:45 usefulnessDelta`，`:130 usefulDense_beats_prf`；`PRFLayer.lean:53 prfEps`，`:89 PrKeyIn`，`:94 advKey`，`:104 IsPRF`。
· 结论：阈值是 `λ > 1-ε`，`λ=1/2` 要 `ε>1/2`，与 `ε≤1/4` 矛盾；任何固定比例 `λ<1` 都要 `ε>1-λ`。`c51c658`（L7do 混合口径）用单一分布 `MixPr` 重做一遍，阈值与 L7dl 逐字同形，没有降门槛。所以「正比例 key 逃出」在两个口径下都撑不起合流，`λ=1` 才是极限。这是负结果，不是待补引理。
· 唯一未证输入是 `IsPRF` 的存在性（外部假设），不依赖 Savitch，也不依赖代数化。建议停线，不要再派人。

## ③ 代数化的硬假设

· 软版 `Algebrizing` 太弱，连 `fun _ => False` 都收（`AlgWorldSeparation.lean:192 algebrizing_not_impl_relativizing_trivially`）。正位宽版是 `AlgWorldSeparation.lean:30 AlgebrizingPos`；卡 ③ 的原样形状被证不可满足：`AlgWorldSeparation.lean:177 separation_shape_unsatisfiable`。
· 条件式屏障已证：`AlgBarrierConditional.lean:132`（单世界）、`:160`（`∃` 世界）、`:182`（逆否）。
· 关键等价：`SecondStepLedger.lean:149 alg_barrier_needs_alg_world`，即 `¬ AlgebrizingPos sepStatement ↔ 存在正位宽代数坍缩世界`。所以硬缺口就是 `AlgBarrierConditional.lean:251 alg_collapse_world_exists`，不是求值机。
· 求值机 ③-1（`OpenGaps.lean:79`）是纯工程；查询下界 ③-2（`OpenGaps.lean:91`）要新数学。就算两条都补上，`alg_collapse_world_exists` 仍是独立的存在性问题。`ALGEBRAIZATION.md:49` 也把屏障本身列为未证。
· 判词：这条不是「再写几千行」能关的，除非有新的代数世界构造。

## ④ `PSPACE ⊆ OracleP codeOracle2` 的隐藏假设

· 定理：`CollapseExactD0Final.lean:388 pspace_subset_OracleP_unconditional_final`。链：`:384 ExactGapSmallD_final`（`d=0` 本文件，`d=2` 走 `CollapseExactD2.lean:1299 ExactGapSmallD_d2`），`CollapseExactBigDSmall.lean:760` 调 `:775 ExactGapBigD_uncond`，`d=1` 走 `CollapsePrinterExact.lean:91 ExactGapD1`。
· 打印口径：`ExactPrinter.lean:84 PrintsExactQueryAt`，`:108` 把打印机接成判定机，`:179` 组装 `PSPACE ⊆ OracleP`；`CodeOracleRoute.lean:99 codeOracle2`，`:63 codeQuery`。
· 隐藏假设：**没有**。`d` 的四类穷尽；`acceptsInSpace`（`SpaceSim.lean:64`）按 `configCount` 步判停，不是「`S` 步内停」，没有偷加时间上限。四个分支都是定理，不是参数。
· 但要说清语义：`codeOracle2` 是 `noncomputable def`，定义本身就是「编码里那台空间机是否接受」的成员判定；所以这是关于这个特定 oracle 的相对化陈述，不等于无相对化的 `PSPACE ⊆ P`。真正的工作量在精确打印（`CollapseExactD2.lean` 全文约 1300 行，外加 BigD），不在 oracle 回答。

## 附注：文档已过期一处（已修）

`OPEN_GAPS.md:40` 原写「全库 grep NTM 零命中」，但 `NondetTM.lean:64` 已有 `NTM`（提交 `da0ed8e`）。该条已在本次补丁改正（`OPEN_GAPS.md:40` 现引 `NondetTM.lean:64` 与 `SavitchStackTM.lean` 等文件）；`OPEN_GAPS.md` 文件头的 HEAD 也已从 `e764131` 改为 `c62c77e`。

## 如果只做一件事

做 ① 的第一块：把 `DblEval.evalDbl` 的 `List.range` 枚举改成「计数器 + 按需 `cfgAdj`」，再接一个显式栈的解释器骨架，先只证 `reachDecide` 与骨架逐点一致，不碰完整 `SpaceDecider`。
理由：四项里只有 ① 通向新的无条件定理。补上 `SliceGapFor` 后，`exists_collapse_of_sliceGap` 与已证的 ④ 直接给出 `∃A, P^A = NP^A`；② 已证固定比例不通，只剩 `λ=1-ε` 的极限口径；③ 卡在等价的存在性命题（不是工程）；④ 已闭。先做 300 行骨架，不要一次上 2k 行。
