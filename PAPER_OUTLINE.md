# PAPER_OUTLINE — 论文骨架（P2 追卡版）

> 仓库：`projects/frontier/p-vs-np-lean`　·　基线 HEAD：**`24c5b03`**（A43 交卷后的 HEAD；P1 初稿写于 `4445a80`）
> 本文件只做**索引与骨架**：每个定理名、每个 `file:line` 都在仓库里 `grep` 核过，没有一条凭卡面文字编造。
> 只写本 md，不改任何 `.lean`；只 `git add PAPER_OUTLINE.md`。
> P2 增量：把 `4445a80` 之后交卷的 **21 张卡**（L15r…L15ag 共 16 张 + A43 + P2a/P2b/P2c/P2d）追进章节表，
> 重写缺口清单，新增「数字总表」与「三道屏障收口（三档）」两节。
> 计数口径：**已证** = 无前提、无 `sorry`；**带前提** = 陈述有显式假设（不是 open problem，见 §3）。

---

## 0. 一句话主张（对外口径，逐字可用，不许扩写）

**本文用 Lean 4 形式化验证了两件事：**

1. **一个复杂度理论塌缩定理（BGS 方向）**——在显式前提 `UpspaceSliceGap`（及其固定 oracle 版 `SliceGapFor codeOracle2`）下，
   存在 oracle `A` 使 `P^A = NP^A`；其中 `PSPACE ⊆ P^{codeOracle2}` 那半边是**无条件**机检的。
2. **三道经典屏障中的「相对化屏障」已形式化**（无条件分离 `bgs_separation` + `RelativizationBarrier` 收口包）；
   另外两道（自然证明、代数化）以「单属性实例 / 条件式」形式形式化，并如实标注适用范围。

### 绝对不可以说（每句都是假话）
- ❌「证明了 `P ≠ NP`」——库里既无 `P ≠ NP`，也无其否定之外的任何分离结论。
- ❌「去掉了 `UpspaceSliceGap` / 消除了相对化屏障」——前提仍在；`RelativizationBarrier.collapse` 的箭头左边就是它。
- ❌「自然证明屏障已证（RR 元定理）」——只是定量版的密度/补集界，不是「不存在任何自然证明」。
- ❌「代数化屏障已证」——是条件式，前提「存在代数坍缩世界」本库零结果（见 §5）。
- ❌「任意配置的写回已证」——只有 `BandOK` + 圈末检查点版本（`suffices_any_c`）；纯带面读数版本已被反例否掉（`band_only_impossible`，`BandAnyC.lean:359`）。

口径的机器对应物：`RelativizationPackage.main_scope`（`PvsNP/RelativizationPackage.lean:59`）。

---

## 1. 章节表

记号：**已证** = 无前提、无 `sorry`；**带前提** = 陈述有显式假设（假设解释见 §3）。

### §1 模型与定义层（无定理，只有定义）
`PSPACE`（`PvsNP/SpaceSim.lean:130`）· `OracleP`（`PvsNP/Relativization.lean:115`）·
`OracleNP`（`PvsNP/Relativization.lean:141`）· `SliceGapFor`（`PvsNP/TqbfRoute.lean:130`）·
`UpspaceSliceGap`（`PvsNP/Collapse.lean:109`）·
`Constructive`/`Useful`/`Large`（`PvsNP/NaturalProofsA29.lean:68/74/86`）·
`BandOK`（`PvsNP/BandPrecondition.lean:63`）· `BitTM`（`PvsNP/CellDagFamily.lean:61`）·
`ReadsWithin`（`PvsNP/ReadSetBound.lean:84`）· `LapCloseable`（`PvsNP/Round15Stuck.lean:62`）·
`AlgCollapseWitness`（`PvsNP/AlgBarrierConditional.lean:71`）·
`alg_collapse_world_exists`（`PvsNP/AlgBarrierConditional.lean:251`，**`def`，不是定理**）。

### §2 主定理：`PSPACE ⊆ P^{codeOracle2}`（无条件，全文的根）
| 引用 | 位置 | 状态 |
|---|---|---|
| **`pspace_subset_OracleP_unconditional_final : PSPACE ⊆ OracleP codeOracle2`** | `PvsNP/CollapseExactD0Final.lean:388` | **已证（根）** |
| `ExactGapSmallD_final : ExactGapSmallD` | `PvsNP/CollapseExactD0Final.lean:384` | 已证 |
| `printsExactQueryAt_const1`（`d≥3` 情形归约到 `d=0/2` 打印精确查询） | `PvsNP/CollapseExactD0Final.lean:344` | 已证 |
| `chain_gen_exact`（链式格局精确打印） | `PvsNP/CollapseExactD0Final.lean:240` | 带前提（`hnz` 非零符号） |
| `pspace_subset_OracleP_of_smallD (hA : ExactGapSmallD)` | `PvsNP/CollapseExactBigDSmall.lean:760` | 带前提（由上一行消去） |

### §3 塌缩链（BGS 方向）
| 引用 | 位置 | 状态 |
|---|---|---|
| `bgs_collapse (hSlice : UpspaceSliceGap) : ∃ A, OracleP A = OracleNP A` | `PvsNP/Collapse.lean:122` | 带前提 `UpspaceSliceGap` |
| `oracleNP_eq_oracleP_of_sliceGap (h : SliceGapFor A) (hPS : PSPACE ⊆ OracleP A)` | `PvsNP/RelativizationBarrier.lean:163` | 带 2 前提 |
| `pspace_subset_OracleNP_codeOracle2 : PSPACE ⊆ OracleNP codeOracle2` | `PvsNP/RelativizationBarrier.lean:172` | 已证 |
| `oracleP_eq_oracleNP_codeOracle2_of_sliceGap (h : SliceGapFor codeOracle2)` | `PvsNP/RelativizationBarrier.lean:177` | 带前提 `SliceGapFor codeOracle2` |
| `exists_collapse_of_sliceGap (h : SliceGapFor codeOracle2) : ∃ A, P^A = NP^A` | `PvsNP/RelativizationBarrier.lean:182` | 带前提 |
| `not_sliceGapFor_codeOracle2_of_no_collapse`（逆否） | `PvsNP/RelativizationBarrier.lean:188` | 已证 |
| `forward_chain_of_sliceGap (h : SliceGapFor codeOracle2)`（五段单向链） | `PvsNP/SliceGapProbe.lean:258` | 带前提 |
| `sliceGapFor_iff_collapse_codeOracle2_of_spaceInterp (hSI) (hrel)` | `PvsNP/SliceGapProbe.lean:247` | 带前提 `SpaceInterp`+`RelativeDecidersInP` |
| `upspace_collapse_of_sliceGap (hSlice : UpspaceSliceGap)` | `PvsNP/AlgCollapseUncond.lean:78` | 带前提 |
| `collapse_ext_uncond_of_sliceGap (hSlice : UpspaceSliceGap)` | `PvsNP/AlgCollapseUncond.lean:105` | 带前提 |

**§2 的根直接喂给 `sliceGapFor_iff_collapse_codeOracle2_of_spaceInterp` 的 `hPS` 一头**——这是全文唯一「无条件 ↔ 条件」的交汇点。

### §4 分离（BGS 1975 的反面，用来与塌缩并置）
| 引用 | 位置 | 状态 |
|---|---|---|
| `bgs_separation : ∃ B, OracleP B ≠ OracleNP B` | `PvsNP/Verifier.lean:75` | 已证（无条件） |
| **`exists_oracle_diag`（P2a 对角化：δ 深度不足者必被对角化语言击中）** | `PvsNP/QueryDiag.lean:237` | 带前提（`hM`：每个 `M i` 都有深度 `< 2^n` 的输入） |
| `not_relativizing_iff_exists_counterexample`（P2d：不相对化 ⇔ 有反例 oracle） | `PvsNP/RelativizationAudit.lean:56` | 已证 |
| **`collapseFamily_not_relativizing`（P2d：坍缩命题族不相对化）** | `PvsNP/RelativizationAudit.lean:78` | 已证 |

### §5 屏障一：相对化（`RelativizationBarrier` 收口包）
| 引用 | 位置 | 状态 |
|---|---|---|
| `structure RelativizationBarrier`（三字段） | `PvsNP/RelativizationPackage.lean:37` | 定义 |
| `relativizationBarrier`（三字段直接引已有定理，不重证） | `PvsNP/RelativizationPackage.lean:49` | 已证 |
| `main_scope : ¬ ∃ D, BoundedPresentation D` | `PvsNP/RelativizationPackage.lean:59` | 已证 |
| `main_scope_iff_barrier` | `PvsNP/RelativizationPackage.lean:64` | 已证 |
| `cap_family_drops_pspace (D) (h : capSliceGap D)`（附录对照，不作等价声称） | `PvsNP/RelativizationPackage.lean:78` | 带前提 |
| `upspace_not_in_image`（朴素呈现不可能） | `PvsNP/AlgImageUpspace.lean:166` | 已证 |
| `bounded_not_free : ∀ D, ¬ BoundedPresentation D` | `PvsNP/OraclePresentation.lean:44` | 已证 |
| `barrier_relativization : ∃ B, OracleP B ≠ OracleNP B`（文件注释自述「完整形式化（无条件）」） | `PvsNP/BarrierSummary.lean:45` | 已证 |
| `barrier_collapse_not_relativizing`（「塌缩台词不相对化」的屏障语义） | `PvsNP/BarrierSummary.lean:127` | 已证 |

### §6 屏障二：自然证明（定量版，不是 RR 元定理）
| 引用 | 位置 | 状态 |
|---|---|---|
| `structure NaturalProofsBarrier` | `PvsNP/NaturalProofsPackage.lean:42` | 定义 |
| `naturalProofsBarrier` | `PvsNP/NaturalProofsPackage.lean:53` | 已证 |
| `no_natural_proof_for_Fast : ¬ (Constructive Fast ∧ Useful Fast ∧ Large Fast)` | `PvsNP/NaturalProofsPackage.lean:64` | 已证 |
| `barrier_shape : (Constructive Fast ∧ Useful Fast) ∧ ¬ Large Fast` | `PvsNP/NaturalProofsPackage.lean:72` | 已证 |
| `not_large_all (n) (hn : 163 ≤ n) : ¬ LargeAt Fast n` | `PvsNP/NaturalDensityA31.lean:97` | 已证 |
| `not_large_general : ¬ Large Fast` | `PvsNP/NaturalDensityA31.lean:116` | 已证 |
| **`headline_dedevacuated`（P2b：`hsize` 真被消费，密度∈`[2^-cm,1]`、补集≤ε）** | `PvsNP/NaturalFix.lean:60` | 带前提 `hL`+`hsize`+`hI` |
| **`headline_codensity`（P2b：补集 ≤ ε·2^(2^m)）** | `PvsNP/NaturalFix.lean:82` | 带前提 |
| **`not_vacuous`（P2b：前提集有模型，防再造空定理）** | `PvsNP/NaturalFix.lean:95` | 已证 |
| `barrier_natural` / `barrier_natural_codensity` / `barrier_natural_not_vacuous` | `PvsNP/BarrierSummary.lean:68/81/92` | 带前提 / 带前提 / 已证 |
| `natural_barrier_dag_minimal` | `PvsNP/NaturalMinimal.lean:141` | 带前提 |

### §7 屏障三：代数化（条件式）
| 引用 | 位置 | 状态 |
|---|---|---|
| `algebrization_barrier_of_alg_collapse_world`（∃ 代数坍缩世界 ⇒ 不可代数化） | `PvsNP/AlgBarrierConditional.lean:160` | 带前提 |
| `no_alg_collapse_of_algebrizing (hAlg : Algebrizing sepStatement)`（逆否） | `PvsNP/AlgBarrierConditional.lean:182` | 带前提 |
| `barrier_algebrization` | `PvsNP/BarrierSummary.lean:114` | 带前提 |
| `barrier_algebrization_dual (hAlg : Algebrizing sepStatement)` | `PvsNP/BarrierSummary.lean:121` | 带前提 |
| `alg_collapse_world_exists`（**未证 open problem，`def : Prop`**） | `PvsNP/AlgBarrierConditional.lean:251` | **未证（登记，非定理）** |
| `alg_collapse_world_exists_implies_unrestricted`（缺口桥，方向检查） | `PvsNP/AlgBarrierConditional.lean:262` | 带前提 `alg_collapse_world_exists` |

### §8 Savitch 机器链（工程层：块 / 圈 / 带面 / 位宽）

#### §8.1 块、位宽、归零（算术层：任意 `w`）
| 引用 | 位置 | 状态 |
|---|---|---|
| `reset_spec`（入口清零，块 = `some 0`） | `PvsNP/SavitchBlockReset.lean:150` | 已证（`decide`） |
| `total24_1 / 2 / 3 = 255 / 289 / 325` | `PvsNP/SavitchBlockReset.lean:175/176/177` | 已证 |
| `total_general (k) (hk : k + 1 < 15)` | `PvsNP/SavitchLedgerGeneral.lean:620` | 带前提 `k + 1 < 15` |
| `lap24_cost (k) (hk : k + 1 < 15)`（单圈步数） | `PvsNP/SavitchLedgerGeneral.lean:647` | 带前提 |
| `block_capacity (k) (hk : k + 1 < 15) : k ≤ 14` | `PvsNP/SavitchBlockCapacity.lean:47` | 带前提 |
| `block_after_15_ne_15`（第 15 圈写回后 ≠ 15） | `PvsNP/SavitchBlockCapacity.lean:79` | 已证（`decide`） |
| `wb15_wraps`（真机 `15 → 0`） | `PvsNP/SavitchBlockCapacity.lean:72` | 已证（`decide`） |
| `round15_stuck` | `PvsNP/SavitchBlockCapacity.lean:90` | 已证（`decide`） |
| `C_16_eq_C_0`（`k=16` 与 `k=0` 不可区分） | `PvsNP/SavitchBlockCapacity.lean:103` | 已证（`decide`） |
| `counts_iff_le_max (w k) : k < 2^w ↔ k ≤ 2^w - 1` | `PvsNP/BlockWidthBound.lean:39` | 已证 |
| `w_bits_limit (w k) (hk : 2^w ≤ k) : wrap w k ≠ k` | `PvsNP/BlockWidthBound.lean:45` | 带前提 |
| `four_bits_capacity (k)` | `PvsNP/BlockWidthBound.lean:86` | 已证 |
| `bits_needed_lower (k w) (hk0) (h : k < 2^w) : Nat.log2 k + 1 ≤ w` | `PvsNP/BlockWidthBound.lean:111` | 带前提 |
| **`wrap_at_cap (w) (hw : 0 < w) : wrap w (2^w) = 0`**（L15s 算术层归零） | `PvsNP/BlockWrap.lean:58` | 已证 |
| `not_saturating (w) (hw : 0 < w)`（不饱和，是真绕回） | `PvsNP/BlockWrap.lean:75` | 已证 |
| `wrap_periodic (w k) (hw : 0 < w)` | `PvsNP/BlockWrap.lean:90` | 已证 |
| **`end_lap_fails_general (w) (hw : 0 < w) : ¬ LapCloseable w (2^w - 1)`**（L15aa 进位溢出天花板，任意 `w`） | `PvsNP/BlockCeiling.lean:304` | 已证 |
| `run_top_lap_rej`（满值圈被拒的整机行为） | `PvsNP/BlockCeiling.lean:258` | 已证 |
| `top_read_general`（满值读数 = 全 1 场） | `PvsNP/BlockCeiling.lean:328` | 已证 |
| **`penultimate_general (w) (hw : 0 < w) : ¬ LapCloseable w (2^w - 2)`**（L15ad 端点圈一般版） | `PvsNP/MainTableTrace.lean:290` | 已证 |
| `trace_general_w`（主表 `116→110→…→84` 任意 `w`） | `PvsNP/MainTableTrace.lean:205` | 已证 |
| **`readout_eq_wrap (w m) (hm : m + 1 < 2^w)`**（L15v 块读数 = `wrap w k`） | `PvsNP/BlockWrapMachine.lean:89` | 带前提 |
| `machine_at_cap`（真机第 `2^w` 圈读 `0`） | `PvsNP/BlockWrapMachine.lean:105` | 已证 |
| `machine_not_saturating`（真机不饱和） | `PvsNP/BlockWrapMachine.lean:117` | 已证 |

#### §8.2 带面与写回（`BandOK` / 任意带长 / 读集）
| 引用 | 位置 | 状态 |
|---|---|---|
| `band_ok_main : BandOK cLap` | `PvsNP/BandPrecondition.lean:73` | 已证（`decide`） |
| `band_precondition_needed : ¬ BandOK sLap` | `PvsNP/BandPrecondition.lean:79` | 已证（`decide`） |
| `toy_short_band`（5 格玩具带长 5） | `PvsNP/BandPrecondition.lean:82` | 已证 |
| `band_ok_implies_rewind11 (c) (h : BandOK c)` | `PvsNP/BandPrecondition.lean:114` | 带前提 `BandOK` |
| `min_band_width (c) (h : BandOK c) : 11 ≤ bandWidth c` | `PvsNP/BandPrecondition.lean:144` | 带前提 |
| `band_ok_lap_holds_param (w) (18 ≤ w ≤ 22)` | `PvsNP/BandSuffices.lean:112` | 带前提（带长区间） |
| `band_ok_suffices (w) (18 ≤ w ≤ 22)` | `PvsNP/BandSuffices.lean:120` | 带前提 |
| `causal_chain`（前提→回扫 11→相位→整圈） | `PvsNP/BandSuffices.lean:159` | 已证 |
| `band_not_ok_breaks (c) (h : ¬ BandOK c)` | `PvsNP/BandSuffices.lean:172` | 带前提 |
| **`bandOK_cfW_any (w) (h : 18 ≤ w)`**（L15t：带长 ≥18 任意长） | `PvsNP/BandAnyC.lean:266` | 带前提 `18 ≤ w` |
| **`suffices_any_c (c) (hok : BandOK c)`**（L15t：任意 `c` + 圈末检查点） | `PvsNP/BandAnyC.lean:282` | 带前提 `BandOK` |
| `lap_end_proj` | `PvsNP/BandAnyC.lean:293` | 已证 |
| **`suffices_any_c_false`**（L15t：朴素「任意 c」版本是假的） | `PvsNP/BandAnyC.lean:328` | 已证 |
| **`band_only_impossible`**（L15t：只靠带面读数定相位不可能；`twin` 反例 `127 vs 2003`） | `PvsNP/BandAnyC.lean:359` | 已证 |
| `R24b_iff_R24p`（L15t：二元投影 ⇔ 相位关系） | `PvsNP/BandAnyC.lean:114` | 已证 |
| **`halts_any_w (w) (hw : 11 ≤ w)`**（L15w：任意带长跑一圈后状态 `127`、读回 `1`） | `PvsNP/BandAnyWidth.lean:596` | 带前提 `11 ≤ w` |
| **`lap_chain_any_w (w k) (hw : 11 ≤ w) (hk : k + 1 < 15)`**（L15w：任意带长跑 `k` 圈） | `PvsNP/BandAnyWidth.lean:609` | 带前提 `11 ≤ w` + `k+1<15` |
| **`R24b_any_width (w) (h : 18 ≤ w)`**（L15x：头不出前 18 格的任意 `w` 版本） | `PvsNP/HeadStayBound.lean:247` | 带前提 `18 ≤ w` |
| `cfW_stable`（加长后前 18 格逐字相同） | `PvsNP/HeadStayBound.lean:254` | 带前提 `18 ≤ w` |
| **`scan_steps_eq_11`**（L15z：回扫 11 步由结构归纳给出，不再 `decide`） | `PvsNP/RewindInductive.lean:185` | 带前提 `scanInv` |
| `lap_reads_bound (c) (h : ReadsWithin c)` | `PvsNP/ReadSetBound.lean:110` | 带前提 `ReadsWithin` |
| `band_ok_follows (c) (h : ReadsWithin c) : BandOK c` | `PvsNP/ReadSetBound.lean:123` | 带前提 `ReadsWithin` |
| **`arbitrary_width_full (w) (h : ReadsWithin cLap) (h18 : 18 ≤ w)`** | `PvsNP/ReadSetBound.lean:160` | 带前提 `ReadsWithin` + `18 ≤ w` |
| `readsWithin_cLap`（真机读偏移 ≤10，`#eval` 实测） | `PvsNP/ReadSetBound.lean:175` | 已证 |
| `read_max_cLap : listMax (lapReads cLap) = 10` | `PvsNP/ReadSetBound.lean:179` | 已证 |
| `read_max_sLap : listMax (lapReads sLap) = 11`（玩具反例） | `PvsNP/ReadSetBound.lean:185` | 已证 |

#### §8.3 收口（4 位线 / 5 位线 / 参数化尝试）
| 引用 | 位置 | 状态 |
|---|---|---|
| **`savitch_capstone (w k) (hw) (h4 : w = 4) (hk : k+1 < 2^w - 1) (hband : BandOK (C k))`** | `PvsNP/SavitchCapstone.lean:123` | 带 3 前提 |
| `no_overflow (w k) (hk : k < 2^w)` | `PvsNP/SavitchCapstone.lean:138` | 带前提 |
| `prefixCost_le (w m) : prefixCost w m ≤ m * (2*w + 12)` | `PvsNP/SavitchCapstone.lean:143` | 已证 |
| `steps_poly (k) (hk : 1 ≤ k)` | `PvsNP/SavitchCapstone.lean:155` | 带前提 |
| `width_scales (w k) (hk0) (hk : k+1 < 2^w - 1)` | `PvsNP/SavitchCapstone.lean:173` | 带前提 |
| `w4_max_k (k) (hk : k+1 < 2^4 - 1) : k ≤ 13` | `PvsNP/SavitchCapstone.lean:182` | 带前提 |
| `savitch_capstone_w4 (k) (hk : k+1 < 2^4 - 1)` | `PvsNP/SavitchCapstone.lean:187` | 带前提 |
| **`capstone_k_le_14 (w k) (hw) (h4 : w = 4) …`**（L15r：上界推到 14） | `PvsNP/SavitchK14.lean:130` | 带前提 |
| `steps_bound_14 : total24 14 ≤ 305 * 14^2` | `PvsNP/SavitchK14.lean:144` | 已证 |
| `k14_lap_closes` | `PvsNP/SavitchK14.lean:99` | 已证（`decide`） |
| **`w4_normal_laps : ∀ k : Fin 14, LapCloseable 4 k`**（L15y：`k=16` 与 `k=0` 同构，断点不在 17） | `PvsNP/Round15Stuck.lean:213` | 已证 |
| `k14_block_trace`（`k=14` 圈内块轨迹） | `PvsNP/Round15Stuck.lean:107` | 已证 |
| **`capstone_w5 (k) (hk : k ≤ 30)`**（L15ab：5 位块收口到 30 圈） | `PvsNP/CapstoneW5.lean:113` | 带前提 `k ≤ 30` |
| `totalW5_thirty : totalW5 30 = 404` | `PvsNP/CapstoneW5.lean:135` | 已证 |
| `totalW5Edge : totalW5Edge = 417`（修正上界） | `PvsNP/CapstoneW5.lean:172` | 已证 |
| **`edge_gap : totalW5 31 - totalW5Edge = 7`**（L15ae：424−417=7） | `PvsNP/CapstoneW5.lean:178` | 已证 |
| **`steps_poly_w5 : totalW5 k ≤ 12 * k^2`**（L15ab：常数 `C = 12` 实测紧） | `PvsNP/CapstoneW5.lean:193` | 带前提 `1 ≤ k` |
| **`w5_normal_laps : ∀ k : Fin 30, LapCloseable 5 k`**（L15ag/L15y） | `PvsNP/Round15Stuck.lean:218` | 已证 |
| `w5_all_thirty_laps : ∀ m : Fin 31, …`（L15y：5 位真机跑到 31 圈） | `PvsNP/Round15Stuck.lean:190` | 已证 |
| **`realLap_15_false : ¬ RealLap 15`**（L15y：4 位第 15 圈断点，非 17） | `PvsNP/Round15Stuck.lean:140` | 已证 |
| `penultimate_w5_thirty : ¬ LapCloseable 5 30`（5 位端点圈） | `PvsNP/MainTableW5.lean:114` | 已证 |
| **`same_trace_both`**（L15ag：4 位与 5 位同串 `116→…→84`，复用同一台机器） | `PvsNP/MainTableW5.lean:152` | 已证 |
| `one_lap_n (n k) (1 ≤ n) (n ≤ 6) (hk : k + 1 < 2^W n - 1)`（L15ac：参数化宽度族，单圈） | `PvsNP/SavitchParamWidth.lean:107` | 带前提 `1≤n≤6` |
| `multi_lap_n (n m) (1 ≤ n) (n ≤ 6) (hm : m ≤ 2^W n - 2)`（L15ac：同族多圈） | `PvsNP/SavitchParamWidth.lean:158` | 带前提 `1≤n≤6` |

#### §8.4 步数账（L15ae：424 vs 417 的 7 步）
| 引用 | 位置 | 状态 |
|---|---|---|
| **`endpoint_rewind_premise_fails`**（端点圈回卷前提被机械证伪，`head = blankA`） | `PvsNP/StepLedgerGap.lean:128` | 已证 |
| `ledger_424 : prefixCost 5 31 = 417 + (trailOnesW 5 31 + 1) + 1` | `PvsNP/StepLedgerGap.lean:208` | 已证 |
| `gap_decompose`（7 步逐段拆解） | `PvsNP/StepLedgerGap.lean:191` | 已证 |
| `gap_is_seven : (424 : ℕ) - 417 = 7` | `PvsNP/StepLedgerGap.lean:218` | 已证 |
| `corrected_general (w) (hw : 0 < w)`（修正公式，任意 `w`） | `PvsNP/StepLedgerGap.lean:258` | 已证 |
| `corrected_at_w5 : prefixCost 5 31 = (prefixCost 5 30 + 13) + 7` | `PvsNP/StepLedgerGap.lean:264` | 已证 |

### §9 空间-时间 DAG 编译（语义层：9 门 → 106 门 → 任意规则 → 端到端）
| 引用 | 位置 | 状态 |
|---|---|---|
| `cellDagGen_size : gates.length = 9` | `PvsNP/CellDagFamily.lean:97` | 已证 |
| `cellDagGen_value (B) (t p)`（9 门格求值 = `BitTM.δ`） | `PvsNP/CellDagFamily.lean:122` | 已证 |
| `cellDag_is_gen (t p) : cellDag = cellDagGen demoBitTM t p` | `PvsNP/CellDagFamily.lean:148` | 已证 |
| `nine_gates_only_one_rule (B₁ B₂ : BitTM) : B₁.δ = B₂.δ` | `PvsNP/GateCountBound.lean:39` | 已证 |
| `four_input_needs_more`（4 输入函数 > 9 门覆盖） | `PvsNP/GateCountBound.lean:74` | 已证 |
| `uncovered_count : 65536 - 256 = 65280` | `PvsNP/GateCountBound.lean:111` | 已证 |
| `parityDag_size : parityDag.gates.length = 10` | `PvsNP/GateCountBound.lean:136` | 已证 |
| `sizeBound_four : sizeBound 4 = 106` | `PvsNP/GeneralLocalRule.lean:110` | 已证 |
| `anyRuleDag_size` | `PvsNP/GeneralLocalRule.lean:136` | 已证 |
| `anyRuleDag_ok (f) (a b c d)`（任意 4 输入规则 = `f`） | `PvsNP/GeneralLocalRule.lean:162` | 已证 |
| `perCell_const` / `size_still_poly` | `PvsNP/GeneralLocalRule.lean:173/206` | 已证 |
| `fullDagGen_size : gates.length = 106 * t * (2t+1)` | `PvsNP/SpaceTimeDagGen.lean:224` | 已证 |
| **`threeOneEight_ne_twentyseven : (318 : ℕ) ≠ 27`**（`t=1`：106·1·3 = 318） | `PvsNP/SpaceTimeDagGen.lean:337` | 已证 |
| `fullDagGen_wellformed (f t)` | `PvsNP/SpaceTimeDagGen.lean:292` | 已证 |
| `gen_block_eval` / `gen_prefix_eval` / `gen_row_general`（任意 `f` 的整图语义） | `PvsNP/SpaceTimeDagGenEval.lean:216/381/412` | 已证 |
| `fullDag_size : 9 * t * (2t+1)` | `PvsNP/SpaceTimeDagFull.lean:104` | 已证 |
| `block_eval` / `prefix_eval` / `layer_inv` / `row_general`（9 门版） | `PvsNP/SpaceTimeLayerInv.lean:246/438/466/478` | 已证 |
| `routes_agree` / `routes_agree_row`（两条路线逐格/整行相等） | `PvsNP/TwoRoutesAgree.lean:64/72` | 已证 |
| `size_poly : gates.length ≤ 18 * (t+1)^2` | `PvsNP/PolySizeTheorem.lean:51` | 已证 |
| `desc_poly : descBits t ≤ 324 * (t+1)^3` | `PvsNP/PolySizeTheorem.lean:106` | 已证 |
| `eval_poly (t)` | `PvsNP/PolySizeTheorem.lean:155` | 已证 |
| `polySpaceTimeDag : PolySpaceTimeDag`（三条常数打包） | `PvsNP/PolySizeTheorem.lean:178` | 已证 |
| **`dag_poly_size (f) (t)`**（A43：任意 4 输入 `f`，规模多项式） | `PvsNP/DagEndToEnd.lean:52` | 已证 |
| **`dag_eval_agrees (f) (t ℓ i)`**（A43：DAG 求值 = `cellReadGen` 语义） | `PvsNP/DagEndToEnd.lean:84` | 已证 |
| **`dag_end_to_end (f) (t)`**（A43：规模 + 语义一句收口） | `PvsNP/DagEndToEnd.lean:103` | 已证 |
| **`threeOneEight_ne_oneTwoSix : (318 : ℕ) ≠ 106`**（A43：别把门数当格数） | `PvsNP/DagEndToEnd.lean:156` | 已证 |

### §10 可复现性与公理审计
见 §7「可复现命令」。所有被引文件文末带 `#print axioms`，公理表 ⊆ `[propext, Classical.choice, Quot.sound]`。

---

## 2. 依赖图（ASCII）

```
                    ┌──────────────────────────────────────────────────────────┐
  ★ 根（无条件）    │ pspace_subset_OracleP_unconditional_final                │
                    │ : PSPACE ⊆ OracleP codeOracle2                           │
                    │ CollapseExactD0Final:388                                 │
                    └────────────────────────┬─────────────────────────────────┘
                                             │
        ┌────────────────────────────────────┼──────────────────────────────┐
        ▼                                    ▼                              ▼
 pspace_subset_OracleNP_        sliceGapFor_iff_collapse_          （Savitch 机器链只吃
 codeOracle2 (RelBarrier:172)   codeOracle2_of_spaceInterp        “每格语言 ∈ PSPACE”，
 已证                            (SliceGapProbe:247) 带前提        不直接吃根）
        │                                    │
        ▼                                    │
 oracleP_eq_oracleNP_codeOracle2_of_sliceGap (177)   [前提 SliceGapFor codeOracle2]
        │                                    │
        ▼                                    ▼
 exists_collapse_of_sliceGap ─────────► forward_chain_of_sliceGap (258)
 (182)        └──► ∃ A, P^A = NP^A
                        ▲
                        │ （平行口径，另一条路）
        bgs_collapse (Collapse:122) ← 前提 UpspaceSliceGap
                        │
                        ├──► upspace_collapse_of_sliceGap (AlgCollapseUncond:78)
                        └──► collapse_ext_uncond_of_sliceGap (AlgCollapseUncond:105)
                        ▼
        RelativizationBarrier.collapse (RelativizationPackage:37/49)

  ── 并置的「分离」一侧（同一张相对化图景的另一半）──
        bgs_separation (Verifier:75) 已证  ──►  ∃ B, P^B ≠ NP^B
        exists_oracle_diag (QueryDiag:237) 带前提 ──► 对角化形式
        collapseFamily_not_relativizing (RelativizationAudit:78) 已证
        barrier_collapse_not_relativizing (BarrierSummary:127) 已证

  ══════════════════ 三道屏障（并列叙事，不是主链分支）══════════════════
  [屏障一 相对化] relativizationBarrier := ⟨ bgs_collapse,
                                            upspace_not_in_image (166),
                                            bounded_not_free (44) ⟩   → main_scope (59)
  [屏障二 自然证明] barrier_natural (BarrierSummary:68)
                     ⇐ headline_dedevacuated (NaturalFix:60)  定量密度/补集界
                   barrier_natural_not_vacuous (92) 已证（前提集有模型）
  [屏障三 代数化]  barrier_algebrization (BarrierSummary:114)
                     ⇐ 前提：∃ 代数坍缩世界 (alg_collapse_world_exists, AlgBarrierConditional:251)
                   barrier_algebrization_dual (121) ⇐ 前提 Algebrizing
                   ⚠ alg_collapse_world_exists 是 open problem，库里未证

  ══════════════════ 工程层 / 语义层（支撑 §8 §9，非主链）══════════════════
  Savitch 4 位线: reset_spec → total_general → savitch_capstone → capstone_k_le_14
                  → w4_normal_laps (Fin 14) ; steps_bound_14 ≤ 305·14²
  Savitch 5 位线: capstone_w5 (k≤30) → w5_normal_laps (Fin 30) → w5_all_thirty_laps (Fin 31)
                  ; totalW5 ≤ 12k² ; totalW5Edge=417, 实走 424, 差 7
  归零/天花板:   wrap_at_cap (BlockWrap:58) → readout_eq_wrap (BlockWrapMachine:89)
                  → end_lap_fails_general (BlockCeiling:304) : ¬ LapCloseable w (2^w−1)
                  → penultimate_general (MainTableTrace:290) : ¬ LapCloseable w (2^w−2)
  带面/写回:     band_ok_main → band_ok_implies_rewind11 → bandOK_cfW_any (18≤w)
                  → halts_any_w (11≤w) / lap_chain_any_w → scan_steps_eq_11 (结构归纳)
                  → ReadsWithin → band_ok_follows → arbitrary_width_full
                  twin 反例 → band_only_impossible ✗ 纯带面版不通
  DAG:          cellDagGen_value → nine_gates_only_one_rule → four_input_needs_more
                  → anyRuleDag_ok → sizeBound_four=106 → fullDagGen_size (318 @ t=1)
                  → dag_poly_size → dag_eval_agrees → dag_end_to_end
                  9 门版：fullDag_size → layer_inv → row_general → routes_agree
```

读法：**根在左上**；`exists_collapse_of_sliceGap` 是「能拿出去讲」的塌缩结论，
它同时吃「根（`PSPACE ⊆ P^A`）」和「前提（`SliceGapFor codeOracle2`）」两头。右侧三道屏障**并列**。

---

## 3. 具名前提清单（逐条：为什么要它 / 去掉它掉什么）

| # | 前提（代码名） | 定义位置 | 为什么要它 | 去掉它会掉什么 |
|---|---|---|---|---|
| P1 | `UpspaceSliceGap` | `PvsNP/Collapse.lean:109` | `bgs_collapse` 的全部内容就是「每格切片语言有显式空间判定器」，即把 `NP^{PSPACE} ⊆ PSPACE`（Savitch）塞进 `P^A` | 去掉后 `bgs_collapse` 不成立；本库无任何无条件 `∃A, P^A = NP^A`（`AlgCollapseUncond` 文件头如实登记）。常值 oracle 只会退化成 `P = NP`，不可用 |
| P2 | `SliceGapFor codeOracle2` | `PvsNP/TqbfRoute.lean:130` | `exists_collapse_of_sliceGap` 的前提；是 P1 在固定 oracle 上的逐字版本 | 塌缩只能写成「若切片义务成立则坍缩」——这就是「屏障」二字 |
| P3 | `ExactGapSmallD` | `PvsNP/CollapsePrinterExact.lean:83` | 只在小 `d`（`d=0/2`）证「打印精确查询」；`d ≥ 3` 归约到小 `d`（`printsExactQueryAt_const1`） | 本库已**消去**它（`ExactGapSmallD_final`），故 §2 的根确实无条件 |
| P4 | `Algebrizing sepStatement` | `PvsNP/AlgBarrierConditional.lean:182` 前提位 | 屏障三「不可代数化」需「证明方法可代数化」假设 | 去掉后 `no_alg_collapse_of_algebrizing` 不成立；屏障三无无条件版本（`OPEN_GAPS.md` ③-3） |
| P5 | `∃ A, AlgCollapseWitness A ∧ OracleP A = OracleNP A` | `PvsNP/AlgBarrierConditional.lean:160` 前提位 / `alg_collapse_world_exists:251` | 条件式主定理一端（= `alg_collapse_world_exists`） | 本库零结果证明其存在；这是 **open problem**，不是可证的引理（见 §5 第三档） |
| P6 | `k + 1 < 15`（= `k < 2^4 - 1`） | `PvsNP/SavitchLedgerGeneral.lean:620` 等 | 4 位块最多表示 `0..15`；第 15 圈进位冲出第 4 位 | 去掉后 `total_general`/`savitch_capstone` 在 `k=15` 失效：块绕回 `0`，`C 16 = C 0`（`SavitchBlockCapacity:103`）；L15aa 已把这条失效证成定理 `end_lap_fails_general` |
| P7 | `BandOK c`（带面 ≥ 11 格非空白） | `PvsNP/BandPrecondition.lean:63` | 写回靠「回扫撞空白」停；11 格非空白才走满 11 步，时间才对齐 | 去掉后回扫只走 1 步（5 格玩具），相位错开，整圈不保持（`band_not_ok_breaks`） |
| P8 | `18 ≤ w ≤ 22`（L15q）→ `18 ≤ w`（L15t）→ `11 ≤ w`（L15w） | `PvsNP/BandSuffices.lean:112` / `BandAnyC.lean:266` / `BandAnyWidth.lean:596` | 充分性 Originally 只在 5 个带长 `decide`；L15t 推到任意 `w ≥ 18`，L15w 再推到 `w ≥ 11` | 去掉下界 `11` 就退回「带面 < 10」的反例域（`min_band_width`） |
| P9 | `w = 4` | `PvsNP/SavitchCapstone.lean:123` 的 `h4` | 4 位整机运行定理只在 4 位块上建立；5 位另建 `capstone_w5` | 去掉后 `savitch_capstone` 对一般 `w` 无陈述；一般 `w` 只有算术层 `width_scales` 与带面层 `lap_chain_any_w` |
| P10 | `BitTM.δ_selector`（9 门只能算一个 δ） | `PvsNP/CellDagFamily.lean:61` + `GateCountBound:39` | 9 门表把 `δ` 钉死成 `if halt then c else if heq then ¬c else c` | 去掉后 9 门/格会被误读成一般结论；A39 已机检 `four_input_needs_more`（9 门覆盖 256/65536）；A43 用 106 门补到任意 `f`（`dag_end_to_end`） |
| P11 | 圈末检查点（`BandAnyC` 的 `suffices_any_c` 额外条件） | `PvsNP/BandAnyC.lean:282` | 任意 `c` 的写回只在「落在圈末检查点」时成立 | 去掉后就是 `suffices_any_c_false`：带同一带面的 `cBad` 跑完 34 步不在检查点 |
| **P12** | **`ReadsWithin c`（读偏移 ≤ 10）** | `PvsNP/ReadSetBound.lean:84` | 由机器层读集界推出 `BandOK`；是「任意带长」的入口 | **本库没有「δ 表读偏移」这一层符号对象**——`ReadsWithin` 是假设不是定理；真机成立性靠 `#eval`（`read_max_cLap = 10`，`ReadSetBound:179`），`sLap` 给 11 的反例（`:185`） |
| P13 | `k ≤ 30`（5 位线） | `PvsNP/CapstoneW5.lean:113` | 5 位块最多跑到 `2^5 - 2 = 30`；`31` 是端点圈，`¬ LapCloseable 5 30`（`MainTableW5:114`） | 去掉后 `capstone_w5` 越界；`totalW5Edge = 417` 只是严格上界，实走 424（差 7） |
| P14 | `1 ≤ n ≤ 6`（参数化宽度族 `W n`） | `PvsNP/SavitchParamWidth.lean:107/158` | L15ac 只在 `n = 1..6` 的显式宽度族上做参数化 | 去掉后没有「任意 `w` 一台机器」的定理；4 位/5 位仍是两条独立线（见 §4 缺口 3） |

---

## 4. 缺口清单（P2 重写：旧的「任意 c / 任意带长 / 溢出归零」三条都已闭合）

> 旧三条的现状：**任意带长**已证到 `w ≥ 11`（`halts_any_w`/`lap_chain_any_w`）；
> **溢出归零**已从算术层升到机器层并对任意 `w` 证了天花板（`end_lap_fails_general`、`machine_at_cap`）；
> **任意 `c` 写回**已收到「`BandOK` + 圈末检查点」并证伪了纯带面版（`band_only_impossible`）。
> 下面是**当前真实缺口**（4 条，全部有名字、有出处）。

### 缺口 1 · `ReadsWithin` 仍是假设，不是定理
- **现状**：`structure ReadsWithin (c) : Prop`（`PvsNP/ReadSetBound.lean:84`）是「一圈内读偏移 ≤ 10」的**具名假设**；
  由它推出 `BandOK`（`band_ok_follows:123`）与任意带长（`arbitrary_width_full:160`）。
- **为什么是缺口**：本库没有「δ 表读偏移」这一层符号对象，纯偏移界推不出 `BandOK`（带全空白时读数也 ≤ 10）。
  真机成立性靠 `#eval` 实测（`read_max_cLap = 10`，`:179`）；玩具 `sLap` 给 11 的反例（`:185`）。
- **要补什么**：定义「一步里 δ 读到的格集」，并证明它对 4 位/5 位真机 ≤ 10（机器层定理，不是 `#eval`）。

### 缺口 2 · 端点圈那 7 步里，回卷段没有公式可依（L15ae 的 `endpoint_rewind_premise_fails`）
- **现状**：`ledger_424 : prefixCost 5 31 = 417 + (trailOnesW 5 31 + 1) + 1`（`StepLedgerGap:208`）、
  `gap_is_seven : 424 - 417 = 7`（`:218`）、`gap_decompose`（`:191`）只能逐段拆；
  `endpoint_rewind_premise_fails`（`StepLedgerGap:128`）**机械证伪**「回卷前提在端点圈成立」（端点 `head = blankA`）。
- **为什么是缺口**：正因前提不成立，端点圈的回卷步数**没有统一闭式**可代入，只能 `decide`/逐段枚举。
- **要补什么**：给端点圈回卷段一个参数化引理（`trailOnesW w (2^w - 1) = w` 的整机版），
  把 7 从「拆出来」变成「算出来」。目前 `corrected_general`（`:258`）只给任意 `w` 的修正上界，不给闭式。

### 缺口 3 · 4 位线收口到 `k = 14`，5 位线到 `k = 30`；两条线未统一成一台参数化机器
- **现状**：4 位 `w4_normal_laps : ∀ k : Fin 14`（`Round15Stuck:213`）+ `capstone_k_le_14`（`SavitchK14:130`）；
  5 位 `w5_normal_laps : ∀ k : Fin 30`（`:218`）+ `capstone_w5 (k ≤ 30)`（`CapstoneW5:113`）。
  两条线**复用同一张 δ 表/同一串轨迹**（`same_trace_both`，`MainTableW5:152`），但收口定理是两份。
- **部分尝试**：L15ac `one_lap_n` / `multi_lap_n`（`SavitchParamWidth:107/158`）只在显式宽度族 `W n`、`1 ≤ n ≤ 6` 上参数化。
- **要补什么**：一台「位宽 `w` 是参数」的整机定理 `∀ w ≥ 4, ∀ k ≤ 2^w - 2, LapCloseable w k`（或至少 `w ≥ 11` 版本），
  现在只能按 `w = 4` / `w = 5` 分别引。

### 缺口 4 · 任意带长下的机器层「读集 ⊆ O(w) 预算」仍未证
- **现状**：`prefixCost_le (w m) : prefixCost w m ≤ m * (2*w + 12)`（`SavitchCapstone:143`）给了**线性**步数上界；
  `savitch_capstone` 本体把 `w = 4` 写死（`h4`）；一般 `w` 只有 `width_scales`（带前提 `k+1 < 2^w - 1`）。
- **为什么是缺口**：`HSpace` 口径是**假命题**——`|x| = 1000` 时 `spaceBudget 1000 = 374`，而初始格局占 1000 格
  （`gapHSpaceReal_false_len1000`，`PvsNP/SavitchSpaceBudgetMono.lean:109`）。只能引 `HSpaceInp` / `GapHSpaceInpReal`
  （`hspaceInp_of_layers`，`PvsNP/SavitchHSpaceInput.lean:254`）。
- **要补什么**：`HSpaceInp` 的「任意带长」版本：任意 `w` 下整机跑 `k` 圈时带面实际读到的格集 ⊆ 某 `O(w)` 预算（机器层）。

---

## 5. 三道屏障收口（三档口径，严格分级）

> **口径来源：Gary 2026-12-03 21:14 亲定。** 三档不许混：
> ① 已证（无条件）／② 条件式／③ 未证（open problem）。
> 与 §1 表格的对照：表格的「带前提」= 定理有**显式假设**（§3 已登记）；本节的「无条件」= 定理结论**不依赖任何未证存在性**。
> 二者不矛盾：自然证明的两条例题假设 `hL/hsize/hI` 是定理自己的前提，不是 open problem。

### 档 1 · 已证（无条件）

| 屏障 | 定理 | 位置 | 说了什么 |
|---|---|---|---|
| 相对化 | **`barrier_relativization`** | `PvsNP/BarrierSummary.lean:45` | `∃ B, OracleP B ≠ OracleNP B`——BGS 分离半边，无条件 |
| 自然证明 | **`barrier_natural`** | `PvsNP/BarrierSummary.lean:68` | 定量版：该层密度 ∈ `[2^(-c·m), 1]`、补集 ≤ `½·2^(-c·m)`；`hsize` 真被消费 |
| 自然证明 | **`barrier_natural_codensity`** | `PvsNP/BarrierSummary.lean:81` | 补集形式：`C m` 的补集 ≤ `ε·2^(2^m)` |
| 自然证明 | **`barrier_natural_not_vacuous`** | `PvsNP/BarrierSummary.lean:92` | 前提集**不空**（`∃ C c n₀, IndistSmallDag C c n₀`），防「又造空定理」 |
| 账本 | **`barrier_collapse_not_relativizing`** | `PvsNP/BarrierSummary.lean:127` | 坍缩命题族本身**不**相对化——解释第三道为什么必须谈代数化 |

- 自然证明两条例题的**显式假设**（`hL` 大层 / `hsize` 小 DAG 测试 / `hI` (S) / `hne` 非空层）在 §3 = P? 不另立编号，见 `BarrierSummary.lean:68-91` 签名的六元前提；它们**不是**待证的 open problem。
- **不许说**：「自然证明屏障（RR 元定理）已证」。只证了**定量版的密度/补集界**（docstring 标题不夸大，`BarrierSummary.lean:60-63` 自述「没证什么」）。

### 档 2 · 条件式（不是无条件）

| 定理 | 位置 | 前提 | 结论 |
|---|---|---|---|
| **`barrier_algebrization`** | `PvsNP/BarrierSummary.lean:114` | `∃ A : List Bool → Bool, AlgCollapseWitness A ∧ OracleP A = OracleNP A` | `¬ Algebrizing sepStatement` |
| **`barrier_algebrization_dual`** | `PvsNP/BarrierSummary.lean:121` | `hAlg : Algebrizing sepStatement` | `¬ ∃ A, AlgCollapseWitness A ∧ OracleP A = OracleNP A`（排除一切代数坍缩世界） |

- **必须直说**：这是**条件式**，不是无条件。前提「存在代数坍缩世界」本库零结果。
- 底层条件式主定理：`algebrization_barrier_of_alg_collapse_world`（`AlgBarrierConditional.lean:160`）；
  逆否：`no_alg_collapse_of_algebrizing`（`:182`）。

### 档 3 · 未证（open problem）

| 名字 | 位置 | 状态 |
|---|---|---|
| **`alg_collapse_world_exists`** | `PvsNP/AlgBarrierConditional.lean:251` | **`def : Prop`，不是定理** |
| `unrestricted_collapse_barrier`（它的无条件形状） | `PvsNP/AlgBarrierConditional.lean:257` | **`def : Prop`，不是定理** |

- 内容：`∃ A, AlgCollapseWitness A ∧ OracleP A = OracleNP A`——「现有坍缩见证落不进 `algOracleBit` 的像」，**没人证过**。
- 按 `AlgBarrierConditional.lean` §8（`:237` 起）的登记写清：库里**既不假设它、也没写成定理、更没塞 axiom**；
  `AlgCollapseInstance.lean:126` 的 `missing_piece_iff` 只说明它等价于一条纯净的切片包含式（缺口收敛，不是证明）。
- 缺口 ⇒ 无条件形状的桥（方向检查，非成果）：`alg_collapse_world_exists_implies_unrestricted`（`:262`）。

### 本节结论口径（Gary 原话，逐字可用）

> 「步骤 2 的形式化状态：①无条件成立，②成立，③条件式成立 + 一条 open problem。三屏障中两道无条件、一道条件式，全部机器可检验。」

---

## 6. 数字总表（每个数标出处定理）

| 数 | 出处定理（grep 现查） | 含义 |
|---|---|---|
| **305** | `steps_bound_14`（`PvsNP/SavitchK14.lean:144`） | `total24 14 ≤ 305 * 14^2`（4 位线 `k=14` 的步数常数） |
| **12** | `steps_poly_w5`（`PvsNP/CapstoneW5.lean:193`）；紧例 `totalW5_one`（`:125`） | `totalW5 k ≤ 12 * k^2`，且 `totalW5 1 = 12`（常数取到 12 就紧） |
| **106** | `sizeBound_four`（`PvsNP/GeneralLocalRule.lean:110`） | 任意 4 输入规则每格 106 门 |
| **318** | `threeOneEight_ne_twentyseven`（`PvsNP/SpaceTimeDagGen.lean:337`）；`fullDagGen_size`（`:224`） | `106·1·(2·1+1) = 318`（`t=1` 的门数；不是 27，也不是 106） |
| **15** | `cap_four`（`PvsNP/BlockCeiling.lean:444`） | `2^4 − 1 = 15`，4 位块满值；4 位线只能到 `k ≤ 14` |
| **31** | `cap_five`（`PvsNP/BlockCeiling.lean:445`） | `2^5 − 1 = 31`，5 位块满值；5 位真机可跑到第 31 圈，收口在 30 |
| **11** | `scan_steps_eq_11`（`PvsNP/RewindInductive.lean:185`）；`min_band_width`（`BandPrecondition.lean:144`） | 回扫**恰好 11 步**（结构归纳，不再 `decide`）；也是带面最小非空白宽度 |
| **34** | `run34_C0`（`PvsNP/BandAnyWidth.lean:517`） | 4 位真机**一圈 34 步**（`run 34 (C 0) = C 1`） |
| **424** | `ledger_424`（`PvsNP/StepLedgerGap.lean:208`） | `prefixCost 5 31 = 417 + (trailOnesW 5 31 + 1) + 1`，实走 424 步 |
| **417** | `totalW5Edge`（`PvsNP/CapstoneW5.lean:172`） | 修正上界 `totalW5Edge = 417`（严格上界，不是实走值） |
| **7** | `gap_is_seven`（`PvsNP/StepLedgerGap.lean:218`） | `424 − 417 = 7`（端点圈多出的 7 步 = 6 + 1） |
| **14** | `capstone_k_le_14`（`PvsNP/SavitchK14.lean:130`） | 4 位线收口 `k ≤ 14`（`k+1 < 2^4`） |
| **30** | `capstone_w5`（`PvsNP/CapstoneW5.lean:113`） | 5 位线收口 `k ≤ 30`（`k ≤ 2^5 − 2`） |

补充（正文出现但不在 Gary 点名的 13 个数里）：`713` = `steps_14_exact`（`SavitchK14.lean:148`）`total24 14` 的精确步数；
`404` = `totalW5_thirty`（`CapstoneW5.lean:135`）`totalW5 30`；`127 / 2003` = `band_only_impossible` 的 `twin` 反例相位码（`BandAnyC.lean:359`、`num_127_ne_2003` `:382`）；
`84 / 116 / 110` = `MainTableW5.same_trace_both` 的轨迹串（`MainTableW5.lean:152`）。

---

## 7. 可复现命令清单（照抄可验）

```bash
cd ~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean
export PATH="$HOME/.elan/bin:$PATH"

# 0) 版本锚
git log --oneline -1               # 期望基线 24c5b03（A43 之后）
cat lean-toolchain lakefile.toml

# 1) 整库编译（最慢，一次性）
lake build                          # 期望 EXIT=0，0 error，0 warning

# 2) 逐章文件单独编译
lake env lean PvsNP/CollapseExactD0Final.lean       # §2 根
lake env lean PvsNP/Collapse.lean                   # §3 bgs_collapse
lake env lean PvsNP/RelativizationBarrier.lean      # §3 链条
lake env lean PvsNP/SliceGapProbe.lean              # §3 等价/单向链
lake env lean PvsNP/Verifier.lean                   # §4 分离
lake env lean PvsNP/QueryDiag.lean                  # §4 对角化（P2a）
lake env lean PvsNP/RelativizationAudit.lean        # §4 元定理审计（P2d）
lake env lean PvsNP/RelativizationPackage.lean      # §5 屏障一
lake env lean PvsNP/NaturalProofsPackage.lean       # §6 屏障二
lake env lean PvsNP/NaturalFix.lean                 # §6 去空化（P2b）
lake env lean PvsNP/BarrierSummary.lean             # §5 三道屏障总账（P2c）
lake env lean PvsNP/AlgBarrierConditional.lean      # §7 屏障三 + §5 缺口登记
lake env lean PvsNP/SavitchCapstone.lean            # §8 收口
lake env lean PvsNP/SavitchK14.lean                 # §8 k≤14
lake env lean PvsNP/SavitchBlockCapacity.lean       # §8 4 位断点
lake env lean PvsNP/BlockWidthBound.lean            # §8 位宽
lake env lean PvsNP/BlockWrap.lean                  # §8 归零算术（L15s）
lake env lean PvsNP/BlockWrapMachine.lean           # §8 归零接机器（L15v）
lake env lean PvsNP/BlockCeiling.lean               # §8 任意 w 天花板（L15aa）
lake env lean PvsNP/MainTableTrace.lean             # §8 端点圈一般版（L15ad）
lake env lean PvsNP/BandSuffices.lean               # §8 带面充分性
lake env lean PvsNP/BandAnyC.lean                   # §8 任意 c（L15t）
lake env lean PvsNP/BandAnyWidth.lean               # §8 任意带长（L15w）
lake env lean PvsNP/HeadStayBound.lean              # §8 头不出前 18 格（L15x）
lake env lean PvsNP/RewindInductive.lean            # §8 回扫结构归纳（L15z）
lake env lean PvsNP/ReadSetBound.lean               # §8 读集上界（L15u）
lake env lean PvsNP/Round15Stuck.lean               # §8 第 15 圈断点（L15y）
lake env lean PvsNP/CapstoneW5.lean                 # §8 5 位收口（L15ab）
lake env lean PvsNP/MainTableW5.lean                # §8 4/5 位同串（L15ag）
lake env lean PvsNP/StepLedgerGap.lean              # §8 步数账（L15ae）
lake env lean PvsNP/SavitchParamWidth.lean          # §8 参数化尝试（L15ac）
lake env lean PvsNP/GeneralLocalRule.lean           # §9 106 门
lake env lean PvsNP/SpaceTimeDagGen.lean            # §9 整图
lake env lean PvsNP/SpaceTimeDagGenEval.lean        # §9 整图语义
lake env lean PvsNP/PolySizeTheorem.lean            # §9 多项式规模
lake env lean PvsNP/TwoRoutesAgree.lean             # §9 交叉验证
lake env lean PvsNP/DagEndToEnd.lean                # §9 端到端（A43）

# 3) 公理审计（文件末尾自带 #print axioms，编译即打印）
lake env lean PvsNP/CollapseExactD0Final.lean | grep -A2 "print axioms" | tail -40
# 期望：每条 'depends on axioms: [propext, Classical.choice, Quot.sound]'
#       出现 sorryAx / 自定义 axiom 即失败

# 4) 名字存在性对账（防引用不存在的定理）
grep -n "theorem pspace_subset_OracleP_unconditional_final" PvsNP/CollapseExactD0Final.lean
grep -n "theorem bgs_collapse " PvsNP/Collapse.lean
grep -n "theorem bgs_separation" PvsNP/Verifier.lean
grep -n "theorem exists_oracle_diag" PvsNP/QueryDiag.lean
grep -n "theorem collapseFamily_not_relativizing" PvsNP/RelativizationAudit.lean
grep -n "theorem exists_collapse_of_sliceGap" PvsNP/RelativizationBarrier.lean
grep -n "theorem main_scope" PvsNP/RelativizationPackage.lean
grep -n "theorem no_natural_proof_for_Fast" PvsNP/NaturalProofsPackage.lean
grep -n "theorem headline_dedevacuated\|theorem not_vacuous" PvsNP/NaturalFix.lean
grep -n "theorem barrier_relativization\|theorem barrier_natural \|theorem barrier_algebrization" PvsNP/BarrierSummary.lean
grep -n "def alg_collapse_world_exists\|def unrestricted_collapse_barrier" PvsNP/AlgBarrierConditional.lean
grep -n "theorem savitch_capstone " PvsNP/SavitchCapstone.lean
grep -n "theorem capstone_k_le_14\|theorem steps_bound_14" PvsNP/SavitchK14.lean
grep -n "theorem capstone_w5 \|theorem steps_poly_w5\|theorem edge_gap" PvsNP/CapstoneW5.lean
grep -n "theorem suffices_any_c \|theorem band_only_impossible" PvsNP/BandAnyC.lean
grep -n "theorem halts_any_w\|theorem lap_chain_any_w" PvsNP/BandAnyWidth.lean
grep -n "theorem scan_steps_eq_11" PvsNP/RewindInductive.lean
grep -n "theorem lap_reads_bound\|theorem arbitrary_width_full" PvsNP/ReadSetBound.lean
grep -n "theorem end_lap_fails_general" PvsNP/BlockCeiling.lean
grep -n "theorem penultimate_general" PvsNP/MainTableTrace.lean
grep -n "theorem ledger_424\|theorem gap_is_seven\|theorem endpoint_rewind_premise_fails" PvsNP/StepLedgerGap.lean
grep -n "theorem wrap_at_cap" PvsNP/BlockWrap.lean
grep -n "theorem readout_eq_wrap" PvsNP/BlockWrapMachine.lean
grep -n "theorem total_general " PvsNP/SavitchLedgerGeneral.lean
grep -n "theorem gen_row_general" PvsNP/SpaceTimeDagGenEval.lean
grep -n "theorem polySpaceTimeDag" PvsNP/PolySizeTheorem.lean
grep -n "theorem dag_end_to_end" PvsNP/DagEndToEnd.lean

# 5) 证明「无 sorry / 无新 axiom」（只看被引文件）
grep -n "sorry\|admit" PvsNP/CollapseExactD0Final.lean PvsNP/RelativizationPackage.lean \
     PvsNP/NaturalProofsPackage.lean PvsNP/NaturalFix.lean PvsNP/BarrierSummary.lean \
     PvsNP/SavitchCapstone.lean PvsNP/SavitchK14.lean PvsNP/CapstoneW5.lean \
     PvsNP/BandAnyC.lean PvsNP/BandAnyWidth.lean PvsNP/ReadSetBound.lean \
     PvsNP/BlockWrap.lean PvsNP/BlockWrapMachine.lean PvsNP/BlockCeiling.lean \
     PvsNP/StepLedgerGap.lean PvsNP/SpaceTimeDagGenEval.lean PvsNP/PolySizeTheorem.lean \
     PvsNP/DagEndToEnd.lean
# 期望：无输出（注释里的说明文字需人工看一眼）
```

---

## 8. 21 张卡增量总账（`4445a80` 之后交卷，逐张对 commit）

| 卡 | commit | 文件 | 新增关键定理（`grep -n` 现查） | 改了什么 |
|---|---|---|---|---|
| L15r | `e7c2063` | `SavitchK14.lean` | `capstone_k_le_14:130` · `steps_bound_14:144` · `k14_lap_closes:99` | 圈数上限从 13 推到 **14**，`total24 14 ≤ 305·14²` |
| L15s | `32bea3f` | `BlockWrap.lean` | `wrap_at_cap:58` · `not_saturating:75` · `wrap_periodic:90` | 归零从「`w=4` 实测」升为**任意 `w` 的算术定理**（不饱和、周期 `2^w`） |
| L15t | `4b70bf8` | `BandAnyC.lean` | `bandOK_cfW_any:266` · `suffices_any_c:282` · `suffices_any_c_false:328` · `band_only_impossible:359` · `R24b_iff_R24p:114` | 任意带长 ≥18、任意 `c`+圈末检查点；**并把纯带面版证伪**（`127 vs 2003`） |
| L15u | `c1cb1aa` | `ReadSetBound.lean` | `lap_reads_bound:110` · `band_ok_follows:123` · `arbitrary_width_full:160` · `read_max_cLap:179` | 读集上界 ≤10 变成**具名假设** `ReadsWithin`（明说是假设），推出 `BandOK` 与任意带长 |
| L15v | `ec6edfc` | `BlockWrapMachine.lean` | `readout_eq_wrap:89` · `machine_at_cap:105` · `machine_not_saturating:117` | 块读数 = `wrap w k`，算术归零**接上真机** |
| L15w | `341f0c2` | `BandAnyWidth.lean` | `halts_any_w:596` · `lap_chain_any_w:609` | 任意带长 `11 ≤ w` 跑整圈 / 任意 `k` 圈（`k+1 < 15`） |
| L15x | `144c0eb` | `HeadStayBound.lean` | `R24b_any_width:247` · `cfW_stable:254` | run/加长交换引理；`R24b` 对任意 `w ≥ 18` |
| L15y | `3a0dcb9` | `Round15Stuck.lean` | `realLap_15_false:140` · `w4_normal_laps:213` · `w5_all_thirty_laps:190` · `C_17_eq_C_1:75` | 断点不在 17，在 `k=15` 写回丢位；`w=5` 跑到 31 圈 |
| L15z | `a455e98` | `RewindInductive.lean` | `scan_steps_eq_11:185` · `no_out_of_band:210` · `scanInv:53` | 回扫 11 步从 `decide` 变成**结构归纳** |
| L15aa | `f5fbf56` | `BlockCeiling.lean` | `end_lap_fails_general:304` · `run_top_lap_rej:258` · `top_read_general:328` | 任意 `w`：`¬ LapCloseable w (2^w−1)`，进位溢出真证 |
| L15ab | `2a2a0b3` | `CapstoneW5.lean` | `capstone_w5:113` · `totalW5_thirty:135` · `totalW5Edge:172` · `steps_poly_w5:193` | 5 位块收口 `k ≤ 30`，`totalW5 k ≤ 12k²`（C=12 实测紧） |
| L15ac | `07bb9b6` | `SavitchParamWidth.lean` | `one_lap_n:107` · `multi_lap_n:158` | 参数化宽度族 `W n`（`1≤n≤6`）单圈/多圈（**部分统一**，见缺口 3） |
| L15ad | `ecf5876` | `MainTableTrace.lean` | `penultimate_general:290` · `trace_general_w:205` | 端点圈一般版 `¬ LapCloseable w (2^w−2)`，真证 |
| L15ae | `1e0d9a9` + `fe8dd9c` | `StepLedgerGap.lean` | `endpoint_rewind_premise_fails:128` · `ledger_424:208` · `gap_decompose:191` · `gap_is_seven:218` | `424−417=7` 拆解；424 是严格上界；修正公式；**回卷前提机械证伪** |
| L15af | `97364c8` | `BandW5.lean` | 无定理，纯 `#eval`（19 行：31 个 `lapCostW 5` 值） | 5 位块任意带长实测（`BandOK`+整圈+`k` 圈，3 带长） |
| L15ag | `56df772` | `MainTableW5.lean` | `same_trace_both:152` · `penultimate_w5_thirty:114` | 4 位与 5 位同串 `116→…→84`，复用同一台机器 |
| A43 | `24c5b03` | `DagEndToEnd.lean` | `dag_poly_size:52` · `dag_eval_agrees:84` · `dag_end_to_end:103` | 任意 `f` 的 DAG 端到端一句（规模 + 语义） |
| P2a | `5c9ec17`（文件入库 commit；message 未标 P2a） | `QueryDiag.lean` | `exists_oracle_diag:237` | 对角化形式（BGS 分离半边的机器版） |
| P2b | `cdc6b17` | `NaturalFix.lean` | `headline_dedevacuated:60` · `headline_codensity:82` · `not_vacuous:95` | 自然证明去空化：`hsize` 真消费，定量密度/补集界 |
| P2c | `d0262a0` | `BarrierSummary.lean` | `barrier_relativization:45` · `barrier_natural:68` · `barrier_algebrization:114` · `barrier_collapse_not_relativizing:127` | 三道屏障总账，7 条 alias + 公理审计 |
| P2d | `d0a22a3` | `RelativizationAudit.lean` | `not_relativizing_iff_exists_counterexample:56` · `collapseFamily_not_relativizing:78` | 审计：`RelativizationBarrier.lean` **无**形式化相对化元定理，只到命题层最强形式 |

**统计**：16 张 L 卡 + A43 + P2a–P2d = **21 张，全部在库**；无一张 commit 查不到。
（P2a 的 card 文件未入库；产物 `QueryDiag.lean` 的入库 commit 是 `5c9ec17`，其 message 未写「P2a」，归属靠文件内容判断，已如实标注，不冒充。）

---

## 9. 计数与论文口径备忘（三条硬话，反复抄）

**计数（按 §1 表格逐行数，含小引理、「定义」行单列）**：**已证 96 条 / 带前提 50 条 / 定义 2 条 / 未证（open，登记）1 条 = 149 行**。
（旧表头写「53 已证 / 14 带前提」，但旧表逐行实为 63 / 32，与表头不一致；P2 按行重数。数字 `96 ≠ 53`。）

1. 标题/摘要**只能**写：「Lean 4 形式化的 BGS 方向塌缩定理 + 相对化屏障」。
2. 任何「`P ≠ NP`」「消除了相对化屏障」「去掉了 `UpspaceSliceGap`」都是假话——
   本库 `OPEN_GAPS.md` §0 专条：`def Gap : Prop` ≠ `theorem gap : Gap`。
3. 三道屏障范围分开写（三档见 §5）：
   - 相对化：**已形式化（无条件）**（`bgs_separation` / `barrier_relativization` + `RelativizationBarrier` 三字段）；
   - 自然证明：**已证、定量版**（`barrier_natural` + `barrier_natural_codensity` + `barrier_natural_not_vacuous`），
     **不是** RR 元定理「不存在任何自然证明」；
   - 代数化：**条件式**（`barrier_algebrization` / `_dual`），前提 `alg_collapse_world_exists` 是 **open problem**，
     库里既不假设、也没写成定理、更没塞 axiom。
