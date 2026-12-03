# PAPER_OUTLINE — 论文骨架（P1 卡产出）

> 仓库：`projects/frontier/p-vs-np-lean`　·　基线 HEAD：`32bea3f`（P1 开工时）
> 本文件只做**索引与骨架**：每个定理名、每个 `file:line` 都在仓库里 `grep` 核过，没有一条凭卡面文字编造。
> 只写本 md，不改任何 `.lean`；只 `git add PAPER_OUTLINE.md`。
> 注：L15s（`BlockWrap.lean`）、L15t（`BandAnyC.lean`）、L15u（`ReadSetBound.lean`）在 20:05–20:12 刚落库，本文件已按**落库后**的事实写。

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
- ❌「自然证明屏障已证」——只对一个具体属性 `Fast` 证了「不够 large」，不是「不存在任何自然证明」。
- ❌「代数化屏障已证」——是条件式，前提「存在代数坍缩世界」本库零结果。
- ❌「任意配置的写回已证」——只有 `BandOK` + 圈末检查点版本（`suffices_any_c`）；纯带面读数版本已被反例否掉（`band_only_impossible`，`BandAnyC.lean`）。

口径的机器对应物：`RelativizationPackage.main_scope`（`PvsNP/RelativizationPackage.lean:59`）。

---

## 1. 章节表

记号：**已证** = 无前提、无 `sorry`；**带前提** = 陈述有显式假设（假设解释见 §3）。

### §1 模型与定义层（无定理，只有定义）
`PSPACE`（`PvsNP/SpaceSim.lean:130`）· `OracleP`（`PvsNP/Relativization.lean:115`）·
`OracleNP`（`PvsNP/Relativization.lean:141`）· `SliceGapFor`（`PvsNP/TqbfRoute.lean:130`）·
`UpspaceSliceGap`（`PvsNP/Collapse.lean:109`）·
`Constructive`/`Useful`/`Large`（`PvsNP/NaturalProofsA29.lean:68/74/86`）·
`BandOK`（`PvsNP/BandPrecondition.lean:63`）· `BitTM`（`PvsNP/CellDagFamily.lean:61`）。

### §2 主定理：`PSPACE ⊆ P^{codeOracle2}`（无条件，全文的根）
| 引用 | 位置 | 状态 |
|---|---|---|
| **`pspace_subset_OracleP_unconditional_final : PSPACE ⊆ OracleP codeOracle2`** | `PvsNP/CollapseExactD0Final.lean:388` | **已证（根）** |
| `ExactGapSmallD_final : ExactGapSmallD` | `PvsNP/CollapseExactD0Final.lean:384` | 已证 |
| `printsExactQueryAt_const1`（`d≥3` 情形归约到 `d=0/2` 打印精确查询） | `PvsNP/CollapseExactD0Final.lean:344` | 已证 |
| `chain_gen_exact`（链式格局精确打印） | `PvsNP/CollapseExactD0Final.lean:240` | 已证（带 `hnz` 非零符号前提） |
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

### §6 屏障二：自然证明（只针对属性 `Fast`）
| 引用 | 位置 | 状态 |
|---|---|---|
| `structure NaturalProofsBarrier` | `PvsNP/NaturalProofsPackage.lean:42` | 定义 |
| `naturalProofsBarrier` | `PvsNP/NaturalProofsPackage.lean:53` | 已证 |
| `no_natural_proof_for_Fast : ¬ (Constructive Fast ∧ Useful Fast ∧ Large Fast)` | `PvsNP/NaturalProofsPackage.lean:64` | 已证 |
| `barrier_shape : (Constructive Fast ∧ Useful Fast) ∧ ¬ Large Fast` | `PvsNP/NaturalProofsPackage.lean:72` | 已证 |
| `not_large_all (n) (hn : 163 ≤ n) : ¬ LargeAt Fast n` | `PvsNP/NaturalDensityA31.lean:97` | 已证 |
| `not_large_general : ¬ Large Fast` | `PvsNP/NaturalDensityA31.lean:116` | 已证 |
| `barrier_natural` / `barrier_natural_codensity` / `barrier_natural_not_vacuous` | `PvsNP/BarrierSummary.lean:68/81/92` | 带前提 / 带前提 / 已证 |
| `natural_barrier_dag_minimal` | `PvsNP/NaturalMinimal.lean:141` | 带前提 |

### §7 屏障三：代数化（条件式）
| 引用 | 位置 | 状态 |
|---|---|---|
| `algebrization_barrier_of_alg_collapse_world`（∃ 代数坍缩世界 ⇒ 不可代数化） | `PvsNP/AlgBarrierConditional.lean:160` | 带前提 |
| `no_alg_collapse_of_algebrizing (hAlg : Algebrizing sepStatement)`（逆否） | `PvsNP/AlgBarrierConditional.lean:182` | 带前提 |
| `barrier_algebrization` | `PvsNP/BarrierSummary.lean:114` | 带前提 |

### §8 Savitch 机器链（工程层：块 / 圈 / 带面 / 位宽）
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
| `band_ok_main : BandOK cLap` | `PvsNP/BandPrecondition.lean:73` | 已证（`decide`） |
| `band_precondition_needed : ¬ BandOK sLap` | `PvsNP/BandPrecondition.lean:79` | 已证（`decide`） |
| `toy_short_band`（5 格玩具带长 5） | `PvsNP/BandPrecondition.lean:82` | 已证 |
| `band_ok_implies_rewind11 (c) (h : BandOK c)` | `PvsNP/BandPrecondition.lean:114` | 带前提 `BandOK` |
| `min_band_width (c) (h : BandOK c) : 11 ≤ bandWidth c` | `PvsNP/BandPrecondition.lean:144` | 带前提 |
| `band_ok_lap_holds_param (w) (18 ≤ w ≤ 22)` | `PvsNP/BandSuffices.lean:112` | 带前提（带长区间） |
| `band_ok_suffices (w) (18 ≤ w ≤ 22)` | `PvsNP/BandSuffices.lean:120` | 带前提 |
| `causal_chain`（前提→回扫 11→相位→整圈） | `PvsNP/BandSuffices.lean:159` | 已证 |
| `band_not_ok_breaks (c) (h : ¬ BandOK c)` | `PvsNP/BandSuffices.lean:172` | 带前提 |
| **`bandOK_cfW_any (w) (h : 18 ≤ w)`**（L15t：带长 ≥18 任意长） | `PvsNP/BandAnyC.lean`（行号随卡漂移，按名 grep） | 带前提 |
| **`suffices_any_c (c) (hok : BandOK c)`**（L15t：任意 `c` + 圈末检查点） | `PvsNP/BandAnyC.lean`（行号随卡漂移，按名 grep） | 带前提 `BandOK` |
| `lap_end_proj` | `PvsNP/BandAnyC.lean`（行号随卡漂移，按名 grep） | 已证 |
| **`suffices_any_c_false`**（L15t：朴素「任意 c」版本是假的） | `PvsNP/BandAnyC.lean`（行号随卡漂移，按名 grep） | 已证 |
| **`band_only_impossible`**（L15t：只靠带面读数定相位不可能；`twin` 反例） | `PvsNP/BandAnyC.lean`（行号随卡漂移，按名 grep） | 已证 |
| `R24b_iff_R24p`（二元投影 ⇔ 相位关系） | `PvsNP/BandAnyC.lean`（行号随卡漂移，按名 grep） | 已证 |
| **`savitch_capstone (w k) (hw) (h4 : w = 4) (hk : k+1 < 2^w - 1) (hband : BandOK (C k))`** | `PvsNP/SavitchCapstone.lean:123` | 带 3 前提 |
| `no_overflow (w k) (hk : k < 2^w)` | `PvsNP/SavitchCapstone.lean:138` | 带前提 |
| `prefixCost_le (w m) : prefixCost w m ≤ m * (2*w + 12)` | `PvsNP/SavitchCapstone.lean:143` | 已证 |
| `steps_poly (k) (hk : 1 ≤ k)` | `PvsNP/SavitchCapstone.lean:155` | 带前提 |
| `width_scales (w k) (hk0) (hk : k+1 < 2^w - 1)` | `PvsNP/SavitchCapstone.lean:173` | 带前提 |
| `w4_max_k (k) (hk : k+1 < 2^4 - 1) : k ≤ 13` | `PvsNP/SavitchCapstone.lean:182` | 带前提 |
| `savitch_capstone_w4 (k) (hk : k+1 < 2^4 - 1)` | `PvsNP/SavitchCapstone.lean:187` | 带前提 |
| `capstone_k_le_14 (w k) (hw) (h4 : w = 4) …`（L15r：上界推到 14） | `PvsNP/SavitchK14.lean:130` | 带前提 |
| `steps_bound_14 : total24 14 ≤ 305 * 14^2` | `PvsNP/SavitchK14.lean:144` | 已证 |
| `k14_lap_closes` | `PvsNP/SavitchK14.lean:99` | 已证（`decide`） |

### §9 空间-时间 DAG 编译（语义层：9 门 → 106 门 → 任意规则）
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
| `fullDagGen_wellformed (f t)` | `PvsNP/SpaceTimeDagGen.lean:292` | 已证 |
| `gen_block_eval` / `gen_prefix_eval` / `gen_row_general`（任意 `f` 的整图语义） | `PvsNP/SpaceTimeDagGenEval.lean:216/381/412` | 已证 |
| `fullDag_size : 9 * t * (2t+1)` | `PvsNP/SpaceTimeDagFull.lean:104` | 已证 |
| `block_eval` / `prefix_eval` / `layer_inv` / `row_general`（9 门版） | `PvsNP/SpaceTimeLayerInv.lean:246/438/466/478` | 已证 |
| `routes_agree` / `routes_agree_row`（两条路线逐格/整行相等） | `PvsNP/TwoRoutesAgree.lean:64/72` | 已证 |
| `size_poly : gates.length ≤ 18 * (t+1)^2` | `PvsNP/PolySizeTheorem.lean:51` | 已证 |
| `desc_poly : descBits t ≤ 324 * (t+1)^3` | `PvsNP/PolySizeTheorem.lean:106` | 已证 |
| `eval_poly (t)` | `PvsNP/PolySizeTheorem.lean:155` | 已证 |
| `polySpaceTimeDag : PolySpaceTimeDag`（三条常数打包） | `PvsNP/PolySizeTheorem.lean:178` | 已证 |

### §10 可复现性与公理审计
见下方 §5「可复现命令」。所有被引文件文末带 `#print axioms`，公理表 ⊆ `[propext, Classical.choice, Quot.sound]`。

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
        barrier_collapse_not_relativizing (BarrierSummary:127) 已证

  ══════════════════ 三道屏障（并列叙事，不是主链分支）══════════════════
  [屏障一 相对化] relativizationBarrier := ⟨ bgs_collapse,
                                            upspace_not_in_image (166),
                                            bounded_not_free (44) ⟩   → main_scope (59)
  [屏障二 自然证明] naturalProofsBarrier := ⟨ our_constructive, our_useful,
                                             not_large_all (97) ⟩  → no_natural_proof_for_Fast (64)
  [屏障三 代数化]  algebrization_barrier_of_alg_collapse_world (160)
                     ⇐ 前提：∃ 代数坍缩世界（本库未证存在）
                   no_alg_collapse_of_algebrizing (182) ⇐ 前提 Algebrizing

  ══════════════════ 工程层 / 语义层（支撑 §8 §9，非主链）══════════════════
  Savitch: reset_spec → total_general → savitch_capstone → capstone_k_le_14
           block_capacity → counts_iff_le_max → w_bits_limit → wrap_at_cap (BlockWrap:58)
           band_ok_main → band_ok_implies_rewind11 → bandOK_cfW_any (BandAnyC.lean)
                        → band_ok_lap_holds_param → band_ok_suffices
           twin 反例 → band_only_impossible (BandAnyC.lean)  ✗ 纯带面版不通
  DAG:     cellDagGen_value → nine_gates_only_one_rule → four_input_needs_more
           → anyRuleDag_ok → sizeBound_four=106 → fullDagGen_size → fullDagGen_wellformed
           → gen_row_general → size_poly/desc_poly/eval_poly → polySpaceTimeDag
           9 门版：fullDag_size → layer_inv → row_general → routes_agree（与截断机交叉验证）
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
| P4 | `Algebrizing sepStatement` | `PvsNP/AlgBarrierConditional.lean` | 屏障三「不可代数化」需「证明方法可代数化」假设 | 去掉后 `no_alg_collapse_of_algebrizing` 不成立；屏障三无无条件版本（`OPEN_GAPS.md` ③-3） |
| P5 | `∃ 代数坍缩世界` | `PvsNP/AlgBarrierConditional.lean:160` 假设位 | 条件式主定理一端 | 本库零结果证明其存在；去掉后屏障三只剩逆否形状 |
| P6 | `k + 1 < 15`（= `k < 2^4 - 1`） | `PvsNP/SavitchLedgerGeneral.lean:620` 等 | 4 位块最多表示 `0..15`；第 15 圈进位冲出第 4 位 | 去掉后 `total_general`/`savitch_capstone` 在 `k=15` 失效：块绕回 `0`，`C 16 = C 0`（`:103`） |
| P7 | `BandOK c`（带面 ≥ 11 格非空白） | `PvsNP/BandPrecondition.lean:63` | 写回靠「回扫撞空白」停；11 格非空白才走满 11 步，时间才对齐 | 去掉后回扫只走 1 步（5 格玩具），相位错开，整圈不保持（`band_not_ok_breaks`） |
| P8 | `18 ≤ w ≤ 22`（L15q）→ `18 ≤ w`（L15t） | `PvsNP/BandSuffices.lean:112` / `PvsNP/BandAnyC.lean` | 充分性 Originally 只在 5 个带长 `decide`；L15t 已推到任意 `w ≥ 18`（结构层+圈末投影） | 去掉下界 `18` 就退回「带面 < 11」的反例域 |
| P9 | `w = 4` | `PvsNP/SavitchCapstone.lean:123` 的 `h4` | 整机运行定理只在 4 位块上建立 | 去掉后 `savitch_capstone` 对一般 `w` 无陈述；一般 `w` 只有算术层 `width_scales` |
| P10 | `BitTM.δ_selector`（9 门只能算一个 δ） | `PvsNP/CellDagFamily.lean:61` + `GateCountBound:39` | 9 门表把 `δ` 钉死成 `if halt then c else if heq then ¬c else c` | 去掉后 9 门/格会被误读成一般结论；A39 已机检 `four_input_needs_more`（9 门覆盖 256/65536） |
| P11 | 圈末检查点（`BandAnyC` 的 `suffices_any_c` 额外条件） | `PvsNP/BandAnyC.lean`（行号随卡漂移，按名 grep） | 任意 `c` 的写回只在「落在圈末检查点」时成立 | 去掉后就是 `suffices_any_c_false`：带同一带面的 `cBad` 跑完 34 步不在检查点 |

---

## 4. 三条未闭合缺口（现状，逐条）

### 缺口 1 · 任意配置 `c` 的写回 → **已二元化，弱版被证伪**
- **已做（L15t，`PvsNP/BandAnyC.lean`）**：
  - `suffices_any_c (c) (hok : BandOK c)`（`:226`）——任意 `c`、任意带长、偏移 10 之后任意内容，**只要落在圈末检查点**，写回就成立；
  - `bandOK_cfW_any (w) (18 ≤ w)`（`:210`）——把带长从 L15q 的 `18..22` 推到**任意 `≥ 18`**；
  - `R24b_iff_R24p`（`:113`）——把相位关系降到二元投影，这是「任意 c」能做成的关键重述。
- **已证伪**：`suffices_any_c_false`——朴素「任意 `c` 只要 `BandOK` 就写回」是**假**的；
  `band_only_impossible`（`:297`）——**只靠带面读数决定相位不可能**，反例 `twin`（`twin_band` 与 `cLap` 带面逐字相同，但 `twin_phase` 相位 = `.scan`、code = 2003）。
- **结论口径**：论文写「任意带长 ≥ 18、圈末检查点版本已证；纯带面版本有反例」。**不能**写「任意配置已证」。

### 缺口 2 · 任意带长的「读集」上界 → **已降为具名假设 `ReadsWithin`（L15u）**
- **L15u 增量（`PvsNP/ReadSetBound.lean`）**：`lap_reads_bound (h : ReadsWithin c)`（`:110`）·
  `band_ok_follows (h : ReadsWithin c) : BandOK c`（`:123`）·
  `arbitrary_width_full (w) (h : ReadsWithin cLap) (h18 : 18 ≤ w)`（`:160`）·
  `readsWithin_cLap`（`:175`，`decide`）· `read_max_cLap = 10`（`:179`）· `read_max_sLap = 11`（`:185`，玩具反例）· `toy_exceeds_bound`（`:193`）。
  **诚实边界**：`ReadsWithin` 是**假设不是定理**——本库没有「δ 表读偏移」这一层符号对象，纯偏移界推不出 `BandOK`（带全空白时读数也 ≤ 10）。真机成立性靠 `#eval` 实测（`read_max_cLap = 10`）。
- **仍缺**：`prefixCost_le (w m) : prefixCost w m ≤ m * (2*w + 12)`（`SavitchCapstone:143`）给了**线性**上界；
  但 `savitch_capstone` 本体把 `w = 4` 写死（`h4 : w = 4`）；一般 `w` 只有 `width_scales`（带前提 `k+1 < 2^w - 1`）。
- **没证**：任意 `w` 下「整机跑 `k` 圈时带面实际读到的格集 ⊆ 某 `O(w)` 预算」这条**机器层**上界，
  即 `HSpaceInp` 口径（`PvsNP/SavitchHSpaceInput.lean:254 hspaceInp_of_layers`）的「任意带长」版本。
- **口径警告**：旧 `HSpace` 是**假命题**——`|x|=1000` 时 `spaceBudget 1000 = 374`，而初始格局占 1000 格
  （`gapHSpaceReal_false_len1000`，`PvsNP/SavitchSpaceBudgetMono.lean:109`）。只能引 `HSpaceInp` / `GapHSpaceInpReal`。

### 缺口 3 · 溢出归零 → **算术层已闭合，机器层只有 `w=4`**
- **算术层（L15s，`PvsNP/BlockWrap.lean`，已闭合）**：
  `wrap_at_cap (w) (hw : 0 < w) : wrap w (2^w) = 0`（`:58`）· `not_saturating`（`:75`，不饱和，是真绕回）·
  `wrap_periodic`（`:90`）· `four_bits_capacity`（`BlockWidthBound:86`）· `counts_iff_le_max`（`:39`）· `w_bits_limit`（`:45`）。
- **机器层（只有 `w=4` 实例）**：`wb15_wraps`（`SavitchBlockCapacity:72`，`15 → 0`）·
  `block_after_15_ne_15`（`:79`）· `round15_stuck`（`:90`）· `C_16_eq_C_0`（`:103`，`k=16` 与 `k=0` 不可区分）。
- **没证**：一般 `w` 的**真机**归零（`realTM24.run` 在 `k = 2^w - 1` 那一圈的实际配置），不是算术 `wrap`。
- **边界**：`capstone_k_le_14`（`SavitchK14:130`）把上界推到 14，`steps_14_exact = 713`；但 `k ≥ 15` 仍是「前提挡住」，不是「机器行为已证」。

---

## 5. 可复现命令清单（照抄可验）

```bash
cd ~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean
export PATH="$HOME/.elan/bin:$PATH"

# 0) 版本锚
git log --oneline -1               # 期望基线 32bea3f 或其后
cat lean-toolchain lakefile.toml

# 1) 整库编译（最慢，一次性）
lake build                          # 期望 EXIT=0，0 error，0 warning

# 2) 逐章文件单独编译
lake env lean PvsNP/CollapseExactD0Final.lean       # §2 根
lake env lean PvsNP/Collapse.lean                   # §3 bgs_collapse
lake env lean PvsNP/RelativizationBarrier.lean      # §3 链条
lake env lean PvsNP/SliceGapProbe.lean              # §3 等价/单向链
lake env lean PvsNP/Verifier.lean                   # §4 分离
lake env lean PvsNP/RelativizationPackage.lean      # §5 屏障一
lake env lean PvsNP/NaturalProofsPackage.lean       # §6 屏障二
lake env lean PvsNP/AlgBarrierConditional.lean      # §7 屏障三
lake env lean PvsNP/SavitchCapstone.lean            # §8 收口
lake env lean PvsNP/SavitchK14.lean                 # §8 k≤14
lake env lean PvsNP/BandSuffices.lean               # §8 带面充分性
lake env lean PvsNP/BandAnyC.lean                   # §8 任意 c（L15t）
lake env lean PvsNP/BlockWidthBound.lean            # §8 位宽
lake env lean PvsNP/BlockWrap.lean                  # §8 归零（L15s）
lake env lean PvsNP/GeneralLocalRule.lean           # §9 106 门
lake env lean PvsNP/SpaceTimeDagGen.lean            # §9 整图
lake env lean PvsNP/SpaceTimeDagGenEval.lean        # §9 整图语义
lake env lean PvsNP/PolySizeTheorem.lean            # §9 多项式规模
lake env lean PvsNP/TwoRoutesAgree.lean             # §9 交叉验证

# 3) 公理审计（文件末尾自带 #print axioms，编译即打印）
lake env lean PvsNP/CollapseExactD0Final.lean | grep -A2 "print axioms" | tail -40
# 期望：每条 'depends on axioms: [propext, Classical.choice, Quot.sound]'
#       出现 sorryAx / 自定义 axiom 即失败

# 4) 名字存在性对账（防引用不存在的定理）
grep -n "theorem pspace_subset_OracleP_unconditional_final" PvsNP/CollapseExactD0Final.lean
grep -n "theorem bgs_collapse " PvsNP/Collapse.lean
grep -n "theorem bgs_separation" PvsNP/Verifier.lean
grep -n "theorem exists_collapse_of_sliceGap" PvsNP/RelativizationBarrier.lean
grep -n "theorem main_scope" PvsNP/RelativizationPackage.lean
grep -n "theorem no_natural_proof_for_Fast" PvsNP/NaturalProofsPackage.lean
grep -n "theorem algebrization_barrier_of_alg_collapse_world" PvsNP/AlgBarrierConditional.lean
grep -n "theorem savitch_capstone " PvsNP/SavitchCapstone.lean
grep -n "theorem suffices_any_c \|theorem band_only_impossible" PvsNP/BandAnyC.lean
grep -n "theorem wrap_at_cap" PvsNP/BlockWrap.lean
grep -n "theorem total_general " PvsNP/SavitchLedgerGeneral.lean
grep -n "theorem gen_row_general" PvsNP/SpaceTimeDagGenEval.lean
grep -n "theorem polySpaceTimeDag" PvsNP/PolySizeTheorem.lean

# 5) 证明「无 sorry / 无新 axiom」（只看被引文件）
grep -n "sorry\|admit" PvsNP/CollapseExactD0Final.lean PvsNP/RelativizationPackage.lean \
     PvsNP/NaturalProofsPackage.lean PvsNP/SavitchCapstone.lean PvsNP/BandAnyC.lean \
     PvsNP/BlockWrap.lean PvsNP/SpaceTimeDagGenEval.lean PvsNP/PolySizeTheorem.lean
# 期望：无输出（注释里的说明文字需人工看一眼）
```

---

## 6. 卡面增量（20:05–20:12 刚落库，写作时按此更新）

| 卡 | 文件 | 关键定理 | 改了什么 |
|---|---|---|---|
| L15s | `PvsNP/BlockWrap.lean` | `wrap_at_cap:58` / `not_saturating:75` / `wrap_periodic:90` | 归零从「`w=4` 实测」升级为**任意 `w` 的算术定理**（不饱和） |
| L15t | `PvsNP/BandAnyC.lean` | `bandOK_cfW_any` / `suffices_any_c` / `suffices_any_c_false` / `band_only_impossible` / `R24b_iff_R24p` | 任意带长 ≥18、任意 `c`+圈末检查点；**并把纯带面版证伪**（`twin` 反例） |
| L15u | `PvsNP/ReadSetBound.lean` | `lap_reads_bound:110` / `band_ok_follows:123` / `arbitrary_width_full:160` / `read_max_cLap:179` | 读集上界 ≤10 变成可引用前提 `ReadsWithin`（明说是假设），推出 `BandOK` 与任意带长 |

三卡都零 `sorry`/零 `axiom`，均只新增文件、未改旧文件。

---

## 7. 论文写作口径备忘（三条硬话，反复抄）

1. 标题/摘要**只能**写：「Lean 4 形式化的 BGS 方向塌缩定理 + 相对化屏障」。
2. 任何「`P ≠ NP`」「消除了相对化屏障」「去掉了 `UpspaceSliceGap`」都是假话——
   本库 `OPEN_GAPS.md` §0 专条：`def Gap : Prop` ≠ `theorem gap : Gap`。
3. 三道屏障范围分开写：
   - 相对化：**已形式化**（`bgs_separation` 无条件 + `RelativizationBarrier` 三字段）；
   - 自然证明：**只对一个属性实例 `Fast`**，不是「所有自然证明」；
   - 代数化：**条件式**，前提「代数坍缩世界存在」在本库零结果。
