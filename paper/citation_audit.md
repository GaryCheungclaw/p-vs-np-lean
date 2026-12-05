# 引文审计：paper/ 中定理名的存在性与公理核查

生成日期：2026-12-05
范围：`paper/LEDGER.md`、`paper/WIDTH_ASSESSMENT.md`、`paper/CAPACITY_SECTION.md`、`paper/LADDER.md`、`paper/ARTIFACT.md`
方法：正则抽取反引号内形如 `xxx_yyy` 的标识符 → 在 `PvsNP/*.lean` 的全部顶层声明（theorem/lemma/def/abbrev/structure/inductive）索引中精确匹配。
**不采信文档自报的文件:行号**，表一「文件:行号」一律为本次 grep 实际命中位置。

## 结论摘要

| 项 | 数量 |
|---|---|
| 抽取到的不同标识符 | 419 |
| 命中 theorem/lemma | 407 |
| 命中的是 def（非定理） | 6 |
| 完全找不到 | 6 |
| 其中真正的「引用造假」（内容也不存在） | **0** |
| 其中「名字写错/记号/策略/已声明废弃名」 | 6 |

6 个找不到里只有 **1 个是文档笔误**：`CAPACITY_SECTION.md` 引用的 `nb_le_of_definableN` 在代码中不存在，
实际机检名为 `nb_le_of_definable`（n=7 版本：`PvsNP/Width3Capacity7.lean:83`）。所述事实为真，名字错。

其余 5 个不是 Lean 名：`S_T`、`Q_7` 是数学记号；`norm_num`、`native_decide` 是策略；
`flatten_same_gate` 是任务书旧称，`LADDER.md:87` 自己就写明「代码中不存在该名，实际为 `evalC_norm`/`sizeC_norm`」。

## 表一：存在性全表（419 条）

| # | 定理名 | 文件:行号 | 种类 | 状态 | 出处文档 |
|---|---|---|---|---|---|
| 1 | `A10_card` | `Width3Capacity10Witness.lean:85` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 2 | `A12_subset_OddSetN` | `Width3Capacity12Witness.lean:127` | theorem | ✅ | LEDGER.md |
| 3 | `A8_card` | `Width3Capacity8Witness.lean:80` | theorem | ✅ | ARTIFACT.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 4 | `A8_odd` | `Width3Capacity8Witness.lean:77` | theorem | ✅ | LEDGER.md |
| 5 | `A9_card` | `Width3Capacity9Witness.lean:78` | theorem | ✅ | ARTIFACT.md, LADDER.md, LEDGER.md |
| 6 | `A9_odd` | `Width3Capacity9Witness.lean:82` | theorem | ✅ | LEDGER.md |
| 7 | `A9_subset_OddSetN` | `Width3Capacity9Witness.lean:100` | theorem | ✅ | LEDGER.md |
| 8 | `Corollary_DNF_to_depth` | `SwitchingStatement.lean:93` | def | ⚠️ 仅 def | ARTIFACT.md, LEDGER.md |
| 9 | `Corollary_iterated` | `SwitchingStatement.lean:121` | def | ⚠️ 仅 def | ARTIFACT.md, LEDGER.md |
| 10 | `Corollary_parity` | `SwitchingStatement.lean:139` | def | ⚠️ 仅 def | ARTIFACT.md, LEDGER.md |
| 11 | `Definable3_7` | `Width3Capacity7.lean:78` | def | ⚠️ 仅 def | WIDTH_ASSESSMENT.md |
| 12 | `EH00_card` | `Width3Capacity10Face.lean:64` | theorem | ✅ | ARTIFACT.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 13 | `EH01_card` | `Width3Capacity10Face.lean:65` | theorem | ✅ | ARTIFACT.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 14 | `EvenSet6_card` | `Width3Capacity6.lean:33` | theorem | ✅ | LEDGER.md, WIDTH_ASSESSMENT.md |
| 15 | `Gap_PolyTimeDecider` | `AdvantageBarrier.lean:155` | def | ⚠️ 仅 def | ARTIFACT.md |
| 16 | `OddSet6_card` | `Width3Capacity6.lean:32` | theorem | ✅ | LEDGER.md |
| 17 | `OddSet7_card` | `Width3Capacity7.lean:40` | theorem | ✅ | LADDER.md |
| 18 | `OddSetN_9_card` | `Width3Capacity9Witness.lean:103` | theorem | ✅ | LEDGER.md |
| 19 | `Q_7` | `—` | — | ❌ 未找到 | LEDGER.md |
| 20 | `S_T` | `—` | — | ❌ 未找到 | LADDER.md, LEDGER.md |
| 21 | `Sset_card` | `Width3Capacity8Face47Card.lean:182` | theorem | ✅ | ARTIFACT.md, CAPACITY_SECTION.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 22 | `accOdd_card_le` | `NatWidth2Structural.lean:172` | lemma | ✅ | ARTIFACT.md, LADDER.md |
| 23 | `accOdd_eq_half_of_carrier` | `SubcubeHalf.lean:244` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 24 | `all_filter_var` | `CanonicalTreeBase.lean:210` | lemma | ✅ | LEDGER.md |
| 25 | `all_map_cons` | `TreeToDnfCnf.lean:150` | lemma | ✅ | LEDGER.md |
| 26 | `alt_normA` | `NatWidth2Bridge.lean:187` | lemma | ✅ | LADDER.md |
| 27 | `and3_approx_no_gain` | `ApproxTable.lean:250` | theorem | ✅ | LADDER.md |
| 28 | `and3_separation_fails` | `ApproxTable.lean:239` | theorem | ✅ | LADDER.md |
| 29 | `and_degree` | `AndDegree.lean:258` | theorem | ✅ | ARTIFACT.md |
| 30 | `any_map_cons` | `TreeToDnfCnf.lean:74` | lemma | ✅ | LEDGER.md |
| 31 | `applyDNF_comp` | `RestrictionComp.lean:273` | theorem | ✅ | LEDGER.md |
| 32 | `applyDNF_cons_kill` | `RestrictionComp.lean:160` | lemma | ✅ | LEDGER.md |
| 33 | `applyDNF_cons_pos` | `RestrictionComp.lean:177` | lemma | ✅ | LEDGER.md |
| 34 | `applyDNF_cons_true` | `RestrictionComp.lean:168` | lemma | ✅ | LEDGER.md |
| 35 | `applyDNF_correct` | `RestrictionBase.lean:170` | theorem | ✅ | ARTIFACT.md, LEDGER.md |
| 36 | `applyDNF_iter` | `RestrictionComp.lean:280` | theorem | ✅ | LEDGER.md |
| 37 | `applyDNF_union` | `RestrictionComp.lean:191` | theorem | ✅ | LEDGER.md |
| 38 | `applyTermR_comp` | `RestrictionComp.lean:267` | theorem | ✅ | LEDGER.md |
| 39 | `applyTermR_cons_none` | `RestrictionComp.lean:67` | lemma | ✅ | LEDGER.md |
| 40 | `applyTermR_cons_some` | `RestrictionComp.lean:74` | lemma | ✅ | LEDGER.md |
| 41 | `applyTermR_union` | `RestrictionComp.lean:86` | theorem | ✅ | LEDGER.md |
| 42 | `badCount_eq_zero_of_width_le` | `SwitchingInstance.lean:117` | theorem | ✅ | LEDGER.md |
| 43 | `badCount_le_unassigned` | `SwitchingInstance.lean:106` | lemma | ✅ | LEDGER.md |
| 44 | `badCount_three_one_le` | `SwitchingInstance.lean:141` | theorem | ✅ | LEDGER.md |
| 45 | `badEventB_iff` | `SurvivalUnionBound.lean:149` | lemma | ✅ | LEDGER.md |
| 46 | `badWeight_le_perTermSum` | `SwitchingPerTerm.lean:49` | theorem | ✅ | LEDGER.md |
| 47 | `badWeight_le_sum` | `SurvivalUnionBound.lean:238` | theorem | ✅ | LEDGER.md |
| 48 | `bad_all_none` | `SwitchingInstance.lean:230` | theorem | ✅ | LEDGER.md |
| 49 | `bad_imp_unassigned` | `SwitchingInstance.lean:96` | lemma | ✅ | LEDGER.md |
| 50 | `barrier_minimal_gap` | `AdvantageBarrierCircuit.lean:98` | theorem | ✅ | LADDER.md |
| 51 | `barrier_minimal_gap_nonvacuous` | `AdvantageBarrierCircuit.lean:130` | theorem | ✅ | LADDER.md |
| 52 | `best_cover_bound` | `CoverTradeoff.lean:51` | theorem | ✅ | LADDER.md |
| 53 | `bitN_flip_ne` | `PigeonholeN.lean:34` | theorem | ✅ | LEDGER.md |
| 54 | `bitN_flip_same` | `PigeonholeN.lean:49` | theorem | ✅ | LEDGER.md |
| 55 | `bitN_le_one` | `PigeonholeN.lean:61` | theorem | ✅ | LEDGER.md |
| 56 | `bitN_two_pow` | `Width3Capacity8Face47.lean:43` | theorem | ✅ | LEDGER.md |
| 57 | `bitN_zero` | `Width3Capacity8Face47.lean:37` | theorem | ✅ | LEDGER.md |
| 58 | `bitN_zero_le_one` | `PigeonholeHalf.lean:48` | theorem | ✅ | LEDGER.md |
| 59 | `bit_flip_ne` | `Width3Capacity7.lean:51` | theorem | ✅ | LEDGER.md |
| 60 | `bit_lt_two` | `Width3Capacity7Face.lean:51` | theorem | ✅ | LEDGER.md |
| 61 | `both_sides_sharp` | `CnfSharp.lean:193` | theorem | ✅ | LADDER.md |
| 62 | `bound_at_five` | `PigeonholeN.lean:301` | theorem | ✅ | LADDER.md, LEDGER.md |
| 63 | `bound_at_four` | `PigeonholeN.lean:300` | theorem | ✅ | LADDER.md, LEDGER.md |
| 64 | `bound_at_seven` | `PigeonholeN.lean:303` | theorem | ✅ | LADDER.md, LEDGER.md |
| 65 | `bound_at_six` | `PigeonholeN.lean:302` | theorem | ✅ | LADDER.md, LEDGER.md |
| 66 | `boundary_numbers` | `Boundary.lean:93` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 67 | `brute_decides_true` | `BruteForceNonConstructive.lean:84` | theorem | ✅ | LEDGER.md |
| 68 | `brute_not_exp` | `BruteForceNonConstructive.lean:92` | theorem | ✅ | LEDGER.md |
| 69 | `canonDnf4_and_true` | `CoverageWitness.lean:58` | def | ⚠️ 仅 def | ARTIFACT.md, LADDER.md |
| 70 | `canonDnf4_depth` | `CoverageWitness.lean:50` | lemma | ✅ | ARTIFACT.md |
| 71 | `canonTreeAux_correct` | `CanonicalTree.lean:87` | theorem | ✅ | LEDGER.md |
| 72 | `canonTreeAux_depth` | `CanonicalTree.lean:157` | theorem | ✅ | LEDGER.md |
| 73 | `canonTree_correct` | `CanonicalTree.lean:236` | theorem | ✅ | LEDGER.md |
| 74 | `canonTree_depth_le` | `CanonicalTree.lean:243` | theorem | ✅ | LEDGER.md |
| 75 | `cap10_le_152` | `Width3Capacity10Face.lean:230` | theorem | ✅ | ARTIFACT.md, CAPACITY_SECTION.md, LADDER.md, WIDTH_ASSESSMENT.md |
| 76 | `cap11_le_278` | `Width3Capacity11Face.lean:230` | theorem | ✅ | ARTIFACT.md, CAPACITY_SECTION.md, LADDER.md, WIDTH_ASSESSMENT.md |
| 77 | `cap12_le_512` | `Width3Capacity12Face.lean:227` | theorem | ✅ | CAPACITY_SECTION.md, LEDGER.md |
| 78 | `cap13_le_944` | `Width3Capacity13Face.lean:226` | theorem | ✅ | CAPACITY_SECTION.md, LEDGER.md |
| 79 | `cap6_le` | `Width3Capacity6.lean:148` | theorem | ✅ | LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 80 | `cap7_le` | `Width3Capacity7.lean:156` | theorem | ✅ | LADDER.md |
| 81 | `cap7_le_26` | `Width3Capacity7Face.lean:180` | theorem | ✅ | LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 82 | `cap8_le_47` | `Width3Capacity8Face47.lean:157` | theorem | ✅ | ARTIFACT.md, CAPACITY_SECTION.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 83 | `cap8_le_48` | `Width3Capacity8Face.lean:195` | theorem | ✅ | ARTIFACT.md, CAPACITY_SECTION.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 84 | `cap9_le_84` | `Width3Capacity9Face.lean:196` | theorem | ✅ | ARTIFACT.md, CAPACITY_SECTION.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 85 | `capacity_le_eight` | `Width3Capacity5Eq.lean:29` | theorem | ✅ | ARTIFACT.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 86 | `capacity_le_four` | `TermCapacity.lean:132` | theorem | ✅ | LADDER.md |
| 87 | `capacity_le_uncond` | `MajorityParity.lean:255` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 88 | `card_T_ne` | `PigeonholeHalf.lean:102` | theorem | ✅ | LEDGER.md |
| 89 | `card_T_zero` | `PigeonholeHalf.lean:72` | theorem | ✅ | LEDGER.md |
| 90 | `card_le` | `MajorityParity.lean:169` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 91 | `card_le_div_of_definableN` | `PigeonholeN.lean:291` | theorem | ✅ | LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 92 | `card_le_of_definableN` | `PigeonholeN.lean:269` | theorem | ✅ | LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 93 | `carrier_card` | `SubcubeHalf.lean:88` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 94 | `chosen_mem` | `CanonicalTreeBase.lean:55` | lemma | ✅ | LEDGER.md |
| 95 | `circuit_parity_implies_wide` | `CircuitDnfBridge.lean:270` | theorem | ✅ | LEDGER.md |
| 96 | `cnf3_lower_uncond` | `Depth3LowerCNF.lean:39` | theorem | ✅ | LADDER.md |
| 97 | `cnf3_parity_lower4` | `Cnf3Parity.lean:235` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 98 | `cnf_bound_sharp_n3` | `CnfParity.lean:313` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 99 | `cnf_lower_from_dnf` | `Duality.lean:237` | theorem | ✅ | ARTIFACT.md |
| 100 | `cnf_size_lower_sharp` | `CnfSharp.lean:106` | theorem | ✅ | LADDER.md |
| 101 | `compatible_extend` | `RestrictionBase.lean:48` | lemma | ✅ | LEDGER.md |
| 102 | `compose_none_of_not_agree` | `RestrictionComp.lean:35` | theorem | ✅ | LEDGER.md |
| 103 | `compose_spec` | `RestrictionComp.lean:27` | theorem | ✅ | LEDGER.md |
| 104 | `constructive_trivial` | `NaturalProofsMechanism.lean:66` | theorem | ✅ | LEDGER.md |
| 105 | `count_bound_degenerates` | `Width3Capacity.lean:284` | theorem | ✅ | ARTIFACT.md, LADDER.md, WIDTH_ASSESSMENT.md |
| 106 | `count_lower_bound` | `Depth3LowerGeneral.lean:129` | theorem | ✅ | ARTIFACT.md |
| 107 | `cover_of_concrete` | `CoverTradeoff.lean:132` | theorem | ✅ | LADDER.md |
| 108 | `coverage_bridge` | `NatWidth2Bridge.lean:273` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 109 | `coverage_nonempty` | `CoverageWitness.lean:90` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 110 | `coveredN_four` | `EvenCovered.lean:148` | theorem | ✅ | LEDGER.md |
| 111 | `defaultFin_val` | `CanonicalTree.lean:227` | lemma | ✅ | LEDGER.md |
| 112 | `definable3N_four` | `EvenCovered.lean:151` | theorem | ✅ | LEDGER.md |
| 113 | `definable_of_term` | `Width3Capacity7.lean:189` | theorem | ✅ | LADDER.md, LEDGER.md |
| 114 | `degenerate_n5_sharp` | `Width3Capacity5Eq.lean:167` | theorem | ✅ | ARTIFACT.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 115 | `degenerate_n6` | `Width3Capacity6.lean:216` | theorem | ✅ | LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 116 | `degenerate_n7` | `Width3Capacity7.lean:225` | theorem | ✅ | LADDER.md |
| 117 | `degree_comp` | `ModThreeDegreeComp.lean:51` | theorem | ✅ | ARTIFACT.md, LADDER.md, WIDTH_ASSESSMENT.md |
| 118 | `degree_comp_two` | `ModThreeDegreeComp.lean:59` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 119 | `degree_size_tradeoff` | `DegreeVsSize.lean:234` | theorem | ✅ | ARTIFACT.md |
| 120 | `demorgan3_dnf` | `Cnf3Parity.lean:122` | theorem | ✅ | ARTIFACT.md |
| 121 | `demorgan_eval` | `Duality.lean:81` | theorem | ✅ | ARTIFACT.md |
| 122 | `depth2_bound_false_at_zero` | `Boundary.lean:274` | theorem | ✅ | LADDER.md |
| 123 | `depth2_n1_sharp` | `Boundary.lean:284` | theorem | ✅ | LADDER.md |
| 124 | `depth2_not_iff_dnf` | `Target.lean:295` | theorem | ✅ | ARTIFACT.md |
| 125 | `depth3_all_gates_uncond` | `Depth3AllGates.lean:305` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 126 | `depth3_all_shapes` | `Depth3Normalize.lean:315` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 127 | `depth3_bound_false_at_zero` | `Boundary.lean:128` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 128 | `depth3_lower_general` | `Depth3LowerGeneral.lean:153` | theorem | ✅ | LADDER.md |
| 129 | `depth3_lower_sharp` | `MajorityParity.lean:293` | theorem | ✅ | ARTIFACT.md, LADDER.md, WIDTH_ASSESSMENT.md |
| 130 | `depth3_lower_sharp_pos` | `Boundary.lean:141` | theorem | ✅ | LADDER.md |
| 131 | `depth3_lower_uncond` | `MajorityParity.lean:312` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 132 | `dim_le_half` | `MajorityParity.lean:89` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 133 | `dnfEval_append` | `CircuitDnfBridge.lean:53` | theorem | ✅ | LEDGER.md |
| 134 | `dnfEval_congr` | `Dnf.lean:108` | theorem | ✅ | CAPACITY_SECTION.md |
| 135 | `dnfEval_of_any_isEmpty` | `CanonicalTree.lean:29` | lemma | ✅ | LEDGER.md |
| 136 | `dnf_degree_le` | `DegreeVsSize.lean:225` | theorem | ✅ | ARTIFACT.md |
| 137 | `dnf_even_bound` | `Duality.lean:219` | theorem | ✅ | ARTIFACT.md |
| 138 | `dnf_negDNF_eval` | `Duality.lean:96` | theorem | ✅ | ARTIFACT.md |
| 139 | `dnf_sharp3_lower` | `DnfSharp3.lean:156` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 140 | `dnf_size_lower_sharp` | `DnfCubeBridge.lean:283` | theorem | ✅ | LADDER.md |
| 141 | `dropVar_length_le` | `CanonicalTreeBase.lean:111` | lemma | ✅ | LEDGER.md |
| 142 | `dropVar_length_lt` | `CanonicalTreeBase.lean:114` | lemma | ✅ | LEDGER.md |
| 143 | `dt_to_dnf` | `DecisionTree.lean:285` | theorem | ✅ | ARTIFACT.md |
| 144 | `empty_dnf_parity_at_zero` | `Boundary.lean:173` | theorem | ✅ | LADDER.md |
| 145 | `evalC_norm` | `Depth3Normalize.lean:70` | lemma | ✅ | ARTIFACT.md, LADDER.md |
| 146 | `evenSetN_add_oddSetN` | `PigeonholeN.lean:109` | theorem | ✅ | LEDGER.md |
| 147 | `evenSetN_card` | `PigeonholeN.lean:148` | theorem | ✅ | LADDER.md, LEDGER.md |
| 148 | `evenSetN_card_eq_oddSetN` | `PigeonholeN.lean:131` | theorem | ✅ | LEDGER.md |
| 149 | `even_covered_of_definable` | `EvenCovered.lean:39` | theorem | ✅ | LEDGER.md |
| 150 | `even_covered_of_definableN` | `EvenCovered.lean:134` | theorem | ✅ | CAPACITY_SECTION.md, LEDGER.md |
| 151 | `even_covered_of_definable_n5` | `EvenCovered.lean:53` | theorem | ✅ | LEDGER.md |
| 152 | `even_covered_of_definable_n6` | `EvenCovered.lean:67` | theorem | ✅ | LEDGER.md |
| 153 | `even_covered_of_definable_n7` | `EvenCovered.lean:81` | theorem | ✅ | LEDGER.md |
| 154 | `even_odd_symmetric` | `Duality.lean:204` | theorem | ✅ | ARTIFACT.md |
| 155 | `exists_Sset_eq` | `Width3Capacity8Face47Card.lean:208` | theorem | ✅ | ARTIFACT.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 156 | `exists_linear_lt_two_pow` | `BarrierEscape.lean:126` | theorem | ✅ | LEDGER.md |
| 157 | `faceEven_card_three` | `Width3Capacity8Face47Card.lean:132` | theorem | ✅ | LEDGER.md, WIDTH_ASSESSMENT.md |
| 158 | `faceEven_empty` | `Width3Capacity8Face47Card.lean:51` | theorem | ✅ | LEDGER.md |
| 159 | `face_beats_pigeonhole` | `Width3Capacity10Face.lean:288` | theorem | ✅ | ARTIFACT.md, CAPACITY_SECTION.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 160 | `face_forced` | `Width3Capacity8Face47.lean:99` | theorem | ✅ | ARTIFACT.md, CAPACITY_SECTION.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 161 | `face_le_pigeon` | `FaceFormulaNumeric.lean:64` | theorem | ✅ | CAPACITY_SECTION.md, LEDGER.md |
| 162 | `face_split_no_151` | `Width3Capacity10Face.lean:300` | theorem | ✅ | ARTIFACT.md, CAPACITY_SECTION.md |
| 163 | `face_split_no_277` | `Width3Capacity11Face.lean:300` | theorem | ✅ | ARTIFACT.md |
| 164 | `face_split_no_83` | `Width3Capacity9Face.lean:266` | theorem | ✅ | ARTIFACT.md, LADDER.md, LEDGER.md |
| 165 | `face_split_no_943` | `Width3Capacity13Face.lean:295` | theorem | ✅ | CAPACITY_SECTION.md, LEDGER.md |
| 166 | `face_split_no_strict` | `Width3Capacity8Face.lean:255` | theorem | ✅ | ARTIFACT.md, CAPACITY_SECTION.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 167 | `face_system_excludes_85` | `Width3Capacity9Face.lean:273` | theorem | ✅ | LADDER.md, LEDGER.md |
| 168 | `face_system_excludes_945` | `Width3Capacity13Face.lean:302` | theorem | ✅ | LEDGER.md |
| 169 | `face_system_max` | `Width3Capacity10Face.lean:291` | theorem | ✅ | ARTIFACT.md, LADDER.md, LEDGER.md |
| 170 | `face_system_sharp` | `Width3Capacity10Face.lean:295` | theorem | ✅ | ARTIFACT.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 171 | `findMin_mem` | `CanonicalTreeBase.lean:40` | lemma | ✅ | LEDGER.md |
| 172 | `flatten_same_gate` | `—` | — | ❌ 未找到 | LADDER.md |
| 173 | `flipN_comm` | `Width3Capacity8Face47.lean:53` | theorem | ✅ | LEDGER.md |
| 174 | `flipN_flipN` | `PigeonholeN.lean:29` | theorem | ✅ | LEDGER.md |
| 175 | `flipN_inj` | `Width3Capacity8Face47Card.lean:41` | theorem | ✅ | LEDGER.md |
| 176 | `flipN_inj_on` | `Width3Capacity10Face.lean:129` | theorem | ✅ | LEDGER.md |
| 177 | `flipN_lt_pow` | `PigeonholeN.lean:93` | theorem | ✅ | LEDGER.md |
| 178 | `flipN_zero` | `Width3Capacity8Face47.lean:40` | theorem | ✅ | LEDGER.md |
| 179 | `flip_mem_EH` | `Width3Capacity10Face.lean:68` | theorem | ✅ | LEDGER.md |
| 180 | `flip_mem_OH` | `Width3Capacity10Face.lean:80` | theorem | ✅ | LEDGER.md |
| 181 | `fss_step` | `FssAssembly.lean:101` | theorem | ✅ | LEDGER.md |
| 182 | `fss_step_instance` | `FssAssembly.lean:148` | theorem | ✅ | LEDGER.md |
| 183 | `gap_reduction` | `SwitchingPerTerm.lean:195` | theorem | ✅ | LEDGER.md |
| 184 | `gf3_vs_f2` | `Gf3Parity.lean:200` | theorem | ✅ | ARTIFACT.md |
| 185 | `hasDepthTree_to_cnf` | `TreeToDnfCnf.lean:226` | theorem | ✅ | ARTIFACT.md, LEDGER.md |
| 186 | `hasDepthTree_to_dnf` | `TreeToDnfCnf.lean:219` | theorem | ✅ | ARTIFACT.md, LEDGER.md |
| 187 | `image_EH` | `Width3Capacity10Face.lean:92` | theorem | ✅ | LEDGER.md |
| 188 | `image_flip_Even` | `Width3Capacity5Moments.lean:31` | theorem | ✅ | LEDGER.md, WIDTH_ASSESSMENT.md |
| 189 | `img_EH00_flip_other` | `Width3Capacity9Face.lean:71` | theorem | ✅ | LEDGER.md |
| 190 | `img_EH00_flip_self` | `Width3Capacity9Face.lean:68` | theorem | ✅ | LEDGER.md |
| 191 | `img_EH01_flip_other` | `Width3Capacity9Face.lean:79` | theorem | ✅ | LEDGER.md |
| 192 | `img_EH01_flip_self` | `Width3Capacity9Face.lean:76` | theorem | ✅ | LEDGER.md |
| 193 | `inner_eq` | `Width3Capacity5Moments.lean:108` | theorem | ✅ | ARTIFACT.md, WIDTH_ASSESSMENT.md |
| 194 | `inner_eq_parity_sum` | `MajorityParity.lean:53` | lemma | ✅ | ARTIFACT.md |
| 195 | `inner_ne` | `PigeonholeHalf.lean:139` | theorem | ✅ | LEDGER.md |
| 196 | `inner_sum0` | `Width3Capacity10Face.lean:137` | theorem | ✅ | LEDGER.md |
| 197 | `inner_sum1` | `Width3Capacity10Face.lean:154` | theorem | ✅ | LEDGER.md |
| 198 | `inner_zero` | `PigeonholeHalf.lean:133` | theorem | ✅ | LEDGER.md |
| 199 | `instance_ok` | `SwitchingInstance.lean:150` | theorem | ✅ | LEDGER.md |
| 200 | `instance_ok_nonvacuous` | `SwitchingInstance.lean:164` | theorem | ✅ | LEDGER.md |
| 201 | `isDNF_of_depth_or` | `Target.lean:145` | theorem | ✅ | ARTIFACT.md |
| 202 | `iterated_kill` | `FssAssembly.lean:227` | theorem | ✅ | LEDGER.md |
| 203 | `keepTerm_eval` | `CanonicalTreeBase.lean:251` | lemma | ✅ | LEDGER.md |
| 204 | `keepTerm_size_le` | `CanonicalTreeBase.lean:136` | lemma | ✅ | LEDGER.md |
| 205 | `keepTerm_size_lt` | `CanonicalTreeBase.lean:143` | lemma | ✅ | LEDGER.md |
| 206 | `kill_all_wide_of_small` | `FssAssembly.lean:69` | theorem | ✅ | LEDGER.md |
| 207 | `kill_wide_exists` | `KillWideTerms.lean:69` | theorem | ✅ | LEDGER.md |
| 208 | `killsLit_eq_false_of_agree_of_sat` | `RestrictionComp.lean:52` | lemma | ✅ | LEDGER.md |
| 209 | `killsLit_iff` | `RestrictionBase.lean:79` | lemma | ✅ | LEDGER.md |
| 210 | `killsLit_union` | `RestrictionComp.lean:41` | lemma | ✅ | LEDGER.md |
| 211 | `large_or_sparse` | `BarrierEscape.lean:169` | theorem | ✅ | ARTIFACT.md, LEDGER.md |
| 212 | `le_sum_map` | `SurvivalUnionBound.lean:191` | lemma | ✅ | LEDGER.md |
| 213 | `length_filter_lt` | `CanonicalTreeBase.lean:93` | lemma | ✅ | LEDGER.md |
| 214 | `length_le_size` | `CanonicalTreeBase.lean:183` | lemma | ✅ | LEDGER.md |
| 215 | `lift_apply` | `TreeToDnfCnf.lean:50` | lemma | ✅ | LEDGER.md |
| 216 | `litEval_eq_false_iff` | `RestrictionBase.lean:68` | lemma | ✅ | LEDGER.md |
| 217 | `litEval_eq_true_iff` | `RestrictionBase.lean:64` | lemma | ✅ | LEDGER.md |
| 218 | `litEval_lift_neg` | `TreeToDnfCnf.lean:57` | lemma | ✅ | LEDGER.md |
| 219 | `litEval_lift_pos` | `TreeToDnfCnf.lean:53` | lemma | ✅ | LEDGER.md |
| 220 | `litEval_of_conflict` | `CanonicalTreeBase.lean:202` | lemma | ✅ | LEDGER.md |
| 221 | `litEval_of_need` | `CanonicalTreeBase.lean:197` | lemma | ✅ | LEDGER.md |
| 222 | `live_dim_zero` | `DnfCubeBridge.lean:153` | theorem | ✅ | LADDER.md |
| 223 | `live_dim_zero_cnf` | `CnfSharp.lean:34` | theorem | ✅ | LADDER.md |
| 224 | `maj_coord_id` | `MajorityParity.lean:48` | lemma | ✅ | ARTIFACT.md, LADDER.md |
| 225 | `majority_fails_width3` | `Width3Capacity.lean:277` | theorem | ✅ | ARTIFACT.md, LADDER.md, WIDTH_ASSESSMENT.md |
| 226 | `maxCapacity3_10_ge` | `Width3Capacity10Witness.lean:123` | theorem | ✅ | ARTIFACT.md, CAPACITY_SECTION.md, LADDER.md, WIDTH_ASSESSMENT.md |
| 227 | `maxCapacity3_11_ge` | `Width3Capacity11Witness.lean:130` | theorem | ✅ | ARTIFACT.md, CAPACITY_SECTION.md, LADDER.md, WIDTH_ASSESSMENT.md |
| 228 | `maxCapacity3_12_ge` | `Width3Capacity12Witness.lean:142` | theorem | ✅ | CAPACITY_SECTION.md, LEDGER.md |
| 229 | `maxCapacity3_4_eq` | `Width3Capacity.lean:258` | theorem | ✅ | ARTIFACT.md, CAPACITY_SECTION.md, LADDER.md, WIDTH_ASSESSMENT.md |
| 230 | `maxCapacity3_5_eq` | `Width3Capacity5Eq.lean:157` | theorem | ✅ | ARTIFACT.md, CAPACITY_SECTION.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 231 | `maxCapacity3_5_ge` | `Width3Capacity5.lean:195` | theorem | ✅ | LADDER.md, WIDTH_ASSESSMENT.md |
| 232 | `maxCapacity3_5_le` | `Width3Capacity5Eq.lean:147` | theorem | ✅ | ARTIFACT.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 233 | `maxCapacity3_6_eq` | `Width3Capacity6Witness.lean:46` | theorem | ✅ | ARTIFACT.md, CAPACITY_SECTION.md, LADDER.md, WIDTH_ASSESSMENT.md |
| 234 | `maxCapacity3_6_ge` | `Width3Capacity6Witness.lean:35` | theorem | ✅ | LADDER.md, WIDTH_ASSESSMENT.md |
| 235 | `maxCapacity3_6_le` | `Width3Capacity6.lean:206` | theorem | ✅ | LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 236 | `maxCapacity3_7_bounds` | `Width3Capacity7Witness.lean:60` | theorem | ✅ | LADDER.md, LEDGER.md |
| 237 | `maxCapacity3_7_bounds_26` | `Width3Capacity7Face.lean:229` | theorem | ✅ | CAPACITY_SECTION.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 238 | `maxCapacity3_7_ge` | `Width3Capacity7Witness.lean:48` | theorem | ✅ | ARTIFACT.md, CAPACITY_SECTION.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 239 | `maxCapacity3_7_le` | `Width3Capacity7.lean:215` | theorem | ✅ | LADDER.md, WIDTH_ASSESSMENT.md |
| 240 | `maxCapacity3_7_le_26` | `Width3Capacity7Face.lean:220` | theorem | ✅ | ARTIFACT.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 241 | `maxCapacity3_8_ge` | `Width3Capacity8Witness.lean:106` | theorem | ✅ | ARTIFACT.md, CAPACITY_SECTION.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 242 | `maxCapacity3_9_ge` | `Width3Capacity9Witness.lean:117` | theorem | ✅ | ARTIFACT.md, CAPACITY_SECTION.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 243 | `maxCapacity4_eq` | `TermCapacity.lean:232` | theorem | ✅ | LADDER.md |
| 244 | `mem_EH` | `Width3Capacity10Face.lean:55` | theorem | ✅ | LEDGER.md |
| 245 | `mem_EvenSet6` | `Width3Capacity6.lean:30` | theorem | ✅ | LEDGER.md |
| 246 | `mem_EvenSetN` | `PigeonholeN.lean:104` | theorem | ✅ | LEDGER.md |
| 247 | `mem_OH` | `Width3Capacity10Face.lean:59` | theorem | ✅ | LEDGER.md |
| 248 | `mem_OddSet6` | `Width3Capacity6.lean:28` | theorem | ✅ | LEDGER.md |
| 249 | `mem_OddSetN` | `EvenCovered.lean:106` | theorem | ✅ | LEDGER.md |
| 250 | `mem_Subcubes6` | `Width3Capacity6.lean:63` | theorem | ✅ | LEDGER.md |
| 251 | `mem_Subcubes7` | `Width3Capacity7.lean:71` | theorem | ✅ | LADDER.md |
| 252 | `mem_badTerms` | `SurvivalUnionBound.lean:141` | lemma | ✅ | LEDGER.md |
| 253 | `mem_restrictDNF` | `CanonicalTree.lean:49` | lemma | ✅ | LEDGER.md |
| 254 | `minDnfSize3_eq_12` | `DnfSharp3.lean:264` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 255 | `n2_attained` | `MajorityParityExample.lean:23` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 256 | `n5_upper_le` | `Width3Capacity5Upper.lean:178` | theorem | ✅ | ARTIFACT.md, LADDER.md, WIDTH_ASSESSMENT.md |
| 257 | `n_mul_card_eq_sum` | `PigeonholeN.lean:260` | theorem | ✅ | LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 258 | `n_mul_card_le_sum` | `PigeonholeN.lean:214` | theorem | ✅ | LEDGER.md |
| 259 | `nat_alt_hw` | `NatWidth2Bridge.lean:240` | theorem | ✅ | ARTIFACT.md |
| 260 | `nat_implies_hw_false` | `NatWidth2Bridge.lean:148` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 261 | `nat_width2_lower_upto4` | `NatWidth2Structural.lean:276` | theorem | ✅ | ARTIFACT.md |
| 262 | `native_decide` | `—` | — | ❌ 未找到 | ARTIFACT.md |
| 263 | `nbN_eq_sum` | `PigeonholeHalf.lean:55` | theorem | ✅ | LEDGER.md |
| 264 | `nbN_eq_sum_ite` | `Width3Capacity10Face.lean:173` | theorem | ✅ | LEDGER.md |
| 265 | `nbN_le_three` | `PigeonholeN.lean:165` | theorem | ✅ | LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 266 | `nb_eq_sum_ite` | `Width3Capacity5Moments.lean:40` | theorem | ✅ | LEDGER.md |
| 267 | `nb_eq_three` | `Width3Capacity8Face47.lean:72` | theorem | ✅ | LEDGER.md |
| 268 | `nb_le_of_definable` | `Width3Capacity7.lean:83` | theorem | ✅ | LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 269 | `nb_le_of_definableN` | `—` | — | ❌ 未找到 | CAPACITY_SECTION.md |
| 270 | `no_single_term4` | `TermCapacity.lean:154` | theorem | ✅ | LADDER.md |
| 271 | `no_small_depth2_full` | `CnfParity.lean:293` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 272 | `nonconstructive_iff_relaxingDetector` | `BruteForceNonConstructive.lean:125` | theorem | ✅ | LEDGER.md |
| 273 | `nonconstructive_is_time_only` | `BruteForceNonConstructive.lean:138` | theorem | ✅ | LEDGER.md |
| 274 | `norm_num` | `—` | — | ❌ 未找到 | LADDER.md |
| 275 | `normal_form3` | `Depth3Normalize.lean:298` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 276 | `oddSetN_four` | `PigeonholeN.lean:307` | theorem | ✅ | LEDGER.md |
| 277 | `odd_cover_bound` | `SubcubeHalf.lean:222` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 278 | `oh_sum` | `Width3Capacity10Face.lean:114` | theorem | ✅ | LEDGER.md |
| 279 | `one_lower` | `Boundary.lean:107` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 280 | `one_upper` | `Boundary.lean:119` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 281 | `or3_separation_fails` | `ApproxTable.lean:244` | theorem | ✅ | LADDER.md |
| 282 | `or_degree` | `AndDegree.lean:262` | theorem | ✅ | ARTIFACT.md |
| 283 | `pair_count` | `Width3Capacity5Moments.lean:100` | theorem | ✅ | ARTIFACT.md, LADDER.md, WIDTH_ASSESSMENT.md |
| 284 | `pair_weight` | `Width3Capacity5Moments.lean:143` | theorem | ✅ | ARTIFACT.md, WIDTH_ASSESSMENT.md |
| 285 | `parity3Gen_computes` | `Parity3Construct.lean:273` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 286 | `parity3Gen_covered` | `CoverageWitness.lean:242` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 287 | `parity3Gen_terms` | `Parity3Construct.lean:168` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 288 | `parity4two_computes` | `CoverTradeoff.lean:98` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 289 | `parity6_four_terms` | `Parity6Search.lean:94` | theorem | ✅ | LADDER.md |
| 290 | `parity6four_computes` | `Parity6Search.lean:85` | theorem | ✅ | LADDER.md |
| 291 | `parity_cnf_lower_bound` | `CnfParity.lean:149` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 292 | `parity_dnf_lower_bound` | `ParityDnf.lean:193` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 293 | `parity_dt_depth` | `DecisionTree.lean:84` | theorem | ✅ | ARTIFACT.md |
| 294 | `parity_dt_leaves` | `DecisionTree.lean:189` | theorem | ✅ | ARTIFACT.md |
| 295 | `parity_gf3_degree` | `Gf3Parity.lean:146` | theorem | ✅ | ARTIFACT.md |
| 296 | `parity_needs_terms_false` | `CoverTradeoff.lean:103` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 297 | `parity_size_ge_two` | `NatWidth2Structural.lean:256` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 298 | `path_clause` | `TreeToDnfCnf.lean:174` | lemma | ✅ | LEDGER.md |
| 299 | `path_term` | `TreeToDnfCnf.lean:98` | lemma | ✅ | LEDGER.md |
| 300 | `perTerm_lt_unionBound` | `SwitchingPerTerm.lean:192` | theorem | ✅ | LEDGER.md |
| 301 | `prfExists_one` | `AdvantageBarrierCircuit.lean:181` | theorem | ✅ | LADDER.md |
| 302 | `prf_kills_advantage_circuit` | `AdvantageBarrierCircuit.lean:85` | theorem | ✅ | LADDER.md |
| 303 | `prob_survive_p` | `RestrictionBase.lean:270` | lemma | ✅ | LEDGER.md |
| 304 | `prod_ite_badp` | `RestrictionBase.lean:251` | lemma | ✅ | LEDGER.md |
| 305 | `proto_barrier` | `NaturalProofsMechanism.lean:106` | theorem | ✅ | LADDER.md |
| 306 | `ptD_badWeight_le_perTerm` | `SwitchingPerTerm.lean:148` | theorem | ✅ | LEDGER.md |
| 307 | `ptD_perTerm_sum` | `SwitchingPerTerm.lean:134` | theorem | ✅ | LEDGER.md |
| 308 | `resWidth_le_unassigned` | `SwitchingInstance.lean:87` | lemma | ✅ | LEDGER.md |
| 309 | `resWidth_le_width` | `SwitchingInstance.lean:82` | lemma | ✅ | LEDGER.md |
| 310 | `restrictDNF_correct` | `CanonicalTreeBase.lean:266` | theorem | ✅ | LEDGER.md |
| 311 | `restrictDNF_size_le` | `CanonicalTreeBase.lean:154` | lemma | ✅ | LEDGER.md |
| 312 | `restrictDNF_size_lt` | `CanonicalTreeBase.lean:164` | lemma | ✅ | LEDGER.md |
| 313 | `restrictTerm_correct` | `CanonicalTreeBase.lean:228` | theorem | ✅ | LEDGER.md |
| 314 | `restrictTerm_some` | `Depth3.lean:153` | lemma | ✅ | LEDGER.md |
| 315 | `restrictionCount_eq` | `SwitchingInstance.lean:72` | theorem | ✅ | LEDGER.md |
| 316 | `satLit_iff` | `RestrictionBase.lean:82` | lemma | ✅ | LEDGER.md |
| 317 | `satLit_union` | `RestrictionComp.lean:46` | lemma | ✅ | LEDGER.md |
| 318 | `scan_decides` | `BruteForceNonConstructive.lean:57` | theorem | ✅ | LEDGER.md |
| 319 | `scan_lt_brute` | `BruteForceNonConstructive.lean:110` | theorem | ✅ | LEDGER.md |
| 320 | `scan_runsInExp` | `BruteForceNonConstructive.lean:65` | theorem | ✅ | LEDGER.md |
| 321 | `seven_unassigned_restrictions` | `SwitchingInstance.lean:134` | theorem | ✅ | LEDGER.md |
| 322 | `sizeC_norm` | `Depth3Normalize.lean:101` | lemma | ✅ | ARTIFACT.md, LADDER.md |
| 323 | `size_append` | `Target.lean:82` | lemma | ✅ | LEDGER.md |
| 324 | `size_cons` | `CanonicalTreeBase.lean:126` | lemma | ✅ | LEDGER.md |
| 325 | `size_eq_zero_nil` | `CanonicalTree.lean:37` | lemma | ✅ | LEDGER.md |
| 326 | `size_le_width_mul` | `CanonicalTree.lean:208` | theorem | ✅ | LEDGER.md |
| 327 | `size_negDNF` | `Duality.lean:112` | theorem | ✅ | ARTIFACT.md |
| 328 | `span_isotropic` | `MajorityParity.lean:142` | lemma | ✅ | ARTIFACT.md, LADDER.md |
| 329 | `sparse_nonvacuous` | `PRFSparse.lean:87` | theorem | ✅ | ARTIFACT.md |
| 330 | `sparse_not_large` | `BarrierEscape.lean:148` | theorem | ✅ | ARTIFACT.md, LEDGER.md |
| 331 | `sq_ident` | `Width3Capacity5Upper.lean:88` | theorem | ✅ | ARTIFACT.md, WIDTH_ASSESSMENT.md |
| 332 | `sq_nb` | `Width3Capacity5Moments.lean:156` | theorem | ✅ | ARTIFACT.md, LADDER.md, WIDTH_ASSESSMENT.md |
| 333 | `strictness_claim_false` | `FaceFormulaNumeric.lean:103` | theorem | ✅ | LEDGER.md |
| 334 | `subcube_parity_half` | `SubcubeHalf.lean:191` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 335 | `subcubesN_four` | `EvenCovered.lean:146` | theorem | ✅ | LEDGER.md |
| 336 | `subcubesN_mem` | `Width3Capacity8Face47.lean:57` | theorem | ✅ | LEDGER.md |
| 337 | `sum_comm_list` | `SurvivalUnionBound.lean:225` | lemma | ✅ | LEDGER.md |
| 338 | `sum_half0` | `Width3Capacity10Face.lean:179` | theorem | ✅ | ARTIFACT.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 339 | `sum_half1` | `Width3Capacity10Face.lean:204` | theorem | ✅ | ARTIFACT.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 340 | `sum_half_general` | `PigeonholeHalf.lean:147` | theorem | ✅ | CAPACITY_SECTION.md, LEDGER.md |
| 341 | `sum_indicator` | `Width3Capacity5Moments.lean:54` | theorem | ✅ | LEDGER.md |
| 342 | `sum_ite_mem_card` | `PigeonholeHalf.lean:61` | theorem | ✅ | LEDGER.md |
| 343 | `sum_le_n_mul_card` | `PigeonholeN.lean:239` | theorem | ✅ | LEDGER.md |
| 344 | `sum_map_const` | `SurvivalUnionBound.lean:215` | lemma | ✅ | LEDGER.md |
| 345 | `sum_map_le` | `ThrComposition.lean:220` | theorem | ✅ | LEDGER.md |
| 346 | `sum_map_nonneg` | `SurvivalUnionBound.lean:181` | lemma | ✅ | LEDGER.md |
| 347 | `sum_nb` | `Width3Capacity5Moments.lean:79` | theorem | ✅ | ARTIFACT.md, LADDER.md, WIDTH_ASSESSMENT.md |
| 348 | `sum_nb6` | `Width3Capacity6.lean:132` | theorem | ✅ | LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 349 | `sum_nb7` | `Width3Capacity7.lean:140` | theorem | ✅ | LADDER.md |
| 350 | `sum_nbN` | `PigeonholeN.lean:193` | theorem | ✅ | LEDGER.md |
| 351 | `sum_prod_adz` | `Width3Capacity5Upper.lean:111` | theorem | ✅ | WIDTH_ASSESSMENT.md |
| 352 | `sum_wtp` | `RestrictionBase.lean:239` | lemma | ✅ | LEDGER.md |
| 353 | `sum_wtp_ite_some` | `RestrictionBase.lean:244` | lemma | ✅ | LEDGER.md |
| 354 | `survWeight_eq_pow` | `SurvivalUnionBound.lean:72` | theorem | ✅ | LEDGER.md |
| 355 | `survWeight_le_pow_of_lt` | `SurvivalUnionBound.lean:265` | theorem | ✅ | LEDGER.md |
| 356 | `survival_prob_le` | `SurvivalUnionBound.lean:279` | theorem | ✅ | LEDGER.md |
| 357 | `survivesB_iff` | `SurvivalUnionBound.lean:61` | lemma | ✅ | LEDGER.md |
| 358 | `termEval_applyTermR` | `RestrictionBase.lean:104` | theorem | ✅ | LEDGER.md |
| 359 | `term_survive_prob` | `RestrictionExpectation.lean:84` | theorem | ✅ | LEDGER.md |
| 360 | `term_survives_count` | `RestrictionBase.lean:291` | theorem | ✅ | ARTIFACT.md, LEDGER.md |
| 361 | `terms_ge_two` | `TermCapacity.lean:180` | theorem | ✅ | LADDER.md |
| 362 | `theorem_fires` | `CoverageWitness.lean:94` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 363 | `three_pow_sub` | `FaceFormulaNumeric.lean:55` | theorem | ✅ | LEDGER.md |
| 364 | `tight_depth3` | `Depth3LowerCNF.lean:74` | theorem | ✅ | LADDER.md |
| 365 | `toCNF_eval` | `TreeToDnfCnf.lean:159` | theorem | ✅ | LEDGER.md |
| 366 | `toCNF_width` | `TreeToDnfCnf.lean:189` | theorem | ✅ | LEDGER.md |
| 367 | `toDNF_correct` | `CircuitDnfBridge.lean:199` | theorem | ✅ | LEDGER.md |
| 368 | `toDNF_eval` | `TreeToDnfCnf.lean:83` | theorem | ✅ | LEDGER.md |
| 369 | `toDNF_width` | `TreeToDnfCnf.lean:113` | theorem | ✅ | LEDGER.md |
| 370 | `total_weight_p` | `RestrictionBase.lean:262` | lemma | ✅ | LEDGER.md |
| 371 | `tree4_norm_fails` | `NatWidth2Bridge.lean:145` | lemma | ✅ | LADDER.md |
| 372 | `tree_to_cnf` | `TreeToDnfCnf.lean:193` | theorem | ✅ | ARTIFACT.md, LEDGER.md |
| 373 | `tree_to_cnf_function` | `TreeToDnfCnf.lean:210` | theorem | ✅ | LEDGER.md |
| 374 | `tree_to_dnf` | `TreeToDnfCnf.lean:118` | theorem | ✅ | ARTIFACT.md, LEDGER.md |
| 375 | `tree_to_dnf_function` | `TreeToDnfCnf.lean:202` | theorem | ✅ | LEDGER.md |
| 376 | `two_mul_div_le` | `FaceFormulaNumeric.lean:45` | theorem | ✅ | LEDGER.md |
| 377 | `weightN_flip_add` | `PigeonholeN.lean:67` | theorem | ✅ | LEDGER.md |
| 378 | `weightN_flip_parity` | `PigeonholeN.lean:85` | theorem | ✅ | LEDGER.md |
| 379 | `weight_all_none` | `SwitchingInstance.lean:224` | theorem | ✅ | LEDGER.md |
| 380 | `weight_form_fails_at_t1` | `SwitchingInstance.lean:236` | theorem | ✅ | LEDGER.md |
| 381 | `weight_nonneg` | `SurvivalUnionBound.lean:171` | lemma | ✅ | LEDGER.md |
| 382 | `weight_sum_one` | `SurvivalUnionBound.lean:38` | theorem | ✅ | LEDGER.md |
| 383 | `why_weak` | `DegreeVsSize.lean:259` | theorem | ✅ | ARTIFACT.md |
| 384 | `wide_expected_decrease` | `RestrictionExpectation.lean:155` | theorem | ✅ | LEDGER.md |
| 385 | `witness10_models` | `Width3Capacity10Witness.lean:82` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 386 | `witness10_odd` | `Width3Capacity10Witness.lean:97` | theorem | ✅ | ARTIFACT.md |
| 387 | `witness11_card` | `Width3Capacity11Witness.lean:99` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 388 | `witness11_models` | `Width3Capacity11Witness.lean:96` | theorem | ✅ | ARTIFACT.md, LADDER.md |
| 389 | `witness11_odd` | `Width3Capacity11Witness.lean:107` | theorem | ✅ | ARTIFACT.md |
| 390 | `witness12_card` | `Width3Capacity12Witness.lean:109` | theorem | ✅ | LEDGER.md |
| 391 | `witness12_models` | `Width3Capacity12Witness.lean:106` | theorem | ✅ | LEDGER.md |
| 392 | `witness12_odd` | `Width3Capacity12Witness.lean:117` | theorem | ✅ | LEDGER.md |
| 393 | `witness12_odd_aux` | `Width3Capacity12Witness.lean:113` | theorem | ✅ | LEDGER.md |
| 394 | `witness12_var` | `Width3Capacity12Witness.lean:135` | theorem | ✅ | LEDGER.md |
| 395 | `witness12_width` | `Width3Capacity12Witness.lean:132` | theorem | ✅ | LEDGER.md |
| 396 | `witness8_card` | `Width3Capacity8Witness.lean:84` | theorem | ✅ | ARTIFACT.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 397 | `witness8_models` | `Width3Capacity8Witness.lean:73` | theorem | ✅ | ARTIFACT.md, LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 398 | `witness8_odd` | `Width3Capacity8Witness.lean:88` | theorem | ✅ | ARTIFACT.md, LEDGER.md |
| 399 | `witness8_var` | `Width3Capacity8Witness.lean:100` | theorem | ✅ | LEDGER.md |
| 400 | `witness8_width` | `Width3Capacity8Witness.lean:97` | theorem | ✅ | LEDGER.md |
| 401 | `witness9_card` | `Width3Capacity9Witness.lean:86` | theorem | ✅ | LEDGER.md |
| 402 | `witness9_models` | `Width3Capacity9Witness.lean:75` | theorem | ✅ | ARTIFACT.md, LADDER.md, LEDGER.md |
| 403 | `witness9_odd` | `Width3Capacity9Witness.lean:90` | theorem | ✅ | ARTIFACT.md, LADDER.md, LEDGER.md |
| 404 | `witness9_var` | `Width3Capacity9Witness.lean:111` | theorem | ✅ | LEDGER.md |
| 405 | `witness9_width` | `Width3Capacity9Witness.lean:108` | theorem | ✅ | LEDGER.md |
| 406 | `witness_models5` | `Width3Capacity5.lean:190` | theorem | ✅ | WIDTH_ASSESSMENT.md |
| 407 | `witness_models6` | `Width3Capacity6Witness.lean:24` | theorem | ✅ | LADDER.md, WIDTH_ASSESSMENT.md |
| 408 | `witness_models7` | `Width3Capacity7Witness.lean:36` | theorem | ✅ | LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 409 | `witness_n4_bound` | `PigeonholeN.lean:311` | theorem | ✅ | LADDER.md, LEDGER.md |
| 410 | `witness_n5` | `EvenCovered.lean:157` | theorem | ✅ | LEDGER.md |
| 411 | `witness_n5_even_card` | `EvenCovered.lean:169` | theorem | ✅ | LEDGER.md |
| 412 | `witness_n5_even_covered` | `EvenCovered.lean:163` | theorem | ✅ | LEDGER.md |
| 413 | `witness_odd5` | `Width3Capacity5.lean:192` | theorem | ✅ | WIDTH_ASSESSMENT.md |
| 414 | `witness_odd6` | `Width3Capacity6Witness.lean:29` | theorem | ✅ | WIDTH_ASSESSMENT.md |
| 415 | `witness_odd7` | `Width3Capacity7Witness.lean:42` | theorem | ✅ | LADDER.md, LEDGER.md, WIDTH_ASSESSMENT.md |
| 416 | `wtp_nonneg` | `SurvivalUnionBound.lean:166` | lemma | ✅ | LEDGER.md |
| 417 | `xor_cancel` | `Width3Capacity5Moments.lean:36` | theorem | ✅ | LEDGER.md |
| 418 | `zeroOn_insert` | `Width3Capacity8Face47Card.lean:30` | theorem | ✅ | LEDGER.md |
| 419 | `zeroOn_zero` | `Width3Capacity8Face47.lean:68` | theorem | ✅ | LEDGER.md |

## 表二：关键定理的 `#print axioms`（19 条，全部干净）

远程执行：GitHub Actions run [47535204821](https://github.com/GaryCheungclaw/p-vs-np-lean/actions/runs/47535204821)（主批 12 条，`paper/axiom_audit.lean`）
与 [47535721968](https://github.com/GaryCheungclaw/p-vs-np-lean/actions/runs/47535721968)（补充批 7 条，`paper/axiom_audit2.lean`）。
允许集合：`propext, Classical.choice, Quot.sound`。**多出任何一条即标红 —— 本表无一多出。**

| # | 全名 | 类别 | `#print axioms` | 判定 |
|---|---|---|---|---|
| 1 | `PvsNP.Width3Capacity7.maxCapacity3_7_le_26` | 容量 | propext, Classical.choice, Quot.sound | ✅ 干净 |
| 2 | `PvsNP.Width3Capacity8Face47.cap8_le_47` | 容量 | propext, Classical.choice, Quot.sound | ✅ 干净 |
| 3 | `PvsNP.Width3Capacity8.maxCapacity3_8_ge` | 容量 | propext, Classical.choice, Quot.sound | ✅ 干净 |
| 4 | `PvsNP.Width3Capacity9Face.cap9_le_84` | 容量 | propext, Classical.choice, Quot.sound | ✅ 干净 |
| 5 | `PvsNP.Width3Capacity10Face.cap10_le_152` | 容量 | propext, Classical.choice, Quot.sound | ✅ 干净 |
| 6 | `PvsNP.Width3Capacity11Face.cap11_le_278` | 容量 | propext, Classical.choice, Quot.sound | ✅ 干净 |
| 7 | `PvsNP.Width3Capacity12Face.cap12_le_512` | 容量 | propext, Classical.choice, Quot.sound | ✅ 干净 |
| 8 | `PvsNP.MajorityParity.capacity_le_uncond` | 容量 | propext, Classical.choice, Quot.sound | ✅ 干净 |
| 9 | `PvsNP.Width3Capacity8Face47Card.Sset_card` | 容量 | propext, Classical.choice, Quot.sound | ✅ 干净 |
| 10 | `PvsNP.Width3Capacity8Face47Card.exists_Sset_eq` | 容量 | propext, Classical.choice, Quot.sound | ✅ 干净 |
| 11 | `PvsNP.Width3Capacity12Face.face_split_no_strict` | 容量 | propext, Classical.choice, Quot.sound | ✅ 干净 |
| 12 | `PvsNP.NatWidthBridge.coverage_bridge` | 桥接 | propext, Classical.choice, Quot.sound | ✅ 干净 |
| 13 | `PvsNP.NatWidthBridge.nat_implies_hw_false` | 桥接 | propext, Classical.choice, Quot.sound | ✅ 干净 |
| 14 | `PvsNP.Advantage.prf_kills_advantage_circuit` | 桥接 | propext, Classical.choice, Quot.sound | ✅ 干净 |
| 15 | `PvsNP.Advantage.barrier_minimal_gap` | 桥接 | propext, Classical.choice, Quot.sound | ✅ 干净 |
| 16 | `PvsNP.Advantage.barrier_minimal_gap_nonvacuous` | 桥接 | propext, Classical.choice, Quot.sound | ✅ 干净 |
| 17 | `PvsNP.CoverageWitness.theorem_fires` | 桥接 | propext, Classical.choice, Quot.sound | ✅ 干净 |
| 18 | `PvsNP.FssAssembly.fss_step` | FSS | propext, Classical.choice, Quot.sound | ✅ 干净 |
| 19 | `PvsNP.FssAssembly.fss_step_instance` | FSS | propext, Classical.choice, Quot.sound | ✅ 干净 |

注：任务要求 12 条，实际扩到 19 条（补上 cap11/cap12、S 面族两条、FSS 桥接三条），全部 ≤ 允许集合。

## 表一备注：重名

419 个名字里 **36 个在多处同名声明**（按 n 分文件的同构副本，如 `maxCapacity3_*`、
`EH00_card`、`nb_le_of_definable` 等）。表一只列首次命中的位置；这些副本经抽查是同一证明在
不同 n 的命名空间里各写一遍，不构成引用歧义。真正「文档指名道姓但代码只有另一个名字」的只有
下面表三第一条。

## 表三：文档里出现但代码里找不到的名字

| 名字 | 所在文档 | 上下文 | 判定 |
|---|---|---|---|
| `nb_le_of_definableN` | `CAPACITY_SECTION.md:27` | 「每个偶点 u 的 A-邻居数 ≤ 3（`nb_le_of_definableN`，Lean 机检）」 | ⚠️ **名字错**：实际为 `nb_le_of_definable`（`PvsNP/Width3Capacity7.lean:83`，n=7 实例）。事实成立，引用名需改。 |
| `flatten_same_gate` | `LADDER.md:87` | 「任务书旧称 `flatten_same_gate`，代码中不存在该名，实际机检名为 `evalC_norm`/`sizeC_norm`」 | ✅ 文档已自我声明，非问题 |
| `S_T` | `LEDGER.md:373,386,579`、`LADDER.md:279,356,359`、`ARTIFACT.md:295,303` | 「A 被强制为 $S_T$ 的形状」 | ✅ 数学记号（面族），非 Lean 声明 |
| `Q_7` | `LEDGER.md:651` | 「同引擎在 `Q_7` 给 48」 | ✅ 数学记号（7 维超立方体） |
| `norm_num` | `LADDER.md:324-327` | 「`norm_num`：`3·2^3/4 = 6`」 | ✅ Lean 策略名，非定理 |
| `native_decide` | `ARTIFACT.md:376` | 「部分 n=3/n=4 的定值用 `native_decide`」 | ✅ Lean 策略名，非定理 |

**表三判定：无「引用的定理在代码中根本不存在且内容也编造」的硬问题。唯一需要改文档的是 `nb_le_of_definableN`。**
