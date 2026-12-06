# 定理索引（THEOREM_INDEX_1206）

> 生成方式：纯静态文本分析（正则 + 词频），**未运行任何 Lean 编译**。
> 仓库：`projects/frontier/p-vs-np-lean`　生成时间：2026-12-06 深夜

## 0. 口径与一处更正

- 统计范围：`verify_all.sh` 的 `FILES=(...)` 数组内的模块（不是全库 1693 个 `.lean`）。
- **更正：脚本头部注释写「清单 143 条」，但数组实际有 152 个条目**，且 151 个源文件全部存在。多出来的 8 个是后续补入的 `Dnf`、`ModTwoDegreeLowerBound`、`ShortClause`、`PHP`、`NaturalBarrierToy`、`NaturalBarrierFamilies`、`SliceQMachine`、`OracleSimSpace`（另 `Width3Capacity7Witness310` 等条目使账面继续上移）。本文按**实际 152 条**统计。
- 抽取规则：行首 `theorem|lemma|def|abbrev`，允许前置 `private/protected/noncomputable/partial/unsafe/nonrec` 修饰符与 `@[...]` 属性；跳过 `--` 行注释与 `/- ... -/` 块注释（含文档注释里的代码块——那里曾出现 5 条假定义）。
- 行号为源文件真实行号（块注释已按换行保留对齐）。

## 1. 总数统计

| 指标 | 数值 |
|---|---:|
| 清单模块数 | **152**（源文件全部存在，0 缺失） |
| `theorem` 数 | **2300** |
| `lemma` 数 | **507** |
| 定理类总数（theorem + lemma） | **2807** |
| `def` / `abbrev` 数 | **1007** |
| 去重后的定理名个数 | 2671（有 129 个名字在多模块重复） |
| 名字命中主结论关键词的定理 | 596 |
| 孤儿定理（全库仅出现 1 次） | 481 |

**一句话：清单内机器可检验的定理总条数 = 2807**（其中 theorem 2300 + lemma 507，另有 1007 个定义/缩写）。

### 1.1 逐模块计数

| # | 模块 | theorem | lemma | def/abbrev | 合计定理 |
|---:|---|---:|---:|---:|---:|
| 1 | `ParityDnf` | 2 | 9 | 17 | 11 |
| 2 | `Target` | 10 | 22 | 24 | 32 |
| 3 | `CnfParity` | 12 | 12 | 18 | 24 |
| 4 | `DnfSharp3` | 5 | 19 | 6 | 24 |
| 5 | `Duality` | 7 | 9 | 4 | 16 |
| 6 | `DecisionTree` | 4 | 12 | 9 | 16 |
| 7 | `DegreeVsSize` | 5 | 11 | 5 | 16 |
| 8 | `Gf3Parity` | 7 | 9 | 12 | 16 |
| 9 | `AndDegree` | 16 | 0 | 8 | 16 |
| 10 | `CoverTradeoff` | 8 | 0 | 8 | 8 |
| 11 | `Parity3Construct` | 6 | 17 | 8 | 23 |
| 12 | `Depth3Normalize` | 2 | 28 | 11 | 30 |
| 13 | `Cnf3Parity` | 8 | 17 | 14 | 25 |
| 14 | `TermCapacity` | 9 | 11 | 9 | 20 |
| 15 | `Depth3LowerGeneral` | 6 | 3 | 1 | 9 |
| 16 | `MajorityParity` | 5 | 13 | 3 | 18 |
| 17 | `MajorityParityExample` | 1 | 0 | 2 | 1 |
| 18 | `NaturalProofsMechanism` | 20 | 0 | 14 | 20 |
| 19 | `AdvantageBarrier` | 17 | 0 | 5 | 17 |
| 20 | `AdvantageBarrierCircuit` | 14 | 0 | 5 | 14 |
| 21 | `AdvantageBarrierEscapes` | 21 | 0 | 6 | 21 |
| 22 | `PRFStrength` | 11 | 10 | 6 | 21 |
| 23 | `PRFSparse` | 11 | 1 | 3 | 12 |
| 24 | `Boundary` | 14 | 20 | 0 | 34 |
| 25 | `Depth3LowerCNF` | 2 | 3 | 0 | 5 |
| 26 | `Depth3AllGates` | 2 | 23 | 5 | 25 |
| 27 | `NatWidth2Bridge` | 5 | 23 | 17 | 28 |
| 28 | `CoverageWitness` | 4 | 29 | 13 | 33 |
| 29 | `NatWidth2Structural` | 3 | 22 | 7 | 25 |
| 30 | `SubcubeHalf` | 8 | 13 | 12 | 21 |
| 31 | `Width3Capacity` | 25 | 0 | 19 | 25 |
| 32 | `Width3Capacity5Upper` | 12 | 0 | 7 | 12 |
| 33 | `Width3Capacity5Moments` | 10 | 0 | 0 | 10 |
| 34 | `Width3Capacity5Eq` | 4 | 0 | 0 | 4 |
| 35 | `ModThreeDegreeComp` | 3 | 0 | 0 | 3 |
| 36 | `CircDegreeDepth` | 16 | 0 | 3 | 16 |
| 37 | `Width3Capacity6` | 16 | 0 | 16 | 16 |
| 38 | `Width3Capacity6Witness` | 4 | 0 | 1 | 4 |
| 39 | `Width3Capacity7` | 16 | 0 | 16 | 16 |
| 40 | `Width3Capacity7Witness` | 4 | 0 | 1 | 4 |
| 41 | `Width3Capacity7Face` | 17 | 0 | 2 | 17 |
| 42 | `EvenCovered` | 12 | 0 | 7 | 12 |
| 43 | `PigeonholeN` | 25 | 0 | 3 | 25 |
| 44 | `SymmetricBound` | 10 | 0 | 0 | 10 |
| 45 | `SymmetricBoundCapacity` | 8 | 0 | 0 | 8 |
| 46 | `Dnf` | 9 | 0 | 12 | 9 |
| 47 | `RestrictionBase` | 3 | 10 | 13 | 13 |
| 48 | `SwitchingStatement` | 0 | 0 | 16 | 0 |
| 49 | `TreeToDnfCnf` | 10 | 7 | 7 | 17 |
| 50 | `BarrierEscape` | 3 | 0 | 12 | 3 |
| 51 | `ModTwoDegreeLowerBound` | 21 | 0 | 7 | 21 |
| 52 | `ACC0NoParity` | 12 | 0 | 1 | 12 |
| 53 | `ACC0ModBinary` | 18 | 0 | 3 | 18 |
| 54 | `ACC0ModBinaryCircuit` | 16 | 0 | 6 | 16 |
| 55 | `ACC0BinaryXor` | 22 | 0 | 12 | 22 |
| 56 | `ACC0UnboundedGuard` | 10 | 0 | 3 | 10 |
| 57 | `THRDegreeFail` | 27 | 0 | 6 | 27 |
| 58 | `FssAssembly` | 15 | 9 | 9 | 24 |
| 59 | `CircuitDnfBridge` | 34 | 0 | 17 | 34 |
| 60 | `ShortClause` | 7 | 18 | 32 | 25 |
| 61 | `ParityDnfLower` | 28 | 0 | 9 | 28 |
| 62 | `ParityDnfTight` | 16 | 0 | 1 | 16 |
| 63 | `ParityCircuitGap` | 20 | 0 | 4 | 20 |
| 64 | `ParityCnfLower` | 28 | 0 | 10 | 28 |
| 65 | `PHP` | 23 | 0 | 12 | 23 |
| 66 | `PHPLower` | 20 | 0 | 5 | 20 |
| 67 | `ResolutionWidth` | 8 | 0 | 4 | 8 |
| 68 | `ResolutionRestriction` | 33 | 0 | 14 | 33 |
| 69 | `PHPRestriction` | 14 | 14 | 9 | 28 |
| 70 | `RestrictRefutation` | 35 | 0 | 14 | 35 |
| 71 | `WStepElim` | 16 | 0 | 0 | 16 |
| 72 | `SizeWidthConditional` | 18 | 0 | 2 | 18 |
| 73 | `HakenSurvival` | 6 | 20 | 6 | 26 |
| 74 | `HakenMeasure` | 30 | 0 | 15 | 30 |
| 75 | `PHPRestrictEmbed` | 33 | 0 | 9 | 33 |
| 76 | `HakenIterate` | 21 | 0 | 6 | 21 |
| 77 | `PHPRestrictBridge` | 11 | 17 | 8 | 28 |
| 78 | `HakenStep` | 7 | 16 | 3 | 23 |
| 79 | `HakenEncode` | 22 | 0 | 6 | 22 |
| 80 | `RestrictDiff` | 25 | 0 | 6 | 25 |
| 81 | `HakenVacuity` | 15 | 0 | 5 | 15 |
| 82 | `HakenTrans` | 9 | 5 | 3 | 14 |
| 83 | `HakenWidthWFix` | 21 | 0 | 3 | 21 |
| 84 | `HakenNoDropCount` | 13 | 0 | 5 | 13 |
| 85 | `HakenEncodeProof` | 19 | 0 | 8 | 19 |
| 86 | `HakenSpaceFix` | 10 | 0 | 4 | 10 |
| 87 | `HakenWideSetCount` | 19 | 0 | 5 | 19 |
| 88 | `HakenOldWrapperFalse` | 20 | 0 | 2 | 20 |
| 89 | `HakenWidthInjective` | 15 | 0 | 5 | 15 |
| 90 | `HakenAssembly` | 12 | 0 | 1 | 12 |
| 91 | `HakenSpaceV3` | 12 | 0 | 6 | 12 |
| 92 | `HakenOneShotCount` | 17 | 0 | 0 | 17 |
| 93 | `HakenSpaceV4` | 20 | 0 | 4 | 20 |
| 94 | `HakenOneShotJoint` | 31 | 0 | 2 | 31 |
| 95 | `HakenTailBound` | 19 | 0 | 4 | 19 |
| 96 | `HakenStandardize` | 36 | 0 | 8 | 36 |
| 97 | `HakenBipolar` | 7 | 3 | 9 | 10 |
| 98 | `HakenBipolarWidth` | 8 | 0 | 2 | 8 |
| 99 | `HakenBipolarCount` | 22 | 0 | 9 | 22 |
| 100 | `HakenWidthUpgrade` | 12 | 0 | 1 | 12 |
| 101 | `HakenNoGo` | 8 | 0 | 1 | 8 |
| 102 | `HakenBiasedWeight` | 5 | 11 | 7 | 16 |
| 103 | `HakenBiasedWeightGen` | 8 | 8 | 7 | 16 |
| 104 | `HakenBiasedSanity` | 16 | 0 | 15 | 16 |
| 105 | `HakenStructRestrict` | 12 | 10 | 4 | 22 |
| 106 | `HakenStructWidth` | 9 | 0 | 1 | 9 |
| 107 | `HakenStructCount` | 13 | 0 | 7 | 13 |
| 108 | `HakenGoodRestrict` | 28 | 1 | 9 | 29 |
| 109 | `HakenGoodCount` | 32 | 0 | 5 | 32 |
| 110 | `HakenTwoXBarrier` | 16 | 0 | 5 | 16 |
| 111 | `HakenBadBoundCore` | 22 | 0 | 6 | 22 |
| 112 | `HakenResidualInv` | 24 | 0 | 3 | 24 |
| 113 | `HakenInductionNew` | 13 | 0 | 5 | 13 |
| 114 | `ResolutionSizeWidth` | 15 | 0 | 2 | 15 |
| 115 | `ResolutionRestrictionLemma` | 28 | 0 | 5 | 28 |
| 116 | `HakenSurvivalProof` | 7 | 8 | 4 | 15 |
| 117 | `HakenSurvivalImpact` | 15 | 0 | 8 | 15 |
| 118 | `HakenStructureProof` | 27 | 0 | 5 | 27 |
| 119 | `HakenWideTail` | 19 | 0 | 2 | 19 |
| 120 | `HakenBWAssembly` | 17 | 0 | 2 | 17 |
| 121 | `HakenBadCountGap` | 50 | 0 | 7 | 50 |
| 122 | `HakenTailClean` | 9 | 0 | 0 | 9 |
| 123 | `HakenMonotone` | 12 | 0 | 2 | 12 |
| 124 | `HakenUnitStepFam` | 32 | 0 | 5 | 32 |
| 125 | `SliceGapDecide` | 19 | 0 | 6 | 19 |
| 126 | `SliceGapSuffices` | 23 | 0 | 4 | 23 |
| 127 | `NaturalBarrierToy` | 45 | 0 | 22 | 45 |
| 128 | `NaturalBarrierFamilies` | 51 | 0 | 24 | 51 |
| 129 | `SliceQMachine` | 24 | 0 | 5 | 24 |
| 130 | `OracleSimSpace` | 26 | 0 | 5 | 26 |
| 131 | `HakenLayerBridge` | 26 | 0 | 2 | 26 |
| 132 | `HakenWidthTransfer` | 18 | 0 | 3 | 18 |
| 133 | `Width3Capacity8Face` | 19 | 0 | 2 | 19 |
| 134 | `Width3Capacity8Witness` | 8 | 0 | 9 | 8 |
| 135 | `Width3Capacity9Face` | 22 | 0 | 2 | 22 |
| 136 | `Width3Capacity9Witness` | 10 | 0 | 6 | 10 |
| 137 | `Width3Capacity10Face` | 21 | 0 | 2 | 21 |
| 138 | `Width3Capacity10Witness` | 10 | 0 | 6 | 10 |
| 139 | `Width3Capacity11Face` | 21 | 0 | 2 | 21 |
| 140 | `Width3Capacity11Witness` | 8 | 0 | 6 | 8 |
| 141 | `Parity6Search` | 4 | 0 | 5 | 4 |
| 142 | `ApproxTable` | 32 | 0 | 16 | 32 |
| 143 | `Width3Capacity7Tables` | 6 | 0 | 12 | 6 |
| 144 | `Width3Capacity7Extremal` | 13 | 0 | 4 | 13 |
| 145 | `Width3Capacity7Assembly` | 38 | 0 | 8 | 38 |
| 146 | `Width3Capacity7Witness310` | 4 | 0 | 1 | 4 |
| 147 | `Width3Capacity7Exact` | 3 | 14 | 21 | 17 |
| 148 | `Width3Capacity7Cor158` | 6 | 5 | 5 | 11 |
| 149 | `Width3Capacity7Summary` | 1 | 0 | 0 | 1 |
| 150 | `Width3Capacity7No307` | 6 | 0 | 0 | 6 |
| 151 | `Width3Capacity7Coverage` | 2 | 0 | 0 | 2 |

#### 定理最多的 15 个模块

| 模块 | theorem+lemma | def |
|---|---:|---:|
| `NaturalBarrierFamilies` | 51 | 24 |
| `HakenBadCountGap` | 50 | 7 |
| `NaturalBarrierToy` | 45 | 22 |
| `Width3Capacity7Assembly` | 38 | 8 |
| `HakenStandardize` | 36 | 8 |
| `RestrictRefutation` | 35 | 14 |
| `Boundary` | 34 | 0 |
| `CircuitDnfBridge` | 34 | 17 |
| `CoverageWitness` | 33 | 13 |
| `ResolutionRestriction` | 33 | 14 |
| `PHPRestrictEmbed` | 33 | 9 |
| `Target` | 32 | 24 |
| `HakenGoodCount` | 32 | 5 |
| `HakenUnitStepFam` | 32 | 5 |
| `ApproxTable` | 32 | 16 |

零定理模块（只有定义/公理）：`SwitchingStatement`

## 2. 主要结论表（名字命中关键词）

关键词：`exact|max|upper|lower|le_|lt_|eq_|collapse|barrier|iff|sound|complete|subset`（不区分大小写，匹配定理名）。
命中 **596** 条，按模块分组、按行号排序。陈述截断 120 字符。

### `ParityDnf`（3 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `termWitness_eq_some` | 177 | lemma | lemma termWitness_eq_some {n : ℕ} {D : DNF n} (hd : ∀ x : Fin n → Bool, dnfEval x D = true ↔ psum x = 1) {T : Term n} (h |
| `parity_dnf_lower_bound` | 193 | theorem | theorem parity_dnf_lower_bound {n : ℕ} (hn : 0 < n) (D : DNF n) (hd : ∀ x : Fin n → Bool, dnfEval x D = true ↔ psum x = |
| `parity_dnf_lower_bound_bool` | 271 | theorem | theorem parity_dnf_lower_bound_bool {n : ℕ} (hn : 0 < n) (D : DNF n) (h : ∀ x : Fin n → Bool, dnfEval x D = parity x) : |

### `Target`（7 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `depthC_eq_zero` | 95 | lemma | lemma depthC_eq_zero {n : ℕ} (c : Circuit n) : depthC c = 0 ↔ ∃ i b, c = .lit i b := by |
| `depthC_le_depthL` | 104 | lemma | lemma depthC_le_depthL {n : ℕ} : ∀ (cs : List (Circuit n)) (c : Circuit n), c ∈ cs → depthC c ≤ depthL cs \| [], _, h => |
| `isDNF_of_depth_le_one` | 132 | lemma | lemma isDNF_of_depth_le_one {n : ℕ} : ∀ c : Circuit n, depthC c ≤ 1 → isDNF c = true \| .lit _ _, _ => rfl \| .and cs, h = |
| `allDNF_of_depthL_le_one` | 138 | lemma | lemma allDNF_of_depthL_le_one {n : ℕ} : ∀ (cs : List (Circuit n)), depthL cs ≤ 1 → allDNF cs = true \| [], _ => rfl \| c : |
| `depthL_le_one` | 236 | lemma | lemma depthL_le_one {n : ℕ} : ∀ (cs : List (Circuit n)), (∀ c ∈ cs, depthC c ≤ 1) → depthL cs ≤ 1 \| [], _ => by simp [de |
| `parity_depth2_or_lower` | 259 | theorem | theorem parity_depth2_or_lower {n : ℕ} (hn : 0 < n) (cs : List (Circuit n)) (hd : depthC (.or cs) ≤ 2) (hev : evalC (.or |
| `depth2_not_iff_dnf` | 295 | theorem | theorem depth2_not_iff_dnf : ¬ (∀ (n : ℕ), ∀ C : Circuit n, (depthC C ≤ 2 ↔ isDNF C = true)) := by |

### `CnfParity`（7 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `any_eq_false_imp` | 23 | lemma | lemma any_eq_false_imp {α : Type*} {p : α → Bool} {l : List α} (h : l.any p = false) {a : α} (ha : a ∈ l) : p a = false |
| `all_eq_false_imp` | 30 | lemma | lemma all_eq_false_imp {α : Type*} {p : α → Bool} {l : List α} (h : l.all p = false) : ∃ a ∈ l, p a = false := by |
| `clauseWitness_eq_some` | 63 | lemma | lemma clauseWitness_eq_some {n : ℕ} {cl : Clause n} (hm : ∀ i : Fin n, ∃ b : Bool, (i, b) ∈ cl) {x : Fin n → Bool} (hx : |
| `parity_cnf_lower_bound` | 149 | theorem | theorem parity_cnf_lower_bound {n : ℕ} (hn : 0 < n) (C : CNF n) (hd : ∀ x : Fin n → Bool, cnfEval x C = true ↔ psum x = |
| `parity_cnf_lower_bound_bool` | 193 | theorem | theorem parity_cnf_lower_bound_bool {n : ℕ} (hn : 0 < n) (C : CNF n) (h : ∀ x : Fin n → Bool, cnfEval x C = parity x) : |
| `cnf_lower_of_depth_le_one` | 271 | theorem | theorem cnf_lower_of_depth_le_one {n : ℕ} (hn : 0 < n) (c : Circuit n) (h1 : depthC c ≤ 1) (hev : evalC c = parityFn n) |
| `parity_depth2_and_lower` | 279 | theorem | theorem parity_depth2_and_lower {n : ℕ} (hn : 0 < n) (cs : List (Circuit n)) (hd : depthC (.and cs) ≤ 2) (hev : evalC (. |

### `DnfSharp3`（5 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `three_mul_length_le_sum` | 117 | lemma | lemma three_mul_length_le_sum {l : List (Term 3)} (h : ∀ T ∈ l, 3 ≤ T.length) : 3 * l.length ≤ (l.map List.length).sum : |
| `dnf_sharp3_lower` | 156 | theorem | theorem dnf_sharp3_lower {D : DNF 3} (hd : ∀ x : Fin 3 → Bool, dnfEval x D = true ↔ psum x = 1) : 12 ≤ size D := by |
| `dnf_sharp3_upper` | 253 | theorem | theorem dnf_sharp3_upper : ∃ D : DNF 3, size D = 12 ∧ (∀ x : Fin 3 → Bool, dnfEval x D = (psum x == 1)) := by |
| `minDnfSize3_eq_12` | 264 | theorem | theorem minDnfSize3_eq_12 : PvsNP.CnfParity.minDnfSize3 = 12 := by decide |
| `minDnfSize3_le_12` | 266 | theorem | theorem minDnfSize3_le_12 : PvsNP.CnfParity.minDnfSize3 ≤ 12 := by |

### `Duality`（1 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `cnf_lower_from_dnf` | 237 | theorem | theorem cnf_lower_from_dnf {n : ℕ} (hn : 0 < n) (C : CNF n) (h : ∀ x : Fin n → Bool, cnfEval x C = parity x) : 2 ^ (n - |

### `DecisionTree`（2 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `two_pow_le_double` | 114 | lemma | lemma two_pow_le_double (k : ℕ) : 2 ^ k ≤ 2 ^ (k - 1) + 2 ^ (k - 1) := by |
| `lits_eq_size` | 231 | lemma | private lemma lits_eq_size (D : DNF n) : size D = lits D := by |

### `Gf3Parity`（2 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `two_eq_C` | 122 | lemma | lemma two_eq_C (n : ℕ) : (2 : MvPolynomial (Fin n) F) = MvPolynomial.C 2 := |
| `parity_gf3_lower` | 140 | theorem | theorem parity_gf3_lower {n : ℕ} (P : MvPolynomial (Fin n) F) (hP : ∀ x : Fin n → Bool, P.eval (fun i => bit3 (x i)) = M |

### `AndDegree`（2 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `and_degree_lower` | 231 | theorem | theorem and_degree_lower (k : Nat) (p : MvPolynomial (Fin k) F) (hp : ∀ x : Fin k → Bool, MvPolynomial.eval (fun i => AC |
| `or_degree_lower` | 242 | theorem | theorem or_degree_lower (k : Nat) (p : MvPolynomial (Fin k) F) (hp : ∀ x : Fin k → Bool, MvPolynomial.eval (fun i => ACC |

### `Parity3Construct`（4 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `two_mul_lt_of` | 31 | lemma | lemma two_mul_lt_of {n i : ℕ} (h : 2 * i + 1 < n) : 2 * i < n := by omega |
| `filter_mem_eq_of_sublist` | 80 | lemma | lemma filter_mem_eq_of_sublist {α : Type*} [DecidableEq α] {S L : List α} (h : S <+ L) (hl : L.Nodup) : L.filter (fun a |
| `psum_eq_cnt` | 239 | lemma | lemma psum_eq_cnt : ∀ (n : ℕ) (x : Fin n → Bool), psum x = ((trueList x).length : ZMod 2) \| 0, x => by have h : trueList |
| `parity_iff_cnt` | 263 | theorem | theorem parity_iff_cnt (n : ℕ) (x : Fin n → Bool) : parity x = true ↔ (trueList x).length % 2 = 1 := by |

### `Cnf3Parity`（4 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `widthN_map_iff` | 145 | lemma | lemma widthN_map_iff {n : ℕ} (D : List (List (List (Lit n)))) (f : Lit n → Lit n) : widthN (D.map (List.map (List.map f) |
| `parity_eq_odd4` | 216 | lemma | lemma parity_eq_odd4 : ∀ x : Fin 4 → Bool, PvsNP.ParityDnf.parity x = PvsNP.TermCapacity.odd x := by decide |
| `dnf3_parity_lower4` | 220 | theorem | theorem dnf3_parity_lower4 (D : DNF3 4) (hwidth : ∀ T ∈ D, ∀ c ∈ T, c.length ≤ 2) (h : ∀ x : Fin 4 → Bool, dnf3Eval x D |
| `cnf3_parity_lower4` | 236 | theorem | theorem cnf3_parity_lower4 (C : CNF3 4) (hwidth : widthN C) (h : ∀ x : Fin 4 → Bool, cnf3Eval x C = PvsNP.ParityDnf.pari |

### `TermCapacity`（5 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `odd_iff_wt` | 133 | lemma | lemma odd_iff_wt : ∀ x : Fin 4 → Bool, (odd x = true) ↔ (wsum x = 1 ∨ wsum x = 3) := by |
| `maxCapacity4` | 154 | theorem | theorem maxCapacity4 : ∀ A ∈ (Finset.univ : Finset (Fin 4 → Bool)).powerset, (∀ x ∈ A, odd x = true) → (∀ a ∈ A, ∀ b ∈ A |
| `capacity_le_four` | 209 | theorem | theorem capacity_le_four {T : Term3 4} (hw : ∀ c ∈ T, c.length ≤ 2) (hvalid : ∀ x, term3Eval x T = true → odd x = true) |
| `no_single_term4` | 231 | theorem | theorem no_single_term4 {T : Term3 4} (hw : ∀ c ∈ T, c.length ≤ 2) : ¬ (∀ x : Fin 4 → Bool, term3Eval x T = odd x) := by |
| `maxCapacity4_eq` | 309 | theorem | theorem maxCapacity4_eq : (2 : ℕ) ^ (4 - 1) / 4 = 2 := by decide |

### `Depth3LowerGeneral`（4 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `count_lower_bound` | 129 | theorem | theorem count_lower_bound {n C : ℕ} {D : DNF3 n} (hcap : ∀ T ∈ D, (Finset.univ.filter (fun x => term3Eval x T = true)).c |
| `depth3_lower_general` | 153 | theorem | theorem depth3_lower_general {n : ℕ} (hn : 2 ≤ n) {D : DNF3 n} (hcov : ∀ x : Fin n → Bool, odd x = true → ∃ T ∈ D, term3 |
| `lower_formula` | 171 | theorem | theorem lower_formula (n : ℕ) (hn : 2 ≤ n) : n - 1 - (n + 1) / 2 = n / 2 - 1 := by omega |
| `matches_upper_even` | 176 | theorem | theorem matches_upper_even (n : ℕ) (hn : Even n) : (2 : ℕ) ^ (n / 2 - 1) = 2 ^ ((n + 1) / 2 - 1) := by |

### `MajorityParity`（7 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `inner_eq_parity_sum` | 53 | lemma | lemma inner_eq_parity_sum {n : ℕ} (a b c : Fin n → ZMod 2) : (∑ i, (a i + c i) * (b i + c i)) = (∑ i, c i) + ∑ i, majZ a |
| `dim_le_half` | 89 | theorem | theorem dim_le_half {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (hW : ∀ u ∈ W, ∀ v ∈ W, dotB n u v = 0) : Module.f |
| `natCast_eq_one_zmod2` | 242 | lemma | lemma natCast_eq_one_zmod2 (m : ℕ) : ((m : ZMod 2) = 1) ↔ m % 2 = 1 := by |
| `toZ_sum_eq_one_iff` | 248 | lemma | lemma toZ_sum_eq_one_iff {n : ℕ} (x : Fin n → Bool) : (∑ i, toZ x i = 1) ↔ odd x = true := by |
| `capacity_le_uncond` | 255 | theorem | theorem capacity_le_uncond {n : ℕ} {T : Term3 n} (hwidth : ∀ c ∈ T, c.length ≤ 2) (hval : ∀ x : Fin n → Bool, term3Eval |
| `depth3_lower_sharp` | 293 | theorem | theorem depth3_lower_sharp {n : ℕ} (hn : 2 ≤ n) {D : DNF3 n} (hwidth : ∀ T ∈ D, ∀ c ∈ T, c.length ≤ 2) (hval : ∀ T ∈ D, |
| `depth3_lower_uncond` | 312 | theorem | theorem depth3_lower_uncond {n : ℕ} (hn : 2 ≤ n) {D : DNF3 n} (hwidth : ∀ T ∈ D, ∀ c ∈ T, c.length ≤ 2) (hval : ∀ T ∈ D, |

### `NaturalProofsMechanism`（5 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `card_le_compl` | 88 | theorem | theorem card_le_compl {n : ℕ} {P : Property n} {G : Finset (Fn n)} (hOut : OutsideFamily P G) : G.card ≤ Nat.card {f : F |
| `proto_barrier` | 106 | theorem | theorem proto_barrier {n : ℕ} {P : Property n} {G : Finset (Fn n)} {ε : ℚ} (hL : Large P ε) (hOut : OutsideFamily P G) ( |
| `toggle_self` | 170 | theorem | theorem toggle_self {n : ℕ} (x : Fin n → Bool) (f : Fn n) : toggle x f x = !(f x) := by |
| `toggle_invol` | 173 | theorem | theorem toggle_invol {n : ℕ} (x : Fin n → Bool) (f : Fn n) : toggle x (toggle x f) = f := by |
| `succ_lt_two_pow` | 248 | theorem | theorem succ_lt_two_pow (n : ℕ) (hn : 2 ≤ n) : n + 1 < 2 ^ n := by |

### `AdvantageBarrier`（3 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `fracIn_eq_zero_of_outside` | 70 | theorem | theorem fracIn_eq_zero_of_outside {n : ℕ} {P : Property n} {G : Finset (Fn n)} (hOut : OutsideFamily P G) : fracIn P G = |
| `barrier_advantage` | 137 | theorem | theorem barrier_advantage (PolyTime : (∀ n, Fn n → Bool) → Prop) {ε δ : ℚ} (hεδ : δ < ε) (P : ∀ n, Property n) (G : ∀ n, |
| `barrier_not_vacuous` | 246 | theorem | theorem barrier_not_vacuous : (1 / 4 : ℚ) < advAgainst (fun f : Fn 2 => out0 f = true) {constFalse 2} := by |

### `AdvantageBarrierCircuit`（5 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `barrier_minimal_gap` | 98 | theorem | theorem barrier_minimal_gap (s : ℕ → ℕ) {G : ∀ n, Finset (Fn n)} {δ ε : ℚ} (hPRF : PRFExists s G δ) (hδε : δ < ε) (n : ℕ |
| `barrier_minimal_gap_nonvacuous` | 130 | theorem | theorem barrier_minimal_gap_nonvacuous : Large (fun f : Fn 2 => out0 f = true) (1 / 2) ∧ OutsideFamily (fun f : Fn 2 => |
| `density_le_one` | 153 | theorem | theorem density_le_one {n : ℕ} (P : Property n) : density P ≤ 1 := by |
| `fracIn_le_one` | 165 | theorem | theorem fracIn_le_one {n : ℕ} (P : Property n) (G : Finset (Fn n)) : fracIn P G ≤ 1 := by |
| `advAgainst_le_one` | 172 | theorem | theorem advAgainst_le_one {n : ℕ} (P : Property n) (G : Finset (Fn n)) : advAgainst P G ≤ 1 := by |

### `AdvantageBarrierEscapes`（1 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `card_subtype_singleton_le_one` | 61 | theorem | theorem card_subtype_singleton_le_one {n : ℕ} (c : Fn n) : Nat.card {f : Fn n // f = c} ≤ 1 := by |

### `PRFStrength`（6 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `size_le_one_cases` | 139 | lemma | lemma size_le_one_cases {n : ℕ} {D : Circuit n} (h : D.size ≤ 1) : (∃ i, D = Circuit.var i) ∨ (∃ b, D = Circuit.const b) |
| `goodAt_false_of_lt_half` | 166 | theorem | theorem goodAt_false_of_lt_half {n : ℕ} {δ : ℚ} (hδ : δ < 1 / 2) : ∀ f : Fn n, ¬ GoodAt (n := n) 1 δ f := by |
| `versionB_iff_versionA` | 175 | theorem | theorem versionB_iff_versionA {n : ℕ} {s : ℕ} {δ : ℚ} : VersionB (n := n) s δ ↔ VersionA (n := n) s δ := by |
| `versionC_singleton_iff` | 230 | theorem | theorem versionC_singleton_iff {n : ℕ} {s : ℕ} {δ : ℚ} (f : Fn n) : VersionC s δ ({f} : Finset (Fn n)) ↔ GoodAt s δ f := |
| `PRFExists_iff_forall_versionC` | 298 | theorem | theorem PRFExists_iff_forall_versionC {s : ℕ → ℕ} {G : ∀ n, Finset (Fn n)} {δ : ℚ} : PRFExists s G δ ↔ ∀ n, VersionC (s |
| `barrier_uses_versionC` | 303 | theorem | theorem barrier_uses_versionC {s : ℕ → ℕ} {G : ∀ n, Finset (Fn n)} {δ : ℚ} (hPRF : PRFExists s G δ) : ∀ n, VersionC (s n |

### `PRFSparse`（2 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `prf_sparse_iff` | 60 | theorem | theorem prf_sparse_iff {s : ℕ → ℕ} {δ : ℚ} : prf_sparse s δ ↔ ∃ G : ∀ n, Finset (Fn n), PRFExistsSparse s G δ := |
| `barrier_sparse` | 115 | theorem | theorem barrier_sparse (s : ℕ → ℕ) {G : ∀ n, Finset (Fn n)} {δ ε : ℚ} (hPRF : PRFExistsSparse s G δ) (hδε : δ < ε) (n : |

### `Boundary`（4 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `blk_eq_ceil` | 76 | lemma | lemma blk_eq_ceil : ∀ n : ℕ, PvsNP.Parity3Construct.blk n = (n + 1) / 2 \| 0 => rfl \| 1 => rfl \| n + 2 => by have ih := b |
| `one_lower` | 107 | theorem | theorem one_lower {D : DNF3 1} (_hwidth : ∀ T ∈ D, ∀ c ∈ T, c.length ≤ 2) (_hval : ∀ T ∈ D, ∀ x : Fin 1 → Bool, term3Eva |
| `one_upper` | 119 | theorem | theorem one_upper : (PvsNP.Parity3Construct.parity3Gen 1).length = 1 ∧ (∀ T ∈ PvsNP.Parity3Construct.parity3Gen 1, ∀ c ∈ |
| `depth3_lower_sharp_pos` | 141 | theorem | theorem depth3_lower_sharp_pos {n : ℕ} (hn : 1 ≤ n) {D : DNF3 n} (hwidth : ∀ T ∈ D, ∀ c ∈ T, c.length ≤ 2) (hval : ∀ T ∈ |

### `Depth3LowerCNF`（3 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `psum_eq_natCast` | 21 | lemma | lemma psum_eq_natCast (x : Fin n → Bool) : PvsNP.ParityDnf.psum x = ((PvsNP.TermCapacity.wsum x : ℕ) : ZMod 2) := by |
| `parity_eq_odd` | 27 | lemma | lemma parity_eq_odd (x : Fin n → Bool) : PvsNP.ParityDnf.parity x = PvsNP.TermCapacity.odd x := by |
| `cnf3_lower_uncond` | 39 | theorem | theorem cnf3_lower_uncond (hn : 2 ≤ n) (C : CNF3 n) (hwidth : widthN C) (h : ∀ x : Fin n → Bool, cnf3Eval x C = PvsNP.Pa |

### `Depth3AllGates`（1 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `all_eq_all_filter` | 168 | lemma | lemma all_eq_all_filter {α : Type} (l : List α) (p q : α → Bool) (hmain : ∀ a ∈ l, q a = false → p a = true) : l.all p = |

### `NatWidth2Bridge`（5 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `alt_normA` | 187 | lemma | lemma alt_normA : ∀ (c : Circuit n), Alt c → normA c = c \| .lit _ _, _ => rfl \| .and cs, h => by simp only [Alt, Altb, B |
| `alt_normLA` | 199 | lemma | lemma alt_normLA : ∀ (cs : List (Circuit n)), (∀ d ∈ cs, isAndC d = false) → AltLb cs = true → normLA cs = cs \| [], _, _ |
| `alt_normLO` | 218 | lemma | lemma alt_normLO : ∀ (cs : List (Circuit n)), (∀ d ∈ cs, isOrC d = false) → AltLb cs = true → normLO cs = cs \| [], _, _ |
| `nat_alt_hw` | 240 | theorem | theorem nat_alt_hw (h1 : NatWidth2 c) (h2 : Alt c) : widthOK (normA c) := by |
| `depth3_natWidth2_alt_uncond` | 244 | theorem | theorem depth3_natWidth2_alt_uncond (hn : 2 ≤ n) (c : Circuit n) (hd : depthC c ≤ 3) (hnat : NatWidth2 c) (halt : Alt c) |

### `CoverageWitness`（1 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `depthL_le_of_forall` | 134 | lemma | lemma depthL_le_of_forall {cs : List (Circuit n)} {k : ℕ} (h : ∀ c ∈ cs, depthC c ≤ k) : depthL cs ≤ k := by |

### `NatWidth2Structural`（2 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `sizeC_le_sizeL` | 162 | lemma | lemma sizeC_le_sizeL : ∀ {cs : List (Circuit n)} {c : Circuit n}, c ∈ cs → sizeC c ≤ sizeL cs \| [], _, h => by simp at h |
| `nat_width2_lower_upto4` | 276 | theorem | theorem nat_width2_lower_upto4 (hn : 2 ≤ n) (hn4 : n ≤ 4) (c : Circuit n) (hd : depthC c ≤ 3) (hnat : PvsNP.NatWidthBrid |

### `SubcubeHalf`（1 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `accOdd_eq_half_of_carrier` | 244 | theorem | theorem accOdd_eq_half_of_carrier {c : Circuit n} {S : Subcube n} (h : ∀ x : Fin n → Bool, evalC c x = true ↔ x ∈ Subcub |

### `Width3Capacity`（4 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `definable_of_term` | 202 | theorem | theorem definable_of_term (F : Finset (Finset (Nat × Bool))) (hwidth : ∀ C ∈ F, C.card ≤ 3) (hvar : ∀ C ∈ F, ∀ l ∈ C, l. |
| `maxCapacity3_4_le` | 227 | theorem | theorem maxCapacity3_4_le (F : Finset (Finset (Nat × Bool))) (hwidth : ∀ C ∈ F, C.card ≤ 3) (hvar : ∀ C ∈ F, ∀ l ∈ C, l. |
| `maxCapacity3_4_ge` | 247 | theorem | theorem maxCapacity3_4_ge : ∃ F : Finset (Finset (Nat × Bool)), (∀ C ∈ F, C.card ≤ 3) ∧ (∀ C ∈ F, ∀ l ∈ C, l.1 < 4) ∧ (m |
| `maxCapacity3_4_eq` | 258 | theorem | theorem maxCapacity3_4_eq : (∀ F : Finset (Finset (Nat × Bool)), (∀ C ∈ F, C.card ≤ 3) → (∀ C ∈ F, ∀ l ∈ C, l.1 < 4) → ( |

### `Width3Capacity5Upper`（1 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `n5_upper_le` | 178 | theorem | theorem n5_upper_le (S : Finset Nat) (hS : S ⊆ OddSet5) (hcard : S.card = 9) : 22 ≤ d2pairs S := by |

### `Width3Capacity5Moments`（1 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `nb_eq_sum_ite` | 40 | theorem | theorem nb_eq_sum_ite (A : Finset Nat) (u : Nat) : nb A u = ∑ i ∈ Finset.range 5, (if fl u i ∈ A then 1 else 0) := by |

### `Width3Capacity5Eq`（3 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `capacity_le_eight` | 29 | theorem | theorem capacity_le_eight (A : Finset Nat) (hA : A ⊆ OddSet5) (hdef : Definable3_5 A) : A.card ≤ 8 := by |
| `maxCapacity3_5_le` | 147 | theorem | theorem maxCapacity3_5_le (F : Finset (Finset (Nat × Bool))) (hwidth : ∀ C ∈ F, C.card ≤ 3) (hvar : ∀ C ∈ F, ∀ l ∈ C, l. |
| `maxCapacity3_5_eq` | 157 | theorem | theorem maxCapacity3_5_eq : (∃ F : Finset (Finset (Nat × Bool)), (∀ C ∈ F, C.card ≤ 3) ∧ (∀ C ∈ F, ∀ l ∈ C, l.1 < 5) ∧ ( |

### `CircDegreeDepth`（2 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `pow_le_pow_succ` | 119 | theorem | theorem pow_le_pow_succ (d : Nat) : 2 ^ d ≤ 2 ^ (d + 1) := |
| `deg_le_two_pow_depth` | 160 | theorem | theorem deg_le_two_pow_depth {n d : Nat} (c : CircD n d) : ∃ p : MvPolynomial (Fin n) (ZMod 3), p.totalDegree ≤ 2 ^ d ∧ |

### `Width3Capacity6`（4 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `nb_le_of_definable` | 75 | theorem | theorem nb_le_of_definable (A : Finset Nat) (hA : A ⊆ OddSet6) (hdef : Definable3_6 A) : ∀ u ∈ EvenSet6, nb A u ≤ 3 := b |
| `nb_eq_sum_ite` | 104 | theorem | theorem nb_eq_sum_ite (A : Finset Nat) (u : Nat) : nb A u = ∑ i ∈ Finset.range 6, (if flip u i ∈ A then 1 else 0) := by |
| `definable_of_term` | 181 | theorem | theorem definable_of_term (F : Finset (Finset (Nat × Bool))) (hwidth : ∀ C ∈ F, C.card ≤ 3) (hvar : ∀ C ∈ F, ∀ l ∈ C, l. |
| `maxCapacity3_6_le` | 206 | theorem | theorem maxCapacity3_6_le (F : Finset (Finset (Nat × Bool))) (hwidth : ∀ C ∈ F, C.card ≤ 3) (hvar : ∀ C ∈ F, ∀ l ∈ C, l. |

### `Width3Capacity6Witness`（2 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `maxCapacity3_6_ge` | 35 | theorem | theorem maxCapacity3_6_ge : ∃ F : Finset (Finset (Nat × Bool)), (∀ C ∈ F, C.card ≤ 3) ∧ (∀ C ∈ F, ∀ l ∈ C, l.1 < 6) ∧ (m |
| `maxCapacity3_6_eq` | 46 | theorem | theorem maxCapacity3_6_eq : (∀ F : Finset (Finset (Nat × Bool)), (∀ C ∈ F, C.card ≤ 3) → (∀ C ∈ F, ∀ l ∈ C, l.1 < 6) → ( |

### `Width3Capacity7`（4 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `nb_le_of_definable` | 83 | theorem | theorem nb_le_of_definable (A : Finset Nat) (hA : A ⊆ OddSet7) (hdef : Definable3_7 A) : ∀ u ∈ EvenSet7, nb A u ≤ 3 := b |
| `nb_eq_sum_ite` | 112 | theorem | theorem nb_eq_sum_ite (A : Finset Nat) (u : Nat) : nb A u = ∑ i ∈ Finset.range 7, (if flip u i ∈ A then 1 else 0) := by |
| `definable_of_term` | 189 | theorem | theorem definable_of_term (F : Finset (Finset (Nat × Bool))) (hwidth : ∀ C ∈ F, C.card ≤ 3) (hvar : ∀ C ∈ F, ∀ l ∈ C, l. |
| `maxCapacity3_7_le` | 215 | theorem | theorem maxCapacity3_7_le (F : Finset (Finset (Nat × Bool))) (hwidth : ∀ C ∈ F, C.card ≤ 3) (hvar : ∀ C ∈ F, ∀ l ∈ C, l. |

### `Width3Capacity7Witness`（2 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `maxCapacity3_7_ge` | 48 | theorem | theorem maxCapacity3_7_ge : ∃ F : Finset (Finset (Nat × Bool)), (∀ C ∈ F, C.card ≤ 3) ∧ (∀ C ∈ F, ∀ l ∈ C, l.1 < 7) ∧ (m |
| `maxCapacity3_7_bounds` | 60 | theorem | theorem maxCapacity3_7_bounds : (∀ F : Finset (Finset (Nat × Bool)), (∀ C ∈ F, C.card ≤ 3) → (∀ C ∈ F, ∀ l ∈ C, l.1 < 7) |

### `Width3Capacity7Face`（4 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `bit_lt_two` | 51 | theorem | theorem bit_lt_two (k i : Nat) : bit k i < 2 := by |
| `cap7_le_26` | 180 | theorem | theorem cap7_le_26 (A : Finset Nat) (hA : A ⊆ OddSet7) (hdef : Definable3_7 A) : A.card ≤ 26 := by |
| `maxCapacity3_7_le_26` | 220 | theorem | theorem maxCapacity3_7_le_26 (F : Finset (Finset (Nat × Bool))) (hwidth : ∀ C ∈ F, C.card ≤ 3) (hvar : ∀ C ∈ F, ∀ l ∈ C, |
| `maxCapacity3_7_bounds_26` | 229 | theorem | theorem maxCapacity3_7_bounds_26 : (∀ F : Finset (Finset (Nat × Bool)), (∀ C ∈ F, C.card ≤ 3) → (∀ C ∈ F, ∀ l ∈ C, l.1 < |

### `EvenCovered`（3 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `even_covered_of_definable_n5` | 53 | theorem | theorem even_covered_of_definable_n5 (A : Finset Nat) (hA : A ⊆ PvsNP.Width3Capacity5.OddSet5) (hdef : PvsNP.Width3Capac |
| `even_covered_of_definable_n6` | 67 | theorem | theorem even_covered_of_definable_n6 (A : Finset Nat) (hA : A ⊆ PvsNP.Width3Capacity6.OddSet6) (hdef : PvsNP.Width3Capac |
| `even_covered_of_definable_n7` | 81 | theorem | theorem even_covered_of_definable_n7 (A : Finset Nat) (hA : A ⊆ PvsNP.Width3Capacity7.OddSet7) (hdef : PvsNP.Width3Capac |

### `PigeonholeN`（9 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `bitN_le_one` | 61 | theorem | theorem bitN_le_one (k i : Nat) : PvsNP.EvenCovered.bitN k i ≤ 1 := by |
| `flipN_lt_pow` | 93 | theorem | theorem flipN_lt_pow {u i n : Nat} (hu : u < 2 ^ n) (hi : i < n) : flipN u i < 2 ^ n := by |
| `evenSetN_card_eq_oddSetN` | 131 | theorem | theorem evenSetN_card_eq_oddSetN {n : Nat} (hn : 1 ≤ n) : (EvenSetN n).card = (PvsNP.EvenCovered.OddSetN n).card := by |
| `nbN_le_three` | 165 | theorem | theorem nbN_le_three (n : Nat) (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN n) (hdef : PvsNP.EvenCovered.Definab |
| `n_mul_card_le_sum` | 214 | theorem | theorem n_mul_card_le_sum {n : Nat} (hn : 1 ≤ n) (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN n) : n * A.card ≤ |
| `sum_le_n_mul_card` | 239 | theorem | theorem sum_le_n_mul_card {n : Nat} (hn : 1 ≤ n) (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN n) : ∑ u ∈ EvenSet |
| `n_mul_card_eq_sum` | 260 | theorem | theorem n_mul_card_eq_sum {n : Nat} (hn : 1 ≤ n) (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN n) : (∑ u ∈ EvenSe |
| `card_le_of_definableN` | 269 | theorem | theorem card_le_of_definableN {n : Nat} (hn : 1 ≤ n) (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN n) (hdef : Pvs |
| `card_le_div_of_definableN` | 291 | theorem | theorem card_le_div_of_definableN {n : Nat} (hn : 1 ≤ n) (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN n) (hdef : |

### `SymmetricBound`（1 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `pigeonhole_bound` | 54 | theorem | theorem pigeonhole_bound (n a b : ℕ) (hn : 2 ≤ n) (hE : (n - 1) * a + b ≤ 3 * 2 ^ (n - 2)) (hO : a + (n - 1) * b ≤ 3 * 2 |

### `RestrictionBase`（5 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `compatible_extend` | 48 | lemma | lemma compatible_extend {n : ℕ} {ρ : Restriction n} {v : Fin n → Bool} (h : ∀ (i : ℕ) (b : Bool), (i, b) ∈ ρ → ∃ hlt : i |
| `litEval_eq_true_iff` | 64 | lemma | lemma litEval_eq_true_iff {σ : ℕ → Bool} (l : Dnf.Lit) : Dnf.litEval σ l = true ↔ σ l.var = need l := by cases l <;> sim |
| `litEval_eq_false_iff` | 68 | lemma | lemma litEval_eq_false_iff {σ : ℕ → Bool} (l : Dnf.Lit) : Dnf.litEval σ l = false ↔ σ l.var = !(need l) := by cases l <; |
| `killsLit_iff` | 79 | lemma | lemma killsLit_iff {n : ℕ} (ρ : Restriction n) (l : Dnf.Lit) : killsLit ρ l = true ↔ (l.var, !(need l)) ∈ ρ := by simp [ |
| `satLit_iff` | 82 | lemma | lemma satLit_iff {n : ℕ} (ρ : Restriction n) (l : Dnf.Lit) : satLit ρ l = true ↔ (l.var, need l) ∈ ρ := by simp [satLit] |

### `BarrierEscape`（1 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `exists_linear_lt_two_pow` | 126 | theorem | theorem exists_linear_lt_two_pow (c : ℕ) : ∃ n : ℕ, c * n < 2 ^ n := by |

### `ModTwoDegreeLowerBound`（11 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `eval_eq_sum_monVal` | 71 | theorem | theorem eval_eq_sum_monVal {n : Nat} (p : MvPolynomial (Fin n) F) (T : Finset (Fin n)) : MvPolynomial.eval (indVec n T) |
| `mem_toggle_of_ne` | 84 | theorem | theorem mem_toggle_of_ne {n : Nat} {i j : Fin n} (hij : i ≠ j) (T : Finset (Fin n)) : (i ∈ toggle j T) ↔ (i ∈ T) := by |
| `mem_toggle_self` | 90 | theorem | theorem mem_toggle_self {n : Nat} (j : Fin n) (T : Finset (Fin n)) : (j ∈ toggle j T) ↔ (j ∉ T) := by |
| `toggle_toggle` | 96 | theorem | theorem toggle_toggle {n : Nat} (j : Fin n) (T : Finset (Fin n)) : toggle j (toggle j T) = T := by |
| `card_toggle_of_notMem` | 106 | theorem | theorem card_toggle_of_notMem {n : Nat} {j : Fin n} {T : Finset (Fin n)} (hj : j ∉ T) : (toggle j T).card = T.card + 1 : |
| `card_toggle_of_mem` | 112 | theorem | theorem card_toggle_of_mem {n : Nat} {j : Fin n} {T : Finset (Fin n)} (hj : j ∈ T) : (toggle j T).card = T.card - 1 := b |
| `sum_monVal_altSum_eq_zero` | 199 | theorem | theorem sum_monVal_altSum_eq_zero {n : Nat} {d : Fin n →₀ ℕ} (hd : d.sum (fun _ e => e) < n) : (∑ T : Finset (Fin n), (- |
| `altSum_eq_zero_of_lt` | 219 | theorem | theorem altSum_eq_zero_of_lt {n : Nat} {p : MvPolynomial (Fin n) F} (hp : p.totalDegree < n) : altSum n p = 0 := by |
| `sum_neg_one_pow_card_eq_zero` | 247 | theorem | theorem sum_neg_one_pow_card_eq_zero {n : Nat} (hn : 1 ≤ n) : (∑ T : Finset (Fin n), (-1 : F) ^ T.card) = 0 := by |
| `eval_indVec_eq_parity` | 346 | theorem | theorem eval_indVec_eq_parity {n : Nat} {p : MvPolynomial (Fin n) F} (hp : ∀ x : Fin n → Bool, MvPolynomial.eval (fun i |
| `modTwo_degree_lower_bound` | 398 | theorem | theorem modTwo_degree_lower_bound (h2 : (2 : F) ≠ 0) (n : Nat) (p : MvPolynomial (Fin n) F) (hp : ∀ x : Fin n → Bool, Mv |

### `ACC0NoParity`（1 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `two_pow_ten_lt_1025` | 161 | theorem | theorem two_pow_ten_lt_1025 : (2 : Nat) ^ 10 < 1025 := by norm_num |

### `ACC0ModBinary`（2 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `Gate.modBinary_mod_iff` | 59 | theorem | theorem Gate.modBinary_mod_iff (k : Nat) (args : List Nat) : (Gate.mod k args).ModBinary ↔ (k = 2 ∧ args.length = 2) ∨ k |
| `eq_pair_of_length_two` | 124 | theorem | theorem eq_pair_of_length_two {args : List Nat} (h : args.length = 2) : ∃ a b, args = [a, b] := by |

### `ACC0ModBinaryCircuit`（2 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `degree_le_of_depth_binMod` | 173 | theorem | theorem degree_le_of_depth_binMod (n : Nat) (C : Circuit) (hWF : C.WellFormed) (hmod : C.ModBinary) : (polyEvalB F n C). |
| `degree_lower_bound_even_parity` | 201 | theorem | theorem degree_lower_bound_even_parity (h2 : (2 : F) ≠ 0) (n : Nat) (p : MvPolynomial (Fin n) F) (hp : ∀ x : Fin n → Boo |

### `ACC0BinaryXor`（2 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `Gate.binXorSet_mod_iff` | 51 | theorem | theorem Gate.binXorSet_mod_iff (k : Nat) (args : List Nat) : (Gate.mod k args).BinXorSet ↔ (k = 2 ∧ args.length = 2) ∨ k |
| `degree_le_of_depth_binXor` | 328 | theorem | theorem degree_le_of_depth_binXor (n : Nat) (C : Circuit) (hWF : C.WellFormed) (hmod : C.BinXorSet) : (polyEvalX F n C). |

### `ACC0UnboundedGuard`（3 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `evenParityBool_eq_not` | 32 | theorem | theorem evenParityBool_eq_not (n : Nat) (x : Fin n → Bool) : evenParityBool n x = !parityBool n x := by |
| `gateEven_eq_even` | 59 | theorem | theorem gateEven_eq_even (n : Nat) (x : Fin n → Bool) : gateEven n x = evenParityBool n x := by |
| `gateEven_eq_not_parity` | 80 | theorem | theorem gateEven_eq_not_parity (n : Nat) (x : Fin n → Bool) : gateEven n x = !parityBool n x := by |

### `THRDegreeFail`（6 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `leafMax_lit` | 107 | theorem | @[simp] theorem leafMax_lit (p : MvPolynomial (Fin n) F) : (Expr.lit p : Expr F n).leafMax = p.totalDegree := rfl |
| `totalDegree_eval_le_of_leaf_bound` | 166 | theorem | theorem totalDegree_eval_le_of_leaf_bound (e : Expr F n) {m : Nat} (hm : e.leafMax ≤ m) : e.eval.totalDegree ≤ 2 ^ e.dep |
| `thrFun_top_eq_andFun` | 193 | theorem | theorem thrFun_top_eq_andFun (m : Nat) (x : Fin m → Bool) : thrFun m m x = andFun m x := by |
| `prod_X_eq_monomial` | 223 | theorem | theorem prod_X_eq_monomial (n : Nat) : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F)) = MvPolynomial.monomia |
| `andTree_leafMax` | 256 | theorem | @[simp] theorem andTree_leafMax (n : Nat) : (andTree (F := F) n).leafMax = n := |
| `prod_bit_eq_bit_andFun` | 274 | theorem | theorem prod_bit_eq_bit_andFun (n : Nat) (x : Fin n → Bool) : (∏ i : Fin n, ACC0Algebraize.bit (F := F) (x i)) |

### `FssAssembly`（4 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `pow_width_le_pow_t` | 40 | lemma | lemma pow_width_le_pow_t (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {T : Term k} {t : ℕ} (h : t ≤ T.width) : (1 - p) ^ T.width |
| `lsum_pow_le_len_mul` | 46 | lemma | lemma lsum_pow_le_len_mul (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : List (Term k)) (t : ℕ) (h : ∀ T ∈ l, t ≤ T.width) : l |
| `bound_four_lt_one` | 135 | theorem | theorem bound_four_lt_one : ((badTerms fourWide4 3).length : ℚ) * (1 - (1 / 2 : ℚ)) ^ 3 < 1 := by |
| `exact_expected_four` | 140 | theorem | theorem exact_expected_four : lsum (badTerms fourWide4 3) (fun T => (1 - (1 / 2 : ℚ)) ^ T.width) = 1 / 4 := by |

### `ShortClause`（3 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `any_eq_any_filter` | 64 | lemma | lemma any_eq_any_filter {α : Type*} (l : List α) (p q : α → Bool) (hmain : ∀ a ∈ l, q a = false → p a = false) : l.any p |
| `clauseEval_eq_residue_any` | 139 | lemma | lemma clauseEval_eq_residue_any {n : ℕ} {ρ : Restr n} {x : Fin n → Bool} {c : Clause n} (hx : Agree ρ x) (ht : hasTrueLi |
| `filter_var_len_le_one` | 283 | lemma | lemma filter_var_len_le_one {n : ℕ} (c : Clause n) (hnd : (c.map Prod.fst).Nodup) (a : Fin n) : (c.filter (fun l => l.1 |

### `ParityDnfLower`（6 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `card_oddSet_eq_evenSet` | 187 | theorem | theorem card_oddSet_eq_evenSet {n : ℕ} (hn : 0 < n) : (oddSet n).card = (evenSet n).card := by |
| `parity_term_lower` | 264 | theorem | theorem parity_term_lower {n : ℕ} (hn : 0 < n) {d : DNF} (hpar : ∀ x : ℕ → Bool, dnfEval x d = parityN n x) : 2 ^ (n - 1 |
| `length_le_size` | 308 | theorem | theorem length_le_size {n : ℕ} (hn : 0 < n) {d : DNF} (hpar : ∀ x : ℕ → Bool, dnfEval x d = parityN n x) : d.length ≤ si |
| `parity_size_lower` | 319 | theorem | theorem parity_size_lower {n : ℕ} (hn : 0 < n) {d : DNF} (hpar : ∀ x : ℕ → Bool, dnfEval x d = parityN n x) : 2 ^ (n - 1 |
| `toDNF_parity_term_lower` | 327 | theorem | theorem toDNF_parity_term_lower {C : ACC0Syntax.Circuit} {d : DNF} {n : ℕ} (hd : toDNF C = some d) (hn : 0 < n) (hpar : |
| `toDNF_parity_size_lower` | 334 | theorem | theorem toDNF_parity_size_lower {C : ACC0Syntax.Circuit} {d : DNF} {n : ℕ} (hd : toDNF C = some d) (hn : 0 < n) (hpar : |

### `ParityDnfTight`（8 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `bits_eq_testBit` | 42 | theorem | theorem bits_eq_testBit (n k i : ℕ) (h : i < n) : bits n k i = k.testBit i := by |
| `image_range_eq_univ` | 96 | theorem | theorem image_range_eq_univ (n : ℕ) : (Finset.range (2 ^ n)).image (bitsFun n) = (Finset.univ : Finset (Fin n → Bool)) : |
| `filter_image_eq_oddSet` | 103 | theorem | theorem filter_image_eq_oddSet (n : ℕ) : ((Finset.range (2 ^ n)).filter (fun k => parityN n (bits n k) = true)).image (b |
| `filter_length_eq_card` | 159 | theorem | theorem filter_length_eq_card (n : ℕ) : (List.filter (fun k => parityN n (bits n k) == true) (List.range (2 ^ n))).lengt |
| `parity_dnf_exact` | 173 | theorem | theorem parity_dnf_exact (n : ℕ) (hn : 0 < n) : (parityDNF n).length = 2 ^ (n - 1) := by |
| `parity_size_exact` | 179 | theorem | theorem parity_size_exact (n : ℕ) (hn : 0 < n) : size (parityDNF n) = n * 2 ^ (n - 1) := by |
| `parity_term_lower_attained` | 196 | theorem | theorem parity_term_lower_attained (n : ℕ) (hn : 0 < n) : 2 ^ (n - 1) ≤ (parityDNF n).length := |
| `parity_size_lower_attained` | 201 | theorem | theorem parity_size_lower_attained (n : ℕ) (hn : 0 < n) : 2 ^ (n - 1) ≤ size (parityDNF n) := by |

### `ParityCircuitGap`（2 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `numTrue_eq_sum` | 45 | theorem | theorem numTrue_eq_sum (l : List Bool) : numTrue l = (l.map (fun b => if b then 1 else 0)).sum := by |
| `decide_congr_iff` | 59 | theorem | theorem decide_congr_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : decide p = decide q := by |

### `ParityCnfLower`（6 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `any_eq_false_imp` | 67 | theorem | theorem any_eq_false_imp {α : Type*} {p : α → Bool} {l : List α} (h : l.any p = false) {a : α} (ha : a ∈ l) : p a = fals |
| `any_eq_false_of` | 75 | theorem | theorem any_eq_false_of {α : Type*} {p : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = false) → l.any p = false \| [], _ => |
| `all_eq_false_imp` | 82 | theorem | theorem all_eq_false_imp {α : Type*} {p : α → Bool} {l : List α} (h : l.all p = false) : ∃ a ∈ l, p a = false := by |
| `parity_clause_lower` | 249 | theorem | theorem parity_clause_lower {n : ℕ} (hn : 0 < n) {φ : CNF} (hpar : ∀ x : Fin n → Bool, cnfEval (extend n x) φ = parityN |
| `parity_size_lower` | 268 | theorem | theorem parity_size_lower {n : ℕ} (hn : 0 < n) {φ : CNF} (hpar : ∀ x : Fin n → Bool, cnfEval (extend n x) φ = parityN n |
| `bool_eq_not_of_ne` | 294 | theorem | theorem bool_eq_not_of_ne {p q : Bool} (h : p ≠ q) : p = !q := by |

### `PHP`（3 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `two_le_step_size` | 170 | theorem | theorem two_le_step_size {s : ResStep} (h : s.Legal) : 2 ≤ s.left.length + s.right.length + s.out.length := by |
| `le_sum_of_mem` | 189 | theorem | theorem le_sum_of_mem : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → a ≤ l.sum \| [], a, h => by simp at h \| b :: t, a, h => by rcases |
| `two_le_length_of_two_mem` | 293 | theorem | theorem two_le_length_of_two_mem {α : Type*} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : 2 ≤ l.leng |

### `PHPLower`（4 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `le_foldr_max` | 55 | theorem | theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by |
| `stepWidth_le_proofWidth` | 67 | theorem | theorem stepWidth_le_proofWidth {π : ResProof} {s : ResStep} (hs : s ∈ π) : stepWidth s ≤ proofWidth π := |
| `validFrom_sound_except` | 76 | theorem | theorem validFrom_sound_except (σ : ℕ → Bool) (pc : Clause) : ∀ (steps : List ResStep) (avail : CNF), (∀ c ∈ avail, c ≠ |
| `skipAssign_iff` | 140 | theorem | theorem skipAssign_iff (n pstar p h : ℕ) : skipAssign n pstar (phpVar p h) = true ↔ (p < n + 1 ∧ p ≠ pstar ∧ h = skipMap |

### `ResolutionWidth`（1 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `tradeoff_informative_iff` | 139 | theorem | theorem tradeoff_informative_iff {π : ResProof} {w : ℕ} : 1 < 2 ^ (proofWidth π - w) ↔ w < proofWidth π := by |

### `ResolutionRestriction`（11 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `killedB_iff` | 29 | theorem | theorem killedB_iff (ρ : Assignment) (c : Clause) : killedB ρ c = true ↔ ClauseKilled ρ c := by simp [killedB, ClauseKil |
| `keepB_eq_true_iff` | 53 | theorem | theorem keepB_eq_true_iff (ρ : Assignment) (s : ResStep) : keepB ρ s = true ↔ ρ s.pivot = none ∧ killedB ρ s.left = fals |
| `tryRestrict_eq_some_iff` | 55 | theorem | theorem tryRestrict_eq_some_iff (ρ : Assignment) (s s' : ResStep) : tryRestrict ρ s = some s' ↔ keepB ρ s = true ∧ s' = |
| `tryRestrict_eq_none_iff` | 60 | theorem | theorem tryRestrict_eq_none_iff (ρ : Assignment) (s : ResStep) : tryRestrict ρ s = none ↔ keepB ρ s = false := by |
| `extend_eq_of_none` | 98 | theorem | theorem extend_eq_of_none {ρ : Assignment} {τ : ℕ → Bool} {v : ℕ} (h : ρ v = none) : extend ρ τ v = τ v := by simp [exte |
| `extend_eq_of_some` | 99 | theorem | theorem extend_eq_of_some {ρ : Assignment} {τ : ℕ → Bool} {v : ℕ} {b : Bool} (h : ρ v = some b) : extend ρ τ v = b := by |
| `satisfiable_of_restrictCNF` | 112 | theorem | theorem satisfiable_of_restrictCNF {ρ : Assignment} {φ : CNF} (h : Satisfiable (restrictCNF ρ φ)) : Satisfiable φ := by |
| `unsatisfiable_of_restrictCNF` | 113 | theorem | theorem unsatisfiable_of_restrictCNF {ρ : Assignment} {φ : CNF} (h : Unsatisfiable φ) : Unsatisfiable (restrictCNF ρ φ) |
| `lit_var_eq_pivot_of_out_nil` | 223 | theorem | theorem lit_var_eq_pivot_of_out_nil {s : ResStep} (hleg : s.Legal) (hout : s.out = []) {l : Lit} (hl : l ∈ s.left) : l.1 |
| `lit_var_eq_pivot_of_out_nil_right` | 228 | theorem | theorem lit_var_eq_pivot_of_out_nil_right {s : ResStep} (hleg : s.Legal) (hout : s.out = []) {l : Lit} (hl : l ∈ s.right |
| `killedB_eq_false_of_forall_none` | 233 | theorem | theorem killedB_eq_false_of_forall_none {ρ : Assignment} {c : Clause} (h : ∀ l ∈ c, ρ l.1 = none) : killedB ρ c = false |

### `PHPRestriction`（3 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `shrinkClause_eq_nil_of_falsified` | 62 | lemma | lemma shrinkClause_eq_nil_of_falsified {ρ : Partial} {c : Clause} (h : PvsNP.restrictDNF ρ c = some false) : shrinkClaus |
| `shrinkClause_eq_self_of_none` | 74 | lemma | lemma shrinkClause_eq_self_of_none {ρ : Partial} {c : Clause} (h : ∀ l ∈ c, PvsNP.litVal ρ l = none) : shrinkClause ρ c |
| `crit_shrink_eq_self` | 181 | theorem | theorem crit_shrink_eq_self {p h : ℕ} {c : Clause} (hne : ∀ l ∈ c, l.1 ≠ phpVar p h) : shrinkClause (crit p h) c = c := |

### `RestrictRefutation`（5 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `assigned_subset_out` | 91 | theorem | theorem assigned_subset_out {ρ : Assignment} {s : ResStep} {b : Bool} {c : Clause} (hleg : s.Legal) (hc : c = s.left ∨ c |
| `litVal_some_true_iff` | 388 | theorem | theorem litVal_some_true_iff (ρ : Assignment) (l : Lit) : PvsNP.litVal ρ l = some true ↔ ρ l.1 = some l.2 := by |
| `killedB_iff_restrictDNF_true` | 396 | theorem | theorem killedB_iff_restrictDNF_true (ρ : Assignment) (c : Clause) : killedB ρ c = true ↔ PvsNP.restrictDNF ρ c = some t |
| `shrinkClause_eq_restrictClause` | 403 | theorem | theorem shrinkClause_eq_restrictClause (ρ : Assignment) (c : Clause) : PvsNP.PHPRestriction.shrinkClause ρ c = restrictC |
| `applyCNF_eq_restrictCNF` | 428 | theorem | theorem applyCNF_eq_restrictCNF (ρ : Assignment) (φ : CNF) : PvsNP.PHPRestriction.applyCNF ρ φ = restrictCNF ρ φ := by |

### `WStepElim`（7 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `validFromW_sound` | 30 | theorem | theorem validFromW_sound (σ : ℕ → Bool) : ∀ (steps : List WStep) (avail : CNF), (∀ c ∈ avail, ClauseSat c σ) → ValidFrom |
| `satisfiable_not_isRefutationW` | 74 | theorem | theorem satisfiable_not_isRefutationW {φ : CNF} (h : Satisfiable φ) (π : List WStep) : ¬ IsRefutationW π φ := by |
| `isRefutationW_annotate_iff` | 172 | theorem | theorem isRefutationW_annotate_iff {φ : CNF} {π : ResProof} (hlast : π.lastOut = some []) : IsRefutationW (annotate π) φ |
| `validFrom_single_empty_eq_nil` | 196 | theorem | theorem validFrom_single_empty_eq_nil {π : ResProof} (h : ValidFrom [[]] π) : π = [] := by |
| `no_refutation_single_empty` | 207 | theorem | theorem no_refutation_single_empty : ¬ ∃ π : ResProof, IsRefutation π [[]] := by |
| `single_weakL_forces_empty_axiom` | 231 | theorem | theorem single_weakL_forces_empty_axiom {φ : CNF} {w : WStep} (h : IsRefutationW [w] φ) (hk : w.kind = WKind.weakL) : [] |
| `single_weakR_forces_empty_axiom` | 259 | theorem | theorem single_weakR_forces_empty_axiom {φ : CNF} {w : WStep} (h : IsRefutationW [w] φ) (hk : w.kind = WKind.weakR) : [] |

### `SizeWidthConditional`（8 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `one_le_proofSize` | 80 | theorem | theorem one_le_proofSize {φ : CNF} {π : ResProof} (h : IsRefutation π φ) : 1 ≤ proofSize π := |
| `size_lower_of_excess` | 111 | theorem | theorem size_lower_of_excess (hBW : SizeWidthTradeoff) {φ : CNF} {π : ResProof} {k : ℕ} (href : IsRefutation π φ) (hk : |
| `size_lower_at_gap` | 119 | theorem | theorem size_lower_at_gap (hBW : SizeWidthTradeoff) {φ : CNF} {π : ResProof} (href : IsRefutation π φ) : 2 ^ (proofWidth |
| `size_lower_mono` | 125 | theorem | theorem size_lower_mono {π : ResProof} {k l : ℕ} (hkl : k ≤ l) (h : 2 ^ l ≤ proofSize π) : 2 ^ k ≤ proofSize π := |
| `php_size_lower_conditional` | 136 | theorem | theorem php_size_lower_conditional (hBW : SizeWidthTradeoff) {n k : ℕ} (hn : 2 ≤ n) {π : ResProof} (href : IsRefutation |
| `php_size_lower_conditional'` | 143 | theorem | theorem php_size_lower_conditional' (hBW : SizeWidthTradeoff) {n k : ℕ} (hn : 2 ≤ n) {π : ResProof} (href : IsRefutation |
| `php_size_lower_at_gap` | 151 | theorem | theorem php_size_lower_at_gap (hBW : SizeWidthTradeoff) {n : ℕ} (hn : 2 ≤ n) {π : ResProof} (href : IsRefutation π (php |
| `one_lt_two_pow_iff` | 191 | theorem | theorem one_lt_two_pow_iff {k : ℕ} : 1 < 2 ^ k ↔ 0 < k := by |

### `HakenSurvival`（5 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `survives_iff_not_satisfied` | 90 | lemma | lemma survives_iff_not_satisfied {v : ℕ} (ρ : Fin v → RV) (c : Clause v) : survives ρ c ↔ ¬ satisfied ρ c := |
| `card_le_of_clause` | 95 | lemma | lemma card_le_of_clause {v : ℕ} (c : Clause v) : c.w ≤ v := by |
| `pow_mul_le_pow` | 164 | theorem | theorem pow_mul_le_pow {v w : ℕ} (h : w ≤ v) : 2 ^ w * 3 ^ (v - w) ≤ 3 ^ v := by |
| `natCard_eq_filter` | 177 | lemma | lemma natCard_eq_filter (v : ℕ) (P : (Fin v → RV) → Prop) : Nat.card {ρ : Fin v → RV // P ρ} = (Finset.univ.filter P).ca |
| `probOf_eq_filter` | 182 | lemma | lemma probOf_eq_filter (v : ℕ) (P : (Fin v → RV) → Prop) : probOf v P = ((Finset.univ.filter P).card : ℚ) / 3 ^ v := by |

### `HakenMeasure`（8 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `pinnedB_eq_true_iff` | 45 | theorem | theorem pinnedB_eq_true_iff {n : ℕ} {ρ : Partial} {p : ℕ} : pinnedB n ρ p = true ↔ pinned n ρ p := by |
| `pinnedB_eq_false_iff` | 49 | theorem | theorem pinnedB_eq_false_iff {n : ℕ} {ρ : Partial} {p : ℕ} : pinnedB n ρ p = false ↔ ¬ pinned n ρ p := by |
| `mu_le_succ` | 74 | theorem | theorem mu_le_succ (n : ℕ) (ρ : Partial) : mu n ρ ≤ n + 1 := by |
| `mu_le_of_pinned` | 81 | theorem | theorem mu_le_of_pinned {n : ℕ} {ρ : Partial} {p₀ : ℕ} (hp₀ : p₀ < n + 1) (hpin : pinned n ρ p₀) : mu n ρ ≤ n := by |
| `pinned_pin_iff` | 108 | theorem | theorem pinned_pin_iff {n : ℕ} {ρ : Partial} {p h q : ℕ} (hqp : q ≠ p) : pinned n (pin ρ p h) q ↔ pinned n ρ q := by |
| `card_wideUnion_le_sum` | 266 | theorem | theorem card_wideUnion_le_sum (W : ℕ) (ρ : ι → Partial) (l : List Clause) : (wideUnion W ρ l).card ≤ (l.map (fun c => (w |
| `sum_map_le_mul_length` | 276 | theorem | theorem sum_map_le_mul_length {l : List Clause} {f : Clause → ℕ} {B : ℕ} (h : ∀ c ∈ l, f c ≤ B) : (l.map f).sum ≤ l.leng |
| `hakenMain_iff_php` | 374 | theorem | theorem hakenMain_iff_php : HakenMain ↔ PvsNP.PHP.HakenLowerBound := Iff.rfl |

### `PHPRestrictEmbed`（6 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `residualCNF_eq_explicit` | 161 | theorem | theorem residualCNF_eq_explicit (ps hs : List ℕ) (hplen : ps.length = hs.length + 1) : residualCNF ps hs = residualExpli |
| `mem_residualCNF_iff` | 197 | theorem | theorem mem_residualCNF_iff {ps hs : List ℕ} {c : Clause} : c ∈ residualCNF ps hs ↔ ∃ d ∈ php hs.length, renameClause (e |
| `residualExplicit_width_lower` | 360 | theorem | theorem residualExplicit_width_lower (ps hs : List ℕ) (hhs : hs.Nodup) {π : ResProof} (h : IsRefutation π (residualExpli |
| `residual_width_lower` | 365 | theorem | theorem residual_width_lower (k : ℕ) (ps hs : List ℕ) (hhs : hs.Nodup) (hk : hs.length = k) (hplen : ps.length = k + 1) |
| `residual_eq_php_one` | 373 | theorem | theorem residual_eq_php_one : residualCNF [0, 1] [0] = php 1 := by |
| `residual_width_lower_instance` | 381 | theorem | theorem residual_width_lower_instance : 1 ≤ proofWidth phpOneProof := |

### `HakenIterate`（8 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `length_le_proofSize` | 59 | theorem | theorem length_le_proofSize {φ : CNF} {π : ResProof} (h : IsRefutation π φ) : π.length ≤ proofSize π := by |
| `proofWidthW_lt_of_narrow` | 86 | theorem | theorem proofWidthW_lt_of_narrow {W : ℕ} (hW : 0 < W) {ρ : Assignment} {π : ResProof} (hnarrow : ∀ c ∈ clausesOf π, clau |
| `not_badBound_of_widthLowerBound` | 215 | theorem | theorem not_badBound_of_widthLowerBound (n : ℕ) (ρ₀ : Partial) (W : ℕ) (φ : CNF) (π : ResProof) (ρ : ι → Partial) (href |
| `size_lower_of_iteration` | 235 | theorem | theorem size_lower_of_iteration (n : ℕ) (ρ₀ : Partial) (W : ℕ) (φ : CNF) (π : ResProof) (ρ : ι → Partial) {B t : ℕ} (hre |
| `four_mul_two_pow_le_three_pow` | 276 | theorem | theorem four_mul_two_pow_le_three_pow (k : ℕ) (hk : 2 ≤ k) : 4 * 2 ^ (5 * k) ≤ 3 ^ (4 * k) := by |
| `php_size_lower_conditional` | 296 | theorem | theorem php_size_lower_conditional {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k) {ρ₀ : Partial} {π : ResProof} {ρ : Fin (3 ^ n |
| `restrictCNF_eq_nil_of_all_killed` | 352 | theorem | theorem restrictCNF_eq_nil_of_all_killed {ρ : Assignment} {φ : CNF} (h : ∀ c ∈ φ, ClauseKilled ρ c) : restrictCNF ρ φ = |
| `validFromW_nil_eq_nil` | 363 | theorem | theorem validFromW_nil_eq_nil {π : List WStep} (h : ValidFromW ([] : CNF) π) : π = [] := by |

### `PHPRestrictBridge`（9 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `pinned_eq_true` | 67 | lemma | lemma pinned_eq_true {ρ : PvsNP.Partial} {p h : ℕ} : pinned ρ p h = true ↔ ρ (phpVar p h) = some true := by simp [pinned |
| `pinnedInRange_eq_false` | 76 | lemma | lemma pinnedInRange_eq_false {ρ : PvsNP.Partial} {n p : ℕ} : pinnedInRange ρ n p = false ↔ ∀ h < n, ρ (phpVar p h) ≠ som |
| `occupied_eq_false` | 80 | lemma | lemma occupied_eq_false {ρ : PvsNP.Partial} {n h : ℕ} : occupied ρ n h = false ↔ ∀ p < n + 1, ρ (phpVar p h) ≠ some true |
| `eq_none_of_not_true_not_false` | 97 | lemma | lemma eq_none_of_not_true_not_false {ρ : PvsNP.Partial} {v : ℕ} (hf : ρ v ≠ some false) (ht : ρ v ≠ some true) : ρ v = n |
| `negative_clause_width_le_two` | 183 | theorem | theorem negative_clause_width_le_two {ρ : PvsNP.Partial} {n : ℕ} (hpin : PinOnlyTrueOn ρ n) {d : Clause} (hd : d ∈ PvsNP |
| `residual_hole_present` | 250 | theorem | theorem residual_hole_present {ρ : PvsNP.Partial} {n p q h : ℕ} (hpin : PinOnlyTrueOn ρ n) (hp : p ∈ ps ρ n) (hq : q ∈ p |
| `residual_width_lower_at` | 286 | theorem | theorem residual_width_lower_at {ρ : PvsNP.Partial} {n : ℕ} (hplen : (ps ρ n).length = (hs ρ n).length + 1) {π : ResProo |
| `width_lower_concrete` | 322 | theorem | theorem width_lower_concrete : 1 ≤ proofWidth ρpinProof := |
| `occupied_hole_pair_extra` | 327 | theorem | theorem occupied_hole_pair_extra : ([(phpVar 1 0, false), (phpVar 2 0, false)] : Clause) ∈ PvsNP.ResolutionRestriction.r |

### `HakenStep`（4 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `crit_eq_some_true_iff` | 87 | lemma | lemma crit_eq_some_true_iff {p h v : ℕ} : PvsNP.HakenMeasure.crit p h v = some true ↔ v = phpVar p h := by |
| `crit_eq_true_of_ne_none` | 97 | lemma | lemma crit_eq_true_of_ne_none {p h v : ℕ} (hne : PvsNP.HakenMeasure.crit p h v ≠ none) : PvsNP.HakenMeasure.crit p h v = |
| `killed_crit_iff` | 110 | lemma | lemma killed_crit_iff {p h : ℕ} {c : Clause} : ClauseKilled (PvsNP.HakenMeasure.crit p h) c ↔ ∃ l ∈ c, l.1 = phpVar p h |
| `restrictClause_crit_eq_self` | 160 | lemma | lemma restrictClause_crit_eq_self {p h : ℕ} {c : Clause} (hne : ∀ l ∈ c, l.1 ≠ phpVar p h) : restrictClause (PvsNP.Haken |

### `HakenEncode`（8 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `phpVar_lt_sq` | 45 | theorem | theorem phpVar_lt_sq {p h n : ℕ} (hp : p ≤ n) (hh : h ≤ n) : phpVar p h < (n + 1) ^ 2 := by |
| `phpVar_lt_vOf` | 53 | theorem | theorem phpVar_lt_vOf {p h n : ℕ} (hp : p < n + 1) (hh : h < n) : phpVar p h < vOf n := by |
| `six_lt_seven` | 63 | theorem | theorem six_lt_seven : (2 + 1) * 2 < phpVar 2 1 := by |
| `encPigeon_w_eq_length` | 114 | theorem | theorem encPigeon_w_eq_length (n p : ℕ) (hp : p ≤ n) : (encPigeon n p hp).w = (pigeonClause n p).length := by |
| `encPigeon_w_eq_clauseWidth` | 120 | theorem | theorem encPigeon_w_eq_clauseWidth (n p : ℕ) (hp : p ≤ n) : (encPigeon n p hp).w = PvsNP.ResolutionWidth.clauseWidth (pi |
| `count_php_wide_exact` | 224 | theorem | theorem count_php_wide_exact {n : ℕ} (hn : 0 < n) : (((List.range (n + 1)).map (pigeonClause n)).toFinset).card = n + 1 |
| `mem_php_wide_iff` | 231 | theorem | theorem mem_php_wide_iff {n W : ℕ} (hW3 : 3 ≤ W) (hWn : W ≤ n) {c : Clause} : (c ∈ php n ∧ W ≤ PvsNP.ResolutionWidth.cla |
| `encHole_w` | 265 | theorem | theorem encHole_w (n a b h : ℕ) (ha : a ≤ n) (hb : b ≤ n) (hh : h ≤ n) (hab : a ≠ b) : (encHole n a b h ha hb hh hab).w |

### `RestrictDiff`（4 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `rho_eq_crit` | 50 | theorem | theorem rho_eq_crit : PvsNP.HakenMeasure.crit 0 0 = PvsNP.PHPRestriction.crit 0 0 := rfl |
| `applyCNF_eq_restrictCNF` | 53 | theorem | theorem applyCNF_eq_restrictCNF : PvsNP.PHPRestriction.applyCNF (PvsNP.PHPRestriction.crit 0 0) (php 2) = restrictCNF rh |
| `restrict_width_lower` | 164 | theorem | theorem restrict_width_lower {π : ResProof} (h : IsRefutation π (restrictCNF rho (php 2))) : 2 ≤ proofWidth π := by |
| `residual_width_lower_inst` | 171 | theorem | theorem residual_width_lower_inst {π : ResProof} (h : IsRefutation π (residualCNF [1, 2] [1])) : 1 ≤ proofWidth π := |

### `HakenVacuity`（2 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `width_table_rhoStar` | 62 | theorem | theorem width_table_rhoStar : (clausesOf phpOneProof).map (fun c => clauseWidth (restrictClause (crit 0 0) c)) = [0, 1, |
| `width_lt_two` | 67 | theorem | theorem width_lt_two {c : Clause} (hc : c ∈ clausesOf phpOneProof) : clauseWidth (restrictClause (crit 0 0) c) < 2 := by |

### `HakenTrans`（1 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `survives_iff_not_killed` | 73 | theorem | theorem survives_iff_not_killed {v : ℕ} (ρ : Fin v → PvsNP.HakenSurvival.RV) (c : PvsNP.HakenSurvival.Clause v) : PvsNP. |

### `HakenWidthWFix`（2 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `size_lower_of_iteration_noDrop` | 230 | theorem | theorem size_lower_of_iteration_noDrop {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ) (ρ₀ : PvsNP.Partial) (W : ℕ) (φ : |
| `php_size_lower_noDrop` | 295 | theorem | theorem php_size_lower_noDrop {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k) {ρ₀ : PvsNP.Partial} {π : ResProof} {ρ : Fin (3 ^ |

### `HakenNoDropCount`（8 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `pinned_toPartial_iff` | 83 | theorem | theorem pinned_toPartial_iff {n p : ℕ} {g : Fin (n * (n + 1)) → RV} : pinned n (toPartial g) p ↔ ∃ x : Fin (n * (n + 1)) |
| `mu_toPartial_eq_succ_iff` | 109 | theorem | theorem mu_toPartial_eq_succ_iff {n : ℕ} {g : Fin (n * (n + 1)) → RV} : mu n (toPartial g) = n + 1 ↔ ∀ x, g x ≠ some tru |
| `noDropB_toPartial_iff` | 135 | theorem | theorem noDropB_toPartial_iff {n : ℕ} {g : Fin (n * (n + 1)) → RV} : noDropB n (fun _ => (none : Option Bool)) (toPartia |
| `four_mul_two_pow_le_three_pow_add` | 193 | theorem | theorem four_mul_two_pow_le_three_pow_add (k : ℕ) : 4 * 2 ^ (6 + k) ≤ 3 ^ (6 + k) := by |
| `four_mul_two_pow_le_three_pow_of_ge` | 205 | theorem | theorem four_mul_two_pow_le_three_pow_of_ge {v : ℕ} (hv : 6 ≤ v) : 4 * 2 ^ v ≤ 3 ^ v := by |
| `six_le_vars` | 211 | theorem | theorem six_le_vars {n : ℕ} (hn : 2 ≤ n) : 6 ≤ n * (n + 1) := by |
| `four_mul_two_pow_le_three_pow_php` | 217 | theorem | theorem four_mul_two_pow_le_three_pow_php {n : ℕ} (hn : 2 ≤ n) : 4 * 2 ^ (n * (n + 1)) ≤ 3 ^ (n * (n + 1)) := |
| `size_lower_of_iteration_noDrop_hnoAll` | 233 | theorem | theorem size_lower_of_iteration_noDrop_hnoAll {n W t B : ℕ} (hn : 2 ≤ n) {φ : CNF} {π : ResProof} (href : IsRefutation π |

### `HakenEncodeProof`（5 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `lit_lt_proofVar` | 50 | theorem | theorem lit_lt_proofVar {π : ResProof} {c : Clause} (hc : c ∈ clausesOf π) {l : Lit} (hl : l ∈ c) : l.1 < proofVar π := |
| `mem_vars_canon_iff` | 108 | theorem | theorem mem_vars_canon_iff (c : Clause) (x : ℕ) : x ∈ (canon c).map (fun l => l.1) ↔ x ∈ c.map (fun l => l.1) := by |
| `clauseWidth_eq_length_of_nodup` | 134 | theorem | theorem clauseWidth_eq_length_of_nodup {c : Clause} (h : (c.map (fun l => l.1)).Nodup) : clauseWidth c = c.length := by |
| `encProofClause_w_eq_length` | 156 | theorem | theorem encProofClause_w_eq_length (π : ResProof) (c : Clause) (hc : c ∈ clausesOf π) (h : (c.map (fun l => l.1)).Nodup) |
| `card_proofClauseSet_le_three` | 211 | theorem | theorem card_proofClauseSet_le_three (π : ResProof) : (proofClauseSet π).card ≤ 3 * π.length := by |

### `HakenSpaceFix`（4 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `le_vOf` | 86 | theorem | theorem le_vOf (n : ℕ) : n ≤ vOf n := by |
| `four_mul_two_pow_div_four_le_three_pow` | 103 | theorem | theorem four_mul_two_pow_div_four_le_three_pow {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k) : 4 * 2 ^ (n / 4) ≤ 3 ^ n := by |
| `php_size_lower_noDrop_space` | 165 | theorem | theorem php_size_lower_noDrop_space {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k) {π : ResProof} (href : IsRefutation π (php n |
| `php_size_lower_noDrop_space'` | 179 | theorem | theorem php_size_lower_noDrop_space' {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k) {π : ResProof} (href : IsRefutation π (php |

### `HakenWideSetCount`（4 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `clauseVars_restrict_subset` | 90 | theorem | theorem clauseVars_restrict_subset (ρ : Partial) (c : Clause) : clauseVars (restrictClause ρ c) ⊆ clauseVars c := by |
| `width_ge_iff` | 126 | theorem | theorem width_ge_iff {c : Clause} (hin : ∀ l ∈ c, l.1 < vOf n) (hk : clauseWidth c ≤ n) (g : Fin (vOf n) → RV) : n ≤ cla |
| `lt_vOf_of_phpVar` | 279 | theorem | theorem lt_vOf_of_phpVar {c : Clause} (h : ∀ l ∈ c, ∃ p h', p < n + 1 ∧ h' < n ∧ l.1 = phpVar p h') : ∀ l ∈ c, l.1 < vOf |
| `size_lower_of_iteration_noDrop_wide` | 314 | theorem | theorem size_lower_of_iteration_noDrop_wide {n t : ℕ} {φ : CNF} {π : ResProof} (href : IsRefutation π φ) (hin : ∀ c ∈ cl |

### `HakenOldWrapperFalse`（2 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `not_n_le_proofWidthW_nil` | 119 | theorem | theorem not_n_le_proofWidthW_nil {n : ℕ} (hn : 1 ≤ n) : ¬ (n ≤ proofWidthW ([] : List WStep)) := by |
| `counterexample_in_haken_domain` | 184 | theorem | theorem counterexample_in_haken_domain (k : ℕ) (hk : 2 ≤ k) : [] ∈ restrictCNF rhoTwo (php (4 * k)) ∧ IsRefutationW ([] |

### `HakenWidthInjective`（2 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `eq_some_true_of_ne_none_of_ne_false` | 74 | theorem | theorem eq_some_true_of_ne_none_of_ne_false {x : Option Bool} (h1 : x ≠ none) (h2 : x ≠ some false) : x = some true := b |
| `eq_some_false_of_ne_none_of_ne_true` | 82 | theorem | theorem eq_some_false_of_ne_none_of_ne_true {x : Option Bool} (h1 : x ≠ none) (h2 : x ≠ some true) : x = some false := b |

### `HakenAssembly`（4 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `foldr_max_lt` | 78 | theorem | theorem foldr_max_lt {l : List ℕ} {k : ℕ} (h : ∀ a ∈ l, a < k) (hk : 0 < k) : l.foldr max 0 < k := by |
| `stepWidth_lt_of_clauses_narrow` | 89 | theorem | theorem stepWidth_lt_of_clauses_narrow {k : ℕ} {σ : List WStep} (hnarrow : ∀ c ∈ clausesOfW σ, clauseWidth c < k) {w : W |
| `proofWidthW_lt_of_stepWidth` | 97 | theorem | theorem proofWidthW_lt_of_stepWidth {k : ℕ} {σ : List WStep} (h : ∀ w ∈ σ, stepWidth w.step < k) (hk : 0 < k) : proofWid |
| `size_lower_of_injective_family` | 216 | theorem | theorem size_lower_of_injective_family {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ι → PvsNP.Partial} {n k : ℕ} {ρ₀ : Pv |

### `HakenSpaceV3`（5 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `le_vOf3` | 79 | theorem | theorem le_vOf3 (n : ℕ) : n ≤ vOf n := by |
| `php_var_lt_vOf3` | 92 | theorem | theorem php_var_lt_vOf3 {p h n : ℕ} (hp : p ≤ n) (hh : h ≤ n) : phpVar p h < vOf n := by |
| `php_vars_lt_vOf3` | 101 | theorem | theorem php_vars_lt_vOf3 {n : ℕ} {c : Clause} (hc : c ∈ php n) {l : Lit} (hl : l ∈ c) : l.1 < vOf n := by |
| `php_size_lower_space3` | 264 | theorem | theorem php_size_lower_space3 {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k) {π : ResProof} (href : IsRefutation π (php n)) (hB |
| `php_size_lower_space3'` | 279 | theorem | theorem php_size_lower_space3' {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k) {π : ResProof} (href : IsRefutation π (php n)) (h |

### `HakenOneShotCount`（9 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `lt_vOf_of_mem_clauseVars` | 80 | theorem | theorem lt_vOf_of_mem_clauseVars {c : Clause} (hin : ∀ l ∈ c, l.1 < vOf n) {w : ℕ} (hw : w ∈ clauseVars c) : w < vOf n : |
| `clauseVars_restrict_subset_filter` | 88 | theorem | theorem clauseVars_restrict_subset_filter (ρ : Partial) (c : Clause) : clauseVars (restrictClause ρ c) ⊆ (clauseVars c). |
| `clauseWidth_restrict_le_noneSet` | 98 | theorem | theorem clauseWidth_restrict_le_noneSet (ρ : Partial) (c : Clause) : clauseWidth (restrictClause ρ c) ≤ ((clauseVars c). |
| `le_noneSet_of_wide` | 129 | theorem | theorem le_noneSet_of_wide {c : Clause} (hin : ∀ l ∈ c, l.1 < vOf n) {g : Fin (vOf n) → RV} {W : ℕ} (h : W ≤ clauseWidth |
| `card_wideSet_le_choose` | 168 | theorem | theorem card_wideSet_le_choose (c : Clause) (hin : ∀ l ∈ c, l.1 < vOf n) (W : ℕ) : (wideSet W (rhoOf n) c).card ≤ (claus |
| `card_wideSet_le_uniform` | 210 | theorem | theorem card_wideSet_le_uniform {c : Clause} (hin : ∀ l ∈ c, l.1 < vOf n) (hkn : clauseWidth c ≤ n) (W : ℕ) : (wideSet W |
| `card_wideSet_le_choose_tight` | 218 | theorem | theorem card_wideSet_le_choose_tight {c : Clause} (hin : ∀ l ∈ c, l.1 < vOf n) (hkn : clauseWidth c = n) : (wideSet n (r |
| `threshold_iff` | 295 | theorem | theorem threshold_iff (m W : ℕ) (hW : W ≤ vOf n) : 3 * m * (n.choose W * 3 ^ (vOf n - W)) < 3 ^ (vOf n) ↔ 3 * m * n.choo |
| `hypothesis_satisfiable_n4` | 324 | theorem | theorem hypothesis_satisfiable_n4 : 3 * 3 * (Nat.choose 4 4 * 3 ^ (vOf 4 - 4)) < 3 ^ (vOf 4) := by decide |

### `HakenSpaceV4`（9 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `vOf_eq_sq` | 74 | theorem | theorem vOf_eq_sq (n : ℕ) : vOf n = (n + 1) ^ 2 := by |
| `le_vOf4` | 77 | theorem | theorem le_vOf4 (n : ℕ) : n ≤ vOf n := by |
| `vOf_eq_vars` | 86 | theorem | theorem vOf_eq_vars (n : ℕ) : vOf n = n * (n + 1) + (n + 1) := by |
| `mu_eq_succ_iff` | 114 | theorem | theorem mu_eq_succ_iff (n : ℕ) (ρ : Partial) : mu n ρ = n + 1 ↔ ∀ p, p < n + 1 → ¬ pinned n ρ p := by |
| `noDropB_toPartialV_iff` | 129 | theorem | theorem noDropB_toPartialV_iff {n : ℕ} {g : Fin (vOf n) → RV} : noDropB n (fun _ => (none : Option Bool)) (toPartialV (v |
| `forall_varFin_iff` | 156 | theorem | theorem forall_varFin_iff {n : ℕ} {g : Fin (vOf n) → RV} : (∀ x : Fin (n * (n + 1)), g (varFin n x) ≠ some true) ↔ ∀ p, |
| `three_mul_le_two_pow_add` | 233 | theorem | theorem three_mul_le_two_pow_add : ∀ m, 3 * (4 + m) ≤ 2 ^ (4 + m) := by |
| `three_mul_le_two_pow` | 248 | theorem | theorem three_mul_le_two_pow {n : ℕ} (hn : 4 ≤ n) : 3 * n ≤ 2 ^ n := by |
| `php_size_lower_noDrop_final` | 491 | theorem | theorem php_size_lower_noDrop_final {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k) {π : ResProof} (href : IsRefutation π (php n |

### `HakenOneShotJoint`（6 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `le_vOf` | 92 | theorem | theorem le_vOf (n : ℕ) : n ≤ PvsNP.HakenEncode.vOf n := by |
| `W4_le_vOf` | 98 | theorem | theorem W4_le_vOf (n : ℕ) : n / 4 ≤ PvsNP.HakenEncode.vOf n := |
| `W4_hypothesis_impossible_n8` | 151 | theorem | theorem W4_hypothesis_impossible_n8 {π : ResProof} (h : IsRefutation π (php 8)) : ¬ (3 * π.length * Nat.choose 8 (8 / 4) |
| `card_pinned_le_card_occupied` | 195 | theorem | theorem card_pinned_le_card_occupied {ρ : PvsNP.Partial} (hpin : PinOnlyTrueOn ρ n) (hinj : PvsNP.HakenWidthInjective.Pi |
| `hs_length_le_n_sub_pinned` | 235 | theorem | theorem hs_length_le_n_sub_pinned {ρ : PvsNP.Partial} (hpin : PinOnlyTrueOn ρ n) (hinj : PvsNP.HakenWidthInjective.PinIn |
| `hs_length_lt_of_narrow_pigeon` | 318 | theorem | theorem hs_length_lt_of_narrow_pigeon {ρ : PvsNP.Partial} {p W : ℕ} (hpin : PinOnlyTrueOn ρ n) (hp : p < n + 1) (hnarrow |

### `HakenTailBound`（9 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `choose_succ_le_self` | 53 | theorem | theorem choose_succ_le_self {w j : ℕ} (hjw : j < w) (h : w ≤ 2 * j + 1) : w.choose (j + 1) ≤ w.choose j := by |
| `tail_le_two_term` | 108 | theorem | theorem tail_le_two_term {w W : ℕ} (hW : w ≤ 2 * W + 1) (hWw : W ≤ w) : tail w W ≤ 2 * term w W := by |
| `card_neq_none` | 216 | theorem | theorem card_neq_none : Nat.card {v : RV // v ≠ none} = 2 := by |
| `sum_range_ite_eq_tail` | 282 | theorem | theorem sum_range_ite_eq_tail (w W : ℕ) (hWw : W ≤ w) : (∑ m ∈ Finset.range (w + 1), (if W ≤ m then term w m else 0)) = |
| `sum_powerset_card_eq_tail` | 306 | theorem | theorem sum_powerset_card_eq_tail (S : Finset (Fin (vOf n))) (W : ℕ) (hW : W ≤ S.card) : (∑ T ∈ S.powerset.filter (fun T |
| `card_funBad_le_tail` | 324 | theorem | theorem card_funBad_le_tail (S : Finset (Fin (vOf n))) (W : ℕ) (hW : W ≤ S.card) : (Finset.univ.filter (fun g : Fin (vOf |
| `wideSet_eq_empty_of_lt` | 380 | theorem | theorem wideSet_eq_empty_of_lt {c : Clause} {W : ℕ} (hlt : clauseWidth c < W) : wideSet W (rhoOf n) c = ∅ := by |
| `card_wideSet_le_tail` | 390 | theorem | theorem card_wideSet_le_tail (c : Clause) (hin : ∀ l ∈ c, l.1 < vOf n) {W : ℕ} (hW : W ≤ clauseWidth c) : (wideSet W (rh |
| `list_sum_map_le_length_mul` | 449 | theorem | theorem list_sum_map_le_length_mul {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ) (h : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ |

### `HakenStandardize`（7 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `proofSize_eq_sum_stepSize` | 39 | theorem | theorem proofSize_eq_sum_stepSize (π : ResProof) : proofSize π = (π.map stepSize).sum := rfl |
| `length_le_of_nodup_subset` | 41 | theorem | theorem length_le_of_nodup_subset {a b : List Lit} (hnd : a.Nodup) (h : ∀ x ∈ a, x ∈ b) : a.length ≤ b.length := by |
| `proofSize_stdProof_le_of_legal` | 57 | theorem | theorem proofSize_stdProof_le_of_legal {π : ResProof} (hleg : ∀ s ∈ π, s.Legal) : proofSize (stdProof π) ≤ proofSize π : |
| `resolventLits_eq_nil_of_out_nil` | 86 | theorem | theorem resolventLits_eq_nil_of_out_nil {s : ResStep} (h : s.Legal) (hout : s.out = []) : s.resolventLits = [] := by |
| `clauseWidth_le_of_litsub` | 136 | theorem | theorem clauseWidth_le_of_litsub {c d : Clause} (h : ∀ l ∈ c, l ∈ d) : clauseWidth c ≤ clauseWidth d := |
| `wideSet_pad_eq_univ` | 327 | theorem | theorem wideSet_pad_eq_univ {n : ℕ} (hn : 1 ≤ n) : wideSet (n - 1) (PvsNP.HakenSpaceV4.rhoOf4 n) (padStep n).out = Finse |
| `php_size_lower_noDrop_noWeakening` | 386 | theorem | theorem php_size_lower_noDrop_noWeakening {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k) {π : ResProof} (href : IsRefutation π |

### `HakenBipolar`（1 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `holeClause_width_le_two` | 143 | theorem | theorem holeClause_width_le_two (ρ : Assignment) {p q h : ℕ} (hpq : p ≠ q) : clauseWidth (restrictClause ρ (holeClause p |

### `HakenBipolarCount`（4 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `filter_true_eq_self` | 159 | theorem | theorem filter_true_eq_self {α : Type*} {p : α → Bool} {l : List α} (h : ∀ x ∈ l, p x = true) : l.filter p = l := by |
| `card_holeSubsets` | 184 | theorem | theorem card_holeSubsets (m : ℕ) : Nat.card {s : Finset (Fin n) // s.card = m} = n.choose m := by |
| `no_good_narrow_of_W_le_k` | 306 | theorem | theorem no_good_narrow_of_W_le_k {k W : ℕ} {π : ResProof} (href : IsRefutation π (php n)) (hk : k ≤ n) (hWk : W ≤ k) (g |
| `threshold_empty_at_W_eq_k` | 328 | theorem | theorem threshold_empty_at_W_eq_k {k : ℕ} {π : ResProof} (hk1 : 1 ≤ k) (hin : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < vOf n) ( |

### `HakenWidthUpgrade`（1 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `noHoleDoubleTrue_iff_pinInjective` | 178 | theorem | theorem noHoleDoubleTrue_iff_pinInjective (ρ : PvsNP.Partial) (n : ℕ) : NoHoleDoubleTrue ρ n ↔ PinInjective ρ n := |

### `HakenBiasedWeight`（3 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `wt_eq_prod` | 52 | lemma | lemma wt_eq_prod {v : ℕ} (m : ℕ) (ρ : Restr v) : wt m ρ = ∏ i, (if ρ i = none then m else 1) := by |
| `mem_specAssigned_iff` | 178 | lemma | lemma mem_specAssigned_iff {v : ℕ} (S : Finset (Fin v)) (ρ : Restr v) : (∀ i, ρ i ∈ specAssigned S i) ↔ ∀ i ∈ S, ρ i ≠ n |
| `mem_specUnset_iff` | 196 | lemma | lemma mem_specUnset_iff {v : ℕ} (S : Finset (Fin v)) (ρ : Restr v) : (∀ i, ρ i ∈ specUnset S i) ↔ ∀ i ∈ S, ρ i = none := |

### `HakenBiasedWeightGen`（3 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `wt3_eq_prod` | 63 | lemma | lemma wt3_eq_prod {v : ℕ} (a b c : ℕ) (ρ : Restr v) : wt3 a b c ρ = ∏ i, pol a b c (ρ i) := by |
| `mem_specT_iff` | 141 | lemma | lemma mem_specT_iff {v : ℕ} (S T : Finset (Fin v)) (hT : T ⊆ S) (ρ : Restr v) : (∀ i, ρ i ∈ specT S T i) ↔ T = S.filter |
| `sum_weight_exactly` | 199 | theorem | theorem sum_weight_exactly {v : ℕ} (a b c : ℕ) (S : Finset (Fin v)) (j : ℕ) : (∑ ρ : Restr v, if (S.filter (fun i => ρ i |

### `HakenBiasedSanity`（3 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `noDrop_lt_total` | 59 | theorem | theorem noDrop_lt_total {m v : ℕ} (hv : 0 < v) : m ^ v < (m + 2) ^ v := |
| `assigned_le_iff` | 256 | theorem | theorem assigned_le_iff {n k u : ℕ} (hkn : k ≤ n) (hun : u ≤ n) : n - u ≤ n - k ↔ k ≤ u := by |
| `block_le_tail` | 284 | theorem | theorem block_le_tail (m : ℕ) {v n t : ℕ} (ht : t ≤ n) : m ^ n * (m + 2) ^ (v - n) ≤ ∑ j ∈ range (n + 1), n.choose j * ( |

### `HakenStructCount`（3 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `ρPH_none_iff` | 75 | theorem | theorem ρPH_none_iff {P H : Finset ℕ} {v : ℕ} : ρPH P H v = none ↔ hitVar P H v := by |
| `clauseVars_restrict_subset_filter` | 85 | theorem | theorem clauseVars_restrict_subset_filter (c : Clause) (P H : Finset ℕ) : clauseVars (restrictClause (ρPH P H) c) ⊆ (cla |
| `width_restrict_le_survivor` | 97 | theorem | theorem width_restrict_le_survivor (c : Clause) (P H : Finset ℕ) : clauseWidth (restrictClause (ρPH P H) c) ≤ ((clauseVa |

### `HakenGoodRestrict`（5 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `goodRho_true_iff` | 72 | theorem | theorem goodRho_true_iff {n p h : ℕ} (hn : 1 ≤ n) : goodRho n (phpVar p h) = some true ↔ p = n ∧ h = n - 1 := by |
| `restrictClause_hole_goodRho` | 135 | theorem | theorem restrictClause_hole_goodRho {n a b h : ℕ} (ha : a ≠ n) (hb : b ≠ n) (hh : h ≠ n - 1) : restrictClause (goodRho n |
| `hole_goodRho_notKilled` | 146 | theorem | theorem hole_goodRho_notKilled {n a b h : ℕ} (ha : a ≠ n) (hb : b ≠ n) (hh : h ≠ n - 1) : ¬ ClauseKilled (goodRho n) (ho |
| `memClauseB_iff` | 210 | theorem | theorem memClauseB_iff {c : Clause} {l : List Clause} : memClauseB c l = true ↔ c ∈ l := by |
| `embedsB_iff` | 225 | theorem | theorem embedsB_iff {n : ℕ} {ρ : Partial} : embedsB n ρ = true ↔ PhpEmbeds n ρ := by |

### `HakenGoodCount`（9 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `mkRho_eq_goodRho` | 66 | theorem | theorem mkRho_eq_goodRho (g : Fin n → Option Bool) {p h : ℕ} (hp : p ≠ n) : mkRho n g (phpVar p h) = goodRho n (phpVar p |
| `mkRho_true_iff` | 82 | theorem | theorem mkRho_true_iff (g : Fin n → Option Bool) (hn : 1 ≤ n) {p h : ℕ} : mkRho n g (phpVar p h) = some true ↔ p = n ∧ ∃ |
| `mkRho_pinned_iff` | 91 | theorem | theorem mkRho_pinned_iff (g : Fin n → Option Bool) (hn : 1 ≤ n) (p : ℕ) : pinned n (mkRho n g) p ↔ p = n ∧ ∃ h : Fin n, |
| `restrictClause_hole_mkRho` | 154 | theorem | theorem restrictClause_hole_mkRho (g : Fin n → Option Bool) {a b h : ℕ} (ha : a ≠ n) (hb : b ≠ n) : restrictClause (mkRh |
| `restrictClause_hole_mkRho'` | 165 | theorem | theorem restrictClause_hole_mkRho' (g : Fin n → Option Bool) {a b h : ℕ} (ha : a ≠ n) (hb : b ≠ n) (hh : h ≠ n - 1) : re |
| `hole_mkRho_notKilled` | 178 | theorem | theorem hole_mkRho_notKilled (g : Fin n → Option Bool) {a b h : ℕ} (ha : a ≠ n) (hb : b ≠ n) (hh : h ≠ n - 1) : ¬ Clause |
| `goodCount_lower` | 271 | theorem | theorem goodCount_lower {n : ℕ} (hn : 2 ≤ n) : ∃ G : Finset (Fin n → Option Bool), (∀ g ∈ G, GoodStep n (mkRho n g)) ∧ G |
| `bad1_le_fam` | 291 | theorem | theorem bad1_le_fam (n : ℕ) (C : Clause) : (bad1 n C).card ≤ (Fam n).card := |
| `threshold_lt_one` | 364 | theorem | theorem threshold_lt_one {n p r : ℕ} (hn : 2 ≤ n) (hp : p < n) (hr : r ≤ n - 1) {π : ResProof} (hlen : 1 ≤ π.length) (hm |

### `HakenTwoXBarrier`（7 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `p_lower` | 82 | theorem | theorem p_lower {n k : ℕ} (S : Step n k) {p : ℚ} (hn : 0 < n) (hq : (assignedCount S.ρ S.C : ℚ) ≤ 2 * p * (n : ℚ)) : pLo |
| `one_sub_two_pLower` | 107 | theorem | theorem one_sub_two_pLower {n k : ℕ} (hn : 0 < n) : 1 - 2 * pLower n k = (k : ℚ) / (n : ℚ) := by |
| `transferBound_le_bound` | 125 | theorem | theorem transferBound_le_bound {n k : ℕ} {p : ℚ} (hn : 0 < n) (hk : 0 < k) (hp : 2 * p < 1) (hplow : pLower n k ≤ p) : t |
| `transferBound_le_two_mul` | 160 | theorem | theorem transferBound_le_two_mul {n k : ℕ} (hk : 0 < k) : transferBound n k ≤ 2 * (n : ℚ) := by |
| `pLower_le_quarter` | 171 | theorem | theorem pLower_le_quarter {n k : ℕ} (hn : 0 < n) (hkn : n ≤ 2 * k) : pLower n k ≤ 1 / 4 := by |
| `quarter_lt_pLower` | 179 | theorem | theorem quarter_lt_pLower {n k : ℕ} (hn : 0 < n) (hkn : 2 * k < n) : (1 / 4 : ℚ) < pLower n k := by |
| `no_single_step_contradiction` | 188 | theorem | theorem no_single_step_contradiction {n k : ℕ} (hn : 0 < n) (hkn : n ≤ 2 * k) : ¬ (transferBound n k < (n : ℚ)) := by |

### `HakenBadBoundCore`（10 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `isBadB2_eq_true_iff` | 57 | theorem | theorem isBadB2_eq_true_iff {n : ℕ} {ρ₀ : Partial} {W : ℕ} {π : ResProof} {ρi : Partial} : isBadB2 n ρ₀ W π ρi = true ↔ |
| `isBadB2_true_iff_not_good` | 64 | theorem | theorem isBadB2_true_iff_not_good {n : ℕ} {ρ₀ : Partial} {W : ℕ} {π : ResProof} {ρi : Partial} : isBadB2 n ρ₀ W π ρi = t |
| `isBadB2_eq_false_of_goodB2` | 70 | theorem | theorem isBadB2_eq_false_of_goodB2 {n : ℕ} {ρ₀ : Partial} {W : ℕ} {π : ResProof} {ρi : Partial} (h : GoodB2 n ρ₀ W π ρi) |
| `noDropB_eq_false_of_goodB2` | 100 | theorem | theorem noDropB_eq_false_of_goodB2 {n : ℕ} {ρ₀ : Partial} {W : ℕ} {π : ResProof} {ρi : Partial} (h : GoodB2 n ρ₀ W π ρi) |
| `any_wideSurvivesB_eq_false_of_goodB2` | 108 | theorem | theorem any_wideSurvivesB_eq_false_of_goodB2 {n : ℕ} {ρ₀ : Partial} {W : ℕ} {π : ResProof} {ρi : Partial} (h : GoodB2 n |
| `isBadB_eq_false_of_goodB2` | 120 | theorem | theorem isBadB_eq_false_of_goodB2 {n : ℕ} {ρ₀ : Partial} {W : ℕ} {π : ResProof} {ρi : Partial} (h : GoodB2 n ρ₀ W π ρi) |
| `badSet_subset_badSet2` | 128 | theorem | theorem badSet_subset_badSet2 (n : ℕ) (ρ₀ : Partial) (W : ℕ) (π : ResProof) (ρ : ι → Partial) : badSet n ρ₀ W π ρ ⊆ badS |
| `badSet_ssubset_witness` | 182 | theorem | theorem badSet_ssubset_witness : ∃ i : Fin 1, i ∈ badSet2 3 (fun _ => (none : Option Bool)) 0 [] (fun _ => pin (crit 0 0 |
| `exists_exact_good_of_badBound2` | 219 | theorem | theorem exists_exact_good_of_badBound2 (n : ℕ) (ρ₀ : Partial) (W : ℕ) (π : ResProof) (ρ : ι → Partial) (hbad : BadBound2 |
| `widthsLtB_iff` | 296 | theorem | theorem widthsLtB_iff {W : ℕ} {l : List Clause} : widthsLtB W l = true ↔ ∀ c ∈ l, clauseWidth c < W := by |

### `HakenResidualInv`（7 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `embeds_le_mu` | 65 | theorem | theorem embeds_le_mu {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {ρ : Partial} (h : EmbedsPhp n k ρ) : k + 1 ≤ mu n ρ := by |
| `mu_eq_not_embeds` | 71 | theorem | theorem mu_eq_not_embeds {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {ρ : Partial} (hmu : mu n ρ = k) : ¬ EmbedsPhp n k ρ := b |
| `struct_true_iff` | 85 | theorem | theorem struct_true_iff {n k p h : ℕ} {ρ : Partial} (S : StructAt n k ρ) (hh : h < n) : ρ (phpVar p h) = some true ↔ k < |
| `struct_hole_unchanged` | 128 | theorem | theorem struct_hole_unchanged {n k a b h : ℕ} {ρ : Partial} (S : StructAt n k ρ) (ha : a ≤ k) (hb : b ≤ k) (hh : h < k) |
| `struct_hole_notKilled` | 138 | theorem | theorem struct_hole_notKilled {n k a b h : ℕ} {ρ : Partial} (S : StructAt n k ρ) (ha : a ≤ k) (hb : b ≤ k) (hh : h < k) |
| `struct_hole_killed` | 146 | theorem | theorem struct_hole_killed {n k a b h : ℕ} {ρ : Partial} (S : StructAt n k ρ) (hab : a < b) (hn : h < n) (hbnd : b < n + |
| `rhoS_succ_diff` | 238 | theorem | theorem rhoS_succ_diff {k p h : ℕ} (hne : ρS k (phpVar p h) ≠ ρS (k + 1) (phpVar p h)) : (p ≤ k ∧ h = k) ∨ (p = k + 1 ∧ |

### `HakenInductionNew`（1 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `size_lower_of_badCountGap` | 294 | theorem | theorem size_lower_of_badCountGap {ι : Type} [Fintype ι] [DecidableEq ι] {n k t B : ℕ} {ρf : ι → Partial} {π : ResProof} |

### `ResolutionSizeWidth`（7 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `one_le_stepSize_of_legal` | 76 | theorem | theorem one_le_stepSize_of_legal {s : ResStep} (h : s.Legal) : 1 ≤ stepSize s := by |
| `stepCount_le_proofSize` | 98 | theorem | theorem stepCount_le_proofSize {φ : CNF} {π : ResProof} (h : IsRefutation π φ) : π.length ≤ proofSize π := by |
| `width_le_size` | 109 | theorem | theorem width_le_size (π : ResProof) : proofWidth π ≤ proofSize π := |
| `clauseVars_eq_image` | 170 | theorem | theorem clauseVars_eq_image (c : Clause) : clauseVars c = c.toFinset.image (fun l => l.1) := by |
| `clauseWidth_le_litCount` | 178 | theorem | theorem clauseWidth_le_litCount (c : Clause) : clauseWidth c ≤ c.toFinset.card := by |
| `length_le_card_of_nodup` | 202 | theorem | theorem length_le_card_of_nodup {β α : Type} [DecidableEq α] (π : List β) (f : β → Finset α) (S : Finset (Finset α)) (hn |
| `bw_informative_iff` | 261 | theorem | theorem bw_informative_iff {π : ResProof} {k : ℕ} : 0 < (proofWidth π - k) ^ 2 ↔ k < proofWidth π := by |

### `ResolutionRestrictionLemma`（5 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `rw_satisfiedBy_iff_any` | 77 | theorem | theorem rw_satisfiedBy_iff_any (ρ : Assignment) (c : Clause) : c.any (PvsNP.ResolutionWidth.satisfiedBy ρ) = true ↔ kill |
| `satisfiable_restrictCNF_iff` | 153 | theorem | theorem satisfiable_restrictCNF_iff {ρ : Assignment} {φ : CNF} : Satisfiable (restrictCNF ρ φ) ↔ ∃ σ, Agrees ρ σ ∧ CNFSa |
| `satisfiable_rwRestrictCNF_iff` | 162 | theorem | theorem satisfiable_rwRestrictCNF_iff {ρ : Assignment} {φ : CNF} : Satisfiable (PvsNP.ResolutionWidth.restrictCNF ρ φ) ↔ |
| `unsatisfiable_iff_no_compatible_sat` | 180 | theorem | theorem unsatisfiable_iff_no_compatible_sat {ρ : Assignment} {φ : CNF} : Unsatisfiable (restrictCNF ρ φ) ↔ ¬ ∃ σ, Agrees |
| `restriction_lower_bound_transfer` | 239 | theorem | theorem restriction_lower_bound_transfer {ρ : Assignment} {φ : CNF} {s : ℕ} (h : ∀ πw : List WStep, IsRefutationW πw (re |

### `HakenSurvivalProof`（4 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `survCount_eq_card` | 142 | lemma | lemma survCount_eq_card (v : ℕ) (c : Clause) : survCount v c = Nat.card {ρ : Fin v → Option Bool // c.any (satisfiedOn ( |
| `canon_any_eq_false` | 153 | lemma | lemma canon_any_eq_false {v w : ℕ} (vs : Fin w → Fin v) (pol : Fin w → Bool) (ρ : Fin v → Option Bool) : (canonClause vs |
| `clauseWidth_le_of_lt` | 192 | lemma | lemma clauseWidth_le_of_lt {v : ℕ} (c : Clause) (hv : ∀ l ∈ c, l.1 < v) : clauseWidth c ≤ v := by |
| `survCount_le_cw` | 205 | theorem | theorem survCount_le_cw {v : ℕ} (c : Clause) (hv : ∀ l ∈ c, l.1 < v) : survCount v c ≤ 2 ^ (clauseWidth c) * 3 ^ (v - cl |

### `HakenSurvivalImpact`（5 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `corrected_at_exact_width` | 108 | theorem | theorem corrected_at_exact_width {v : ℕ} {c : Clause} (hv : ∀ l ∈ c, l.1 < v) : survCount v c ≤ 2 ^ (clauseWidth c) * 3 |
| `old_imp_exact_width` | 114 | theorem | theorem old_imp_exact_width (h : HakenSurvivalEstimate) {v : ℕ} {c : Clause} (hv : ∀ l ∈ c, l.1 < v) : survCount v c ≤ 2 |
| `two_restrictClause_differ` | 165 | theorem | theorem two_restrictClause_differ : restrictClause (embeds (v := 3) (fun i : Fin 3 => if i = 0 then some true else none) |
| `survUnion_card_le_sum` | 192 | theorem | theorem survUnion_card_le_sum {v : ℕ} (l : List Clause) : (survUnion (v := v) l).card ≤ (l.map (fun c => (survSet (v := |
| `sum_map_le_mul_length` | 203 | theorem | theorem sum_map_le_mul_length {l : List Clause} {f : Clause → ℕ} {B : ℕ} (h : ∀ c ∈ l, f c ≤ B) : (l.map f).sum ≤ l.leng |

### `HakenStructureProof`（7 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `innerLen_eq_sum` | 56 | theorem | theorem innerLen_eq_sum (n : ℕ) : innerLen n = ((List.range (n+1)).map (fun p => n - p)).sum := by |
| `php_eq_parts` | 85 | theorem | theorem php_eq_parts (n : ℕ) : php n = (List.range (n+1)).map (pigeonClause n) ++ holePart n := rfl |
| `restrictCNF_eq_filterMap_F` | 138 | theorem | theorem restrictCNF_eq_filterMap_F (k : ℕ) (φ : CNF) : restrictCNF (ρS k) φ = φ.filterMap (F k) := rfl |
| `F_eq_none_of_killed` | 140 | theorem | theorem F_eq_none_of_killed {k : ℕ} {c : Clause} (h : ClauseKilled (ρS k) c) : F k c = none := by |
| `F_eq_some_of_notKilled` | 145 | theorem | theorem F_eq_some_of_notKilled {k : ℕ} {c : Clause} (h : ¬ ClauseKilled (ρS k) c) : F k c = some (restrictClause (ρS k) |
| `range_filter_le_eq` | 182 | theorem | theorem range_filter_le_eq (n k : ℕ) (hk : k ≤ n) : (List.range (n+1)).filter (fun p => decide (p ≤ k)) = List.range (k+ |
| `restrictCNF_ρS_eq_php` | 306 | theorem | theorem restrictCNF_ρS_eq_php {n k : ℕ} (hk : k ≤ n) : restrictCNF (ρS k) (php n) = php k := by |

### `HakenWideTail`（6 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `inner_eq_tail` | 69 | theorem | theorem inner_eq_tail (cw W : ℕ) (hW : W ≤ cw) : (∑ j ∈ Finset.range (cw - W + 1), cw.choose j * 2 ^ j) = tail cw W := b |
| `wideCount_eq_mul_tail` | 93 | theorem | theorem wideCount_eq_mul_tail (v cw W : ℕ) (hW : W ≤ cw) : wideCount v cw W = 3 ^ (v - cw) * tail cw W := by |
| `wideCount_eq_sum` | 101 | theorem | theorem wideCount_eq_sum (v cw W : ℕ) : wideCount v cw W = ∑ j ∈ Finset.range (cw - W + 1), cw.choose j * 2 ^ j * 3 ^ (v |
| `sum_powerset_weight_eq_tail` | 107 | theorem | theorem sum_powerset_weight_eq_tail (cw W : ℕ) (hW : W ≤ cw) : (∑ S ∈ (Finset.univ : Finset (Fin cw)).powerset.filter (f |
| `wideCount_eq_fiberSum` | 125 | theorem | theorem wideCount_eq_fiberSum (v cw W : ℕ) (hW : W ≤ cw) : wideCount v cw W = 3 ^ (v - cw) * (∑ S ∈ (Finset.univ : Finse |
| `wideCount_le_two_term` | 145 | theorem | theorem wideCount_le_two_term (v cw W : ℕ) (hW : W ≤ cw) (hcond : cw ≤ 2 * W + 1) : wideCount v cw W ≤ 3 ^ (v - cw) * (2 |

### `HakenBWAssembly`（5 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `badSet_card_eq_survCount` | 86 | theorem | theorem badSet_card_eq_survCount (v : ℕ) (c : Clause) : (badSet v c).card = survCount v c := rfl |
| `badSet_subset` | 90 | theorem | theorem badSet_subset (v : ℕ) (c : Clause) : badSet v c ⊆ restrictionsOn v := |
| `single_badSet_le` | 100 | theorem | theorem single_badSet_le {v w : ℕ} {c : Clause} (hvars : ∀ l ∈ c, l.1 < v) (hwide : w ≤ clauseWidth c) : (badSet v c).ca |
| `size_lower_bound_transfers` | 182 | theorem | theorem size_lower_bound_transfers {ρ : Assignment} {φ : CNF} {s : ℕ} (h : ∀ πw : List WStep, IsRefutationW πw (restrict |
| `narrow_steps_le_of_distinct` | 200 | theorem | theorem narrow_steps_le_of_distinct {β : Type} (n w : ℕ) (π : List β) (f : β → Finset (Fin n × Bool)) (hwide : ∀ b ∈ π, |

### `HakenBadCountGap`（10 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `mem_family_iff` | 102 | theorem | theorem mem_family_iff {n k : ℕ} {PH : Finset ℕ × Finset ℕ} : PH ∈ family n k ↔ PH.1.card = k + 1 ∧ PH.1 ⊆ Finset.range |
| `ρFam_none_iff` | 147 | theorem | theorem ρFam_none_iff {n k : ℕ} (i : Idx n k) (v : ℕ) : ρFam i v = none ↔ (Nat.unpair v).1 ∈ POf i ∧ (Nat.unpair v).2 ∈ |
| `one_le_n` | 185 | theorem | theorem one_le_n {n k : ℕ} (hk : 1 ≤ k) (i : Idx n k) : 1 ≤ n := by |
| `clauseVars_restrict_subset` | 366 | theorem | theorem clauseVars_restrict_subset {n k : ℕ} (i : Idx n k) (c : Clause) : clauseVars (restrictClause (ρFam i) c) ⊆ (clau |
| `width_le_survivor` | 379 | theorem | theorem width_le_survivor {n k : ℕ} (i : Idx n k) (c : Clause) : clauseWidth (restrictClause (ρFam i) c) ≤ survivor (cla |
| `le_foldr_max_width` | 416 | theorem | theorem le_foldr_max_width : ∀ (l : List Clause) (c : Clause), c ∈ l → clauseWidth c ≤ l.foldr (fun c m => max (clauseWi |
| `clauseWidth_le_maxClauseWidth` | 428 | theorem | theorem clauseWidth_le_maxClauseWidth {π : ResProof} {c : Clause} (hc : c ∈ clausesOf π) : clauseWidth c ≤ maxClauseWidt |
| `hnotbad_iff_wide` | 505 | theorem | theorem hnotbad_iff_wide {n W : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ρf : ι → Partial} {π : ResProof} (hdrop : ∀ i |
| `badCountGapSucc_iff` | 547 | theorem | theorem badCountGapSucc_iff {n k B : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ρf : ι → Partial} {π : ResProof} : BadCo |
| `size_lower_of_badCountGapSucc` | 561 | theorem | theorem size_lower_of_badCountGapSucc {n k B t : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ρf : ι → Partial} {π : ResPr |

### `HakenTailClean`（2 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `card_neq_none_clean` | 170 | theorem | theorem card_neq_none_clean : Nat.card {v : RV // v ≠ none} = 2 := by |
| `card_RV_eq_clean` | 174 | theorem | theorem card_RV_eq_clean : Nat.card RV = 3 := by |

### `HakenMonotone`（7 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `minRefSize_le_size` | 82 | theorem | theorem minRefSize_le_size {φ : CNF} {π : List WStep} (hπ : IsRefutationW π φ) : minRefSize φ ≤ (proofSizeW π : WithTop |
| `w_lower_bound_transfers` | 122 | theorem | theorem w_lower_bound_transfers {k n t : ℕ} (hkn : k ≤ n) (hk : ∀ πw : List WStep, IsRefutationW πw (php k) → t ≤ proofS |
| `minRefSize_mono_of_subset` | 138 | theorem | theorem minRefSize_mono_of_subset {φ ψ : CNF} (h : ∀ s : WithTop ℕ, (∃ π : List WStep, IsRefutationW π ψ ∧ (proofSizeW π |
| `php_exp_lower_bound_climbs` | 172 | theorem | theorem php_exp_lower_bound_climbs {k n : ℕ} (hkn : k ≤ n) (h : ((2 ^ (k / 20) : ℕ) : WithTop ℕ) ≤ minRefSize (php k)) : |
| `w_lower_bound_of_minRefSize` | 187 | theorem | theorem w_lower_bound_of_minRefSize {φ : CNF} {t : ℕ} (h : ((t : ℕ) : WithTop ℕ) ≤ minRefSize φ) {π : List WStep} (hπ : |
| `ordinary_lower_bound_transfers` | 202 | theorem | theorem ordinary_lower_bound_transfers {k n t : ℕ} (hkn : k ≤ n) (hk : ∀ πw : List WStep, IsRefutationW πw (php k) → t ≤ |
| `php_ordinary_lower_bound_of_minRefSize` | 214 | theorem | theorem php_ordinary_lower_bound_of_minRefSize {k n : ℕ} (hkn : k ≤ n) {t : ℕ} (h : ((t : ℕ) : WithTop ℕ) ≤ minRefSize ( |

### `HakenUnitStepFam`（5 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `unitBase_eq_of_ne` | 77 | theorem | theorem unitBase_eq_of_ne {k p v : ℕ} (hv : v ≠ phpVar p (p - 1)) : unitBase k p v = ρS k v := by |
| `unitRho_eq_base` | 85 | theorem | theorem unitRho_eq_base {k p h0 v : ℕ} (hv : v ≠ phpVar p h0) : unitRho k p h0 v = unitBase k p v := by |
| `unitRho_eq_rhoS` | 90 | theorem | theorem unitRho_eq_rhoS {k p h0 v : ℕ} (h1 : v ≠ phpVar p h0) (h2 : v ≠ phpVar p (p - 1)) : unitRho k p h0 v = ρS k v := |
| `unitRho_hole_unchanged` | 229 | theorem | theorem unitRho_hole_unchanged {k p h0 a b h : ℕ} (hkp : k < p) (ha : a ≤ k) (hb : b ≤ k) (hh : h < k) : restrictClause |
| `unitRho_hole_notKilled` | 239 | theorem | theorem unitRho_hole_notKilled {k p h0 a b h : ℕ} (hkp : k < p) (ha : a ≤ k) (hb : b ≤ k) (hh : h < k) : ¬ ClauseKilled |

### `SliceGapDecide`（7 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `sliceGapFor_iff_slice_mem_PSPACE` | 100 | theorem | theorem sliceGapFor_iff_slice_mem_PSPACE (A : List Bool → Bool) : SliceGapFor A ↔ ∀ (j : ℕ) (q : ℕ[X]), oracleSliceLang |
| `not_sliceGapFor_iff` | 112 | theorem | theorem not_sliceGapFor_iff (A : List Bool → Bool) : ¬ SliceGapFor A ↔ ∃ (j : ℕ) (q : ℕ[X]), oracleSliceLang A j q ∉ PSP |
| `upspaceSliceGap_iff_sliceGapFor` | 126 | theorem | theorem upspaceSliceGap_iff_sliceGapFor : UpspaceSliceGap ↔ SliceGapFor upspaceOracle := |
| `sliceGapFor_codeOracle2_iff` | 131 | theorem | theorem sliceGapFor_codeOracle2_iff : SliceGapFor codeOracle2 ↔ ∀ (j : ℕ) (q : ℕ[X]), oracleSliceLang codeOracle2 j q ∈ |
| `init_space_le_one` | 155 | theorem | theorem init_space_le_one {Q Γ : Type} (M : TM Q Γ) (x : List Bool) : Cfg.space (M.init x) ≤ x.length + 1 := by |
| `oracleSliceLang_allAccept_eq_univ` | 298 | theorem | theorem oracleSliceLang_allAccept_eq_univ (j : ℕ) (hj : enumDecider j = allAcceptOD) (A : List Bool → Bool) : oracleSlic |
| `oracleSliceLang_allReject_eq_empty` | 305 | theorem | theorem oracleSliceLang_allReject_eq_empty (j : ℕ) (hj : enumDecider j = allRejectOD) (A : List Bool → Bool) : oracleSli |

### `SliceGapSuffices`（6 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `slice_eval_eq_of_const` | 104 | theorem | theorem slice_eval_eq_of_const (A : List Bool → Bool) (j : ℕ) (q : ℕ[X]) (hq : IsConstPoly q) (x : List Bool) : QueryKin |
| `oracleSliceLang_const_eq_univ_or_empty` | 112 | theorem | theorem oracleSliceLang_const_eq_univ_or_empty (A : List Bool → Bool) (j : ℕ) (q : ℕ[X]) (hq : IsConstPoly q) : oracleSl |
| `sliceGapFor_iff_nonconst` | 175 | theorem | theorem sliceGapFor_iff_nonconst (A : List Bool → Bool) : SliceGapFor A ↔ ∀ (j : ℕ) (q : ℕ[X]), ¬ IsConstPoly q → oracle |
| `sliceGapNonconst_iff` | 201 | theorem | theorem sliceGapNonconst_iff (A : List Bool → Bool) : SliceGapFor A ↔ SliceGapNonconst A := |
| `sliceGapNamed_iff` | 230 | theorem | theorem sliceGapNamed_iff (A : List Bool → Bool) : SliceGapNamed A ↔ SliceGapFor A := |
| `necessary_to_suffices_iff` | 241 | theorem | theorem necessary_to_suffices_iff (A : List Bool → Bool) (C : Prop) (h_nec : SliceGapFor A → C) (h_suf : C → SliceGapFor |

### `NaturalBarrierToy`（5 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `barrier_fails_toy` | 296 | theorem | theorem barrier_fails_toy : Large pAt0 (1/2) ∧ Constructive pAt0 ∧ Useful pAt0 G := |
| `bare_barrier_false` | 301 | theorem | theorem bare_barrier_false : ¬ (∀ P : U → Prop, Large P (1/2) → Constructive P → ¬ Useful P G) := by |
| `barrier_toy` | 320 | theorem | theorem barrier_toy {P : U → Prop} {G : Finset U} {ε δ : ℚ} (hG : 0 < G.card) (hPR : PseudoRandom G δ) (hε : δ < ε) (hL |
| `barrier_G` | 340 | theorem | theorem barrier_G {P : U → Prop} (hC : Constructive P) (hL : Large P (3/4)) : ¬ Useful P G := by |
| `barrier_sharp` | 349 | theorem | theorem barrier_sharp : ¬ (∀ P : U → Prop, PseudoRandom G (1/2) → Large P (1/2) → Constructive P → ¬ Useful P G) := by |

### `NaturalBarrierFamilies`（9 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `fMaj_eq_fAnd` | 62 | theorem | theorem fMaj_eq_fAnd : fMaj = fAnd := by decide |
| `barrier_fails_G1` | 156 | theorem | theorem barrier_fails_G1 : Large pAt0 (1/2) ∧ Constructive pAt0 ∧ Useful pAt0 G1 := |
| `barrier_fails_G2` | 161 | theorem | theorem barrier_fails_G2 : Large pAt0 (1/2) ∧ Constructive pAt0 ∧ Useful pAt0 G2 := |
| `barrier_fails_G1_affine` | 166 | theorem | theorem barrier_fails_G1_affine : Large pAffine (1/2) ∧ Constructive pAffine ∧ Useful pAffine G1 := |
| `bareBarrier_iff` | 186 | theorem | theorem bareBarrier_iff (G : Finset U) : ¬ HasBareWitness G ↔ (∃ f ∈ G, f 0 = true) ∧ (∃ f ∈ G, f 0 = false) ∧ (∃ f ∈ G, |
| `bare_barrier_G3` | 234 | theorem | theorem bare_barrier_G3 : ¬ HasBareWitness G3 := |
| `bare_barrier_G3'` | 238 | theorem | theorem bare_barrier_G3' : ∀ P : U → Prop, Constructive P → Large P (1/2) → ¬ Useful P G3 := by |
| `bare_barrier_min` | 262 | theorem | theorem bare_barrier_min : ¬ HasBareWitness Gmin := |
| `eval_table_agrees` | 345 | theorem | theorem eval_table_agrees : witnessB fam1 = true ∧ witnessB fam2 = true ∧ witnessB fam3 = false := by |

### `SliceQMachine`（9 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `mem_oracleSliceLang_X_iff` | 89 | theorem | theorem mem_oracleSliceLang_X_iff (A : List Bool → Bool) (j : ℕ) (x : List Bool) : x ∈ oracleSliceLang A j (Polynomial.X |
| `oracleSliceLang_X_eq_setOf` | 97 | theorem | theorem oracleSliceLang_X_eq_setOf (A : List Bool → Bool) (j : ℕ) : oracleSliceLang A j (Polynomial.X : ℕ[X]) = {x \| ∃ y |
| `oracleSliceLang_eq_witnessSearch` | 106 | theorem | theorem oracleSliceLang_eq_witnessSearch (A : List Bool → Bool) (j : ℕ) (q : ℕ[X]) : oracleSliceLang A j q = witnessSear |
| `relRunLang_eq_relative` | 113 | theorem | theorem relRunLang_eq_relative (A : List Bool → Bool) (j : ℕ) : relRunLang A j = {y \| QueryKind.eval A (.relative j) y = |
| `sliceX_mem_eq_of_length` | 127 | theorem | theorem sliceX_mem_eq_of_length (A : List Bool → Bool) (j : ℕ) (n : ℕ) (x x' : List Bool) (hx : x.length = n) (hx' : x'. |
| `witnessSearch_const_eq_univ_or_empty` | 142 | theorem | theorem witnessSearch_const_eq_univ_or_empty (L : Language) (q : ℕ[X]) (hq : SliceGapSuffices.IsConstPoly q) : witnessSe |
| `sliceX_eq_univ_of_immediate_accept` | 255 | theorem | theorem sliceX_eq_univ_of_immediate_accept (A : List Bool → Bool) (j : ℕ) (h : ∀ y : List Bool, (enumDecider j).M.toTM.h |
| `sliceX_eq_empty_of_immediate_reject` | 272 | theorem | theorem sliceX_eq_empty_of_immediate_reject (A : List Bool → Bool) (j : ℕ) (hacc : (enumDecider j).M.accept ≠ (enumDecid |
| `relRunLang_allAccept_eq_univ` | 333 | theorem | theorem relRunLang_allAccept_eq_univ (A : List Bool → Bool) (j : ℕ) (hj : enumDecider j = SliceGapDecide.allAcceptOD) : |

### `OracleSimSpace`（14 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `spaceComputable_lang_mem_PSPACE` | 62 | theorem | theorem spaceComputable_lang_mem_PSPACE (A : List Bool → Bool) (d : ℕ) (h : SpaceComputable A (fun n => n ^ d + d)) : {w |
| `spaceComputable_const_true` | 69 | theorem | theorem spaceComputable_const_true : SpaceComputable (fun _ => true) (fun n => n + 1) := by |
| `spaceComputable_const_false` | 75 | theorem | theorem spaceComputable_const_false : SpaceComputable (fun _ => false) (fun n => n + 1) := by |
| `spaceComputable_nonvacuous` | 81 | theorem | theorem spaceComputable_nonvacuous : ∃ (A : List Bool → Bool) (s : ℕ → ℕ), SpaceComputable A s := |
| `buf_length_le_steps` | 87 | theorem | theorem buf_length_le_steps {k m : ℕ} (V : OTM (Fin k) (Fin m)) (A : List Bool → Bool) (t : ℕ) (x : List Bool) : ((V.oru |
| `query_length_le_steps` | 95 | theorem | theorem query_length_le_steps {k m : ℕ} (V : OTM (Fin k) (Fin m)) (A : List Bool → Bool) (t : ℕ) (x : List Bool) {i S : |
| `query_payload_length_le_steps` | 104 | theorem | theorem query_payload_length_le_steps {k m : ℕ} (V : OTM (Fin k) (Fin m)) (A : List Bool → Bool) (t : ℕ) (x : List Bool) |
| `acceptsInSpace_iff_run_final` | 164 | theorem | theorem acceptsInSpace_iff_run_final {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) (S : ℕ) (hh : M.halted (M.run (c |
| `witness_oracleP_subset_PSPACE` | 214 | theorem | theorem witness_oracleP_subset_PSPACE {A : List Bool → Bool} {s : ℕ → ℕ} (W : QueryRecomputeWitness A s) : OracleP A ⊆ P |
| `simObligation_iff_exists_family` | 234 | theorem | theorem simObligation_iff_exists_family (A : List Bool → Bool) : OraclePSimObligation A ↔ ∃ sim : SimFamily, ∀ (k m : ℕ) |
| `spaceComputable_peak_bound` | 321 | theorem | theorem spaceComputable_peak_bound {A : List Bool → Bool} {s : ℕ → ℕ} (hA : SpaceComputable A s) (T : ℕ) : ∃ (ka ma : ℕ) |
| `oracleP_subset_PSPACE_of_spaceComputable` | 330 | theorem | theorem oracleP_subset_PSPACE_of_spaceComputable {A : List Bool → Bool} {s : ℕ → ℕ} (hA : SpaceComputable A s) (build : |
| `oracleP_subset_PSPACE_constTrue` | 340 | theorem | theorem oracleP_subset_PSPACE_constTrue (build : ∀ (ka ma : ℕ) (Ma : TM (Fin ka) (Fin ma)), (∀ w : List Bool, (fun _ => |
| `oracleP_subset_PSPACE_constFalse` | 349 | theorem | theorem oracleP_subset_PSPACE_constFalse (build : ∀ (ka ma : ℕ) (Ma : TM (Fin ka) (Fin ma)), (∀ w : List Bool, (fun _ => |

### `HakenLayerBridge`（4 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `layerDown_mu_eq_pred` | 195 | theorem | theorem layerDown_mu_eq_pred {k h0 n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hh0 : h0 < k) : mu n (layerDown k h0) = mu n (ρS |
| `layerDown_hole_unchanged` | 229 | theorem | theorem layerDown_hole_unchanged {k h0 a b h : ℕ} (hk1 : 1 ≤ k) (ha : a ≤ k - 1) (hb : b ≤ k - 1) (hh : h < k - 1) : res |
| `layerDown_hole_notKilled` | 240 | theorem | theorem layerDown_hole_notKilled {k h0 a b h : ℕ} (hk1 : 1 ≤ k) (ha : a ≤ k - 1) (hb : b ≤ k - 1) (hh : h < k - 1) : ¬ C |
| `fullChain_eq_rhoChain` | 310 | theorem | theorem fullChain_eq_rhoChain (n t : ℕ) : fullChain n t = rhoChain n t := rfl |

### `HakenWidthTransfer`（4 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `width_lt_two_mul` | 109 | theorem | theorem width_lt_two_mul {w q r : ℕ} (hq : 2 * q ≤ w) (h : w - q < r) : w < 2 * r := by |
| `div_two_add_one_le_of_lt_two_mul` | 113 | theorem | theorem div_two_add_one_le_of_lt_two_mul {w q : ℕ} (h : w < 2 * q) : w / 2 + 1 ≤ q := by |
| `assignedOn_eq_assignedCount` | 127 | theorem | theorem assignedOn_eq_assignedCount {C : Clause} (hin : ∀ l ∈ C, l.1 < vOf n) (g : Fin (vOf n) → RV) : assignedOn (n := |
| `proofWidth_lt_of_clauses` | 398 | theorem | theorem proofWidth_lt_of_clauses {π : ResProof} {R : ℕ} (h : ∀ C ∈ clausesOf π, clauseWidth C < R) (hR : 0 < R) : proofW |

### `Width3Capacity8Face`（3 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `nbN_eq_sum_ite` | 138 | theorem | theorem nbN_eq_sum_ite (A : Finset Nat) (u : Nat) : nbN 8 A u = ∑ j ∈ Finset.range 8, (if flipN u j ∈ A then 1 else 0) : |
| `cap8_le_48` | 195 | theorem | theorem cap8_le_48 (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 8) (hdef : PvsNP.EvenCovered.Definable3N 8 A) : |
| `face_system_max` | 247 | theorem | theorem face_system_max (a b : ℕ) (h0 : 7 * a + b ≤ 192) (h1 : a + 7 * b ≤ 192) : a + b ≤ 48 := by omega |

### `Width3Capacity8Witness`（1 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `maxCapacity3_8_ge` | 106 | theorem | theorem maxCapacity3_8_ge : ∃ F : Finset (Finset (Nat × Bool)), (∀ C ∈ F, C.card ≤ 3) ∧ (∀ C ∈ F, ∀ l ∈ C, l.1 < 8) ∧ (m |

### `Width3Capacity9Face`（3 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `nbN_eq_sum_ite` | 139 | theorem | theorem nbN_eq_sum_ite (A : Finset Nat) (u : Nat) : nbN 9 A u = ∑ j ∈ Finset.range 9, (if flipN u j ∈ A then 1 else 0) : |
| `cap9_le_84` | 196 | theorem | theorem cap9_le_84 (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 9) (hdef : PvsNP.EvenCovered.Definable3N 9 A) : |
| `face_system_max` | 257 | theorem | theorem face_system_max (a b : ℕ) (h0 : 8 * a + b ≤ 384) (h1 : a + 8 * b ≤ 384) : a + b ≤ 84 := by omega |

### `Width3Capacity9Witness`（2 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `A9_subset_OddSetN` | 100 | theorem | theorem A9_subset_OddSetN : A9 ⊆ OddSetN 9 := by |
| `maxCapacity3_9_ge` | 117 | theorem | theorem maxCapacity3_9_ge : ∃ F : Finset (Finset (Nat × Bool)), (∀ C ∈ F, C.card ≤ 3) ∧ (∀ C ∈ F, ∀ l ∈ C, l.1 < 9) ∧ (m |

### `Width3Capacity10Face`（3 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `nbN_eq_sum_ite` | 173 | theorem | theorem nbN_eq_sum_ite (A : Finset Nat) (u : Nat) : nbN 10 A u = ∑ j ∈ Finset.range 10, (if flipN u j ∈ A then 1 else 0) |
| `cap10_le_152` | 230 | theorem | theorem cap10_le_152 (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 10) (hdef : PvsNP.EvenCovered.Definable3N 10 A |
| `face_system_max` | 291 | theorem | theorem face_system_max (a b : ℕ) (h0 : 9 * a + b ≤ 768) (h1 : a + 9 * b ≤ 768) : a + b ≤ 152 := by omega |

### `Width3Capacity10Witness`（2 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `A10_subset_OddSetN` | 106 | theorem | theorem A10_subset_OddSetN : A10 ⊆ OddSetN 10 := by |
| `maxCapacity3_10_ge` | 123 | theorem | theorem maxCapacity3_10_ge : ∃ F : Finset (Finset (Nat × Bool)), (∀ C ∈ F, C.card ≤ 3) ∧ (∀ C ∈ F, ∀ l ∈ C, l.1 < 10) ∧ |

### `Width3Capacity11Face`（3 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `nbN_eq_sum_ite` | 173 | theorem | theorem nbN_eq_sum_ite (A : Finset Nat) (u : Nat) : nbN 11 A u = ∑ j ∈ Finset.range 11, (if flipN u j ∈ A then 1 else 0) |
| `cap11_le_278` | 230 | theorem | theorem cap11_le_278 (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 11) (hdef : PvsNP.EvenCovered.Definable3N 11 A |
| `face_system_max` | 291 | theorem | theorem face_system_max (a b : ℕ) (h0 : 10 * a + b ≤ 1536) (h1 : a + 10 * b ≤ 1536) : a + b ≤ 278 := by omega |

### `Width3Capacity11Witness`（2 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `A11_subset_OddSetN` | 116 | theorem | theorem A11_subset_OddSetN : A11 ⊆ OddSetN 11 := by |
| `maxCapacity3_11_ge` | 130 | theorem | theorem maxCapacity3_11_ge : ∃ F : Finset (Finset (Nat × Bool)), (∀ C ∈ F, C.card ≤ 3) ∧ (∀ C ∈ F, ∀ l ∈ C, l.1 < 11) ∧ |

### `ApproxTable`（13 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `errCount_eq_zero_iff` | 94 | theorem | theorem errCount_eq_zero_iff {f : (Fin 3 → Bool) → ZMod 3} {g : (Fin 3 → Bool) → Bool} : errCount f g = 0 ↔ ∀ x, f x = b |
| `one_le_errCount_of_not_exact` | 106 | theorem | theorem one_le_errCount_of_not_exact {f : (Fin 3 → Bool) → ZMod 3} {g : (Fin 3 → Bool) → Bool} (h : ¬ ∀ x, f x = bit (g |
| `and3_no_exact_of_altSum_zero` | 137 | theorem | theorem and3_no_exact_of_altSum_zero {f : (Fin 3 → Bool) → ZMod 3} (h : altSum f = 0) : ¬ (∀ x : Fin 3 → Bool, f x = bit |
| `or3_no_exact_of_altSum_zero` | 145 | theorem | theorem or3_no_exact_of_altSum_zero {f : (Fin 3 → Bool) → ZMod 3} (h : altSum f = 0) : ¬ (∀ x : Fin 3 → Bool, f x = bit |
| `and3_no_affine_exact` | 152 | theorem | theorem and3_no_affine_exact (c : Fin 4 → ZMod 3) : ¬ (∀ x : Fin 3 → Bool, evalAff c x = bit (and3Bool x)) := |
| `and3_no_quad_exact` | 156 | theorem | theorem and3_no_quad_exact (c : Fin 7 → ZMod 3) : ¬ (∀ x : Fin 3 → Bool, evalQuad c x = bit (and3Bool x)) := |
| `or3_no_affine_exact` | 160 | theorem | theorem or3_no_affine_exact (c : Fin 4 → ZMod 3) : ¬ (∀ x : Fin 3 → Bool, evalAff c x = bit (or3Bool x)) := |
| `or3_no_quad_exact` | 164 | theorem | theorem or3_no_quad_exact (c : Fin 7 → ZMod 3) : ¬ (∀ x : Fin 3 → Bool, evalQuad c x = bit (or3Bool x)) := |
| `min'_image_eq_one` | 196 | theorem | theorem min'_image_eq_one {α : Type*} [Fintype α] (f : α → ℕ) (h : (Finset.univ.image f).Nonempty) (h1 : ∀ a, 1 ≤ f a) ( |
| `and3_cubic_exact` | 261 | theorem | theorem and3_cubic_exact (x : Fin 3 → Bool) : evalCubic and3Poly x = bit (and3Bool x) := by |
| `or3_cubic_exact` | 266 | theorem | theorem or3_cubic_exact (x : Fin 3 → Bool) : evalCubic or3Poly x = bit (or3Bool x) := by |
| `and3_exact_degree_three` | 271 | theorem | theorem and3_exact_degree_three : (∃ c : Fin 8 → ZMod 3, ∀ x : Fin 3 → Bool, evalCubic c x = bit (and3Bool x)) ∧ (∀ c : |
| `or3_exact_degree_three` | 277 | theorem | theorem or3_exact_degree_three : (∃ c : Fin 8 → ZMod 3, ∀ x : Fin 3 → Bool, evalCubic c x = bit (or3Bool x)) ∧ (∀ c : Qu |

### `Width3Capacity7Tables`（1 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `dg_le_four` | 124 | theorem | theorem dg_le_four : ∀ y ∈ Finset.range 16, ((Finset.range 16).filter (fun i => pc16 (i ^^^ y) = 1)).card ≤ 4 := by |

### `Width3Capacity7Extremal`（2 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `vS_le_five` | 78 | theorem | theorem vS_le_five (X : Finset Nat) (hX : X ⊆ Finset.range 16) (y : Nat) (hy : y ∈ Finset.range 16) : vS X y ≤ 5 := by |
| `lay_eq_sum` | 118 | theorem | theorem lay_eq_sum (S : Finset Nat) (q : Nat) : lay S q = ∑ j ∈ Finset.range 5, min (((Finset.range 16).filter (fun y => |

### `Width3Capacity7Assembly`（3 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `vS_le_five` | 104 | theorem | theorem vS_le_five (X : Finset Nat) (hX : X ⊆ Finset.range 16) (y : Nat) (hy : y ∈ Finset.range 16) : vS X y ≤ 5 := by |
| `lay_eq_sum` | 149 | theorem | theorem lay_eq_sum (S : Finset Nat) (q : Nat) : lay S q = ∑ j ∈ Finset.range 5, min (((Finset.range 16).filter (fun y => |
| `assembly_25_le_310` | 522 | theorem | theorem assembly_25_le_310 (T : Finset Nat) (hT : T ⊆ Finset.range 64) (hc : T.card = 25) : ((T.product T).filter (fun p |

### `Width3Capacity7Witness310`（2 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `T306_subset` | 43 | theorem | theorem T306_subset : T306 ⊆ Finset.range 64 := by |
| `T306_eq_range` | 56 | theorem | theorem T306_eq_range : T306 = Finset.range 25 := by |

### `Width3Capacity7Exact`（3 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `boundF_le_306` | 224 | lemma | lemma boundF_le_306 : ∀ p0 ∈ Finset.range 9, ∀ p1 ∈ Finset.range 9, ∀ p2 ∈ Finset.range 9, ∀ p3 ∈ Finset.range 9, isSize |
| `assembly_25_le_306` | 348 | theorem | theorem assembly_25_le_306 (T : Finset Nat) (hT : T ⊆ Finset.range 64) (hc : T.card = 25) : ((T.product T).filter (fun p |
| `exact_max_306` | 535 | theorem | theorem exact_max_306 : (∀ T ⊆ Finset.range 64, T.card = 25 → ((T.product T).filter (fun p => 1 ≤ d6 p.1 p.2 ∧ d6 p.1 p. |

### `Width3Capacity7Cor158`（5 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `unordered_le_153` | 136 | theorem | theorem unordered_le_153 (T : Finset Nat) (hT : T ⊆ Finset.range 64) (hc : T.card = 25) : (unordSet T).card ≤ 153 := by |
| `lt_158` | 144 | theorem | theorem lt_158 (T : Finset Nat) (hT : T ⊆ Finset.range 64) (hc : T.card = 25) : (unordSet T).card < 158 := by |
| `neq_158` | 150 | theorem | theorem neq_158 (T : Finset Nat) (hT : T ⊆ Finset.range 64) (hc : T.card = 25) : (unordSet T).card ≠ 158 := by |
| `exact_153` | 156 | theorem | theorem exact_153 : ∃ T ⊆ Finset.range 64, T.card = 25 ∧ (unordSet T).card = 153 := by |
| `exact_max_153` | 167 | theorem | theorem exact_max_153 : (∀ T ⊆ Finset.range 64, T.card = 25 → (unordSet T).card ≤ 153) ∧ (∃ T ⊆ Finset.range 64, T.card |

### `Width3Capacity7Summary`（1 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `width3_25_exact` | 41 | theorem | theorem width3_25_exact : (∀ T ⊆ Finset.range 64, T.card = 25 → (pairSet T).card ≤ 306) ∧ (∃ T ⊆ Finset.range 64, T.card |

### `Width3Capacity7No307`（1 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `card_le_306` | 37 | theorem | theorem card_le_306 (T : Finset Nat) (hT : T ⊆ Finset.range 64) (hc : T.card = 25) : (pairSet T).card ≤ 306 := |

### `Width3Capacity7Coverage`（1 条）

| 定理名 | 行 | 类型 | 陈述（截断） |
|---|---:|---|---|
| `partition_complete` | 27 | theorem | theorem partition_complete : ∀ p0 ∈ Finset.range 17, ∀ p1 ∈ Finset.range 17, ∀ p2 ∈ Finset.range 17, ∀ p3 ∈ Finset.range |

## 3. 孤儿定理（证了但全库没人引用）

判定：定理名在全部 `PvsNP/*.lean`（1693 个文件）中作为独立标识符只出现 **1 次**（即定义处）。共 **441** 条 —— 占定理类总数 2807 的 15.7%（重算口径 `scripts/count_theorems.py`）。

可能的原因有三类：①论文/README 直接引用的「终端结论」，本来就不需要被别的 Lean 文件 import；②私有辅助引理（`private` 前缀）；③真正的死代码。

### 前 30 条（按模块清单顺序）

| # | 模块 | 定理名 | 行 | 陈述（截断 100） |
|---:|---|---|---:|---|
| 1 | `Target` | `termEval_append` | 78 | lemma termEval_append {n : ℕ} (x : Fin n → Bool) (a b : Term n) : termEval x (a ++ b) = (termEval x… |
| 2 | `Target` | `dnfOf_spec` | 204 | theorem dnfOf_spec {n : ℕ} (C : Circuit n) (h : isDNF C = true) : (∀ x, evalC C x = dnfEval x (dnfO… |
| 3 | `Target` | `ofDNF_spec` | 251 | theorem ofDNF_spec {n : ℕ} (D : DNF n) : depthC (ofDNF D) ≤ 2 ∧ (∀ x, evalC (ofDNF D) x = dnfEval x… |
| 4 | `Target` | `NoSmallDepth2_dnfShape` | 274 | theorem NoSmallDepth2_dnfShape : ∀ (n : ℕ), 0 < n → ∀ C : Circuit n, isDNF C = true → evalC C = par… |
| 5 | `Target` | `depth2_not_iff_dnf` | 295 | theorem depth2_not_iff_dnf : ¬ (∀ (n : ℕ), ∀ C : Circuit n, (depthC C ≤ 2 ↔ isDNF C = true)) := by |
| 6 | `CnfParity` | `NoSmallDepth2_holds` | 299 | theorem NoSmallDepth2_holds : PvsNP.Target.NoSmallDepth2 := |
| 7 | `CnfParity` | `NoSmallDepth2CNF_holds` | 301 | theorem NoSmallDepth2CNF_holds : PvsNP.Target.NoSmallDepth2CNF := |
| 8 | `DnfSharp3` | `minDnfSize3_le_12` | 266 | theorem minDnfSize3_le_12 : PvsNP.CnfParity.minDnfSize3 ≤ 12 := by |
| 9 | `DnfSharp3` | `minDnfSize3_ge_12` | 269 | theorem minDnfSize3_ge_12 : 12 ≤ PvsNP.CnfParity.minDnfSize3 := by |
| 10 | `Duality` | `cnfSize_negDNF` | 124 | theorem cnfSize_negDNF {n : ℕ} (D : DNF n) : cnfSize (negDNF D) = cnfSize D := |
| 11 | `DecisionTree` | `dt_to_dnf_depth2` | 291 | theorem dt_to_dnf_depth2 (t : DT n) (hd : dtDepth t ≤ 2) : size (dtToDNF t) ≤ 2 * dtLeaves t := by |
| 12 | `DegreeVsSize` | `bit3_apply` | 96 | @[simp] lemma bit3_apply (b : Bool) : bit3 b = if b then (1 : F) else 0 := by |
| 13 | `DegreeVsSize` | `tradeoff_parity3` | 284 | theorem tradeoff_parity3 : (3 : ℕ) ≤ 4 * 3 := |
| 14 | `AndDegree` | `low_degree_cannot_represent_or` | 275 | theorem low_degree_cannot_represent_or (k : Nat) (p : MvPolynomial (Fin k) F) (hp : ∀ x : Fin k → B… |
| 15 | `AndDegree` | `and_or_dual` | 282 | theorem and_or_dual (k : Nat) : (andPoly (F := F) k).totalDegree = k ∧ (orPoly (F := F) k).totalDeg… |
| 16 | `Depth3Normalize` | `depth3_all_shapes` | 315 | theorem depth3_all_shapes (c : Circuit n) (h : depthC c ≤ 3) : ∃ d, evalC d = evalC c ∧ sizeC d ≤ s… |
| 17 | `TermCapacity` | `capacity_bound4` | 281 | theorem capacity_bound4 : (2 : ℕ) ^ (4 - 1) ≤ 2 * 4 := by decide |
| 18 | `TermCapacity` | `capTerm4_width` | 296 | theorem capTerm4_width : ∀ c ∈ capTerm4, c.length ≤ 2 := by decide |
| 19 | `TermCapacity` | `capTerm4_valid` | 299 | theorem capTerm4_valid : ∀ x : Fin 4 → Bool, term3Eval x capTerm4 = true → odd x = true := by |
| 20 | `TermCapacity` | `maxCapacity4_eq` | 309 | theorem maxCapacity4_eq : (2 : ℕ) ^ (4 - 1) / 4 = 2 := by decide |
| 21 | `Depth3LowerGeneral` | `lower_formula` | 171 | theorem lower_formula (n : ℕ) (hn : 2 ≤ n) : n - 1 - (n + 1) / 2 = n / 2 - 1 := by omega |
| 22 | `Depth3LowerGeneral` | `matches_upper_even` | 176 | theorem matches_upper_even (n : ℕ) (hn : Even n) : (2 : ℕ) ^ (n / 2 - 1) = 2 ^ ((n + 1) / 2 - 1) :=… |
| 23 | `MajorityParity` | `dotB_comm` | 71 | lemma dotB_comm {n : ℕ} (u w : Fin n → ZMod 2) : dotB n u w = dotB n w u := by |
| 24 | `MajorityParity` | `depth3_lower_uncond` | 312 | theorem depth3_lower_uncond {n : ℕ} (hn : 2 ≤ n) {D : DNF3 n} (hwidth : ∀ T ∈ D, ∀ c ∈ T, c.length … |
| 25 | `MajorityParityExample` | `n2_attained` | 23 | theorem n2_attained : ∃ A : Finset (Fin 2 → ZMod 2), A.card = 2 ^ (2 / 2) ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ c … |
| 26 | `NaturalProofsMechanism` | `large_useful_hard_count` | 121 | theorem large_useful_hard_count {n : ℕ} {P : Property n} {s : ℕ → ℕ} {ε : ℚ} (hL : Large P ε) (hUse… |
| 27 | `NaturalProofsMechanism` | `rr_separation` | 144 | theorem rr_separation {n : ℕ} {P : Property n} {s : ℕ → ℕ} {ε : ℚ} (hL : Large P ε) (hUse : UsefulA… |
| 28 | `NaturalProofsMechanism` | `large_but_not_useful` | 310 | theorem large_but_not_useful : Large (fun f : Fn 2 => ¬ (f = constFalse 2)) (1 / 2) ∧ ¬ UsefulAt (f… |
| 29 | `NaturalProofsMechanism` | `parity_large_not_useful` | 316 | theorem parity_large_not_useful : Large (fun f : Fn 2 => ¬ (f = parity2)) (1 / 2) ∧ ¬ UsefulAt (fun… |
| 30 | `AdvantageBarrier` | `large_gives_advantage_n3` | 187 | theorem large_gives_advantage_n3 : (1 / 2 : ℚ) ≤ advAgainst (fun f : Fn 3 => out0 f = true) {constF… |

### 孤儿最多的模块（前 10）

| 模块 | 孤儿数 |
|---|---:|
| `NaturalBarrierFamilies` | 23 |
| `NaturalBarrierToy` | 18 |
| `RestrictDiff` | 17 |
| `HakenOneShotJoint` | 13 |
| `HakenBadCountGap` | 12 |
| `CoverageWitness` | 11 |
| `HakenWideTail` | 10 |
| `ACC0ModBinary` | 9 |
| `THRDegreeFail` | 9 |
| `ResolutionRestrictionLemma` | 9 |

## 4. 结论

- **机器可检验的定理总条数 = 2807**（152 个清单模块内，theorem 2300 / lemma 507；口径 `scripts/count_theorems.py`）。
- 其中 596 条名字带「界 / 等号 / 崩塌 / 屏障 / 完备性」类关键词，是论文叙事真正依赖的骨架。
- 481 条定理全库无引用；抽样看多为终端结论或私有辅助，但存在死代码，建议论文只引用其中被明确点名的那些。
- `verify_all.sh` 头部「143 条」已过时，实际 152 条 —— 对外报数请改用 152。
