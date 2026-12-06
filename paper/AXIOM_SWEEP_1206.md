# AXIOM_SWEEP_1206 — 全库公理体检（verify_all 清单 141 个文件）

- 日期：2026-12-06 23:25–23:40（CST）
- 仓库：`projects/frontier/p-vs-np-lean`；扫描时 HEAD `344e1ba`（写报告时已到 `323805a`，子线仍在提交，见 §9 注意事项）
- 工具链：Lean 4.35.0（commit eb6cafb）/ Lake 5.0.0-src+eb6cafb；一律 `lake env lean`，不跑 `lake build` 全库
- 工具：`tools/axiom_sweep.sh`（上一轮已写好，本轮原样复用，未改一行）
- 清单：`verify_all.sh` 的 `FILES=(...)`，**141 条**（任务书写 139；清单当天已增至 141，去重后 141，无重复）
- 产物目录：`out/axiom_sweep_20261206_232544/`
  （`summary.tsv` 每文件计数 / `dirty.tsv` 逐条不干净常量 / `source_hints.tsv` 源码旁证 / `raw/` 8 批 probe 与日志）
- 判定口径
  - `clean`：公理闭包为空，或 ⊆ `{propext, Classical.choice, Quot.sound}`
  - `native`：出现 `native_decide` 生成的私有公理，形如 `PvsNP.X.foo._native.native_decide.ax_1_N`
  - `sorry/custom`：出现 `sorryAx`，或源码中有自定义 `axiom` 声明

## 0. 三行结论

1. **126 / 141 个文件完全干净**（3155 条常量，只依赖 Lean 标准三件套）。
2. **15 个文件 / 87 条常量依赖 native 私有公理**（共 168 条不同的 `ax_*`），全部来自 `native_decide` 有限穷举，无一条是 `Lean.ofReduceBool` 或 `trustCompiler`。
3. **0 个文件 / 0 条常量**出现 `sorryAx` 或自定义 `axiom`；问题清单长度 **0**。

## 1. 汇总数字

| 项 | 数值 |
|---|---:|
| 清单文件 | 141 |
| 扫描模块 / 常量（ilean 声明） | 141 / 3477 |
| `#print axioms` 打印行 | 3498 |
| 解析成功的常量记录 | 3491（3477 去重后归属文件 + 14 条同名跨文件重复） |
| ① 完全干净文件 | **126** |
| ② 依赖 native 公理 | **15 文件 / 87 常量 / 168 条不同私有公理** |
| ③ sorry 或自定义 axiom | **0 文件 / 0 常量** |
| native 常量占比 | 87 / 3477 = 2.50% |

## 2. 方法

1. 从 `verify_all.sh` 抽取 `FILES=(...)`，得到唯一真源清单（141 条）。
2. 从 `.lake/build/lib/lean/PvsNP/<M>.ilean` 取该文件**全部声明名**（不是 grep 猜的），含 Unicode 名与 `private` 名。
3. 每 20 个模块拼一批 probe：`import` 全部 + 对每个声明 `#print axioms`，共 8 批、3498 条打印。
4. 解析 `'X' depends on axioms: [...]` / `'X' does not depend on any axioms`，按上述口径分类。
5. 另做源码级旁证：去注释后 grep `sorry` / `native_decide` / 行首 `axiom`，用于交叉验证解释器输出（§7）。

## 3. ① 完全干净（126 个文件）

公理闭包只含 `propext / Classical.choice / Quot.sound`（或为空）。文件名按 `verify_all.sh` 顺序，四列排布：

```
ParityDnf                  Target                     CnfParity                  DnfSharp3
Duality                    DecisionTree               DegreeVsSize               Gf3Parity
AndDegree                  CoverTradeoff              Parity3Construct           Depth3Normalize
Cnf3Parity                 MajorityParity             MajorityParityExample      NaturalProofsMechanism
AdvantageBarrier           AdvantageBarrierCircuit    AdvantageBarrierEscapes    PRFStrength
PRFSparse                  Boundary                   Depth3LowerCNF             Depth3AllGates
NatWidth2Bridge            CoverageWitness            NatWidth2Structural        SubcubeHalf
Width3Capacity             Width3Capacity5Upper       Width3Capacity5Moments     Width3Capacity5Eq
ModThreeDegreeComp         CircDegreeDepth            Width3Capacity6            Width3Capacity6Witness
Width3Capacity7            Width3Capacity7Witness     Width3Capacity7Face        EvenCovered
PigeonholeN                SymmetricBound             SymmetricBoundCapacity     RestrictionBase
SwitchingStatement         TreeToDnfCnf               BarrierEscape              ACC0NoParity
ACC0ModBinary              ACC0ModBinaryCircuit       ACC0BinaryXor              ACC0UnboundedGuard
THRDegreeFail              FssAssembly                CircuitDnfBridge           ParityDnfLower
ParityDnfTight             ParityCircuitGap           ParityCnfLower             PHPLower
ResolutionWidth            ResolutionRestriction      PHPRestriction             RestrictRefutation
WStepElim                  SizeWidthConditional       HakenSurvival              HakenMeasure
PHPRestrictEmbed           HakenIterate               PHPRestrictBridge          HakenStep
HakenEncode                RestrictDiff               HakenVacuity               HakenTrans
HakenWidthWFix             HakenNoDropCount           HakenEncodeProof           HakenSpaceFix
HakenWideSetCount          HakenOldWrapperFalse       HakenWidthInjective        HakenAssembly
HakenSpaceV3               HakenOneShotCount          HakenSpaceV4               HakenOneShotJoint
HakenStandardize           HakenBipolar               HakenBipolarWidth          HakenWidthUpgrade
HakenNoGo                  HakenBiasedWeight          HakenBiasedWeightGen       HakenBiasedSanity
HakenStructRestrict        HakenStructWidth           HakenStructCount           HakenGoodRestrict
HakenGoodCount             HakenTwoXBarrier           HakenBadBoundCore          HakenResidualInv
HakenInductionNew          ResolutionSizeWidth        ResolutionRestrictionLemma HakenSurvivalImpact
HakenStructureProof        HakenBWAssembly            HakenTailClean             HakenMonotone
HakenUnitStepFam           SliceGapDecide             HakenLayerBridge           HakenWidthTransfer
Width3Capacity8Face        Width3Capacity8Witness     Width3Capacity9Face        Width3Capacity9Witness
Width3Capacity10Face       Width3Capacity10Witness    Width3Capacity11Face       Width3Capacity11Witness
Parity6Search              ApproxTable
```

## 4. ② 依赖 native 公理（15 文件 / 87 常量 / 168 条不同 `ax_*`）

「常量」= 该文件中公理闭包含 native 私有公理的声明数；「不同 ax」= 去重后的私有公理条数（含继承）。

| 文件 | native 常量 / 总常量 | 不同 ax | 涉及定理（简名） |
|---|---:|---:|---|
| HakenTailBound | 8 / 22 | 135 | card_RV_eq, card_fiber, card_funBad_le_tail, card_neq_none, card_wideSet_le_tail, card_wideSet_tail, exists_all_narrow_tail, perClause |
| HakenBipolarCount | 5 / 31 | 135 | card_badClause_le, card_good_ge, exists_good_narrow, threshold_empty_at_W_eq_k, threshold_forces_W_gt_k |
| Width3Capacity7Assembly | 23 / 46 | 14 | assembly_25_le_310, arith_{adj,adj5,bound,opp,same,tight}, blk_{card_le,lo_inj}, bound_{cross16,same16}, cross_{adj4,adj5,diag}, image_lo_sub, lo_{inj,mem}, pc16_zero, range25_{bound,count}, same_blk, step_pt, vS_le_five |
| Width3Capacity7Exact | 16 / 38 | 21 | exact_max_306, assembly_25_le_306, boundF_le_306, cls_{allowed,bound}, cross_ref{4,5}, d6_eq, same_ref, size_mem, tU_spec, u4_{DE,ED,EE}, witness306, arith_dichotomy |
| Width3Capacity7Extremal | 7 / 17 | 7 | arith_{adj,opp,same}, bound_{cross16,same16}, step_pt, vS_le_five |
| Width3Capacity7No307 | 6 / 6 | 21 | no_307, no_308, no_309, not_310, card_le_306, no_value_above_306 |
| Width3Capacity7Cor158 | 5 / 16 | 21 | exact_153, exact_max_153, lt_158, neq_158, unordered_le_153 |
| Width3Capacity7Tables | 4 / 18 | 3 | dg_le_four, f4_fact, u4_fact, u4_vec |
| HakenBadCountGap | 3 / 57 | 3 | t1_fails_n8, t1_fails_n12, t1_fails_Wk_n8 |
| TermCapacity | 2 / 20 | 1 | maxCapacity4, capacity_le_four |
| HakenSurvivalProof | 2 / 17 | 1 | cex_count, hakenSurvivalEstimate_false |
| HakenWideTail | 2 / 21 | 133 | hB_from_fiber_tail, hB_tail |
| Depth3LowerGeneral | 1 / 10 | 1 | n4_instance（继承 TermCapacity） |
| Width3Capacity7Summary | 1 / 1 | 21 | width3_25_exact（单点入口） |
| Width3Capacity7Coverage | 2 / 2 | 2 | partition_complete, refine_branch_of_not_coarse |

要点：
- 8 个文件的**源码**里直接写了 `native_decide`（§7）；其余 7 个文件是**传递继承**（Depth3LowerGeneral ← TermCapacity；HakenBipolarCount ← HakenTailBound；HakenSurvivalProof ← ResolutionWidth；HakenWideTail ← HakenTailBound；Cor158/Summary/No307 ← Assembly/Exact/Witness310）。
- 全部 native 公理都是 Lean 编译 `native_decide` 时生成的**私有常量**（`*._native.native_decide.ax_1_N`），不是 `Lean.ofReduceBool`、也不是 `Lean.trustCompiler`（全库 grep 0 次命中）。
- 语义上这些是「对有限小表做机器穷举」的背书：U4/F4 16 点表、25 点分类、n=8/12 反例表等。可信度等同 `native_decide` 本身（依赖编译器 + 硬件正确性），论文里若要「纯内核可查」，这 15 个文件是唯一的缺口。

## 5. ③ 含 `sorryAx` 或自定义 `axiom`（0）

- `dirty.tsv` 中 `class=sorry` 行数：**0**；`class=custom` 行数：**0**。
- 源码旁证（去注释后 grep `sorry`）：141 个文件全部 `no`（`source_hints.tsv` 第 2 列无一个 `yes`）。
- 源码旁证（行首 `axiom` 声明）：141 个文件全部 `no`。
- 结论：**问题清单长度 = 0**，无需修复项。

## 6. 未解析的 7 条 `private` 声明（不影响结论，但记账）

`#print axioms` 在模块外无法引用 `_private.*` 名（Lean 私有名不导出），以下 7 条只能靠源码旁证：

| 文件 | 私有声明 |
|---|---|
| DecisionTree | any_map_cons, lits_append, lits_eq_size, lits_map_cons |
| PigeonholeN | pair_inj |
| THRDegreeFail | Expr.pow_succ_mul |
| Width3Capacity5Moments | 一条宏规则辅助（termFl 展开） |

这 4 个文件的源码 `sorry`/`axiom` 旁证均为 `no`，且同文件其余全部声明为 clean；其中被公开定理使用到的私有引理会传递进公开定理的公理闭包（那部分已检查）。

## 7. 源码级旁证（`native_decide` 出现的 8 个文件）

`TermCapacity`、`HakenTailBound`、`HakenSurvivalProof`、`HakenBadCountGap`、`Width3Capacity7Tables`、`Width3Capacity7Extremal`、`Width3Capacity7Assembly`、`Width3Capacity7Exact`。
其余 133 个文件源码中既无 `sorry`、无 `native_decide`、无行首 `axiom` 声明。

## 8. 复跑命令

```bash
cd projects/frontier/p-vs-np-lean
# 全量重跑（默认 BATCH=20、单批 900s；本次实测 8 批全部 < 60s）
bash tools/axiom_sweep.sh
# 结果看三行汇总 + 三个清单
cat out/axiom_sweep_*/summary.tsv | awk -F'\t' 'NR>1 && ($4>0||$5>0||$6>0){print}'
cat out/axiom_sweep_*/dirty.tsv
```

单点抽查（本轮实测过，可当回归样例）：

```bash
printf 'import PvsNP.Width3Capacity7No307\n#print axioms PvsNP.Width3Capacity7No307.no_307\n' > /tmp/spot.lean
lake env lean /tmp/spot.lean | head -5     # 期望：含 ...Width3Capacity7Asm.arith_adj._native...
printf 'import PvsNP.ParityDnf\n#print axioms PvsNP.ParityDnf.psum_flip\n' > /tmp/spot2.lean
lake env lean /tmp/spot2.lean              # 期望：[propext, Classical.choice, Quot.sound]
```

## 9. 注意事项

- 本次扫描的是**当时**的 141 条清单与对应 olean（HEAD `344e1ba`）。子线在扫描期间继续提交（写报告时 HEAD 已到 `323805a`，新增 `SliceGapSuffices` 等未入清单文件），下一次全库体检请重跑 §8 命令。
- `out/` 未纳入 git；产物可用 §8 一条命令重建。本报告只提交自身，未动任何 `.lean`、未改 `verify_all.sh`。
- 「干净」只说明公理闭包干净，**不**说明定理非平凡、不说明前提非空真——那不属公理体检的范围（见各自的 AUDIT_* 文档）。
