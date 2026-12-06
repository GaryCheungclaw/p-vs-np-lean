# AXIOM_SWEEP_1206 — 全库公理体检（2026-12-07 00:50 复测；清理后口径）

- 首测 2026-12-06 23:25–23:40（CST）：清单 141 条，产物 `out/axiom_sweep_20261206_232544/`，HEAD `344e1ba`
- **复测 2026-12-07 00:50（CST）**：清单 **157 条**（`verify_all.sh` 已补至 157 并提交，HEAD `d93d353`），产物 `out/axiom_sweep_20261207_005217/`
- 复测按要求先 `lake build` 全部 157 个清单模块（9459 jobs，1m27s，EXIT=0），再跑 `tools/axiom_sweep.sh`（工具未改，BATCH=20，8 批）
- 工具链 Lean 4.35.0 / Lake 5.0.0-src；判定口径与首测完全一致

## 0. 三行结论（新 → 旧）

1. **148 / 157 个文件完全干净**（4096 条常量，只依赖 `propext / Classical.choice / Quot.sound`）——首测 126 / 141。
2. **9 个文件 / 62 条常量依赖 native 私有公理**（不同 `ax_*` 共 **27** 条）——首测 15 文件 / 87 常量 / 168 条；**全部只剩 `Width3Capacity7*` 家族及其继承者**。
3. **0 个文件 / 0 条常量**出现 `sorryAx` 或自定义 `axiom`（源码旁证也全 `no`）；问题清单长度 **0**，与首测相同。

## 1. 汇总数字（新旧对照）

| 项 | 首测 12-06 23:30（141 条） | 复测 12-07 00:50（157 条） |
|---|---:|---:|
| 清单文件 | 141 | **157** |
| 扫描模块 / 常量 | 141 / 3477 | **157 / 4158** |
| `#print axioms` 打印行 | 3498 | **4158** |
| 解析成功的常量记录 | 3491 | **4158** |
| ① 完全干净文件 | 126 | **148**（+22） |
| ① 干净常量 | 3390 | **4096** |
| ② native 文件 / 常量 | 15 / 87 | **9 / 62**（−6 文件 / −25 常量） |
| ② 不同 native `ax_*` | 168 | **27**（−141） |
| ③ sorry / 自定义 axiom | 0 / 0 | **0 / 0** |
| native 常量占比 | 2.50% | **1.49%** |

## 2. 方法（与首测相同，仅清单换成 157 条）

1. 从 `verify_all.sh` 的 `FILES=(...)` 取唯一真源（157 条，含新增 16 个文件）；声明名直接读 `.lake/build/lib/lean/PvsNP/<M>.ilean`，不 grep 猜。
2. 每 20 模块一批：全部 `import` + 逐声明 `#print axioms`，8 批共 4158 条打印，并全部解析归属到文件。
3. 判定：`clean` = 闭包 ⊆ 三件套；`native` = 出现 `native_decide` 私有公理；`sorry/custom` = `sorryAx` 或源码自定义 `axiom`。
4. 源码旁证：去注释后 grep `sorry` / `native_decide` / 行首 `axiom`（§7）。

## 3. ① 完全干净（148 个文件）
公理闭包只含 `propext / Classical.choice / Quot.sound`（或为空）。按 `verify_all.sh` 顺序：

```
ParityDnf Target CnfParity DnfSharp3 Duality DecisionTree DegreeVsSize Gf3Parity AndDegree CoverTradeoff
Parity3Construct Depth3Normalize Cnf3Parity TermCapacity Depth3LowerGeneral MajorityParity MajorityParityExample
NaturalProofsMechanism AdvantageBarrier AdvantageBarrierCircuit AdvantageBarrierEscapes PRFStrength PRFSparse Boundary
Depth3LowerCNF Depth3AllGates NatWidth2Bridge CoverageWitness NatWidth2Structural SubcubeHalf Width3Capacity
Width3Capacity5Upper Width3Capacity5Moments Width3Capacity5Eq ModThreeDegreeComp CircDegreeDepth Width3Capacity6
Width3Capacity6Witness Width3Capacity7 Width3Capacity7Witness Width3Capacity7Face EvenCovered PigeonholeN
SymmetricBound SymmetricBoundCapacity Dnf RestrictionBase SwitchingStatement TreeToDnfCnf BarrierEscape
BruteForceNonConstructive ModTwoDegreeLowerBound ACC0NoParity ACC0ModBinary ACC0ModBinaryCircuit ACC0BinaryXor
ACC0UnboundedGuard THRDegreeFail FssAssembly CircuitDnfBridge ShortClause ParityDnfLower ParityDnfTight
ParityCircuitGap ParityCnfLower PHP PHPLower ResolutionWidth ResolutionRestriction PHPRestriction RestrictRefutation
WStepElim SizeWidthConditional HakenSurvival HakenMeasure PHPRestrictEmbed HakenIterate PHPRestrictBridge HakenStep
HakenEncode RestrictDiff HakenVacuity HakenTrans HakenWidthWFix HakenNoDropCount HakenEncodeProof HakenSpaceFix
HakenWideSetCount HakenOldWrapperFalse HakenWidthInjective HakenAssembly HakenSpaceV3 HakenOneShotCount HakenSpaceV4
HakenOneShotJoint HakenTailBound HakenStandardize HakenBipolar HakenBipolarWidth HakenBipolarCount HakenWidthUpgrade
HakenNoGo HakenBiasedWeight HakenBiasedWeightGen HakenBiasedSanity HakenStructRestrict HakenStructWidth
HakenStructCount HakenGoodRestrict HakenGoodCount HakenTwoXBarrier HakenBadBoundCore HakenResidualInv
HakenInductionNew ResolutionSizeWidth ResolutionRestrictionLemma HakenSurvivalProof HakenSurvivalImpact
HakenStructureProof HakenWideTail HakenBWAssembly HakenBadCountGap HakenTailClean HakenMonotone HakenUnitStepFam
SliceGapDecide SliceGapSuffices NaturalBarrierToy NaturalBarrierFamilies SliceQMachine OracleSimSpace FinalStateDock
DockSingleQuery QueryCacheSemantics NaturalBarrierUniverse Pc16ClosedForm HakenLayerBridge HakenWidthTransfer
Width3Capacity8Face Width3Capacity8Witness Width3Capacity9Face Width3Capacity9Witness Width3Capacity10Face
Width3Capacity10Witness Width3Capacity11Face Width3Capacity11Witness Parity6Search ApproxTable
```

## 4. ② 依赖 native 公理（9 文件 / 62 常量 / 27 条不同 `ax_*`）

| 文件 | native 常量 / 总常量 | 涉及声明（简名） |
|---|---:|---|
| Width3Capacity7Assembly | 22 / 46 | arith_{adj,adj5,bound,opp,same,tight}, assembly_25_le_310, blk_{card_le,lo_inj}, bound_{cross16,same16}, cross_{adj4,adj5,diag}, image_lo_sub, lo_{inj,mem}, pc16_zero, range25_{bound,count}, same_blk, step_pt |
| Width3Capacity7Exact | 16 / 38 | arith_dichotomy, assembly_25_le_306, boundF_le_306, cls_{allowed,bound}, cross_ref{4,5}, d6_eq, exact_max_306, same_ref, size_mem, tU_spec, u4_{DE,ED,EE}, witness306 |
| Width3Capacity7Extremal | 6 / 17 | arith_{adj,opp,same}, bound_{cross16,same16}, step_pt |
| Width3Capacity7No307 | 6 / 6 | no_307, no_308, no_309, no_value_above_306, not_310, card_le_306 |
| Width3Capacity7Cor158 | 5 / 16 | exact_153, exact_max_153, lt_158, neq_158, unordered_le_153 |
| Width3Capacity7Tables | 3 / 44 | f4_fact, u4_fact, u4_vec |
| Width3Capacity7Coverage | 2 / 2 | partition_complete, refine_branch_of_not_coarse |
| Width3Capacity7Summary | 1 / 1 | width3_25_exact |
| Width3Capacity7Witness310 | 1 / 5 | T306_count |

要点：5 个文件源码里直接写 `native_decide`（Tables / Extremal / Assembly / Witness310 / Exact）；其余 4 个是传递继承（Cor158 / Summary / No307 / Coverage ← Assembly / Exact / Witness310）。27 条 `ax_*` 全部是 `native_decide` 生成的私有常量，无一为 `Lean.ofReduceBool` 或 `trustCompiler`（全库 grep 0 命中）。

## 5. ③ 含 `sorryAx` 或自定义 `axiom`（0）

- `dirty.tsv`：`class=sorry` **0** 行、`class=custom` **0** 行，62 行脏记录全部 `native`；157 个文件去注释后 grep `sorry` 与行首 `axiom` 也全 `no`。

## 6. 清理账（首测 → 复测：7 个文件退出 native 类，净减 25 条常量）

| 文件 | 首测 native | 复测 | 说明 |
|---|---:|---:|---|
| HakenTailBound | 8 / 22 | **0 / 22** | 135 条 ax 链整条消失 |
| HakenBipolarCount | 5 / 31 | **0 / 31** | 继承 HakenTailBound，随上游干净 |
| HakenBadCountGap | 3 / 57 | **0 / 57** | 3 条反例表改用内核证明 |
| TermCapacity | 2 / 20 | **0 / 29** | 文件增到 29 常量，全部干净 |
| HakenSurvivalProof | 2 / 17 | **0 / 17** | 两处 native 改成内核证明 |
| HakenWideTail | 2 / 21 | **0 / 21** | 133 条 ax 链消失 |
| Depth3LowerGeneral | 1 / 10 | **0 / 10** | 继承 TermCapacity，随上游干净 |
| Width3Capacity7Tables | 4 / 18 | 3 / 44 | 文件扩到 44 常量，native 由 4 降到 3 |
| Width3Capacity7Extremal | 7 / 17 | 6 / 17 | −1 |
| Width3Capacity7Assembly | 23 / 46 | 22 / 46 | −1 |
| Width3Capacity7Witness310 | （不在首测清单） | +1 / 5 | 新增文件，带入 1 条 |

算术对账：87 − 23（7 个退出文件）− 3（Width3 家族内部减少）+ 1（新文件）= **62**；文件数 15 − 7 + 1 = **9**；不同 `ax_*` 168 → **27**。另：首测后清单新增 16 个文件（如 `DockSingleQuery`、`QueryCacheSemantics`、`NaturalBarrier*`、`SliceGapSuffices` 等），其中 15 个直接干净，仅 `Width3Capacity7Witness310` 带 native。

## 7. 源码级旁证（`native_decide` 只剩 5 个文件）

`Width3Capacity7Tables`、`Width3Capacity7Extremal`、`Width3Capacity7Assembly`、`Width3Capacity7Witness310`、`Width3Capacity7Exact`；其余 152 个源码无 `sorry`、无 `native_decide`、无行首 `axiom`（首测为 8 个含 `native_decide` 的文件，已少 4 个、新增 1 个）。

## 8. 未解析的 7 条 `private` 声明（与首测相同，不影响结论）

模块外无法引用 `_private.*` 名，原始日志 7 条 `unknown constant`（4 个模块）只能靠源码旁证：

- `DecisionTree`：any_map_cons / lits_append / lits_eq_size / lits_map_cons
- `PigeonholeN`：pair_inj；`THRDegreeFail`：Expr.pow_succ_mul
- `Width3Capacity5Moments`：一条宏规则辅助（termFl 展开）

这 4 个文件源码 `sorry`/`axiom` 旁证均为 `no`，同文件其余声明全 clean；4158 条成功解析记录全部能归属到清单文件。

## 9. 复跑与抽查（本轮实测）

```bash
cd projects/frontier/p-vs-np-lean
# 0) 先把清单模块全部 build（lake env lean 不更新 olean）；1) 再跑体检
lake build $(sed -n '/^FILES=(/,/^)/p' verify_all.sh | grep '^  [A-Za-z]' | sed 's/^  /PvsNP./')
bash tools/axiom_sweep.sh && cat out/axiom_sweep_*/dirty.tsv
```

单点抽查（本轮三条都跑过）：

```bash
printf 'import PvsNP.HakenTailBound\n#print axioms PvsNP.HakenTailBound.card_RV_eq\n' >/tmp/a1.lean
lake env lean /tmp/a1.lean      # 实测 [propext, Classical.choice, Quot.sound]（首测该定理带 135 条 ax）
printf 'import PvsNP.Width3Capacity7No307\n#print axioms PvsNP.Width3Capacity7No307.no_307\n' >/tmp/a2.lean
lake env lean /tmp/a2.lean      # 实测含 ...Width3Capacity7Asm.arith_adj._native.native_decide.ax_1_1
printf 'import PvsNP.SliceGapSuffices\n#print axioms PvsNP.SliceGapSuffices.not_isConstPoly_X\n' >/tmp/a3.lean
lake env lean /tmp/a3.lean      # 实测 [propext, Classical.choice, Quot.sound]
```

## 10. 注意事项

- 复测扫描 **157 条清单 + 复测时 olean**（HEAD `d93d353`）。工作树中 `PvsNP/DockSingleQuery.lean` 有未提交改动，本次按工作树内容扫描并 build，判定干净（31 常量）；其改动不属于本报告提交范围。
- `out/` 未入 git，产物可一条命令重建；本报告只提交自身，未动任何 `.lean`、未改 `verify_all.sh`。「干净」只指公理闭包干净，**不**说明定理非平凡、不说明前提非空真（见各自 AUDIT_*）。
- 首测的 141 条结论仍保留在 §1 右列对照；旧产物目录 `out/axiom_sweep_20261206_232544/` 未删除。
