# NAME_EXIST_1206 — 论文里 `PvsNP.*` 标识符存在性静态核对

> 口径：`paper/*.md`（顶层 86 个文件，不含 `paper/out/`）↔ `PvsNP/**/*.lean`（1704 个文件）。
> 方法：纯静态正则 + 命名空间栈，**零编译**（未跑 `lake build` / `lake env lean`）。
> 生成时间：2026-12-06 深夜（C33 线）。

## 0. 结论（TL;DR）

| 项 | 数 |
|---|---:|
| 扫到的 `PvsNP.*` token（去重） | **209** |
| 其中真名字（去掉 `PvsNP.lean` / `PvsNP.xxx` 两个非名字 token） | **207** |
| 引用总次数 | **315**（另 4 次属于上述 2 个非名字 token） |
| 命中文件数 | **30** / 86 |

判决：

- **OK（精确命中真实声明）：138 条**
- **模块/构建目标（`import PvsNP.X` / `lake build PvsNP.X`，文件存在）：54 条**
- **短名（写了短名、实际在 namespace 里）：0 条** —— 论文里的全名基本都写全了
- **截断假象（不是错误）：11 条**（10 条来自 `THEOREM_INDEX_1206.md` 的 120 字符截断，1 条命名空间通配）
- **计划中的命名空间：1 条**（`PvsNP.ACC0Parity`，只在 `ACC0_PLAN_1205.md` 的设计稿里）
- **投影（`T306.card`）：1 条，有效**
- 🔴 **ERROR：1 条** —— `PvsNP.P_ne_NP`（当前 HEAD 已不存在）

**ERROR k = 1。**

---

## 1. 方法（可复现的描述）

1. 从 `paper/*.md` 用 `PvsNP\.[A-Za-z0-9_.']+` 抽取，去掉尾部 `.`/`'`，排除 `PvsNP` 本体，得到 209 个 token、315 处引用（含代码块与行内反引号里的名字）。
2. 扫 `PvsNP/**/*.lean`，按 `namespace X` / `end` 维护前缀栈（`section`/`mutual` 也入栈但不出前缀），抓
   `theorem|lemma|def|abbrev|structure|inductive|class|instance` 后的声明名，拼成 `PvsNP.Foo.bar` 全名。
   共解析出约 **4.3 万条** line-start 声明（宽松计 8.4 万条目，含裸名）。
3. 比对顺序：精确命中 → 模块文件存在（`PvsNP/<rest>.lean` 或 `PvsNP/<rest 按点转目录>.lean`）→ 严格前缀（判截断/命名空间）→ 结构体投影 → 后缀唯一匹配 → ERROR。
4. 唯一命中的名字逐条抽了 8 条回源 `grep` 复核（`parity`、`wsum`、`small_escape`、`restrictDNF`、`versionB_iff_versionA`、`satisfiedBy`、`Definable3N`、`cnf3_lower_uncond`），全对。

## 2. ERROR 明细（1 条）

### E1 · `PvsNP.P_ne_NP` —— 名字已被删除，文档没跟上

| 论文位置 | 写的名字 | 事实 |
|---|---|---|
| `paper/FINAL_CLAIM_AUDIT.md:195` | `'PvsNP.P_ne_NP' depends on axioms: [propext, sorryAx, …]` | 当前 HEAD **没有**这个声明 |
| `paper/FINAL_CLAIM_AUDIT.md:201` | 读者跑 `#print axioms PvsNP.P_ne_NP` 会看到 `sorryAx` | 会直接 `unknown identifier` |

- 历史上确实存在：`PvsNP/Main.lean:12` 曾有 `theorem P_ne_NP : P ≠ NP := sorry`。
- 但它在 **`89a90ec`**（"删除 Main.lean 的 P_ne_NP := sorry 占位（无 importer）"）被删；当前 `HEAD 00d3707` 的 `PvsNP/Main.lean` 只剩注释 + 空 `namespace PvsNP`。
- 同一漂移还出现在 `paper/AUDIT_W3_1206.md:100` 与 `:287`（这两处写的是裸名 `P_ne_NP`、`theorem P_ne_NP : P ≠ NP := sorry`，未带 `PvsNP.` 前缀，故不在上面的 207 个 token 里，但同样把「现状」写成了「还有这个 sorry 定理」）。
- 仓库里已经有正确口径可对齐：`paper/CLAIMS_MIN_1206.md:41/75`、`paper/REPRO_WIDTH3.md:157` 都明确写「已于 89a90ec 删除 / 现在是空 namespace」。

**最接近的真实名字**（不是替代品，只是供改文时指路）：

- `PvsNP.P_subset_NP`（`PvsNP/Complexity.lean:98`，`P : Set Language` / `NP` 在 `:34/:49`）
- 若要保留审计叙事，建议改成：「历史占位 `P_ne_NP` 已于 `89a90ec` 删除；当前全库不存在任何 `P ≠ NP` 断言」。

> 说明：这条不是「编造定理」，是**审计文档与代码基线漂移**。但审稿人照抄 `#print axioms PvsNP.P_ne_NP` 会直接报错，所以按 ERROR 记。

## 3. 不算 ERROR、但必须心里有数的几类

### 3.1 同名双定义（存在，但不能同时 `import`）

`PvsNP.bgs_separation` 在 `PvsNP/Verifier.lean:75`（无条件）与 `PvsNP/RouteBGS.lean:120`（带 `BGSDiagonalization` 前提）各有一份，同名同命名空间。两份不能同时 import，否则 `environment already contains`。

- 论文自己已记录（`FINAL_CLAIM_AUDIT.md:14` E2），`CONCLUSION_1206.md:24` 引用时也带了 `Verifier.lean:75` 的文件定位 → **可解析、有交代**，不算 ERROR。
- 但所有 207 个名字里，只有这一条落在「同名多文件」集合中（我们另外全库扫出 55 组同名双定义，其余 54 组没有被 `paper/*.md` 以 `PvsNP.*` 形式引用）。

### 3.2 10 条截断假象（`THEOREM_INDEX_1206.md` 生成物）

该文件头部写明「陈述截断 120 字符」，表格把 Lean 语句从中间切断，于是产生了半截名字。**不是论文声称的定理名，不需要改代码，最多在索引里加省略号**：

| 截断写法 | 实际指向（前缀匹配到的真实声明，节选） | 归属 |
|---|---|---|
| `PvsNP.EvenCovered.Definab` | `PvsNP.EvenCovered.Definable3N` | 主线 |
| `PvsNP.Haken` | `PvsNP.HakenMeasure.crit`（`restrictClause_crit_eq_self` 的实参，被切在 `Haken` 处） | **Haken 线（另一条线负责）** |
| `PvsNP.HakenWidthInjective.Pi` | `PvsNP.HakenWidthInjective.PinInjective` | **Haken 线（另一条线负责）** |
| `PvsNP.HakenWidthInjective.PinIn` | `PvsNP.HakenWidthInjective.PinInjective` | **Haken 线（另一条线负责）** |
| `PvsNP.NatWidthBrid` | `PvsNP.NatWidthBridge.*` | 主线 |
| `PvsNP.Pa` | `PvsNP.ParityDnf.parity…`（`cnf3_lower_uncond` 行） | 主线 |
| `PvsNP.ParityDnf.pari` | `PvsNP.ParityDnf.parity` | 主线 |
| `PvsNP.ResolutionRestriction.r` | `PvsNP.ResolutionRestriction.restrict…` | **Resolution 线（另一条线负责）** |
| `PvsNP.ResolutionWidth.cla` | `PvsNP.ResolutionWidth.clauseVars/clauseWidth…` | **Resolution 线（另一条线负责）** |
| `PvsNP.Width3Capac` | `PvsNP.Width3Capacity5.Definable3_5` | 主线 |

另 1 条 `PvsNP.ACC0WellFormed` 是 `VERIFIED.md:64` 的 `PvsNP.ACC0WellFormed.*` 通配写法，命名空间真实存在（`PvsNP/ACC0WellFormed.lean`），**OK**。

### 3.3 模块名 vs 定理名（54 条）

`import PvsNP.X` / `lake build PvsNP.X` / `target=PvsNP.X` 里的是**模块**，不是声明。逐条按文件存在性核对，**54/54 都有对应 `.lean`**（只查文件，不查能否编译）。完整名单见附录 B。

### 3.4 其余杂项

- `PvsNP.X`（`DEADFILES_1206.md:3`、`DEPGRAPH_1206.md:8`）：文档里的**占位符模板**（"import PvsNP.X"），不是真名字。
- `PvsNP.ACC0Parity`（`ACC0_PLAN_1205.md:23`）：设计稿里的 `namespace PvsNP.ACC0Parity`，**尚未落地**（仓库无此命名空间/文件）。属于计划，不算错误；若论文正文引用它会变成 ERROR。
- `PvsNP.Width3Capacity7Witness310.T306.card`（`AUDIT_W3_1206.md:182`）：`T306` 是 `def`（`PvsNP/Width3Capacity7Witness310.lean:39`），`.card` 是 `Finset` 投影 → **有效**。

## 4. 附录 A · OK 名单（138 条，按前缀分组）

> 均为「`PvsNP.<组>.<名>` 精确命中源码声明」，按前缀分组。

### PvsNP.ACC0NoParity（1）

- `PvsNP.ACC0NoParity.acc0_no_parity_of_depth`

### PvsNP.Advantage（27）

- `PvsNP.Advantage.PRFExists_iff_forall_versionC`
- `PvsNP.Advantage.advantage_beats_cardinality`
- `PvsNP.Advantage.barrier_advantage`
- `PvsNP.Advantage.barrier_minimal_gap`
- `PvsNP.Advantage.barrier_minimal_gap_nonvacuous`
- `PvsNP.Advantage.barrier_not_vacuous`
- `PvsNP.Advantage.barrier_sparse`
- `PvsNP.Advantage.escape_is_a_disjunction`
- `PvsNP.Advantage.gap_after_sparse`
- `PvsNP.Advantage.large_gives_advantage`
- `PvsNP.Advantage.no_free_lunch`
- `PvsNP.Advantage.nonconstructive_escape`
- `PvsNP.Advantage.not_prfExists_out0`
- `PvsNP.Advantage.prfExists_one`
- `PvsNP.Advantage.prf_kills_advantage`
- `PvsNP.Advantage.prf_kills_advantage_circuit`
- `PvsNP.Advantage.prf_strength_table`
- `PvsNP.Advantage.small_escape`
- `PvsNP.Advantage.sparse_exists_fails_fullset`
- `PvsNP.Advantage.sparse_nonvacuous`
- `PvsNP.Advantage.sparse_singleton_needs_half`
- `PvsNP.Advantage.three_escapes`
- `PvsNP.Advantage.useless_escape`
- `PvsNP.Advantage.versionB_iff_versionA`
- `PvsNP.Advantage.versionB_to_versionC`
- `PvsNP.Advantage.versionC_univ`
- `PvsNP.Advantage.which_escape_is_real`

### PvsNP.BarrierFinal（1）

- `PvsNP.BarrierFinal.no_natural_property_dag_closed_final`

### PvsNP.BreakpointScan（1）

- `PvsNP.BreakpointScan.breakpoint_characterization`

### PvsNP.CnfParity（2）

- `PvsNP.CnfParity.minDnfSize3`
- `PvsNP.CnfParity.no_small_depth2_full`

### PvsNP.CoverageWitness（3）

- `PvsNP.CoverageWitness.coverage_nonempty`
- `PvsNP.CoverageWitness.parity3Gen_covered`
- `PvsNP.CoverageWitness.theorem_fires`

### PvsNP.Depth3Capstone（3）

- `PvsNP.Depth3Capstone.cnf3_lower_uncond`
- `PvsNP.Depth3Capstone.depth3_all_gates_uncond`
- `PvsNP.Depth3Capstone.tight_depth3`

### PvsNP.EvenCovered（3）

- `PvsNP.EvenCovered.Definable3N`
- `PvsNP.EvenCovered.OddSetN`
- `PvsNP.EvenCovered.bitN`

### PvsNP.FssAssembly（2）

- `PvsNP.FssAssembly.fss_step`
- `PvsNP.FssAssembly.fss_step_instance`

### PvsNP.HakenBipolarCount（5）

- `PvsNP.HakenBipolarCount.card_badClause_le`
- `PvsNP.HakenBipolarCount.card_good_ge`
- `PvsNP.HakenBipolarCount.exists_good_narrow`
- `PvsNP.HakenBipolarCount.threshold_empty_at_W_eq_k`
- `PvsNP.HakenBipolarCount.threshold_forces_W_gt_k`

### PvsNP.HakenConditionalSize（1）

- `PvsNP.HakenConditionalSize.no_nonvacuous_witness`

### PvsNP.HakenEncode（1）

- `PvsNP.HakenEncode.vOf`

### PvsNP.HakenMeasure（1）

- `PvsNP.HakenMeasure.crit`

### PvsNP.HakenSpaceV4（1）

- `PvsNP.HakenSpaceV4.rhoOf4`

### PvsNP.HakenStructWidth（1）

- `PvsNP.HakenStructWidth.struct_width_ge_k`

### PvsNP.HakenSurvival（2）

- `PvsNP.HakenSurvival.Clause`
- `PvsNP.HakenSurvival.RV`

### PvsNP.HakenTailBound（8）

- `PvsNP.HakenTailBound.card_RV_eq`
- `PvsNP.HakenTailBound.card_fiber`
- `PvsNP.HakenTailBound.card_funBad_le_tail`
- `PvsNP.HakenTailBound.card_neq_none`
- `PvsNP.HakenTailBound.card_wideSet_le_tail`
- `PvsNP.HakenTailBound.card_wideSet_tail`
- `PvsNP.HakenTailBound.exists_all_narrow_tail`
- `PvsNP.HakenTailBound.perClause`

### PvsNP.HakenTwoXBarrier（1）

- `PvsNP.HakenTwoXBarrier.no_single_step_contradiction`

### PvsNP.MajorityParity（3）

- `PvsNP.MajorityParity.capacity_le_uncond`
- `PvsNP.MajorityParity.card_le`
- `PvsNP.MajorityParity.depth3_lower_sharp`

### PvsNP.NatMech（4）

- `PvsNP.NatMech.constructive_trivial`
- `PvsNP.NatMech.parity_large_not_useful`
- `PvsNP.NatMech.proto_barrier`
- `PvsNP.NatMech.where_is_the_gap`

### PvsNP.NatWidthBridge（3）

- `PvsNP.NatWidthBridge.coverage_bridge`
- `PvsNP.NatWidthBridge.depth3_natWidth2_alt_uncond`
- `PvsNP.NatWidthBridge.nat_implies_hw_false`

### PvsNP.PHP（1）

- `PvsNP.PHP.HakenLowerBound`

### PvsNP.PHPRestriction（3）

- `PvsNP.PHPRestriction.applyCNF`
- `PvsNP.PHPRestriction.crit`
- `PvsNP.PHPRestriction.shrinkClause`

### PvsNP.Parity3Construct（2）

- `PvsNP.Parity3Construct.blk`
- `PvsNP.Parity3Construct.parity3Gen`

### PvsNP.ParityCnfLower（2）

- `PvsNP.ParityCnfLower.parityCNF_tight`
- `PvsNP.ParityCnfLower.parity_cnf_sharp`

### PvsNP.ParityDnf（2）

- `PvsNP.ParityDnf.parity`
- `PvsNP.ParityDnf.psum`

### PvsNP.ParityDnfTight（2）

- `PvsNP.ParityDnfTight.parity_dnf_exact`
- `PvsNP.ParityDnfTight.parity_size_exact`

### PvsNP.Partial（1）

- `PvsNP.Partial`

### PvsNP.PigeonholeN（2）

- `PvsNP.PigeonholeN.n_mul_card_eq_sum`
- `PvsNP.PigeonholeN.nbN_le_three`

### PvsNP.RefuteHardened（1）

- `PvsNP.RefuteHardened.old_refute_insufficient_false`

### PvsNP.ResolutionWidth（4）

- `PvsNP.ResolutionWidth.clauseWidth`
- `PvsNP.ResolutionWidth.php_width_ge`
- `PvsNP.ResolutionWidth.restrictCNF`
- `PvsNP.ResolutionWidth.satisfiedBy`

### PvsNP.SavingDecay（1）

- `PvsNP.SavingDecay.Tower.saving_decay`

### PvsNP.SliceGapSuffices（1）

- `PvsNP.SliceGapSuffices.not_isConstPoly_X`

### PvsNP.StepSim（2）

- `PvsNP.StepSim.StepSimulatorExists`
- `PvsNP.StepSim.univtm_encodeCfg_no_decoder`

### PvsNP.Target（2）

- `PvsNP.Target.NoSmallDepth2`
- `PvsNP.Target.NoSmallDepth2CNF`

### PvsNP.TermCapacity（2）

- `PvsNP.TermCapacity.odd`
- `PvsNP.TermCapacity.wsum`

### PvsNP.Width3Capacity10Face（1）

- `PvsNP.Width3Capacity10Face.cap10_le_152`

### PvsNP.Width3Capacity11Face（1）

- `PvsNP.Width3Capacity11Face.cap11_le_278`

### PvsNP.Width3Capacity12Face（2）

- `PvsNP.Width3Capacity12Face.cap12_le_512`
- `PvsNP.Width3Capacity12Face.face_split_no_strict`

### PvsNP.Width3Capacity5（1）

- `PvsNP.Width3Capacity5.OddSet5`

### PvsNP.Width3Capacity6（1）

- `PvsNP.Width3Capacity6.OddSet6`

### PvsNP.Width3Capacity7（2）

- `PvsNP.Width3Capacity7.OddSet7`
- `PvsNP.Width3Capacity7.maxCapacity3_7_le_26`

### PvsNP.Width3Capacity7Asm（1）

- `PvsNP.Width3Capacity7Asm.assembly_25_le_310`

### PvsNP.Width3Capacity7Exact（3）

- `PvsNP.Width3Capacity7Exact.assembly_25_le_306`
- `PvsNP.Width3Capacity7Exact.exact_max_306`
- `PvsNP.Width3Capacity7Exact.witness306`

### PvsNP.Width3Capacity7No307（1）

- `PvsNP.Width3Capacity7No307.no_307`

### PvsNP.Width3Capacity7Summary（1）

- `PvsNP.Width3Capacity7Summary.width3_25_exact`

### PvsNP.Width3Capacity8（1）

- `PvsNP.Width3Capacity8.maxCapacity3_8_ge`

### PvsNP.Width3Capacity8Face（1）

- `PvsNP.Width3Capacity8Face.cap8_le_48`

### PvsNP.Width3Capacity8Face47（3）

- `PvsNP.Width3Capacity8Face47.cap8_le_47`
- `PvsNP.Width3Capacity8Face47.face_forced`
- `PvsNP.Width3Capacity8Face47.nb_eq_three`

### PvsNP.Width3Capacity8Face47Card（2）

- `PvsNP.Width3Capacity8Face47Card.Sset_card`
- `PvsNP.Width3Capacity8Face47Card.exists_Sset_eq`

### PvsNP.Width3Capacity9Face（1）

- `PvsNP.Width3Capacity9Face.cap9_le_84`

### PvsNP.acc0_binXor_no_parity_of_depth（1）

- `PvsNP.acc0_binXor_no_parity_of_depth`

### PvsNP.barrier_algebrization（1）

- `PvsNP.barrier_algebrization`

### PvsNP.barrier_natural（1）

- `PvsNP.barrier_natural`

### PvsNP.barrier_natural_not_vacuous（1）

- `PvsNP.barrier_natural_not_vacuous`

### PvsNP.barrier_pair_of_sliceGap（1）

- `PvsNP.barrier_pair_of_sliceGap`

### PvsNP.barrier_relativization（1）

- `PvsNP.barrier_relativization`

### PvsNP.bgs_collapse（1）

- `PvsNP.bgs_collapse`

### PvsNP.bgs_separation（1）

- `PvsNP.bgs_separation`

### PvsNP.bgs_separation_unconditional（1）

- `PvsNP.bgs_separation_unconditional`

### PvsNP.binXor_no_parity_at_1025（1）

- `PvsNP.binXor_no_parity_at_1025`

### PvsNP.dtime_lowBudget_ssubset（1）

- `PvsNP.dtime_lowBudget_ssubset`

### PvsNP.litVal（1）

- `PvsNP.litVal`

### PvsNP.pspace_subset_OracleP_unconditional_final（1）

- `PvsNP.pspace_subset_OracleP_unconditional_final`

### PvsNP.restrictDNF（1）

- `PvsNP.restrictDNF`


## 5. 附录 B · 模块/构建目标（54 条，文件均存在）

- `PvsNP.ACC0BinaryXor` → `PvsNP/ACC0BinaryXor.lean`
- `PvsNP.AdvantageBarrier` → `PvsNP/AdvantageBarrier.lean`
- `PvsNP.AdvantageBarrierCircuit` → `PvsNP/AdvantageBarrierCircuit.lean`
- `PvsNP.AdvantageBarrierEscapes` → `PvsNP/AdvantageBarrierEscapes.lean`
- `PvsNP.AndDegree` → `PvsNP/AndDegree.lean`
- `PvsNP.BruteForceNonConstructive` → `PvsNP/BruteForceNonConstructive.lean`
- `PvsNP.Cnf3Parity` → `PvsNP/Cnf3Parity.lean`
- `PvsNP.CnfParity` → `PvsNP/CnfParity.lean`
- `PvsNP.CoverTradeoff` → `PvsNP/CoverTradeoff.lean`
- `PvsNP.CoverageWitness` → `PvsNP/CoverageWitness.lean`
- `PvsNP.DecisionTree` → `PvsNP/DecisionTree.lean`
- `PvsNP.DegreeVsSize` → `PvsNP/DegreeVsSize.lean`
- `PvsNP.Depth2ParityEndToEnd` → `PvsNP/Depth2ParityEndToEnd.lean`
- `PvsNP.Depth3LowerGeneral` → `PvsNP/Depth3LowerGeneral.lean`
- `PvsNP.Depth3Normalize` → `PvsNP/Depth3Normalize.lean`
- `PvsNP.Dnf` → `PvsNP/Dnf.lean`
- `PvsNP.DnfSharp3` → `PvsNP/DnfSharp3.lean`
- `PvsNP.Duality` → `PvsNP/Duality.lean`
- `PvsNP.Gf3Parity` → `PvsNP/Gf3Parity.lean`
- `PvsNP.HakenBadBoundCore` → `PvsNP/HakenBadBoundCore.lean`
- `PvsNP.HakenStructWidth` → `PvsNP/HakenStructWidth.lean`
- `PvsNP.HakenSurvivalProof` → `PvsNP/HakenSurvivalProof.lean`
- `PvsNP.HakenTailBound` → `PvsNP/HakenTailBound.lean`
- `PvsNP.HakenTwoXBarrier` → `PvsNP/HakenTwoXBarrier.lean`
- `PvsNP.Main` → `PvsNP/Main.lean`
- `PvsNP.MajorityParity` → `PvsNP/MajorityParity.lean`
- `PvsNP.MajorityParityExample` → `PvsNP/MajorityParityExample.lean`
- `PvsNP.NaturalProofsMechanism` → `PvsNP/NaturalProofsMechanism.lean`
- `PvsNP.PRFSparse` → `PvsNP/PRFSparse.lean`
- `PvsNP.PRFStrength` → `PvsNP/PRFStrength.lean`
- `PvsNP.PackingBridge` → `PvsNP/PackingBridge.lean`
- `PvsNP.Parity3Construct` → `PvsNP/Parity3Construct.lean`
- `PvsNP.ParityCnfLower` → `PvsNP/ParityCnfLower.lean`
- `PvsNP.ParityDnf` → `PvsNP/ParityDnf.lean`
- `PvsNP.ParityDnfTight` → `PvsNP/ParityDnfTight.lean`
- `PvsNP.ReadsWithinTheorem` → `PvsNP/ReadsWithinTheorem.lean`
- `PvsNP.ResolutionWidth` → `PvsNP/ResolutionWidth.lean`
- `PvsNP.RouteBGS` → `PvsNP/RouteBGS.lean`
- `PvsNP.SliceGapSuffices` → `PvsNP/SliceGapSuffices.lean`
- `PvsNP.Target` → `PvsNP/Target.lean`
- `PvsNP.TermCapacity` → `PvsNP/TermCapacity.lean`
- `PvsNP.Verifier` → `PvsNP/Verifier.lean`
- `PvsNP.Width3Capacity` → `PvsNP/Width3Capacity.lean`
- `PvsNP.Width3Capacity5` → `PvsNP/Width3Capacity5.lean`
- `PvsNP.Width3Capacity6Witness` → `PvsNP/Width3Capacity6Witness.lean`
- `PvsNP.Width3Capacity7` → `PvsNP/Width3Capacity7.lean`
- `PvsNP.Width3Capacity7Coverage` → `PvsNP/Width3Capacity7Coverage.lean`
- `PvsNP.Width3Capacity7Exact` → `PvsNP/Width3Capacity7Exact.lean`
- `PvsNP.Width3Capacity7Extremal` → `PvsNP/Width3Capacity7Extremal.lean`
- `PvsNP.Width3Capacity7No307` → `PvsNP/Width3Capacity7No307.lean`
- `PvsNP.Width3Capacity7Summary` → `PvsNP/Width3Capacity7Summary.lean`
- `PvsNP.Width3Capacity7Tables` → `PvsNP/Width3Capacity7Tables.lean`
- `PvsNP.Width3Capacity7Witness` → `PvsNP/Width3Capacity7Witness.lean`
- `PvsNP.Width3Capacity8Face47` → `PvsNP/Width3Capacity8Face47.lean`

## 6. 附录 C · 声明扫描的局限

- 只认**行首附近**的声明关键字；`where` 子句里的辅助定义、`let`、匿名 `instance` 不计入（但它们也不会被论文以 `PvsNP.*` 全名引用）。
- 声明名正则允许 Unicode 之外的 `[A-Za-z0-9_.']`；`paper/*.md` 里没有出现带 Unicode 的 `PvsNP.*` 全名（只有 `PvsNP.<模块名>` 这类占位），所以不影响结论。
- 模块存在 ≠ 能编译；本报告刻意不碰编译（机上有别的 Lean 在跑）。
- Haken*/Resolution* 的语义正确性由另一条线负责；本报告只核名字存在性，相关截断项已在 3.2 标注。
