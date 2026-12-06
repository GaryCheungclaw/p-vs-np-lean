# ARTIFACT：p6 / p7 / p8 的 Lean 4 机检说明与复现指引

本文件说明三篇短文（`p6_depth2_complete.md`、`p7_depth3.md`、`p8_barrier_skeleton.md`）对应的 Lean 4 artifact：用了什么工具链、每个关键定理怎么复现、依赖哪些源文件、哪些文件被排除、当前验证到什么程度。

所有命令都在仓库根目录 `p-vs-np-lean/` 下执行。

## 1. 工具链与依赖

| 项目 | 值 |
|---|---|
| Lean 版本 | `leanprover/lean4:v4.35.0`（`lean-toolchain` 原文） |
| Mathlib | rev `56a005855ea17e0b0958f73ec801ae140b0a1679`（`lake-manifest.json`） |
| 构建系统 | Lake，仓库名 `pvsnp` |
| 库范围 | `lakefile.toml` 中 `globs = ["PvsNP.+"]`，覆盖 `PvsNP/` 下全部 `.lean` |
| 源文件数 | `PvsNP/*.lean` 共 1574 个（2026-12-05 实际 `ls` 计数；2026-12-04 记为 1530） |
| 验证机器 | macOS arm64（2026-12-04 记录） |

`lake` 不在默认 PATH 时，先执行：

```bash
export PATH="$HOME/.elan/bin:$PATH"
```

## 2. 复现命令的形式

### 2.1 单文件类型检查

对任意源文件：

```bash
lake env lean PvsNP/<文件名>.lean
```

退出码 0 表示该文件在当前依赖下通过。若依赖的 `.olean` 尚未生成，先构建对应模块：

```bash
lake build PvsNP.<模块名>
```

### 2.2 公理检查

`#print axioms` 需要一个临时 Lean 文件。模板如下（示例同时检查 p6、p7、p8 各一条主定理）：

```bash
cat > /tmp/pnp_axioms.lean <<'EOF'
import PvsNP.CnfParity
import PvsNP.MajorityParity
import PvsNP.PRFSparse
#print axioms PvsNP.CnfParity.no_small_depth2_full
#print axioms PvsNP.MajorityParity.depth3_lower_sharp
#print axioms PvsNP.Advantage.sparse_nonvacuous
EOF
lake env lean /tmp/pnp_axioms.lean
```

期望输出三行，每行形如：

```text
'PvsNP.CnfParity.no_small_depth2_full' depends on axioms: [propext, Classical.choice, Quot.sound]
```

2026-12-04 实测：上述三条均为 `[propext, Classical.choice, Quot.sound]`，没有 `sorryAx`，没有用户自定义公理。

## 3. p6 依赖文件与定理复现

### 3.1 文件清单（10 个）

| 文件 | 行数 | 作用 |
|---|---:|---|
| `PvsNP/ParityDnf.lean` | 300 | DNF 一侧下界，一般 n |
| `PvsNP/Target.lean` | 314 | `Circuit` 类型、深度、求值、DNF 形状 |
| `PvsNP/CnfParity.lean` | 320 | CNF 一侧下界，深度 2 全形状定理，n=3 定值 |
| `PvsNP/DnfSharp3.lean` | 276 | n=3 的 DNF 定值 12 |
| `PvsNP/Duality.lean` | 271 | De Morgan 对偶，CNF 半边第二证明 |
| `PvsNP/DecisionTree.lean` | 320 | 决策树路线 |
| `PvsNP/DegreeVsSize.lean` | 294 | GF(3) 次数与文字数权衡 |
| `PvsNP/Gf3Parity.lean` | 279 | PARITY 在 GF(3) 上的次数为 n |
| `PvsNP/AndDegree.lean` | 319 | AND 与 OR 的次数恰为 k |
| `PvsNP/CoverTradeoff.lean` | 197 | 深度 3 反例与覆盖权衡 |

### 3.2 定理与命令

| 定理 | 复现命令 |
|---|---|
| `parity_dnf_lower_bound` | `lake env lean PvsNP/ParityDnf.lean` |
| `parity_cnf_lower_bound` | `lake env lean PvsNP/CnfParity.lean` |
| `no_small_depth2_full` | `lake env lean PvsNP/CnfParity.lean` |
| `cnf_bound_sharp_n3` | `lake env lean PvsNP/CnfParity.lean` |
| `dnf_sharp3_lower` | `lake env lean PvsNP/DnfSharp3.lean` |
| `minDnfSize3_eq_12` | `lake env lean PvsNP/DnfSharp3.lean` |
| `isDNF_of_depth_or` | `lake env lean PvsNP/Target.lean` |
| `cnfWitness` | `lake env lean PvsNP/Target.lean` |
| `depth2_not_iff_dnf` | `lake env lean PvsNP/Target.lean` |
| `demorgan_eval` | `lake env lean PvsNP/Duality.lean` |
| `dnf_negDNF_eval` | `lake env lean PvsNP/Duality.lean` |
| `size_negDNF` | `lake env lean PvsNP/Duality.lean` |
| `even_odd_symmetric` | `lake env lean PvsNP/Duality.lean` |
| `dnf_even_bound` | `lake env lean PvsNP/Duality.lean` |
| `cnf_lower_from_dnf` | `lake env lean PvsNP/Duality.lean` |
| `parity_dt_depth` | `lake env lean PvsNP/DecisionTree.lean` |
| `parity_dt_leaves` | `lake env lean PvsNP/DecisionTree.lean` |
| `dt_to_dnf` | `lake env lean PvsNP/DecisionTree.lean` |
| `dnf_degree_le` | `lake env lean PvsNP/DegreeVsSize.lean` |
| `degree_size_tradeoff` | `lake env lean PvsNP/DegreeVsSize.lean` |
| `why_weak` | `lake env lean PvsNP/DegreeVsSize.lean` |
| `parity_gf3_degree` | `lake env lean PvsNP/Gf3Parity.lean` |
| `gf3_vs_f2` | `lake env lean PvsNP/Gf3Parity.lean` |
| `and_degree` | `lake env lean PvsNP/AndDegree.lean` |
| `or_degree` | `lake env lean PvsNP/AndDegree.lean` |
| `parity4two_computes` | `lake env lean PvsNP/CoverTradeoff.lean` |
| `parity_needs_terms_false` | `lake env lean PvsNP/CoverTradeoff.lean` |

## 4. p7 依赖文件与定理复现

### 4.1 文件清单（7 个）

| 文件 | 行数 | 作用 |
|---|---:|---|
| `PvsNP/Parity3Construct.lean` | 299 | 宽度 2 的显式深度 3 构造 |
| `PvsNP/Depth3Normalize.lean` | 318 | 深度 3 归一化与形状定理 |
| `PvsNP/Cnf3Parity.lean` | 320 | CNF3 对偶，n=4 下界 |
| `PvsNP/TermCapacity.lean` | 237 | 单 term 容量上界 |
| `PvsNP/Depth3LowerGeneral.lean` | 218 | 奇输入计数与一般下界 |
| `PvsNP/MajorityParity.lean` | 320 | 多数封闭集合、各向同性、锋利下界 |
| `PvsNP/MajorityParityExample.lean` | 40 | n=2 达到等号 |

### 4.2 定理与命令

| 定理 | 复现命令 |
|---|---|
| `parity3Gen_computes` | `lake env lean PvsNP/Parity3Construct.lean` |
| `parity3Gen_terms` | `lake env lean PvsNP/Parity3Construct.lean` |
| `evalC_norm` | `lake env lean PvsNP/Depth3Normalize.lean` |
| `sizeC_norm` | `lake env lean PvsNP/Depth3Normalize.lean` |
| `normal_form3` | `lake env lean PvsNP/Depth3Normalize.lean` |
| `depth3_all_shapes` | `lake env lean PvsNP/Depth3Normalize.lean` |
| `demorgan3` | `lake env lean PvsNP/Cnf3Parity.lean` |
| `demorgan3_dnf` | `lake env lean PvsNP/Cnf3Parity.lean` |
| `cnf3_parity_lower4` | `lake env lean PvsNP/Cnf3Parity.lean` |
| `oddCount` | `lake env lean PvsNP/Depth3LowerGeneral.lean` |
| `count_lower_bound` | `lake env lean PvsNP/Depth3LowerGeneral.lean` |
| `maj_coord_id` | `lake env lean PvsNP/MajorityParity.lean` |
| `inner_eq_parity_sum` | `lake env lean PvsNP/MajorityParity.lean` |
| `span_isotropic` | `lake env lean PvsNP/MajorityParity.lean` |
| `dim_le_half` | `lake env lean PvsNP/MajorityParity.lean` |
| `card_le` | `lake env lean PvsNP/MajorityParity.lean` |
| `capacity_le_uncond` | `lake env lean PvsNP/MajorityParity.lean` |
| `depth3_lower_sharp` | `lake env lean PvsNP/MajorityParity.lean` |
| `depth3_lower_uncond` | `lake env lean PvsNP/MajorityParity.lean` |
| `n2_attained` | `lake env lean PvsNP/MajorityParityExample.lean` |

公理检查示例：

```bash
cat > /tmp/pnp_p7_ax.lean <<'EOF'
import PvsNP.MajorityParity
#print axioms PvsNP.MajorityParity.depth3_lower_sharp
#print axioms PvsNP.MajorityParity.card_le
EOF
lake env lean /tmp/pnp_p7_ax.lean
```

## 5. p8 依赖文件与定理复现

### 5.1 文件清单（6 个）

| 文件 | 行数 | 作用 |
|---|---:|---|
| `PvsNP/NaturalProofsMechanism.lean` | 320 | `Large`、`Constructive`、屏障骨架 |
| `PvsNP/AdvantageBarrier.lean` | 253 | 优势版屏障，n=2 非空实例 |
| `PvsNP/AdvantageBarrierCircuit.lean` | 187 | 电路版最小缺口与非空性 |
| `PvsNP/AdvantageBarrierEscapes.lean` | 302 | 三种逃逸路线 |
| `PvsNP/PRFStrength.lean` | 308 | PRF 强度三版本 |
| `PvsNP/PRFSparse.lean` | 163 | 稀疏 PRF 与非空性 |

### 5.2 定理与命令

| 定理 | 复现命令 |
|---|---|
| `PvsNP.NatMech.constructive_trivial` | `lake env lean PvsNP/NaturalProofsMechanism.lean` |
| `PvsNP.NatMech.proto_barrier` | `lake env lean PvsNP/NaturalProofsMechanism.lean` |
| `PvsNP.NatMech.where_is_the_gap` | `lake env lean PvsNP/NaturalProofsMechanism.lean` |
| `PvsNP.NatMech.parity_large_not_useful` | `lake env lean PvsNP/NaturalProofsMechanism.lean` |
| `PvsNP.Advantage.large_gives_advantage` | `lake env lean PvsNP/AdvantageBarrier.lean` |
| `PvsNP.Advantage.prf_kills_advantage` | `lake env lean PvsNP/AdvantageBarrier.lean` |
| `PvsNP.Advantage.barrier_advantage` | `lake env lean PvsNP/AdvantageBarrier.lean` |
| `PvsNP.Advantage.advantage_beats_cardinality` | `lake env lean PvsNP/AdvantageBarrier.lean` |
| `PvsNP.Advantage.barrier_not_vacuous` | `lake env lean PvsNP/AdvantageBarrier.lean` |
| `PvsNP.Advantage.barrier_minimal_gap` | `lake env lean PvsNP/AdvantageBarrierCircuit.lean` |
| `PvsNP.Advantage.barrier_minimal_gap_nonvacuous` | `lake env lean PvsNP/AdvantageBarrierCircuit.lean` |
| `PvsNP.Advantage.prfExists_one` | `lake env lean PvsNP/AdvantageBarrierCircuit.lean` |
| `PvsNP.Advantage.not_prfExists_out0` | `lake env lean PvsNP/AdvantageBarrierCircuit.lean` |
| `PvsNP.Advantage.no_free_lunch` | `lake env lean PvsNP/AdvantageBarrierCircuit.lean` |
| `PvsNP.Advantage.small_escape` | `lake env lean PvsNP/AdvantageBarrierEscapes.lean` |
| `PvsNP.Advantage.nonconstructive_escape` | `lake env lean PvsNP/AdvantageBarrierEscapes.lean` |
| `PvsNP.Advantage.useless_escape` | `lake env lean PvsNP/AdvantageBarrierEscapes.lean` |
| `PvsNP.Advantage.three_escapes` | `lake env lean PvsNP/AdvantageBarrierEscapes.lean` |
| `PvsNP.Advantage.escape_is_a_disjunction` | `lake env lean PvsNP/AdvantageBarrierEscapes.lean` |
| `PvsNP.Advantage.which_escape_is_real` | `lake env lean PvsNP/AdvantageBarrierEscapes.lean` |
| `PvsNP.Advantage.versionB_iff_versionA` | `lake env lean PvsNP/PRFStrength.lean` |
| `PvsNP.Advantage.versionB_to_versionC` | `lake env lean PvsNP/PRFStrength.lean` |
| `PvsNP.Advantage.versionC_univ` | `lake env lean PvsNP/PRFStrength.lean` |
| `PvsNP.Advantage.prf_strength_table` | `lake env lean PvsNP/PRFStrength.lean` |
| `PvsNP.Advantage.PRFExists_iff_forall_versionC` | `lake env lean PvsNP/PRFStrength.lean` |
| `PvsNP.Advantage.sparse_nonvacuous` | `lake env lean PvsNP/PRFSparse.lean` |
| `PvsNP.Advantage.sparse_singleton_needs_half` | `lake env lean PvsNP/PRFSparse.lean` |
| `PvsNP.Advantage.sparse_exists_fails_fullset` | `lake env lean PvsNP/PRFSparse.lean` |
| `PvsNP.Advantage.barrier_sparse` | `lake env lean PvsNP/PRFSparse.lean` |
| `PvsNP.Advantage.gap_after_sparse` | `lake env lean PvsNP/PRFSparse.lean` |

公理检查示例：

```bash
cat > /tmp/pnp_p8_ax.lean <<'EOF'
import PvsNP.PRFSparse
#print axioms PvsNP.Advantage.sparse_nonvacuous
#print axioms PvsNP.Advantage.barrier_sparse
EOF
lake env lean /tmp/pnp_p8_ax.lean
```

## 5b. p9 依赖文件与定理复现（2026-12-04 补）

`paper/p9_two_rungs.md` 建立在深度 3 的机检栈上，另加两个桥接文件。五个模块都可用同一形式单独检查：

| 文件 | 命令 | 机检内容 |
|---|---|---|
| `PvsNP/Boundary.lean` | `lake env lean PvsNP/Boundary.lean` | n=0/1 边界：`boundary_numbers`、`one_lower`/`one_upper`、`depth3_bound_false_at_zero`（说明 `2 ≤ n` 前提必要） |
| `PvsNP/Depth3LowerCNF.lean` | `lake env lean PvsNP/Depth3LowerCNF.lean` | 深度 3 的 CNF 半边下界（一般 n） |
| `PvsNP/Depth3AllGates.lean` | `lake env lean PvsNP/Depth3AllGates.lean` | 主定理 `depth3_all_gates_uncond`（前提 `widthOK (normA c)`） |
| `PvsNP/NatWidth2Bridge.lean` | `lake env lean PvsNP/NatWidth2Bridge.lean` | `NatWidth2 ∧ Alt ⇒ widthOK (normA c)`（`nat_alt_hw`）；`tree4` 反例 `nat_implies_hw_false`；覆盖类 `CoveredNat` 与 `coverage_bridge` |
| `PvsNP/CoverageWitness.lean` | `lake env lean PvsNP/CoverageWitness.lean` | `Covered` 类定义；n=4 非空成员 `dnfEnc4`；p9 §7 的两个反例；`parity3Gen_covered`（一般 n） |

### 5b.1 p9 §7 的两个反例与 `Covered` 成员（`PvsNP/CoverageWitness.lean`）

| 定理/定义 | 内容 | `#eval` 见证 |
|---|---|---|
| `canonDnf4` + `canonDnf4_depth` / `_size` / `_parity` / `_hw` | n=4 规范 PARITY DNF：8 项 × 4 文字，深度 2、size 32、逐点算 PARITY、`¬ widthOK (normA ·)` | `(false, 2, 32)` |
| `canonDnf4_and_true` + 同族四条 | 与恒真门 `∧[]` 合取：深度 3、size 32、仍 `¬ widthOK` | `(false, 3, 32)` |
| `dnfEnc4` + `coverage_nonempty` | n=4 的 `Covered` 非空成员（宽 2 clause 编码 4-文字项）：深度 3、`widthOK` 真、size 96 | `(true, 3, 96)` |
| `theorem_fires` | 主定理在 `dnfEnc4` 上真的发射：`2^(4-1-4/2) = 2 ≤ 96` | `(2, 96)` |
| `parity3Gen_covered` | 一般 n：`dnfToC (parity3Gen n) ∈ Covered n`（clause 宽 1..2，门型严格交替） | 项数 `n=4 → 2`、`n=6 → 4` |

```bash
lake env lean PvsNP/CoverageWitness.lean
```

期望：五条 `#eval` 输出（与上表一致）+ 三条 `#print axioms`，均只列 `[propext, Classical.choice, Quot.sound]`，没有 `sorryAx`，没有用户公理。

诚实条款：`parity3Gen` 属于 `Covered`（即 `widthOK (normA ·)` 那一类），但**不属于** `NatWidth2Bridge.CoveredNat`（`NatWidth2 ∧ Alt`）：`blk n ≥ 3`（n ≥ 6）时根 ∨ 的门扇入 = 奇重子集数 > 2，`#eval` 见证 n=6 为 4 项。两类不可互相包含（`tree4` / `wideRoot` 已各自给出反例）。

### 5b.2 深度 3 结构 / 容量支撑模块（3 个；2026-12-04 深夜清单已由 33 扩至 37）

以下三个模块是 2026-12-04 后段产物（`SubcubeHalf` commit `310325e`，`NatWidth2Structural` / `Width3Capacity` 同批），**晚于「30 条清单」与 §5b 的冻结时点**，所以早期只散见于 `LADDER.md`，`verify_all.sh` 的固定清单曾未收录。2026-12-04 21:5x 已把脚本清单从 30 扩到 33，三条均实跑 PASS。

| 文件 | 命令 | 机检内容 |
|---|---|---|
| `PvsNP/NatWidth2Structural.lean` | `lake env lean PvsNP/NatWidth2Structural.lean` | `accOdd_card_le`（任意电路 `#接受奇点 ≤ sizeC·2^(n-2)`，只推出 `sizeC ≥ 2`）；`parity_size_ge_two`；`nat_width2_lower_upto4` |
| `PvsNP/SubcubeHalf.lean` | `lake env lean PvsNP/SubcubeHalf.lean` | `carrier_card`、`subcube_parity_half`、`odd_cover_bound`、`accOdd_eq_half_of_carrier`（子立方体点数与奇偶各半的计数） |
| `PvsNP/Width3Capacity.lean` | `lake env lean PvsNP/Width3Capacity.lean` | `maxCapacity3_4_eq`（n=4 宽 3 容量 = 6）、`majority_fails_width3`、`count_bound_degenerates`（计数退化到 `项数 ≥ 2`） |

```bash
lake env lean PvsNP/NatWidth2Structural.lean
lake env lean PvsNP/SubcubeHalf.lean
lake env lean PvsNP/Width3Capacity.lean
```

诚实条款：这三个模块**不含 n ≥ 5 的宽 3 容量定理**；本节初写时 `paper/WIDTH_ASSESSMENT.md` 里 n=6 的 16、n=7 的区间还只是 Python 数值（仅数值，未机检）。**2026-12-05 更新**：n=6 的 16（`maxCapacity3_6_eq`）、n=7 的 `[24,26]`（`maxCapacity3_7_ge` / `maxCapacity3_7_le_26`）、n=8 的 `[36,47]`（`maxCapacity3_8_ge` / `cap8_le_47`；48 只是方法界 `cap8_le_48`）、n=9/10/11 的 `[64,84]`/`[96,152]`/`[136,278]`（§5b.5）现均已机检，见 §5b.3、§5b.4、§5b.5 与 `paper/LADDER.md` 十四·补二至十四·补六。

### 5b.3 n=5 宽 3 容量收口与 MOD₃ 次数（4 个，2026-12-04 深夜补入，清单 33→37）

| 文件 | 行数 | 机检内容 |
|---|---|---|
| `PvsNP/Width3Capacity5Upper.lean` | 232 | `n5_upper_le`（每个 9 点子集距离 2 点对数 `M ≥ 22`，`by decide` 小表 + Cauchy–Schwarz 计数）、`degV`、`sq_ident`、`hA2M` |
| `PvsNP/Width3Capacity5Moments.lean` | 241 | `sum_nb`（一阶矩 `∑ nb = 5|A|`）、`sq_nb`（二阶矩 `∑ nb² = 5|A| + 4M`）、`pair_count`（16×16 `decide`）、`inner_eq`、`pair_weight` |
| `PvsNP/Width3Capacity5Eq.lean` | 172 | `capacity_le_eight`（可定义 ⇒ `|A| ≤ 8`）、`maxCapacity3_5_le`、`maxCapacity3_5_eq`（容量恰为 8）、`degenerate_n5_sharp` |
| `PvsNP/ModThreeDegreeComp.lean` | 66 | `degree_comp`（复合总次数 ≤ `deg p · e`）、`degree_comp_two`、`totalDegree_bind₁_le` |

```bash
lake env lean PvsNP/Width3Capacity5Upper.lean
lake env lean PvsNP/Width3Capacity5Moments.lean
lake env lean PvsNP/Width3Capacity5Eq.lean
lake env lean PvsNP/ModThreeDegreeComp.lean
```

`maxCapacity3_5_eq` 的 `#print axioms` 只见 `[propext, Classical.choice, Quot.sound]`，无 `sorryAx`，无用户公理。

### 5b.4 n=8 宽 3 容量上界与见证（2026-12-05）

n=8 的宽 3 容量区间 $36 \le \mathrm{cap}(8) \le 47$，**两端都是机检定理**（上界 47 由 `cap8_le_47` 给出，真值只知在区间内；48 只是计数与面拆分的方法界，不是上界）。

| 文件 | 行数 | 机检内容 |
|---|---|---|
| `PvsNP/Width3Capacity8Face.lean` | 269 | 面拆分方法界：`EH00_card`/`EH01_card`（偶点按 bit 0 分半各 64）、`sum_half0`（$7a+b$）、`sum_half1`（$7b+a$）、**`cap8_le_48`**（$|A| \le 48$，方法界）、`face_system_max`、**`face_system_sharp`**（$(a,b)=(24,24)$ 同时取等）、**`face_split_no_strict`**（面拆分推不出 $<48$，路线证到头） |
| `PvsNP/Width3Capacity8Face47.lean` | — | 上界收紧：**`cap8_le_47`**（若 $|A| = 48$ 则 A 被强制为 $S_T$，再导出 $5$ 邻居矛盾）；配套 `face_forced`；Card 文件的 `Sset_card`、`exists_Sset_eq`；不依赖 SAT |
| `PvsNP/Width3Capacity8Witness.lean` | 119 | 显式下界：`witness8`（16 条宽 $\le 3$ clause）、`witness8_models`、`A8_card`/`witness8_card`（模型恰 36 点）、`witness8_odd`、**`maxCapacity3_8_ge`**（存在模型恰 36 个且全奇重量的宽 3 term ⇒ 容量 $\ge 36$，`decide` 约 3.4s） |

```bash
lake env lean PvsNP/Width3Capacity8Face.lean
lake env lean PvsNP/Width3Capacity8Witness.lean
```

**诚实条款**：$36$ 这个数最初来自 SAT 求解器/局部搜索找到的构造（16 面块族，最小化奇数点并集），但 **$36$ 这个数字本身已经机检**（`maxCapacity3_8_ge`：16 条 clause 的模型集经 `decide` 验为 36 点全奇重量）；$47$ 是机检上界（`cap8_le_47`，结构论证：$|A|=48$ 强制 $A=S_T$ 后 $5$ 邻居矛盾，无 SAT 依赖）；$48$ 只是计数与面拆分的方法界（`cap8_le_48`），不是真界；**区间内的真值未知**，$[36,47]$ 里除两端外一个候选值都没排除。`face_split_no_strict` 只说明「面拆分 + 每点 $nb \le 3$」这条路线在 n=8 已到头（$384$ 被 $8$ 整除、$(24,24)$ 取等），不是说明 $\mathrm{cap}(8) < 47$ 不可能。

## 5b.5 n=9/10/11 宽 3 容量两端（6 个，2026-12-05 补入，清单 50→56）

三个区间 $64 \le \mathrm{cap}(9) \le 84$、$96 \le \mathrm{cap}(10) \le 152$、$136 \le \mathrm{cap}(11) \le 278$，**两端都是机检定理**。同一招（按 bit 0 分半）在每个 n 只压得动 1：鸽笼 85/153/279 → 84/152/278。

| 文件 | 行数 | 机检内容 |
|---|---:|---|
| `PvsNP/Width3Capacity9Face.lean` | 285 | `EH00_card`/`EH01_card`（各 128）、`sum_half0`（$8a+b$）、`sum_half1`（$8b+a$）、**`cap9_le_84`**、`face_beats_pigeonhole`、`face_system_sharp`（$84$ 取等）、`face_split_no_83` |
| `PvsNP/Width3Capacity9Witness.lean` | 130 | `witness9`（12 条宽 3 clause）、`witness9_models`/`A9_card`（模型恰 64 点）、`witness9_odd`、**`maxCapacity3_9_ge`**（容量 $\ge 64$） |
| `PvsNP/Width3Capacity10Face.lean` | 319 | `EH00_card`/`EH01_card`（各 256）、`sum_half0`（$9a+b$）、`sum_half1`（$9b+a$）、**`cap10_le_152`**、`face_system_sharp`（$152$ 取等）、`face_split_no_151` |
| `PvsNP/Width3Capacity10Witness.lean` | 136 | `witness10`（16 条 clause）、`witness10_models`/`A10_card`（模型恰 96 点）、`witness10_odd`、**`maxCapacity3_10_ge`**（容量 $\ge 96$，1024 点 `decide` 约 10s） |
| `PvsNP/Width3Capacity11Face.lean` | 319 | `EH00_card`/`EH01_card`（各 512）、`sum_half0`（$10a+b$）、`sum_half1`（$10b+a$）、**`cap11_le_278`**、`face_system_sharp`（$278$ 取等）、`face_split_no_277` |
| `PvsNP/Width3Capacity11Witness.lean` | 143 | `witness11`（16 条 clause）、`witness11_models`/`witness11_card`（模型恰 136 点）、`witness11_odd`、**`maxCapacity3_11_ge`**（容量 $\ge 136$，2048 点 `decide` 约 22s） |

```bash
lake env lean PvsNP/Width3Capacity9Face.lean
lake env lean PvsNP/Width3Capacity9Witness.lean
lake env lean PvsNP/Width3Capacity10Face.lean
lake env lean PvsNP/Width3Capacity10Witness.lean
lake env lean PvsNP/Width3Capacity11Face.lean
lake env lean PvsNP/Width3Capacity11Witness.lean
```

**诚实条款**：这三个 $n$ 只有区间，没有精确值。下界（64/96/136）来自机器搜索构造 + `decide`，**只证 $\ge$，不证最优**；上界一侧由面拆分提供（每个 n 只压 1）。Lean 里**没有**一般 n 的面拆分定理：n=7/9/10/11 各自一个文件，n=8 面拆分取等、压不动（`face_split_no_strict`），但 47 这个上界另由 `cap8_le_47` 的结构论证机检给出（见 §5b.4），48 只是方法界。另：n=9/10/11 的 84/152/278 全部被 Krotov–Potapov (2021) 的球填充界 80/149/273 支配，只能当机检记录，不得作为新上界（见 `CLAIMS.md` §0）。

## 5c. AC⁰ 地基（第 3 级起步，2026-12-05 补）

第 3 级从零搭起 AC⁰ 的**地基**：限制的集合表示、开关引理陈述、决策树→DNF/CNF 翻译、RR 屏障绕行地图。四件都机检通过，但**都不是开关引理本体**，更不是 AC⁰ 下界。

| 文件 | 行数 | 机检内容 |
|---|---|---|
| `PvsNP/RestrictionBase.lean` | 320 | 限制 `Restriction n := Finset (ℕ × Bool)`、`applyDNF` 改写语义；**`applyDNF_correct`**（相容赋值下改写前后求值相等）、**`term_survives_count`**（宽度 k、变量互异项被杀的精确有理数计数 `1 - (1 - p/2)^k`，并附题面 `1 - ((1-p)/2)^w` 的勘误） |
| `PvsNP/SwitchingStatement.lean` | 180 | 开关引理（Håstad 形式）的**精确陈述**，全部写成 `def ... : Prop`：`SwitchingLemmaClaim`、`Corollary_DNF_to_depth`、`Corollary_iterated`、`Corollary_parity`；**只立靶子，不证明**，零 sorry、零新公理 |
| `PvsNP/TreeToDnfCnf.lean` | 251 | 深度 ≤ t 的决策树 ⇒ 宽度 ≤ t 的 DNF **且** CNF：`tree_to_dnf`、`tree_to_cnf`，外加函数版 `hasDepthTree_to_dnf` / `hasDepthTree_to_cnf`；纯结构归纳，`#print axioms` 只见 `[propext, Quot.sound]`（无 `Classical.choice`） |
| `PvsNP/BarrierEscape.lean` | 172 | Razborov–Rudich 三条件（`Constructive` / `Large` / `UsefulAgainst` / `Natural`）与四条绕行路线（稀疏、非构造、算法方法、放松区分器）写成 `def ... : Prop`；真证的只有 `sparse_not_large`、`large_or_sparse` 两条小引理 |

```bash
lake env lean PvsNP/RestrictionBase.lean
lake env lean PvsNP/SwitchingStatement.lean
lake env lean PvsNP/TreeToDnfCnf.lean
lake env lean PvsNP/BarrierEscape.lean
```

**诚实条款**：这四件是 AC⁰ 方向的**地基**（符号与语义、靶子陈述、一条真做的翻译引理、屏障地图），**不是 switching lemma 本体**：`SwitchingLemmaClaim` 只有陈述没有证明；`TreeToDnfCnf` 是开关引理的标准**推论侧**（树→小宽度公式），不含随机限制下的收缩论证。第 4 步（用开关引理推 PARITY 的 AC⁰ 下界）**未动**：本轮既没有机检 PARITY 的 AC⁰ 下界，也没有机检任何新下界。`BarrierEscape` 同理只给形状，不证 RR 定理与 Williams 定理。

## 5d. 6-cube 25 点极值核（2026-12-06 补；四件，清单 117→129）

目标结论（下一条拼装文件用）：6-cube `{0..63}` 上**任 25 点集**，其「Hamming 距离 1 或 2」的有序点数 ≤ 306（即无序对数 ≤ 153 < 158）。按 bit4/bit5 分四块后，每块都只需 16 点（4-cube）的**精确表**，本组两个文件就把两张表机检下来。

| 文件 | 机检内容 | 单文件耗时 |
|---|---|---|
| `PvsNP/Width3Capacity7Tables.lean` | 两张 16 点精确表：`f4tab`（n 点集内距离 1/2 的最大无序对数）与 `U4tab`（p 集对 q 集「Q4 距离 ≤ 1」最大有序对数，层积形式）；定理 `f4_fact`、`u4_fact` 均由 65536 个子集穷举机检，另有 `layVec_get`（查表桥接）、`layer_cake`、`dg_le_four` | **~216s**（全清单最重） |
| `PvsNP/Width3Capacity7Extremal.lean` | 6-bit ↔ 4-bit 距离分解三件（`arith_same` / `arith_adj` / `arith_opp`）、`lo_inj`、点对计数=双和（`pair_sum`）、`lay` 的 `Finset.sum` 桥接（`foldl_add_range` / `countP_range` / `lay_eq_sum`），以及两块核心界 `bound_same16`（同块 ≤ 2·f4tab）与 `bound_cross16`（跨块 ≤ U4tab） | ~2s |
| `PvsNP/Width3Capacity7Assembly.lean` | **主定理 `assembly_25_le_310`**：`T ⊆ {0..63}`、`#T = 25` ⇒ 距离 1/2 的有序点数 ≤ 310。四块分解 + 16 组块对三类界 + `arith_bound`（2616 组 `(p0..p3)` 纯算术 `native_decide`）；另带两条证书：`arith_tight`（`(1,8,8,8)` 处**算术表达式** = 310，注意不是点集见证）、`range25_count`（`T = {0..24}` 实测 306 有序对） | ~2s |
| `PvsNP/Width3Capacity7Witness310.lean` | **可达性下探（负结果）**：`T306_subset` / `T306_card` / `T306_count`（`{0..24}` ⇒ 306）/ `T306_eq_range`；配合全枚举极值集对（310 的 20 组、308 的 8 组全部无解）⇒ **真最大值 306，310 不可达** | ~6s |

```bash
lake env lean PvsNP/Width3Capacity7Tables.lean    # 约 3-4 分钟
timeout 400 lake env lean PvsNP/Width3Capacity7Extremal.lean
```

**性能注记**：`Width3Capacity7Tables` 最初用「Finset 过滤器」版 popcount + 对每个 `q` 重算一遍，`decide` 全文件 1619s，**进不了逐文件复现**。2026-12-06 做了两处等价改写：① `pc16` 改成二进制递归（不再每次分配 Finset）；② u4 那一层先按 `S` 把 17 个 `q` 的整行一次算完（`layVec`）再做逐点查表。降到 ~216s，`verify_all.sh` 的单条上限相应从 300s 放宽到 400s。数学陈述（`f4_fact` / `u4_fact`）一字未改。

**诚实条款（2026-12-06 21:15 修正）**：主定理「≤ 310」已机检，但 **310 不是可达值** —— 310 只是 16 个块对各自上界之和（取等要求每项同时取等，不相容）。机检得到的真最大值是 **306**（`Width3Capacity7Witness310.lean`：`T306_count = 306`，`T306_eq_range`（`{0..24}`）；另经全枚举极值集对：上界 310 的 20 组、上界 308 的 8 组**全部无解**，上界 306 的 80 组有解）。所以对外可以说「无序对 ≤ 153」（由 306 得，且 153 可达），与 158 差 5。`arith_tight` 仅说明表达式在 `(1,8,8,8)` 处 = 310，**不是**点集见证。公理账：仅 `propext` / `Classical.choice` / `Quot.sound` 加 `native_decide` 生成的 `_native.native_decide.ax_*`（与 `Width3Capacity7Tables` 自身同款），无 `sorry`、无自声明 `axiom`。

## 6. 今日新增模块

2026-12-04 新增的 24 个模块中，22 个已列入上面的 p6 / p7 / p8 清单，2 个只登记在 LADDER。24 个模块为：

`ParityDnf` `CnfParity` `Target` `Duality` `DecisionTree` `DegreeVsSize` `Gf3Parity` `AndDegree` `CoverTradeoff` `DnfSharp3` `Parity3Construct` `TermCapacity` `Depth3LowerGeneral` `Depth3Normalize` `MajorityParity` `MajorityParityExample` `Parity6Search` `NaturalProofsMechanism` `AdvantageBarrier` `AdvantageBarrierCircuit` `AdvantageBarrierEscapes` `PRFStrength` `PRFSparse` `ApproxTable`

其中 `Parity6Search.lean`（113 行）与 `ApproxTable.lean`（300 行）今天新增，但只登记在 `paper/LADDER.md`，不是 p6 / p7 / p8 正文的直接依赖。其余 22 个的复现命令见第 3 到第 5 节。两个 LADDER 模块的单独复现命令：

```bash
lake env lean PvsNP/Parity6Search.lean
lake env lean PvsNP/ApproxTable.lean
```

## 7. 排除项与原因

1. **`PvsNP.ReadsWithinTheorem`**：**只在本地（16GB Mac）排除**，不是本 artifact 的真缺口。
   - 本地：单文件峰值约 9.9GB，本机会打到交换、并与其它编译互挤（2026-12-06 曾把网关挤到 V8 OOM 自杀）→ 不进本机 `verify_all.sh` 清单。
   - **GitHub CI 上它在跑，而且绿过**：手动触发 `lean-build`（`gh workflow run 441895673 -R GaryCheungclaw/p-vs-np-lean -f target="PvsNP.ReadsWithinTheorem"`），run `47668466427` 成功；push 触发的全库 `lake build`（run `47667621381`、`47668267810`，各约 12–13 分钟）也包含它。它的 olean 存在于 CI 的 `.lake` 缓存里，说明确实在 CI 编译成功过。
   - 该文件的公理账在 run 日志里有全套 `#print axioms` 输出：仅 `propext / Classical.choice / Quot.sound`，零 `sorry`/`admit`/新 `axiom`。
   - 结论：**要复现它，请用 CI，不要在 16GB 本机跑。**
2. ~~`PvsNP/PaperAudit.lean`~~、~~`PvsNP/Audit.lean`~~：2026-12-06 23:40 实测**磁盘上不存在这两个文件**，原列条目作废（见 `paper/LIST_AUDIT_1206.md`）。
3. **`_wip/`、`archive/`、`quarantine/`、`scratch/`、`draft/`**：在库 glob 之外，不属于本 artifact 的可复现范围。
4. **纸面但未机检的部分**：p7 的 CNF 半边一般 n 只到对偶论证，Lean 只机检到 n=4；p8 是屏障骨架，不声称机检了 Razborov 与 Rudich 定理的一般形式。这两点在论文正文中已明确写出。

## 8. 验证状态

- **全库**：2026-12-04 主控记录为 4654/4655 个构建目标通过。唯一失败项是 `PvsNP.ReadsWithinTheorem`，原因见第 7 节。
- **今日新增 11 个模块串行编译**：2026-12-04 §S7.1 记录，`Parity6Search`、`TermCapacity`、`Depth3LowerGeneral`、`Parity3Construct`、`DnfSharp3`、`CoverTradeoff`、`Depth3Normalize`、`NaturalProofsMechanism`、`AdvantageBarrier`、`AdvantageBarrierCircuit`、`ApproxTable` 逐个 `lake build`，全部 RC=0。
- **p7 核心模块**：`MajorityParity` 与 `MajorityParityExample` 单文件编译 RC=0（2026-12-04，commit `e8cf1b6`）。
- **本次抽查**：`lake env lean PvsNP/CnfParity.lean` 与 `lake env lean PvsNP/DnfSharp3.lean` 无错误；`lake build PvsNP.PRFSparse PvsNP.MajorityParityExample` RC=0；`#print axioms` 对 `no_small_depth2_full`、`depth3_lower_sharp`、`card_le`、`sparse_nonvacuous` 均只报 `propext`、`Classical.choice`、`Quot.sound`。
- **源文件卫生**：p6 / p7 / p8 依赖的 23 个文件中没有 `sorry`，没有 `admit`，没有用户自定义公理。部分 n=3 / n=4 的定值与有限实例用 `native_decide`，上述主定理的 `#print axioms` 仍只报三条标准公理。

### 8.1 2026-12-05 全库逐文件审计

2026-12-05 15:16 用 `scripts/audit_all.sh`，对 `PvsNP/*.lean` 全清单**逐文件**跑 `lake env lean`（2 路并行，单文件硬超时 120s，超时 `killpg` 连带杀 `lake`+`lean`；复用现成 `.lake` olean，**不跑 `lake build`**，不修改任何 `.lean` 源文件）。完整报告见 [`AUDIT_1205.md`](AUDIT_1205.md)。

| 项 | 值 |
|---|---|
| 清单总文件数 | 1587 |
| 已审计 | 1586 |
| 通过 (rc=0) | **1586** |
| 失败 (rc≠0) | **0**（自身报错 0 / 被 olean 遮挡 0 / 混合 0 / 超时 0） |
| 人工跳过 | 1（`PvsNP/ReadsWithinTheorem.lean`，单文件约 9.9GB 内存炸弹） |
| commit | `1e64c38` |

口径：这是**逐文件** `lean` 类型检查，**不是全库 `lake build`**；1586 是已审计的源文件数，不是构建目标数。

编译峰值内存 >3GB 的 heavy 文件（按峰值 RSS 排序前 10，完整清单见报告第三节；数值对机器敏感，仅作机器选型参考）：

| 文件 | 峰值 RSS |
|---|---|
| `PvsNP/Width3Capacity12Witness.lean` | 5.5 GB |
| `PvsNP/SpaceBound.lean` | 5.4 GB |
| `PvsNP/THRCircuit.lean` | 4.8 GB |
| `PvsNP/Width3Capacity9Face.lean` | 4.7 GB |
| `PvsNP/Width3Capacity11Witness.lean` | 4.4 GB |
| `PvsNP/Width3Capacity13Face.lean` | 4.0 GB |
| `PvsNP/Width3Capacity12Face.lean` | 3.8 GB |
| `PvsNP/SimInit.lean` | 3.8 GB |
| `PvsNP/BandAnyWidth.lean` | 3.7 GB |
| `PvsNP/Q24LapEntryFromC.lean` | 3.6 GB |

## 9. 不声称的东西

- 没有证明 P 不等于 NP。
- 没有新的数学定理。p6 是已知深度 2 下界的机检重做，p7 是宽度 2 深度 3 的定量下界，p8 是屏障骨架。
- p6 的 12 与 4 不矛盾：一般定理给 4 的下界，n=3 的枚举定值给 12，后者更强但只在一个 n 上成立。
- p7 的下界是精确计算，不是近似，也不涉及“多数输入上近似计算 PARITY”。
- p8 的 `Gap_PolyTimeDecider` 明确留作未证缺口，仓库没有多项式时间图灵机的 API。

## 10. 最近一次一键复现结果

**2026-12-05 01:3x（本机 macOS arm64）**，脚本 `verify_all.sh`（仓库根目录）逐条串行检查第 3、4、5、5b、5b.2、5b.3、5b.4、5b.5、5c、6 节列出的全部 56 个模块（当时清单 56 条）：

```bash
bash verify_all.sh
```

| 项 | 值 |
|---|---|
| 通过 | **129 / 129**（当时清单 129 条；2026-12-06 21:45-22:08 全量复跑，日志 `/tmp/verify_all_129.log`、目录 `/tmp/pnp_verify_all.DKlyAe`） |
| 失败 | **0** |
| 总耗时 | **1358 秒** |
| 命令形式 | 每条 `timeout $LIMIT lake env lean PvsNP/<文件>.lean`，一条一条跑（`LIMIT` 现为 600s；`Width3Capacity7Tables` 实测 216s 空载 / 362s 有并发编译，所以要留余量） |
| 是否跑全库 `lake build` | **否**（纪律要求，未跑） |

> 上一版这段写的是「56 / 56、280 秒、timeout 300」，对应 2026-12-05 的清单；清单此后扩到 117、120、129 条，现为 162 条（2026-12-07 01:06 awk 实测；新增 p1 头条 5 条）。下面的「清单构成」一段是 56 条时代的说明，数字已过期，只作结构参考。

清单构成：p6 10 条 + p7 7 条 + p8 6 条 + p9 5 条 + §5b.2 支撑 3 条 + n=5 容量收口/MOD₃ 4 条 + n=6 容量 2 条 + n=7 容量 3 条 + EvenCovered 1 条 + PigeonholeN 1 条 + AC⁰ 地基 4 条 + n=8 容量 2 条（该次 verify_all 清单只含 `Width3Capacity8Face` 与 `Width3Capacity8Witness` 两件；§5b.4 另列 `Width3Capacity8Face47` 与 `Width3Capacity8Face47Card` 两个结构模块，未进这次 56 条清单。47 是 `cap8_le_47` 给出的容量上界数值，与清单词条数无关） + n=9/10/11 容量 6 条 + LADDER 2 条 = 56 条。本轮新增 6 条为 §5b.5 的 `Width3Capacity9/10/11` × (Face, Witness)，PASS 分别 24s/11s、13s/20s、9s/27s，无失败项。（n=11 的 2048 点 `decide` 与 n=10 的 1024 点 `decide` 是新清单里最重的两项。）

（本条替换 2026-12-05 01:1x「50/50、204 秒」、2026-12-05 00:5x「48/48、170 秒」、2026-12-04 23:5x「37/37、90 秒」、2026-12-04 21:5x「33/33、78 秒」与早前「30/30、74 秒」的记录。）

排除项不变：`PvsNP/ReadsWithinTheorem.lean`（单文件约 9.9GB 内存，见第 7 节），脚本头部注释已写明。

脚本行为：任一文件失败立即停止并打印前 3 条错误行与完整日志路径，末尾汇总 `N passed, M failed`，退出码非 0。可重复执行，不依赖清单顺序以外的任何状态。

## 11. 论文 PDF 的生成（p1–p9，全部已有成品）

9 篇正文全部有 PDF，落在 `paper/out/pN.pdf`，生成链是 **pandoc（Markdown → standalone LaTeX）→ tectonic（LaTeX → PDF）**，单篇两行：

```bash
pandoc p1_collapse.md -s -o out/p1.tex && tectonic out/p1.tex
```

批量模板（在 `paper/` 下执行；源文件名按前缀匹配）：

```bash
# shell 变量前缀是 $ 符号，与本文件其余处的数学定界符无关
for i in 1 2 3 4 5 6 7 8 9; do src=$(ls p${i}_*.md) && pandoc $src -s -o out/p${i}.tex && tectonic out/p${i}.tex; done
```

当前页数（`pdfinfo`，2026-12-04 深夜）：p1=6、p2=7、p3=7、p4=6、p5=4、p6=8、p7=7、p8=6、p9=11。p1–p4 为当夜新出，p5 为重出；p6–p9 沿用同日重出版本。PDF 只由 Markdown 生成，不参与 Lean 机检，也不在 `verify_all.sh` 的 56 条清单内（当时清单 56 条；现 162 条）。
