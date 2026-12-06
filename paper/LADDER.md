# LADDER 台账（2026-12-04 晚，S7 整合）

规则：只登记机检过的结论。凡未进 Lean 的，一律标注「纸面未机检」，不得冒充「已证」。
本台账对应的 11 个模块今日全部 `lake build` 通过（RC=0，见 `/tmp/pnp3/RESULT_AC.md` §S7）。
`MajorityParity.lean` 与 `MajorityParityExample.lean` 另经 `lake env lean` 单文件验证（RC=0，commit `b89af68`），未跑全库。

## 一、深度 2 无条件闭合（已证，一般 n ≥ 1）

| 定理名 | 文件 | 状态 |
|---|---|---|
| `no_small_depth2_full` | PvsNP/CnfParity.lean | 已证（深度 ≤2 任意电路算 PARITY，字面量数 ≥ 2^(n-1)，前提 `0 < n`） |
| `parity_dnf_lower_bound` | PvsNP/ParityDnf.lean | 已证（DNF 半边，一般 n ≥ 1） |
| `parity_cnf_lower_bound` | PvsNP/CnfParity.lean | 已证（CNF 半边，一般 n ≥ 1） |
| `cnf_bound_sharp_n3` | PvsNP/CnfParity.lean | 已证（n=3，`minCnfSize3 = 12`，`by decide`） |
| `dnf_sharp3_lower` | PvsNP/DnfSharp3.lean | 已证（n=3，任意 DNF 算 PARITY 需字面量 ≥ 12） |
| `minDnfSize3_eq_12` | PvsNP/DnfSharp3.lean | 已证（n=3，`minDnfSize3 = 12`，`by decide`） |
| `depth2_bound_false_at_zero` | PvsNP/Boundary.lean | 已证（n=0，深度 1 的空 `∨[]` 逐点等于 PARITY₀，故 `2^(0-1) ≤ sizeC` 为假 ⇒ 前提 `0 < n` 必要、不是保守；**单位：literals**） |

边界：`2^(n-1)` 在 n=0 为假，`depth2_bound_false_at_zero`（PvsNP/Boundary.lean）给出 `.or []`：深度 1、规模 0、逐点等于 PARITY₀，
故前提 `0 < n` 必要；n=1 由 `depth2_n1_sharp` 取等 `2^(1-1) = 1`。

### 一·补、深度 2 紧界 `n·2^(n-1)`（已机检，`0 < n`）

| 定理名 | 文件 | 状态与单位 |
|---|---|---|
| `live_dim_zero` | PvsNP/DnfCubeBridge.lean:153 | 已证（算 PARITY 时任何「活」项都没有自由坐标，`dim (cubeOf T) = 0`；结构引理） |
| `dnf_size_lower_sharp` | PvsNP/DnfCubeBridge.lean:283 | 已证（`0 < n`，`n · 2^(n-1) ≤ size D`；**单位：literals**） |
| `live_dim_zero_cnf` | PvsNP/CnfSharp.lean:34 | 已证（算 PARITY 的 CNF 里每个活子句都提到全部 n 个变量；结构引理） |
| `cnf_size_lower_sharp` | PvsNP/CnfSharp.lean:106 | 已证（`0 < n`，`n · 2^(n-1) ≤ cnfSize C`；**单位：literals**） |
| `both_sides_sharp` | PvsNP/CnfSharp.lean:193 | 已证（DNF 与 CNF 两侧共用同一字面量下界 `n · 2^(n-1)`；**单位：literals**） |

说明：这组把深度 2 的紧界从「仅数值」升级为机检；n=1、2、3 取等，**一般等式未证**（下界已证）。

## 二、深度 3 上界（已证，一般 n）

| 定理名 | 文件 | 状态 |
|---|---|---|
| `parity3Gen_computes` | PvsNP/Parity3Construct.lean | 已证（一般 n，全部输入 `dnf3Eval = parity`） |
| `parity3Gen_terms` | PvsNP/Parity3Construct.lean | 已证（一般 n，项数 = `2 ^ (blk n) / 2`） |
| `parity6four_computes` | PvsNP/Parity6Search.lean | 已证（n=6，4 个 term 算 PARITY₆，`decide` 64 输入） |
| `parity6_four_terms` | PvsNP/Parity6Search.lean | 已证（n=6 只用 4 项，宽度 ≤2） |

## 三、深度 3 下界（已证，无条件，一般 n ≥ 1）

| 定理名 | 文件 | 状态 |
|---|---|---|
| `depth3_lower_sharp_pos` | PvsNP/Boundary.lean | 已证（一般 n≥1，前提 `1 ≤ n`，项数 ≥ `2^(n-1-⌊n/2⌋)` = `2^(⌈n/2⌉-1)`，与上界咬合；与 `depth3_lower_sharp` 同一证明） |
| `depth3_lower_sharp` | PvsNP/MajorityParity.lean | 已证（前提 `2 ≤ n`，比 pos 版多一格保守；保留为旧接口） |
| `depth3_lower_uncond` | PvsNP/MajorityParity.lean | 已证（弱形式，项数 ≥ `2^(⌊n/2⌋-1)`，由 sharp 版直接推出） |
| `depth3_lower_general` | PvsNP/Depth3LowerGeneral.lean | 已被 `depth3_lower_sharp` 取代，无条件（旧接口，仅历史保留；旧定理**仍显式接收** `hcap`，新定理不接收任何前提） |

说明：`hcap` 的数学内容即容量界，现已在 `PvsNP/MajorityParity.lean` 无条件机检（`capacity_le_uncond`），
所以下界不再带任何未证前提；`depth3_lower_general` 仅作为历史接口保留，下游不应再引用旧形式。

下界的 n 范围是 `1 ≤ n`：`2 ≤ n` 只是保守，但 n=0 必须排除（见三·补）。

## 三·补、n=0 / n=1 边界（已机检，commit `c5ca572`）

| 定理名 | 文件 | 状态 |
|---|---|---|
| `one_lower` | PvsNP/Boundary.lean | 已证（n=1，任何合法宽≤2 DNF3 至少 1 项） |
| `one_upper` | PvsNP/Boundary.lean | 已证（n=1，构造恰 1 项、宽≤2、逐点等于 PARITY） |
| `depth3_bound_false_at_zero` | PvsNP/Boundary.lean | 已证（n=0，空 DNF 满足宽度/只收奇点/覆盖全部奇点三条前提，而结论 `2^(0-1-0/2) ≤ 0` 即 `1 ≤ 0` 为假 ⇒ `1 ≤ n` 必要，不是保守） |
| `boundary_numbers` | PvsNP/Boundary.lean | 已证（`blk 0 = 0`，`2^(blk 0)/2 = 0`，`2^(0-1-0/2) = 1`，`2^(1-1-1/2) = 1`） |

说明：n=0 的正确答案是 0 项，空 DNF 取到（`empty_dnf_parity_at_zero`，同文件）；`2^(blk n)/2` 在 n=0 返回 0，与真值一致，
而指数式 `2^(n-1-⌊n/2⌋)` 在 ℕ 截断下读到 1，所以下界必须写 `1 ≤ n`。n=1 的上界与下界都恰好是 1。
`PvsNP/Boundary.lean` 300 行，`lake env lean` RC=0，0 sorry，`#print axioms` 只有 propext / Classical.choice / Quot.sound。

## 四、深度 3 容量（已机检，一般 n 无条件）

| 定理名 | 文件 | 状态 |
|---|---|---|
| `card_le` | PvsNP/MajorityParity.lean | 已证（`A` 对逐坐标多数封闭、所有点同奇偶 ⇒ `|A| ≤ 2^(n/2)`） |
| `capacity_le_uncond` | PvsNP/MajorityParity.lean | 已证（宽 ≤2、只接受奇点的 term 真值集 ≤ `2^(n/2)`） |
| `n2_attained` | PvsNP/MajorityParityExample.lean | 已证（n=2 取等，`#eval` 打印 2） |

说明：T2 的证明路线为「差空间全迷向（`span_isotropic`）→ 维数 ≤ n/2（`dim_le_half`）→ 容量界」，
关键恒等式是逐坐标的 `maj_coord_id`：`(aᵢ-cᵢ)(bᵢ-cᵢ) = cᵢ - majᵢ`。
`PvsNP/MajorityParity.lean` 320 行，`lake env lean` RC=0（commit `b89af68`），0 sorry，
`#print axioms` 只有 propext / Classical.choice / Quot.sound。

## 五、门形状规范化（已证）

| 定理名 | 文件 | 状态 |
|---|---|---|
| `evalC_norm` / `sizeC_norm`（同型门合并，保持求值与规模） | PvsNP/Depth3Normalize.lean | 已证（任务书旧称 `flatten_same_gate`，代码中不存在该名，实际机检名为这两个） |
| `normal_form3` | PvsNP/Depth3Normalize.lean | 已证（深度 ≤3 电路规范后形如 深度 ≤2 / DNF3 / CNF3 三者之一） |
| `depth3_all_shapes` | PvsNP/Depth3Normalize.lean | 已证（存在同函数、字面量数不更大、且属于三类形状的代表） |

## 六、屏障（骨架，唯一未证假设 PRFExists）

| 定理名 | 文件 | 状态 |
|---|---|---|
| `barrier_minimal_gap` | PvsNP/AdvantageBarrierCircuit.lean | 条件性（除 `PRFExists` 外全部机检；假设 `PRFExists` 与 `δ<ε` 推出 `False`） |
| `barrier_minimal_gap_nonvacuous` | PvsNP/AdvantageBarrierCircuit.lean | 已证（n=2，三条反 PRF 前提同时成立，非空真） |
| `prfExists_one` | PvsNP/AdvantageBarrierCircuit.lean | 已证（`δ=1` 时 `PRFExists` 可满足，不是伪装成假设的 `False`） |
| `prf_kills_advantage_circuit` | PvsNP/AdvantageBarrierCircuit.lean | 已证（`PRFExists` ⇒ 小电路优势 ≤ δ） |
| `proto_barrier` | PvsNP/NaturalProofsMechanism.lean | 已证（RR 三条件计数矛盾，有限层形式） |

## 七、近似路线（负结果）

| 定理名 | 文件 | 状态 |
|---|---|---|
| `and3_separation_fails` | PvsNP/ApproxTable.lean | 已证（负结果：t=1 最小误差不小于 t=0，次数没换来改善） |
| `and3_approx_no_gain` | PvsNP/ApproxTable.lean | 已证（负结果：次数 ≤2 的每个多项式至少错 1 点） |
| `or3_separation_fails` | PvsNP/ApproxTable.lean | 已证（对偶负结果） |

## 八、覆盖路线（已证，具体数）

| 定理名 | 文件 | 状态 |
|---|---|---|
| `best_cover_bound` | PvsNP/CoverTradeoff.lean | 已证（覆盖大小 s 的界 `2^(n-s-1)`，取最小覆盖最强） |
| `cover_of_concrete` | PvsNP/CoverTradeoff.lean | 已证（n=4，界 2 恰等于实际 2 项，取紧） |
| `parity_needs_terms_false` | PvsNP/CoverTradeoff.lean | 已证（反例：n=4 用 2 项，推翻 2^(n-1) 项数下界） |
| `parity4two_computes` | PvsNP/CoverTradeoff.lean | 已证（n=4 两项构造逐点等于 PARITY₄，16 输入全算） |

## 九、单 term 容量（已证，实例 n=4）

| 定理名 | 文件 | 状态 |
|---|---|---|
| `capacity_le_four` | PvsNP/TermCapacity.lean | 已证（n=4，合法 term 真值集 ≤ 4） |
| `no_single_term4` | PvsNP/TermCapacity.lean | 已证（n=4，单个宽 ≤2 term 不等于 PARITY₄） |
| `terms_ge_two` | PvsNP/TermCapacity.lean | 已证（n=4，项数 ≥ 2，配合构造是最优） |
| `maxCapacity4_eq` | PvsNP/TermCapacity.lean | 已证（n=4 容量恰为 4） |

## 十、p9 覆盖见证（`PvsNP/CoverageWitness.lean`，已机检）

| 定理/定义 | 状态与单位 |
|---|---|
| `dnfEnc4`（含 `_depth`/`_size`/`_hw`/`_parity`、`coverage_nonempty`） | 已证（n=4：深度 3、`widthOK (normA ·)` 真、逐点算 PARITY₄；`sizeC = 96`；**单位：literals**；`#eval` 见证 `(true,3,96)`） |
| `canonDnf4`（含 `_depth`/`_size`/`_parity`/`_hw`） | 已证（n=4 反例：深度 2、逐点算 PARITY、`¬ widthOK`；`sizeC = 32`；**单位：literals**；`#eval` 见证 `(false,2,32)`） |
| `canonDnf4_and_true`（含同族四条） | 已证（n=4 反例：与恒真门 `∧[]` 合取后深度 3、仍 `¬ widthOK`；`sizeC = 32`；**单位：literals**；`#eval` 见证 `(false,3,32)`） |
| `parity3Gen_covered` | 已证（一般 n：`dnfToC (parity3Gen n) ∈ Covered n`，clause 宽 1..2、门型严格交替；**单位：terms**，项数 `2^(blk n)/2`） |
| `theorem_fires` | 已证（n=4：`2^(4-1-4/2) = 2 ≤ sizeC dnfEnc4 = 96`，主定理在该成员上真的发射；**单位：literals**） |

## 十一、深度 3 CNF 半边与全门形状（已机检，一般 n ≥ 2）

| 定理 | 文件 | 状态与单位 |
|---|---|---|
| `cnf3_lower_uncond` | PvsNP/Depth3LowerCNF.lean | 已证（`2 ≤ n`，任意宽 ≤2 CNF3 逐点算 PARITY ⇒ `2^(n-1-⌊n/2⌋) ≤ C.length`；**单位：clauses**） |
| `tight_depth3` | PvsNP/Depth3LowerCNF.lean | 已证（`2 ≤ n`，构造 `parity3Gen n` 的项数恰为 `2^(n-1-⌊n/2⌋)`，与 DNF 下界同常数咬合；**单位：terms**） |
| `depth3_all_gates_uncond` | PvsNP/Depth3AllGates.lean | 已证（`2 ≤ n`，深度 ≤3、`widthOK (normA c)`、逐点算 PARITY ⇒ `2^(n-1-⌊n/2⌋) ≤ sizeC c`；**单位：literals**） |

说明：本组把 DNF 半边（`depth3_lower_sharp`）、CNF 半边（`cnf3_lower_uncond`）与全门形状（`depth3_all_gates_uncond`）统一到同一常数 `2^(n-1-⌊n/2⌋)`，前提均为 `2 ≤ n`。

## 十二、覆盖 / 子立方体结构（已机检，一般 n）

| 定理 | 文件 | 状态与单位 |
|---|---|---|
| `accOdd_card_le`（`lemma`） | PvsNP/NatWidth2Structural.lean:172 | 已证（`2 ≤ n`，任意 De Morgan 电路 `¬ TrueConst ⇒ #接受奇点 ≤ sizeC · 2^(n-2)`；常数在单文字处取等、无法整体改进，仅推出 `sizeC ≥ 2`（`parity_size_ge_two`），不推出指数下界；**单位：literals**） |
| `carrier_card` | PvsNP/SubcubeHalf.lean | 已证（子立方体点数 `= 2^dim`；点计数，非规模单位） |
| `subcube_parity_half` | PvsNP/SubcubeHalf.lean:191 | 已证（`dim ≥ 1` ⇒ 奇点数 = 偶点数 = `2^(dim-1)`；点计数） |
| `odd_cover_bound` | PvsNP/SubcubeHalf.lean:222 | 已证（一族 `dim ≥ 1` 立方体覆盖全部奇点 ⇒ `#奇点 ≤ Σ 2^(dᵢ-1)`；点计数）；**但该路线已证否**：`live_dim_zero`（DnfCubeBridge）说明算 PARITY 的项 `dim = 0`，故「`dim ≥ 1` 的 carrier 覆盖全部奇点」这一前提为假，定理成立却对该问题**空转**，不是可用路线 |
| `accOdd_eq_half_of_carrier` | PvsNP/SubcubeHalf.lean | 已证（电路接受集恰为某 `dim ≥ 1` 立方体 ⇒ `accOdd = 2^(dim-1)`；点计数） |

说明：n=4 的 `x₀∧x₁` 项 accOdd = 2，旧估计 `sizeC · 2^(n-2) = 8`，紧 4 倍（`#eval` 交叉核对）。诚实：只覆盖「项 = ∧ of literals」这一子类；一般深度 3 DNF 形电路的接受集是若干立方体之并，缺一条「DNF 形电路 = 子立方体之并」的语法桥（本批未形式化），故 n ≥ 5 的目标界未推进。

⚠️ 路线状态：`odd_cover_bound` 本身是真定理（机检），但把它接到深度 3 的那条 R1 路线**被 X1 `live_dim_zero` 证否**（前提 `dim ≥ 1` 为假），只能当计数引理看，不得写成「可用的规模下界路线」。

## 十三、自然宽度桥（`PvsNP/NatWidth2Bridge.lean`，已机检，n ≥ 2）

| 定理 | 状态与单位 |
|---|---|
| `coverage_bridge` | 已证（`2 ≤ n`，`CoveredNat n c`（深度 ≤3 ∧ `NatWidth2` ∧ `Alt` ∧ 逐点算 PARITY）⇒ `2^(n-1-⌊n/2⌋) ≤ sizeC c`；**单位：literals**） |
| `alt_normA` | 已证（门型严格交替 ⇒ `normA c = c`；结构引理，无规模单位） |
| `tree4_norm_fails`（`lemma`） | 已证（反例：每门 ≤2 孩子，但 `¬ widthOK (normA tree4)`；结构，无规模单位） |
| `nat_implies_hw_false` | 已证（`∃ c, NatWidth2 c ∧ ¬ widthOK (normA c)`，即 `NatWidth2` 不蕴含 `hw`；结构，无规模单位） |

说明：桥接不能只靠 `NatWidth2`，必须叠加 `Alt`（严格交替）；否则 `normA` 会把原生 ≤2 扇入摊平成 >2 宽字面门。`hw` 与 `NatWidth2` 两族互不包含（`tree4` / `wideRoot` 各自给反例）。**「`NatWidth2 ⇒ hw`」这条简化桥已证否**（`tree4_norm_fails`）；可用桥只有 `coverage_bridge`（需 `CoveredNat = 深度 ≤3 ∧ NatWidth2 ∧ Alt ∧ 逐点算 PARITY`）。

## 十四、宽度 >2：容量与计数退化（n=4、n=5、n=6 已机检；n=7 定值 24，其中上界 24 由 `tools/n7_audit.py` 完整枚举给出、非 Lean 机检，Lean 内区间仍为 $[24,26]$；n=8 区间 $[36,47]$、n=9 区间 $[64,84]$、n=10 区间 $[96,152]$、n=11 区间 $[136,278]$，两端均已机检）

宽 3 的单个 term 是 clause 宽 ≤3 的合取（3-CNF），解集只含奇重量点。相关机检结论（`PvsNP/Width3Capacity.lean`、`PvsNP/Width3Capacity5.lean`、`PvsNP/Width3Capacity5Upper.lean`、`PvsNP/Width3Capacity5Moments.lean`、`PvsNP/Width3Capacity5Eq.lean`、`PvsNP/Width3Capacity6.lean`、`PvsNP/Width3Capacity6Witness.lean`、`PvsNP/Width3Capacity7.lean`、`PvsNP/Width3Capacity7Witness.lean`、`PvsNP/Width3Capacity7Face.lean`）：

| 定理 | 状态与单位 |
|---|---|
| `maxCapacity3_4_eq` | 已证（n=4，宽 ≤3 且模型全为奇点的 term 最多装 6 个奇点，且有恰为 6 的显式构造；`#eval capMax = 6`；点计数（容量），非规模单位） |
| `majority_fails_width3` | 已证（n=4 反例：`x0∨x1∨x2` 的三个满足点 1/2/4 逐坐标多数 = 0，而 0 不满足；故宽 2 赖以工作的多数封闭在宽 3 失效；结构反例，无规模单位） |
| `count_bound_degenerates` | 已证（容量 6、奇点 8 ⇒ 覆盖下界只剩 `2 ≤ m`，即「计数路线在宽 3 无信息」；**单位：terms**） |

要点：宽 3 的计数下界退化成 `项数 ≥ 2`（因为 8 / 6 < 2），即使容量定理完美也无信息。**若要指数下界必须换方法**（直接对「m 个 3-CNF 之并覆盖奇点类」做结构或秩论证），不能靠加宽参数把宽 2 的计数引擎自然延续。

容量数值表（n=4、n=5、n=6 已入 Lean 机检；n=7 定值 24：下界 24 = Lean 机检 `maxCapacity3_7_ge`，上界 24 = `tools/n7_audit.py` 完整枚举（$L_3(Q_6)=24$，**非 Lean 机检**），Lean 内的区间上界仍是 `maxCapacity3_7_le_26` 的 26）：

| n | 宽 ≤2（已机检路线） | 宽 ≤3 |
|---|---|---|
| 4 | 4 | **6**（已机检 `maxCapacity3_4_eq`） |
| 5 | 4 | **8**（已机检 `maxCapacity3_5_eq`，`PvsNP/Width3Capacity5Eq.lean:157`） |
| 6 | 8 | **16**（已机检 `maxCapacity3_6_eq`，`PvsNP/Width3Capacity6Witness.lean:46`；= 奇点总数一半 = `2^(n-2)`） |
| 7 | 8 | **24**（下界 24 = Lean 机检 `maxCapacity3_7_ge`；上界 24 = `tools/n7_audit.py` 完整枚举，**非 Lean**。Lean 内区间仍是 $[24,26]$：`maxCapacity3_7_le_26`；25 已被完整枚举排除） |
| 8 | 16 | 落在 $[36,47]$（**两端均已机检**：下界 36 = `maxCapacity3_8_ge`，上界 47 = `cap8_le_47`；面拆分只给方法界 48，见十四·补五） |
| 9 | 16 | 落在 $[64,84]$（**两端均已机检**：下界 64 = `maxCapacity3_9_ge`，上界 84 = `cap9_le_84`，面拆分把鸽笼的 85 压到 84，见十四·补六） |
| 10 | 32 | 落在 $[96,152]$（**两端均已机检**：下界 96 = `maxCapacity3_10_ge`，上界 152 = `cap10_le_152`，鸽笼 153 → 152） |
| 11 | 32 | 落在 $[136,278]$（**两端均已机检**：下界 136 = `maxCapacity3_11_ge`，上界 278 = `cap11_le_278`，鸽笼 279 → 278） |

### 十四·补、n=5 宽 3 容量 = 8（已机检）

| 定理 | 文件 | 状态与单位 |
|---|---|---|
| `maxCapacity3_5_ge` | PvsNP/Width3Capacity5.lean:195 | 已证（显式 13 条宽 ≤3 clause 的 term，模型恰为 8 个且全奇重量 ⇒ 容量 **≥ 8**；点计数（容量）） |
| `sum_nb` | PvsNP/Width3Capacity5Moments.lean:79 | 已证（一阶矩 `∑_{u∈EvenSet5} nb(A,u) = 5·|A|`；翻位双射，ℤ 版） |
| `sq_nb` | PvsNP/Width3Capacity5Moments.lean:156 | 已证（二阶矩 `∑ nb² = 5·|A| + 4·M`，`M = d2pairs A`；展开后按 `(i,j)` 计数） |
| `pair_count` | PvsNP/Width3Capacity5Moments.lean:100 | 已证（16×16 `decide` 小表：`(i,j)` 使 `a⊕2^i⊕2^j=b` 的数目 = `a=b` 时 5、`d2 a b` 时 2、否则 0） |
| `n5_upper_le` | PvsNP/Width3Capacity5Upper.lean:178 | 已证（每个 9 奇点子集距离 2 点对数 `M ≥ 22`；纯计数 + 两级 Cauchy–Schwarz） |
| `capacity_le_eight` | PvsNP/Width3Capacity5Eq.lean:29 | 已证（`A ⊆ OddSet5` 且 3-CNF 可定义 ⇒ `|A| ≤ 8`。`|A| ≥ 10` 用鸽笼 `∑ nb = 5|A| > 48 = 16·3`；`|A| = 9` 时 `∑ nb² = 45+4M` 夹在 `[133,135]` 逼出 `M = 22`，再由 `∑ nb(3−nb) = 2` 得唯一 `p` 的 `nb(p) ∈ {1,2}`、其余 `nb ∈ {0,3}`，而 `∑ nb = 45` 不可能 `≡ 1,2 (mod 3)`） |
| `maxCapacity3_5_le` | PvsNP/Width3Capacity5Eq.lean:147 | 已证（任意宽 ≤3、变量 <5、只收奇点的 clause 集，模型数 ≤ 8） |
| `maxCapacity3_5_eq` | PvsNP/Width3Capacity5Eq.lean:157 | 已证（**容量 = 8**，上界与下界打包；点计数（容量）） |
| `degenerate_n5_sharp` | PvsNP/Width3Capacity5Eq.lean:167 | 已证（`OddSet5.card = 16`、`16/8 = 2`，且可定义集 ≤ 8；计数下界恰为 2 项） |

说明：n=5 的「8」现在是完整等式（`maxCapacity3_5_eq`），`#print axioms` 只见 `propext, Classical.choice, Quot.sound`。上界不再依赖任何未证前提。

### 十四·补二、n=6 宽 3 容量 = 16（已机检）

| 定理 | 文件 | 状态与单位 |
|---|---|---|
| `sum_nb6` | PvsNP/Width3Capacity6.lean:132 | 已证（一阶矩 `∑_{偶点} nb(A,u) = 6·|A|`；翻位双射，ℤ 版） |
| `nb_le_of_definable` | PvsNP/Width3Capacity6.lean:75 | 已证（可定义 ⇒ 每个偶点 `nb ≤ 3`；由 `codim ≤ 3` 子立方判据，与 n 无关） |
| `cap6_le` | PvsNP/Width3Capacity6.lean:148 | 已证（`A ⊆ OddSet6` 且 3-CNF 可定义 ⇒ `|A| ≤ 16`；`6·|A| ≤ 3·32 = 96`，纯鸽笼） |
| `maxCapacity3_6_le` | PvsNP/Width3Capacity6.lean:206 | 已证（宽 ≤3 term 的模型集 ≤ 16，经 `definable_of_term` 桥） |
| `maxCapacity3_6_ge` | PvsNP/Width3Capacity6Witness.lean:35 | 已证（8 条宽 ≤3 clause，模型恰为 16 个全奇点；`witness_models6` 的 `decide` 表） |
| `maxCapacity3_6_eq` | PvsNP/Width3Capacity6Witness.lean:46 | 已证（**容量 = 16**，上下界打包；点计数（容量）） |
| `degenerate_n6` | PvsNP/Width3Capacity6.lean:216 | 已证（`OddSet6.card = 32`、`32/16 = 2`；计数下界恰为 2 项） |

说明：n=6 的上界不需要两级矩与 Cauchy–Schwarz，只要「每个偶点 `nb ≤ 3`」这一步：`6·|A| = ∑ nb ≤ 3·32 = 96 ⇒ |A| ≤ 16`。两个模块已入 `verify_all.sh`（清单 37→39；2026-12-04 实跑 39 passed / 0 failed，单文件 `lake env lean`）。`#print axioms` 对 `maxCapacity3_6_le`、`maxCapacity3_6_ge`、`maxCapacity3_6_eq`、`witness_models6`、`cap6_le` 五个常数均只见 `propext, Classical.choice, Quot.sound`（日志 `/tmp/pnp3/AxN6_LLL1.log`）。

### 十四·补三、MOD₃ 路线的复合次数（已机检）

| 定理 | 文件 | 状态与单位 |
|---|---|---|
| `totalDegree_bind₁_le` | PvsNP/ModThreeDegreeComp.lean:18 | 已证（代入后总次数 ≤ `∑ support 系数 · e`；MvPolynomial 结构引理） |
| `degree_comp` | PvsNP/ModThreeDegreeComp.lean:51 | 已证（`deg p ≤ d`、每个代入式 `deg ≤ e` ⇒ `deg (bind₁ f p) ≤ d·e`；**次数单位**，非规模） |
| `degree_comp_two` | PvsNP/ModThreeDegreeComp.lean:59 | 已证（二次复合二次 ⇒ 次数 ≤ 4） |

说明：这三条服务于 MOD₃ 代数化路线（F₃ 上多项式表示的门计数），不直接产出电路下界。`degree_comp_two` 同时证否了一条诱人的捷径：`band(band x y, band x y)` 的次数是 4（`(xy)²`），所以「每门都是二次多项式 ⇒ 深度 2 的电路次数 ≤ 2」不成立；门的次数按层数相乘，不能把「门二次」当成「深度二次」。

### 十四·补四、n=7 宽 3 容量定值 24（下界 Lean 机检，上界 Python 完整枚举）

| 定理 | 文件 | 状态与单位 |
|---|---|---|
| `OddSet7_card` | PvsNP/Width3Capacity7.lean:40 | 已证（`OddSet7.card = 64`；128 点中奇重量恰一半，`decide`） |
| `mem_Subcubes7` | PvsNP/Width3Capacity7.lean:71 | 已证（`S ∈ Subcubes7 ↔ S ⊆ range 7 ∧ S.card ≤ 3`；codim ≤3 子立方判据） |
| `nb_le_of_definable` | PvsNP/Width3Capacity7.lean:83 | 已证（可定义 ⇒ 每个偶点 `nb ≤ 3`；与 n 无关的结构引理） |
| `sum_nb7` | PvsNP/Width3Capacity7.lean:140 | 已证（一阶矩 `∑_{偶点} nb(A,u) = 7·|A|`；翻位双射，ℤ 版） |
| `cap7_le` | PvsNP/Width3Capacity7.lean:156 | 已证（`A ⊆ OddSet7` 且 3-CNF 可定义 ⇒ `|A| ≤ 27`；`7·|A| ≤ 3·64 = 192`，纯鸽笼） |
| `definable_of_term` | PvsNP/Width3Capacity7.lean:189 | 已证（宽 ≤3 term 的模型集 3-CNF 可定义，桥到 `cap7_le`） |
| `maxCapacity3_7_le` | PvsNP/Width3Capacity7.lean:215 | 已证（宽 ≤3 term、变量 <7、模型全奇重量 ⇒ 至多 **27** 个模型；点计数（容量）。`#print axioms` 只见 `propext, Classical.choice, Quot.sound`） |
| `degenerate_n7` | PvsNP/Width3Capacity7.lean:222 | 已证（`OddSet7.card = 64`、`192/7 = 27`；计数下界退化为 64/27 < 3 项） |
| `witness_models7` | PvsNP/Width3Capacity7Witness.lean:36 | 已证（12 条宽 3 clause 的模型集 `decide` 恰为 24 点 `{1,2,13,14,21,22,25,26,35,47,55,59,64,76,84,88,97,98,109,110,117,118,121,122}`） |
| `witness_odd7` | PvsNP/Width3Capacity7Witness.lean:42 | 已证（这 24 点全为奇重量；`decide`） |
| `maxCapacity3_7_ge` | PvsNP/Width3Capacity7Witness.lean:48 | 已证（存在宽 ≤3 term，恰 24 个模型且全奇重量 ⇒ 容量 **≥ 24**；点计数（容量）。`#print axioms` 只见 `propext, Classical.choice, Quot.sound`） |
| `maxCapacity3_7_bounds` | PvsNP/Width3Capacity7Witness.lean:60 | 已证（打包 $24 \le$ 容量 $\le 27$：上界取 `maxCapacity3_7_le`，下界取显式 witness；已被下面 $[24,26]$ 的 `maxCapacity3_7_bounds_26` 取代） |
| `sum_half0` | PvsNP/Width3Capacity7Face.lean:129 | 已证（按坐标 0 把偶点分半后的一阶矩：`Σ_{u∈EH 0 0} nb A u = 6a + b`，其中 `a = |A.filter (bit · 0 = 0)|`、`b = |A.filter (bit · 0 = 1)|`；ℤ 版，翻位双射） |
| `sum_half1` | PvsNP/Width3Capacity7Face.lean:154 | 已证（另一半：`Σ_{u∈EH 0 1} nb A u = 6b + a`；ℤ 版） |
| `cap7_le_26` | PvsNP/Width3Capacity7Face.lean:180 | 已证（`A ⊆ OddSet7` 且 3-CNF 可定义 ⇒ `|A| ≤ 26`。由 `6a+b ≤ 96`、`6b+a ≤ 96` 相减得 `a = b`，再 `7a ≤ 96` 与 `|A| = 2a`） |
| `maxCapacity3_7_le_26` | PvsNP/Width3Capacity7Face.lean:220 | 已证（宽 ≤3 term、变量 <7、模型全奇重量 ⇒ 至多 **26** 个模型；面拆分，收紧了 `maxCapacity3_7_le` 的 27。点计数（容量）；`#print axioms` 只见 `propext, Classical.choice, Quot.sound`） |
| `maxCapacity3_7_bounds_26` | PvsNP/Width3Capacity7Face.lean:229 | 已证（**打包区间** $24 \le$ 容量 $\le 26$：上界取 `maxCapacity3_7_le_26`，下界取 `maxCapacity3_7_ge`；`#print axioms` 只见 `propext, Classical.choice, Quot.sound`） |

一般公式：每个偶点 `nb ≤ 3`、偶点共 $2^{n-1}$ 个，一阶矩 $∑ nb = n|A|$ 给

$$|A| \le \left\lfloor \frac{3\cdot 2^{n-1}}{n} \right\rfloor .$$

代真值：n=4 给 $24/4 = 6$（`maxCapacity3_4_eq` 为 6，紧）；n=6 给 $96/6 = 16$（`maxCapacity3_6_eq` 为 16，紧）；n=7 给 $192/7 = 27.43$，故一般界给上界 27（`maxCapacity3_7_le`），而面拆分把它收到 26（`maxCapacity3_7_le_26`）；完整枚举再定出真值 24（`tools/n7_audit.py`，非 Lean 机检）。**n=5 时公式给 $48/5 \to 9$，而真值 8（`maxCapacity3_5_eq`），松 1**：鸽笼在 n=5 不够紧，正是 `PvsNP/Width3Capacity5Moments.lean` 的二阶矩加 Cauchy–Schwarz 才能收紧到 8 的位置。n=7 的一般界也松 1，补上的是面拆分那一步。

定值读法：下界 **24** 来自显式机检见证 `maxCapacity3_7_ge`（12 条宽 3 clause，模型集经 `decide` 验为 24 点）；上界 **24** 来自 `tools/n7_audit.py` 的完整枚举（降到 $L_3(Q_6)$：120 个尺寸向量，104 个被必要不等式直接杀掉，剩 16 个 case 穷举共 175,744,896 对，0 个 25 点解；同一引擎在 24 找到解作正向对照）。这一步**不是 Lean 机检**，也不是 SAT 旁证：枚举无求解器、无抽样、无启发式剪枝。Lean 内可引用的区间仍是 `24 ≤ cap3(7) ≤ 26`（`maxCapacity3_7_bounds_26`，上界 `maxCapacity3_7_le_26` 把鸽笼的 27 收紧 1）。旧记的「Python 分支限界：$\le 24$ 不可行」**已被 `maxCapacity3_7_ge` 证伪**（该纪录无源，不采信）。

面拆分的推导（`PvsNP/Width3Capacity7Face.lean` 文件头与 `cap7_le_26`）：按 bit 0 把 64 个偶点分成两半 `EH 0 0`、`EH 0 1`（各 32 点），记 `a`、`b` 为 `A` 在这两半里的点数（即 `A` 中 bit 0 为 0 / 为 1 的奇点数）。翻位双射给出 `Σ_{EH 0 0} nb = 6a + b`、`Σ_{EH 0 1} nb = 6b + a`；再用每个偶点 `nb ≤ 3` 与 `|EH 0 c| = 32` 得 `6a + b ≤ 96` 与 `6b + a ≤ 96`。两式相加得 `7(a+b) ≤ 192`，两式相减得 `5(a−b) ≤ 0` 且 `5(b−a) ≤ 0`，即 `a = b`；于是 `7a ≤ 96 ⇒ a ≤ 13`，而 `|A| = 2a ≤ 26`。这一步比鸽笼 `7|A| ≤ 192 ⇒ |A| ≤ 27` 强，因为它额外用上了「两半的点数相等」。

- **完整枚举（不是 Lean 机检）**：`cap3(7) = 24` 的上界由 `tools/n7_audit.py` 的完整枚举给出（$L_3(Q_6)=24$，16 个 case、175,744,896 对、0 个 25 解；主控本机复跑一致，结果落盘 `/tmp/pnp3/n7_result.json`，`upper_bound_complete = true`）。它**未在 Lean 内复现**，不能与上面的机检定理并列。早先的 SAT 旁证（k=25 UNSAT、k=24 SAT，两套独立编码 × 四个求解器）与此结论一致，但两者证据类型不同。Lean 里的机检结论只有 `24 ≤ cap3(7) ≤ 26`（`maxCapacity3_7_bounds_26`）。

### 十四·补五、n=8 宽 3 容量区间 $[36,47]$（两端已机检，2026-12-05）

| 定理 | 文件:行 | 状态与单位 |
|---|---|---|
| `EH00_card` / `EH01_card` | PvsNP/Width3Capacity8Face.lean:63、:64 | 已证（按 bit 0 把 128 个偶点分半，各 64 点；`decide`） |
| `sum_half0` | PvsNP/Width3Capacity8Face.lean:144 | 已证（$\sum_{u \in \mathrm{EH}\,0\,0} nb\,A\,u = 7a + b$；翻位双射，$a$/$b$ 为 $A$ 中 bit 0 为 0 / 1 的点数；ℤ 版） |
| `sum_half1` | PvsNP/Width3Capacity8Face.lean:169 | 已证（另一半：$\sum_{u \in \mathrm{EH}\,0\,1} nb\,A\,u = 7b + a$） |
| `cap8_le_48` | PvsNP/Width3Capacity8Face.lean:195 | 已证（`A ⊆ OddSetN 8` 且 3-CNF 可定义 ⇒ `\|A\| ≤ 48`；由 `7a+b ≤ 192`、`a+7b ≤ 192` 相加得 $8(a+b) ≤ 384$。这是计数与面拆分的方法界，不是真界） |
| `cap8_le_47` | PvsNP/Width3Capacity8Face47.lean:157 | 已证（上界：若 `\|A\| = 48` 则 A 被强制为 `S_T`，再导出 5 邻居矛盾；`face_forced`、`Sset_card`、`exists_Sset_eq` 配套；不依赖 SAT。真值只知在 [36,47]） |
| `face_system_max` | PvsNP/Width3Capacity8Face.lean:247 | 已证（$7a+b ≤ 192$、$a+7b ≤ 192$ ⇒ $a+b ≤ 48$；面拆分能给出的最强结论） |
| `face_system_sharp` | PvsNP/Width3Capacity8Face.lean:251 | 已证（存在 $a=b=24$ 同时让两式取等 ⇒ 不等式组在 48 处**紧**） |
| `face_split_no_strict` | PvsNP/Width3Capacity8Face.lean:255 | 已证（**负结果**：面拆分 + 逐点 $nb ≤ 3$ 推不出 $<48$；面拆分路线在 n=8 已证到头） |
| `witness8_models` / `A8_card` | PvsNP/Width3Capacity8Witness.lean:73、:80 | 已证（16 条宽 ≤3 clause 的模型集 `decide` 恰为 36 点） |
| `witness8_card` | PvsNP/Width3Capacity8Witness.lean:84 | 已证（`(models witness8).card = 36`；与 `A8_card` 咬合） |
| `maxCapacity3_8_ge` | PvsNP/Width3Capacity8Witness.lean:106 | 已证（存在宽 ≤3 term、16 条 clause、模型恰 36 个且全奇重量 ⇒ 容量 **≥ 36**；点计数（容量）） |

一般公式代 n=8：$3\cdot 2^{7}/8 = 384/8 = 48$，整除且无取整损失。面拆分把偶点按 bit 0 分半（各 64 点），得 $7a+b ≤ 192$、$a+7b ≤ 192$，相加仍是 $8(a+b) ≤ 384$，即 $|A| ≤ 48$；而 $(a,b) = (24,24)$ 让两式同时取等（`face_system_sharp`），所以**面拆分在 n=8 得不到任何改进**（`face_split_no_strict`），这与 n=7 时靠 $a=b$ 把 27 压到 26 的情形不同。这里得到的 48 **只是方法界**；上界 47 靠下面的结构论证。

区间读法：$36 \le \mathrm{cap}(8) \le 47$，**两端都是机检**。上界 47 来自 `cap8_le_47` 的结构论证（`Face47` 文件），48 只是计数与面拆分的方法界（`cap8_le_48`），**不再作为容量上界**。**诚实条款**：36 最初来自 SAT/局部搜索找到的构造，但 36 本身已在 Lean 里机检（`maxCapacity3_8_ge`，16 条 clause + `decide` 的 36 点模型表）；**区间内的真值未知**，[36,47] 里除两端外一个候选值都没排除。

### 十四·补六、n=9/10/11 宽 3 容量（6 个模块，2026-12-05 补入，清单 50→56）

| 定理 | 文件:行 | 状态与单位 |
|---|---|---|
| `sum_half0` / `sum_half1` | PvsNP/Width3Capacity9Face.lean:145、:170 | 已证（$\sum_{EH00} nb = 8a+b$、$\sum_{EH01} nb = 8b+a$；翻位双射，ℤ 版） |
| `cap9_le_84` | PvsNP/Width3Capacity9Face.lean:196 | 已证（$A \subseteq \mathrm{OddSetN}\,9$ 且 3-CNF 可定义 ⇒ $|A| \le 84$；面拆分：$8a+b \le 384$、$a+8b \le 384$ ⇒ $a=b$ ⇒ $9a \le 384$） |
| `face_beats_pigeonhole` / `face_system_sharp` / `face_split_no_83` / `face_system_excludes_85` | PvsNP/Width3Capacity9Face.lean:254、:261、:266、:273 | 已证（$84 < 85$；$(a,b)$ 在 84 取等；面拆分推不出 $\le 83$；$a+b=85$ 违约束） |
| `witness9_models` / `A9_card` / `witness9_odd` | PvsNP/Width3Capacity9Witness.lean:75、:78、:90 | 已证（12 条宽 3 clause 的模型集 `decide` 恰为 64 点且全奇重量） |
| `maxCapacity3_9_ge` | PvsNP/Width3Capacity9Witness.lean:117 | 已证（存在模型恰 64 个且全奇重量的宽 3 term ⇒ 容量 $\ge 64$；点计数） |
| `sum_half0` / `sum_half1` | PvsNP/Width3Capacity10Face.lean:179、:204 | 已证（$9a+b$、$9b+a$，EH 各 256 点） |
| `cap10_le_152` | PvsNP/Width3Capacity10Face.lean:230 | 已证（可定义 ⇒ $|A| \le 152$；$9a+b \le 768$、$a+9b \le 768$ ⇒ $a=b$ ⇒ $10a \le 768$） |
| `witness10_models` / `A10_card` | PvsNP/Width3Capacity10Witness.lean:82、:85 | 已证（16 条宽 3 clause 的模型集 `decide` 恰为 96 点且全奇重量） |
| `maxCapacity3_10_ge` | PvsNP/Width3Capacity10Witness.lean:123 | 已证（容量 $\ge 96$；点计数） |
| `sum_half0` / `sum_half1` | PvsNP/Width3Capacity11Face.lean:179、:204 | 已证（$10a+b$、$10b+a$，EH 各 512 点） |
| `cap11_le_278` | PvsNP/Width3Capacity11Face.lean:230 | 已证（可定义 ⇒ $|A| \le 278$；$10a+b \le 1536$、$a+10b \le 1536$ ⇒ $a=b$ ⇒ $11a \le 1536$） |
| `witness11_models` / `witness11_card` | PvsNP/Width3Capacity11Witness.lean:96、:99 | 已证（16 条宽 3 clause 的模型集 `decide` 恰为 136 点且全奇重量） |
| `maxCapacity3_11_ge` | PvsNP/Width3Capacity11Witness.lean:130 | 已证（容量 $\ge 136$；点计数） |

区间：$64 \le \mathrm{cap}(9) \le 84$、$96 \le \mathrm{cap}(10) \le 152$、$136 \le \mathrm{cap}(11) \le 278$，**两端均机检**。面拆分在每个 n 只压得动 1（鸽笼 85/153/279 → 84/152/278），理由与 n=7 同：$a=b$ 要求 $|A|$ 为偶数，鸽笼上界为奇数时恰好挤掉 1；与 n=8 不同（那里 $384$ 被 $8$ 整除，取等、压不动）。

**诚实条款**：三个 n 都只有区间、无精确值；下界（64/96/136）来自机器搜索构造 + `decide`，**只证 $\ge$，不证最优**；上界一侧由面拆分提供。Lean 里**没有**一般 n 的面拆分定理，这三个区间是三个独立机检文件。实测单文件耗时（含导入）：n=9 Face 24s / Witness 11s；n=10 Face 13s / Witness 20s（其中 1024 点 `decide` 约 10s）；n=11 Face 9s / Witness 27s（2048 点 `decide` 约 22s）。

## 十五、一般 n 的宽度 3 容量上界（已机检，`n ≥ 1`）

这一节把前面 n=4、5、6、7 各节里重复出现的鸽笼算术收成一条一般定理。文件 `PvsNP/PigeonholeN.lean`（320 行，`lake env lean` RC=0，commit `c4cb7d2`），`#print axioms` 只见 `propext, Classical.choice, Quot.sound`。

| 定理 / 定义 | 文件:行 | 状态与单位 |
|---|---|---|
| `nbN`（定义） | PvsNP/PigeonholeN.lean:159 | `nbN n A u = #{i < n : flipN u i ∈ A}`，即 `u` 在 `A` 里的 **Hamming 距离 1 邻居数**。**不是**覆盖 `u` 的子立方个数：后者是 `1 + n + C(n,2) + C(n,3)`，随 n 增长，根本没有 ≤3 之界。这一区分是整条路线成立的前提 |
| `nbN_le_three` | PvsNP/PigeonholeN.lean:165 | 已证（任意 `n`：`u < 2^n` 且 `u ∉ A` ⇒ `nbN n A u ≤ 3`。`Definable3N` 给出一条过 `u`、不碰 `A` 的 codim ≤3 子立方 `T`；任何 `flipN u i ∈ A` 必须 `i ∈ T`，否则翻第 i 位不改 `T` 上坐标，与该点不在 `A` 矛盾。故 `A`-邻居至多 `|T| ≤ 3` 个。这对所有 `n` 成立，不是 n=5/6/7 的巧合） |
| `n_mul_card_eq_sum` | PvsNP/PigeonholeN.lean:260 | 已证（`1 ≤ n`、`A ⊆ OddSetN n` ⇒ `∑_{u ∈ EvenSetN n} nbN n A u = n * A.card`。双计数恒等式，两个方向都是单射，机检） |
| `card_le_of_definableN` | PvsNP/PigeonholeN.lean:269 | 已证（`1 ≤ n`、`A ⊆ OddSetN n`、`Definable3N n A` ⇒ `n * A.card ≤ 3 * 2^(n-1)`。乘法形式，避开除法截断） |
| `card_le_div_of_definableN` | PvsNP/PigeonholeN.lean:291 | 已证（同前提 ⇒ `A.card ≤ 3 * 2^(n-1) / n`，即 `|A| ≤ ⌊3·2^(n-1)/n⌋`） |
| `bound_at_four` | PvsNP/PigeonholeN.lean:300 | 已证（`norm_num`：`3·2^3/4 = 6`） |
| `bound_at_five` | PvsNP/PigeonholeN.lean:301 | 已证（`norm_num`：`3·2^4/5 = 9`） |
| `bound_at_six` | PvsNP/PigeonholeN.lean:302 | 已证（`norm_num`：`3·2^5/6 = 16`） |
| `bound_at_seven` | PvsNP/PigeonholeN.lean:303 | 已证（`norm_num`：`3·2^6/7 = 27`） |
| `witness_n4_bound` | PvsNP/PigeonholeN.lean:311 | 已证（非空实例：n=4 的 6 点 witness 走一遍主定理，`6 ≤ ⌊3·8/4⌋ = 6`，与 `maxCapacity3_4_eq` 咬合。定理不是空真条件式） |

一般公式：对任意 `n ≥ 1`，若 `A` 是全部奇重量点的一个 3-CNF 可定义子集，则

$$|A| \le \left\lfloor \frac{3\cdot 2^{n-1}}{n} \right\rfloor .$$

证明只有两个部件：逐点界 `nbN_le_three`（偶点不在 `A`，每个偶点至多 3 个 `A`-邻居）与双计数恒等式 `n_mul_card_eq_sum`（偶侧邻居总数恰为 `n·|A|`）；再用 `#EvenSetN n = 2^(n-1)`（`evenSetN_card`，PvsNP/PigeonholeN.lean:148）夹出 `n·|A| ≤ 3·2^(n-1)`。n=4、5、6、7 各节里的 `sum_nb`、`sum_nb6`、`sum_nb7` 与各自的 `cap*_le` 都是这条一般定理在具体 `n` 的代入，不再是彼此独立的算术。

松紧对照：n=4 代入得 6，真值 6（`maxCapacity3_4_eq`）；n=6 代入得 16，真值 16（`maxCapacity3_6_eq`）；n=7 代入得 `192/7`，向下取整 27，比机检上界 `maxCapacity3_7_le_26` 的 26 松 1（面拆分补掉的那 1），比完整枚举定出的真值 24 松 3（Lean 内只知 [24,26]）；n=5 代入得 9，而真值 8（`maxCapacity3_5_eq`），**松 1**，这正是 n=5 必须补二阶矩与 Cauchy-Schwarz 才能压到 8 的原因，一般界本身在 n=5 不够紧。n=8 代入得 `384/8 = 48`，这是方法界（与 `cap8_le_48` 一致），比机检上界 47 松 1（`cap8_le_47`），真值只知在 [36,47]（下界 36 = `maxCapacity3_8_ge`），所以「公式取等」只说明鸽笼/面拆分这条路线到头了，**不等于**容量真值是 48。n=9/10/11 代入分别得 85/153/279，面拆分各自压 1 到 84/152/278（`cap9_le_84`/`cap10_le_152`/`cap11_le_278`），真值只知在 [64,84]/[96,152]/[136,278]。

**诚实条款**：这个一般界对 n=4（6）、n=6（16）与真值一致；对 n=7 给 27，比 Lean 机检上界 26 松 1，比完整枚举定出的真值 24 松 3（Lean 内只知 24 ≤ cap(7) ≤ 26），不能把 27 称作已证真值；对 n=5 松 1（公式 9，真值 8）；n=8 公式给 48，比机检上界 47 松 1，真值只知在 [36,47]，公式是否真值仍未知。它给出的是上界，不是容量精确值。

## 今天没拿到的东西

1. 一般 n 的无条件深度 3 下界（Lean 层面）：已拿到。`depth3_lower_sharp_pos` 对 DNF 形一般 n≥1 无条件（`1 ≤ n`；n=0 的反例见三·补）；
   CNF 形的一般 n 也已机检：`cnf3_lower_uncond`（PvsNP/Depth3LowerCNF.lean:39，`2 ≤ n`，任意宽 ≤2 CNF3），
   n=4 的 `cnf3_parity_lower4` 只是历史实例。
2. 深度 3 之外的一切：没有。深度 4 及以上、非宽 2 的 term、混合形状的规模下界，全部空白。
3. 屏障的正面突破：没有。`barrier_minimal_gap` 只是把 RR 机制整理成「唯一假设 PRFExists」的骨架，
   `PRFExists` 本身在 Lean 里不可能证明，也没有绕开它的正面结果。

## 诚实条款

- 本台账只登记 Lean 里机检通过的声明，文件与定理名可逐一 `grep` 到。
- T2 容量界已机检（`capacity_le_uncond`，`card_le`），不再是纸面结论，下游可直接引用。
  CNF 形一般 n 也已机检（`cnf3_lower_uncond`，见「今天没拿到的东西」第 1 条），不再列为纸面。
- n=3、n=4、n=5、n=6 的具体数只说明这些 n，不是一般结论。
- 「条件性」一律指：结论依赖一个未证假设，假设已在对应文件里具名。
- 宽度 >2 的 n=8 容量区间（$[36,47]$）**两端均已机检**：下界 36 是 Lean 定理 `maxCapacity3_8_ge`（`PvsNP/Width3Capacity8Witness.lean:106`，16 条宽 3 clause 的显式见证，`witness8_models`/`witness8_card` 的 `decide` 表），上界 47 是 Lean 定理 `cap8_le_47`（`PvsNP/Width3Capacity8Face47.lean:157`，若 `|A| = 48` 则 A 被强制为 `S_T`，再由 5 邻居矛盾排除 48）；计数与面拆分只到方法界 48（`cap8_le_48`，`face_split_no_strict` 说明这条路推不出更小界）。**36 的来历是搜索构造，但 36 已机检；区间内真值未知。** `Width3Capacity8Face.lean` 与 `Width3Capacity8Witness.lean` 已在 `verify_all.sh`；`Width3Capacity8Face47.lean` 与 `Width3Capacity8Face47Card.lean` 本轮未跑，按纯文档轮处理。
- 宽度 >2 的 n=7 容量**定值 24，但两端证据类型不同**：下界 24 是 Lean 定理 `maxCapacity3_7_ge`（`PvsNP/Width3Capacity7Witness.lean:48`，12 条宽 3 clause 的显式见证，`witness_models7` 的 `decide` 表）；上界 24 是 `tools/n7_audit.py` 的完整枚举（$L_3(Q_6)=24$，16 个 case、175,744,896 对、0 个 25 解），**非 Lean 机检**。Lean 内的区间上界仍是 `maxCapacity3_7_le_26`（`PvsNP/Width3Capacity7Face.lean:220`，面拆分：`6a+b ≤ 96`、`6b+a ≤ 96` ⇒ `a=b` ⇒ `7a ≤ 96` ⇒ `|A| = 2a ≤ 26`），打包为 `maxCapacity3_7_bounds_26`（同文件 :229），`#print axioms` 只见 `propext, Classical.choice, Quot.sound`。早先的 27（`maxCapacity3_7_le`，鸽笼 `7|A| ≤ 3·64 = 192`）仍成立但已被 26 取代。引用时必须写清：下界是 Lean 机检，上界是 Python 完整枚举。
- 宽度 >2 的 n=9/10/11 容量区间（$[64,84]$、$[96,152]$、$[136,278]$）**两端均已机检**：下界分别是 `maxCapacity3_9_ge`/`maxCapacity3_10_ge`/`maxCapacity3_11_ge`（显式 12/16/16 条宽 3 clause 的见证，模型经 `decide` 验为 64/96/136 个奇点），上界分别是 `cap9_le_84`/`cap10_le_152`/`cap11_le_278`（面拆分，各把鸽笼上限 85/153/279 压 1）。三个 n 均**只有区间、无精确值**；下界来自机器搜索构造，只证 $\ge$，不证最优。六个模块已入 `verify_all.sh`（清单 50→56）。
- **n=8 的 47 已机检**：`cap8_le_47`（`PvsNP/Width3Capacity8Face47.lean:157`）给出 $48$ 不可达，论证是「$|A|=48$ 时 A 被强制为 $S_T$」的结构矛盾，不依赖 SAT；本台账上界以 47 为准。旧记「47 未机检、仍写 48」已过时。
- **上界 24 的证据是完整枚举，不是 Lean 机检**：`tools/n7_audit.py` 把 n=7 降到 $L_3(Q_6)$ 后完整枚举（16 个 case、175,744,896 对、0 个 25 解；主控本机复跑一致），给出 `cap3(7) = 24`。它**未在 Lean 内复现**，Lean 只到 `[24,26]`。要把 25、26 彻底排除、把 24 变成机检定理，需要把该枚举形式化，或给出新的 25 不可达论证。早先的 SAT 旁证（k=25 UNSAT、k=24 SAT，两套独立编码 × 四个求解器）结论一致，但证据类型不同。n=4 的 6（`maxCapacity3_4_eq`）、n=5 的 8（`maxCapacity3_5_eq`）、n=6 的 16（`maxCapacity3_6_eq`，`PvsNP/Width3Capacity6Witness.lean:46`）则是完整等式。
- **已作废的旧说法**：`paper/WIDTH_ASSESSMENT.md` 的「Python 分支限界：$\le 24$ 不可行」无源且已被 `maxCapacity3_7_ge` 证伪，一律不再引用；n=7 的下界 24 是机检见证，不是 Python 数值。
- 诚实提示（历史串不一致）：`Width3Capacity7.lean` 的 commit `207fcf9` 消息与 `maxCapacity3_7_le` 的 docstring 写的是 `[24,27]`，那是 26 收紧之前的版本；现在台账记定值 24（下界 24 = 机检 `maxCapacity3_7_ge`，上界 24 = `tools/n7_audit.py` 完整枚举），Lean 内区间为 `[24,26]`（上界 26 = 机检 `maxCapacity3_7_le_26`），**以本台账为准**（三个 `Width3Capacity7*` 模块均已入 `verify_all.sh`，当时清单 44 条；现为 143 条）。
- 子立方体结构（`carrier_card` / `subcube_parity_half` / `odd_cover_bound` / `accOdd_eq_half_of_carrier`）是点计数引理，服务但不等于规模下界；`accOdd_card_le` 只给出 `sizeC ≥ 2`，不给出指数下界。
