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

边界：`2^(n-1)` 在 n=0 为假，`depth2_bound_false_at_zero`（PvsNP/Boundary.lean）给出 `.or []`：深度 1、规模 0、逐点等于 PARITY₀，
故前提 `0 < n` 必要；n=1 由 `depth2_n1_sharp` 取等 `2^(1-1) = 1`。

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

## 今天没拿到的东西

1. 一般 n 的无条件深度 3 下界（Lean 层面）：已拿到。`depth3_lower_sharp_pos` 对 DNF 形一般 n≥1 无条件（`1 ≤ n`；n=0 的反例见三·补）；
   CNF 形的一般 n 仍只有对偶论证（纸面），机检只在 n=4（`cnf3_parity_lower4`）。
2. 深度 3 之外的一切：没有。深度 4 及以上、非宽 2 的 term、混合形状的规模下界，全部空白。
3. 屏障的正面突破：没有。`barrier_minimal_gap` 只是把 RR 机制整理成「唯一假设 PRFExists」的骨架，
   `PRFExists` 本身在 Lean 里不可能证明，也没有绕开它的正面结果。

## 诚实条款

- 本台账只登记 Lean 里机检通过的声明，文件与定理名可逐一 `grep` 到。
- T2 容量界已机检（`capacity_le_uncond`，`card_le`），不再是纸面结论，下游可直接引用。
  仍属纸面的只有 CNF 形一般 n 的对偶归约（见「今天没拿到的东西」第 1 条），引用时必须如此标注。
- n=3、n=4、n=6 的具体数只说明这些 n，不是一般结论。
- 「条件性」一律指：结论依赖一个未证假设，假设已在对应文件里具名。
