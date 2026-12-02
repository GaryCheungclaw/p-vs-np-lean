# OPEN_GAPS.md — 「还差什么」的单一事实来源

> 生成：S2-N124 · 2026-12-02
> 仓库：`projects/frontier/p-vs-np-lean/` · HEAD `c62c77e`（初稿写于 `e764131`，已过时，勿再引用旧 HEAD）
> （交接卡写的是 `4686c61`；实际 HEAD 已到 N116 的 `e764131`，本文件按实际 HEAD 写。）
>
> 机检方式：`~/.elan/bin/lake env lean PvsNP/OpenGaps.lean` → **EXIT=0，0 error，0 warning**。
> 该文件 200 行，零 `sorry` / `admit` / 新 `axiom`；六块缺口全部只是 `def … : Prop`（**登记，不是断言**）。

---

## 0. 读之前先记住一句话

**`def Gap : Prop` ≠ `theorem gap : Gap`。**
`OpenGaps.lean` 里的六块缺口，一个都没有被证；本文件说「到哪一步」，指的是**缺口两侧**已经机检的零件，
不是缺口本身。任何把 `def` 当成定理引用的说法都是假的。

---

## 1. 缺口总表

| # | 缺口（代码里的名字） | 挡住什么（对外结论） | 现在到哪一步（已机检） | 估计工作量 | 需要新数学？ |
|---|---|---|---|---|---|
| ① | `SliceGapOpen` = `SliceGapFor codeOracle2` | `∃A, P^A = NP^A` 的**无条件化** | 已证 `SliceGapOpen ⇒ 坍缩`（`exists_collapse_of_sliceGap`）；`PSPACE ⊆ P^{codeOracle2}` 无条件；`SliceGapFor` 逐字 = 每格切片语言 ∈ PSPACE（`SliceGapProbe` §1 双向） | 取决于①-b/①-c 的机器化 | 不需要（Savitch 1970 已知） |
| ①-b | `SavitchStackMachineOpen adj encode` | 把每格切片做成**真机器**（`NPSPACE ⊆ PSPACE` 的机器层） | 图论核心全机检：`reachable_iff_doubling`、`reachable_iff_doubling_log`、`doublingSpace_bound`、`stack_bits_le`、`savitch_graph_space` | 1.5k–2.5k 行 | 不需要，纯工程 |
| ①-c | `SavitchSpaceAccountingOpen spaceOf frameOf n` | Savitch「空间」那一半：`log²` 的**逐格局**落账 | 有 `Cfg.space` / `Cfg.content`（`SpaceAccount.lean`）与参数化三步账（`TM.acceptsInSpace_of_run`、`space_account_poly/pspace`） | 300–800 行 | 不需要 |
| ③-1 | `AlgOracleEvaluatorOpen p nbits m f` | `algOracleBit ∈ PSPACE`（代数化缺口 ① 的机器层） | 数学心脏全机检：`foldSum_eq_cubeSum`、`foldSum_eq_eval`、`algOracleBit_eq_foldSum`、`enumSpace_poly_in_m`；时间账 `foldTerms = 2^m` 分开写 | 2.6k–3.8k 行 | 不需要，工作量大 |
| ③-2 | `AlgQueryLowerBoundOpen g` | `¬ Algebrizing (P ≠ NP)` 里 AW 下界的实质（`2^m` 级 / `Ω(m)` 位） | 只有路径级必要性 + **平凡界** `1 ≤ 查询数 ≤ t`（`diff_queries_between_one_and_t`）；点级措辞已被反例否掉（`zero_nbits_misses_difference_at_point`） | 数千行 + 代数几何 | **需要** |
| ③-3 | `AlgCollapseWorldOpen` | `¬ Algebrizing sepStatement` 的**无条件化**（真正的 AW 屏障） | 条件式主定理机检（`algebrization_barrier_of_alg_collapse_world`）及其逆否（`no_alg_collapse_of_algebrizing`）；软版 `Algebrizing` 偏弱已登记 | 未知 | **需要**（或定义要重做） |

「五条缺口」= ①（含 ①-b/①-c 三块）+ ③-1 + ③-2 + ③-3；也就是 `OpenGaps.lean` 里的六个 `def`。

---

## 2. 每条缺口的一句话判词

**① SliceGap**：它不是不透明的一格，而是「那一族切片语言都在 PSPACE 里」；
所以缺的其实是 Savitch，不是 BGS。填上它，坍缩是现成的（一条转发定理）。

**①-b Savitch 栈机器**：心脏（`log²` 位、二分可达、栈位数）已经在 Lean 里；
非确定性语法层也有（`NondetTM.lean:64` 的 `structure NTM`，提交 `da0ed8e`）；「压栈/枚举中点/弹栈」真机已落地：计数器 `SavitchStack.lean:46`（`24deea8`）、显式栈 `SavitchStackTM.lean:134/159/200`（`24cfdbd`）、空间桥 `SavitchSpaceBridge.lean:67/118/130`（`ebea94b`）；控制图与真 δ 见 `SavitchControl.lean:155/176`（`9bed406`）、`SavitchRealControl.lean:271`（`c62c77e`）。现在只差 5 条单带一步做不到的控制边（`SavitchRealControl.lean:29-46`）。

**①-c 空间账**：位数账有了；「位 → 带格」的桥已补（`SavitchSpaceBridge.lean:67 spaceOfStack`、`:73 spaceOfStack_eq`、`:130 savitch_space_bound`，`ebea94b`）；`OpenGaps.lean:69` 的 `def` 仍未改，但两侧已有逐字对齐定理。

**③-1 求值机**：`foldSum` 是什么、空间 `O(m)`、时间 `2^m`，全部机检；
缺的是把它实现成 `SpaceDecider` 并与 `algOracleBit` 逐位对齐。纯工程，但是最大的一块工程。

**③-2 查询下界**：现在只有「差异必被问到」和 `1 ≤ q ≤ t`；
这是**平凡界**，`trivial_bound_does_not_close_query_gap` 机检证明 `g ≡ 1` 关不掉这个洞。

**③-3 代数坍缩世界**：条件式屏障是干净的（一个代数世界坍缩 ⇒ 不可代数化证明）；
但「存在这样一个世界」在本库零结果，而且软版 `Algebrizing` 连 `fun _ => False` 都收
（`algebrizing_not_impl_relativizing_trivially`），前提的形状本身还没定稿。

---

## 2.5 证据索引（file:line，全部机检过）

| 事实 | 位置 | 用途 |
|---|---|---|
| `SliceGapFor` 定义 | `PvsNP/TqbfRoute.lean:130` | 缺口①的正身 |
| `exists_collapse_of_sliceGap` | `PvsNP/RelativizationBarrier.lean:182` | ① ⇒ 坍缩 |
| `not_sliceGapFor_codeOracle2_of_no_collapse` | `PvsNP/RelativizationBarrier.lean:188` | 逆否形状 |
| `bgs_separation` | `PvsNP/Verifier.lean:75` | `∃B, P^B ≠ NP^B` 无条件 |
| `reachable_iff_doubling` | `PvsNP/SavitchCore.lean:237` | Savitch 核心（无顶点界） |
| `reachable_iff_doubling_log` | `PvsNP/SavitchCore.lean:314` | `log₂ n + 1` 层版本 |
| `doublingSpace_bound` | `PvsNP/SavitchCore.lean:350` | `O(k log n)` |
| `doublingSpace_log_sq` | `PvsNP/SavitchCore.lean:359` | `k = log₂ n + 1` 时的 `log²` |
| `stack_bits_le` | `PvsNP/SavitchCore.lean:369` | 栈位数 ≤ 预算 |
| `savitch_graph_space` | `PvsNP/SavitchCore.lean:376` | 图论形式的 Savitch |
| `foldSum_eq_eval` | `PvsNP/AlgOracleSpace.lean:219` | 折叠 = 低次扩展求值 |
| `algOracleBit_eq_foldSum` | `PvsNP/AlgOracleSpace.lean:234` | oracle 第 `j` 位 = 折叠值 |
| `enumSpace_poly_in_m` | `PvsNP/AlgOracleSpace.lean:290` | 空间 `O(m)` |
| `one_le_distinct_queries_of_differs` | `PvsNP/AlgQueryLower.lean:321` | 平凡下界 `≥ 1` |
| `diff_queries_between_one_and_t` | `PvsNP/AlgQueryLower.lean:336` | 夹逼 `1 ≤ q ≤ t` |
| `zero_nbits_misses_difference_at_point` | `PvsNP/AlgQueryLower.lean:384` | 点级措辞的反例 |
| `algebrization_barrier_of_one_alg_world` | `PvsNP/AlgBarrierConditional.lean:132` | 单世界条件式 |
| `algebrization_barrier_of_alg_collapse_world` | `PvsNP/AlgBarrierConditional.lean:160` | ∃ 世界条件式 |
| `no_alg_collapse_of_algebrizing` | `PvsNP/AlgBarrierConditional.lean:182` | 逆否 |
| `natural_barrier_dag_minimal` | `PvsNP/NaturalMinimal.lean:141` | 自然证明最小版 |
| `algebrizing_not_impl_relativizing_trivially` | `PvsNP/AlgWorldSeparation.lean:192` | 软版定义偏弱 |

这张表就是「对外引用时该指哪里」的答案；表里没有的名字，不要凭记忆写。

---

## 3. 维护约定

* 任何一条缺口被真正关闭时：**不要**改这里的名字，先把对应 `def` 换成 `theorem`（或新增定理），
  再回来更新「现在到哪一步」这一列，最后才动「能说/不能说」两节。
* 新增缺口：在 `OpenGaps.lean` §1 加一个 `def`，注释里必须写「挡住哪条对外结论」，
  并同步本表。
* 引用库里定理名之前先 `grep`；本文件里所有名字都在 `OpenGaps.lean` 的 `#check` 段里过了一遍。

---

## 4. 明早能对外说的 / 不能说的

### 能说的（三条，均与代码一致）

1. **相对化**：`∃B, P^B ≠ NP^B` 在 Lean 4 里**无条件**机检通过（`bgs_separation`）；
   坍缩方向只剩一格 `SliceGapFor codeOracle2`，并且已机检「补上这一格 ⇒ `∃A, P^A = NP^A`」。
2. **自然证明**：有一层数据 + 一层安全 ⇒ `False` 的最小版机检（`PvsNP.NaturalMinimal.natural_barrier_dag_minimal`）；
   前提是显式的两条，**不是**无条件屏障——这一点必须一起说。
3. **代数化**：条件式定理机检——某个代数世界坍缩 ⇒ `¬ Algebrizing sepStatement`
   （`algebrization_barrier_of_alg_collapse_world`）；查询侧机检了「输出不同 ⇒ 必问到差异点」
   与平凡界 `1 ≤ 不同查询数 ≤ t`。

### 不能说的（三条，硬红线）

1. **不能说「证明了 P ≠ NP」或任何无条件分离。**
   库里没有；`OpenGaps.lean` 六块缺口全部只是 `def`，一个都没证。
2. **不能说「得到了 AW 代数化屏障」。**
   只有条件式；前提 `AlgCollapseWorldOpen`（存在代数坍缩世界）在本库**没有任何存在性结果**，
   且软版 `Algebrizing` 偏弱，屏障的前提形状本身还在讨论中。
3. **不能说「Savitch 已机检」/「NP^PSPACE ⊆ PSPACE 已证」，也不能说「查询下界是 2^m 级」。**
   前者只有图论核心与位数账，没有非确定语法层、递归栈机器、逐格局空间账；
   后者只有平凡界 `1`。
