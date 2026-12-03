# OPEN_GAPS.md — 「还差什么」的单一事实来源

> 生成：S2-N124 · 2026-12-02 · L10j 刷新 **2026-12-03**
> 仓库：`projects/frontier/p-vs-np-lean/` · HEAD **`ac7acac`**（初稿写于 `e764131`，勿再引用旧 HEAD）
>
> 机检方式：`~/.elan/bin/lake env lean PvsNP/OpenGaps.lean` → **EXIT=0，0 error，0 warning**；
> 名字对账：`~/.elan/bin/lake env lean PvsNP/OpenGapsRefresh.lean` → **EXIT=0，0 warning**（本文件引用的每个定理名都在那里 `#check` 过）。
> `OpenGaps.lean` 200 行、`OpenGapsRefresh.lean` 只做 `#check`；两者零 `sorry` / `admit` / 新 `axiom`；六块缺口全部只是 `def … : Prop`（**登记，不是断言**）。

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
| ①-b | `SavitchStackMachineOpen adj encode` | 把每格切片做成**真机器**（`NPSPACE ⊆ PSPACE` 的机器层） | 图论核心全机检（`reachable_iff_doubling`/`savitch_graph_space`）；非确定语法层 `NondetTM.lean:64`（`da0ed8e`）；真 δ 控制边：**back→merge（`edge_back_merge`，`4b56c8d`）**、**backOpen→readParent（`edge_backOpen_readParent13`，`fefd656`）** 已闭合；**仍缺 3 组**：`popRd→base`、`depthInc→pushRd`、`merge*→depthDec`（`SavitchRealControl.lean:38-46`） | 1.5k–2.5k 行（余 3 组边 + 装配） | 不需要，纯工程 |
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
非确定性语法层也有（`NondetTM.lean:64` 的 `structure NTM`，提交 `da0ed8e`）；「压栈/枚举中点/弹栈」真机已落地：计数器 `SavitchStack.lean:46`（`24deea8`）、显式栈 `SavitchStackTM.lean:134/159/200`（`24cfdbd`）、空间桥 `SavitchSpaceBridge.lean:67/118/130`（`ebea94b`）；控制图与真 δ 见 `SavitchControl.lean:155/176`（`9bed406`）、`SavitchRealControl.lean:271`（`c62c77e`）。现在只剩 3 组单带一步做不到的控制边（`SavitchRealControl.lean:38-46`）：`popRd→base`、`depthInc→pushRd`、`merge*→depthDec`；`back→merge*`（`SavitchBackMerge.edge_back_merge`，`4b56c8d`）与 `backOpen→readParent`（`SavitchBackOpenReadParent.edge_backOpen_readParent13`，`fefd656`）已闭合。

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

**2026-12-03 补的对账行**（全部在 `PvsNP/OpenGapsRefresh.lean` 里 `#check` 过）：

| 事实 | 位置 | 用途 |
|---|---|---|
| `structure NTM` / `NStep` / `NRun` / `NAccepts` | `PvsNP/NondetTM.lean:64/87/93/104` | 反「没有非确定机器模型」的旧话 |
| `det_as_ntm_accepts` | `PvsNP/NondetTM.lean:223` | 确定性机当 NTM 与 `TM.acceptsAt` 逐字一致 |
| `edge_back_merge` | `PvsNP/SavitchBackMerge.lean:308` | 边 back→merge*（3 真步） |
| `edge_backOpen_readParent13` | `PvsNP/SavitchBackOpenReadParent.lean:213` | 边 backOpen→readParent（2W+3 步） |
| `space_le_of_depth` | `PvsNP/SavitchSpaceCount.lean:218` | 旧口径分层空间界（常数 0） |
| `hspaceInp_of_layers` | `PvsNP/SavitchHSpaceInput.lean:254` | 修正口径 `HSpaceInp` 前缀空间界 |
| `gapHSpaceReal_false_len1000` | `PvsNP/SavitchSpaceBudgetMono.lean:109` | 旧 `GapHSpaceReal` 在 `|x|=1000` 时假 |
| `GapHSpaceReal.toInp` | `PvsNP/SavitchGapHSpaceInpReal.lean:78` | 旧 ⇒ 新（严格放宽，不是改名） |
| `secondaryStepAppendixBHeadlineCount` / `d13Headlines_length` | `PvsNP/D13Ledger.lean:39/71` | 26 条头条计数机检 |
| `large_secure_witness_false` | `PvsNP/SecureDagUnsat.lean` §5 | 26 条头条前提不可满足（真空真） |

---

## 2.6 2026-12-03 口径修正（重要，旧说法一律作废）

1. **旧 `HSpace` 口径是假命题**。具体数：`|x| = 1000` 时 `spaceBudget 1000 = 374`，
   而初始格局占 `max 1 1000 = 1000` 格，差 **1000 − 374 = 626**。所以不存在任何
   `n ≤ 1000` 的输入能满足旧 `HSpace`——`gapHSpaceReal_false_len1000` 机检了这一点
   （`¬ GapHSpaceReal x`）。
2. **`HSpaceInp` 是唯一正确的记账口径**：上界改成 `|x| + spaceBudget n`
   （`|x| = 1000` 时 = 1374），`hspaceInp_of_layers` 对它给出逐前缀空间界。
   旧 ⇒ 新由 `HSpace.toInp` / `GapHSpaceReal.toInp` 机检（是**放宽**，不是改名）。
3. **旧 `GapHSpaceReal` 是假项，不可引用**；修正项是 `GapHSpaceInpReal`。
   提及旧缺口时只能引用 `gapHSpaceReal_false_len1000` 作为「它为什么假」的证据。

> 一句话：以后所有 Savitch 空间账，**只许用 `HSpaceInp` / `GapHSpaceInpReal`**；
> 看到 `HSpace` / `GapHSpaceReal` 就当它已被机检推翻。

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
   **D13 补正**：`SECOND_STEP_STATUS.md` 附录 B 的 **26 条头条**前提在本库定义下
   **不可满足**（`secondaryStepAppendixBHeadlineCount = 26`、`d13Headlines_length`、
   `large_secure_witness_false`）→ 它们**真空真**，不能当 Razborov–Rudich 的真实例。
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
   前者有图论核心、位数账、非确定语法层（`NondetTM.lean:64`）与一批真 δ 控制边
   （`SavitchRealControl.lean`），但仍缺 3 组控制边（`popRd→base`、`depthInc→pushRd`、`merge*→depthDec`）与
   逐格局空间账的装配——**不能说 Savitch 已机检**；后者只有平凡界 `1`。

---

## 5. 2026-12-03 L11 轮：驱动入口打通后的缺口台账（机检过，不是推测）

> 全部条目都有对应 Lean 文件与 commit；`≠` 均为实测数字。

### 5.1 入口（已通）
- `realTM15p`（= realTM15 + postPush 左移）：`run (2|x|+6) (init x)` 非空 → `popRd`（左带 `reverse.tail`、头 = 栈顶、右带 `[blankA]`）；空 → `base`（6 步）。
  证据：`SavitchEntryAligned.entry_popRd` / `entry_empty_base`（commit e5a1813）；入口空间 `space = |x|+1` 精确（`SavitchSpaceEntry15.space_entry15_exact`，2c215b7）。
- 布局缺口已修：`postPush` 改 `Dir.left`，非空栈不再误判空（`SavitchPopAlignFix.popAlign_nonempty`，83b859b；差项 `44≠20`）。
- back 边已修回 Ph13：`bkShift = 100+c` 而非 Ph10 的 `76+c`，差 24（`SavitchDriverBackFix.back_fix_gap`，2a0c737）。

### 5.2 编码对齐表（`enc13` 逐相一步）
| 边 | 结论 | 证据 |
|---|---|---|
| `base → backOpen` | ✅ 逐字 | `SavitchBaseAlign.base_align`（4b70218） |
| `popRd → popMv → back → bkShift → bkJoin` 等 5 条清栈/回边 | ✅ 逐字 | `SavitchClearStackAlign`（c08bc16） |
| `backOpen → peekGo → readParent`（md 案） | ✅ 逐字 | `SavitchAscendAlign`（2b3d694） |
| `readParent → pushRd`（头 = 空白） | ❌ 差 1 格 | 真机写回 `blankA`(4)，`enc13` 要 `symOf bl`(0)；`readParent_blank_gap` |
| `pushRd → popTst` | ❌ 差一格 | L11d `layout_gap_witness`，已由 postPush 左移修补但 enc 口需同步改 `blankA :: scratch` |

### 5.3 深度语义（结构性缺口，未修）
- `test` 只有 `→ descend` 一条边，永不进 `base`/`halt`/`merge*`；且**设计侧 `stepK` 的 test 就是恒等** → 深度语义不在设计里（`SavitchTestDepthAudit`，06b4622）。
- 待查：`descend` 是否读 k（L11r 在跑）。若也不读，则「k=0 → 基例」分支需单独加相/加寄存器，机器状态数要扩。

### 5.4 死代码（已确认）
- `realTM15` 从入口出发永不再进 `eval1/eval2`（`SavitchEvalDead`，f5a9fe2）；旧 `realTM13.init` 的 3 符号求值器被 1 步 init 彻底旁路。
- 附带事实：旧 init 对 `|x|≤2` 一律 reject（空白不是 `andSG/orSG` 单位元，`SavitchInitAllLengths`，2b8e46f）。

### 5.5 口径更新
- 上一节 §4「仍缺 3 组控制边（`popRd→base`、`depthInc→pushRd`、`merge*→depthDec`）」已被 L11c 的 `diffCount = 60/540` 细化：
  实际丢的 3 条是 **test / descend / postPush**；`popRd→base` 与 `merge*→depthDec` 在 L11b/L11c 的枚举里是**存在**的（以 decide 为准再核一次）。

---

## §6 · 2026-12-03 上午刷新（拉链编码 + 规格层 + 深度分支立项）

### 6.1 §5.2 的四个 ❌ 已全部收口（拉链口径）
| 项 | 结论 | 证据 |
|---|---|---|
| `pushRd`(空白)→`postPush` | ✅ 严格等式 | `SavitchLaneAlign.five_pushRd_blank_lane`（ffa5bc4）→ 拉链版 `SavitchZipTable`（f349431） |
| `pushWr→pushRd` | ✅ 严格等式（曾差一格） | `SavitchZipper.pushWr_zip`（9d0b57c）；根因是「头格」未显式化，拉链 `Zip`(left/head/right) 修掉 |
| `postPush→popTst` | ✅ 严格等式 | `SavitchZipTable.seven_postPush_zip` |
| `readParent`(空白头)→`pushRd` | ✅ 严格等式 | `SavitchZipTable.twenty_readParent_blank_zip` |
- 根因统一说法：`List SG` 容不下空白（`blank_not_symOf`）→ 车道 `Lane = List (Option SG)`（17c14c3）→ 拉链（9d0b57c）。机器状态数不变（108）。
- 附注：`TM.move` 右移遇空右带会长新格，故「位移一格」不守恒（`pushWr_zip_total_len`）。

### 6.2 规格层（对的判据，与机器解耦）
- `SavitchSpecK1`（a4840a6）：`reach_zero`；`reach_one` 原卡面公式**假**（k=0 不认零长），已用 `decide` 钉反例；另立 `reachZ`（与 `evalDbl` 同口径）。
- `SavitchSpecK2`（89517c1）：`reachZ 2 ⇔ 路径 ≤ 4`、`reach 2 ⇔ 恰 4 步`、`Path.trans`、`path_split`。
- `SavitchSpecGeneral`（be2b363）：**`reachZ k ⇔ ∃ j ≤ 2^k, Path G u v j`，一般 k、双向真证**（规格层核心）。
- `SavitchSpecBridge`（8a8f58b）：`evalDbl ⇔ reachZ 0`（需 adapter `evalDblFin`，`rfl` 等价）+ `evalDbl ⇔ 路径 ≤ 1`。
- `SavitchSpecCost`（cb5b015）：`T(k)=1+2n·T(k-1)`，`calls ≤ (2n+1)^k`；3 值 1/7/43/259，`43 < 49`（界不紧）。
- `SavitchSpecSpace`（4cdee11）：`(k+1)·3W ≤ spaceBudget`（前提 `k+1 ≤ W n` 不可去；n=4,k=4 反例 60 > 52）。
- `SavitchGraphCode`（ca1638d）：`decode3∘encode3 = some`（**需 `Canon`**：12 位只装 4096 种，任意表 64000 种）；`codeLen n = n + n²`。

### 6.3 深度语义：从「缺」到「有候选机」
- `SavitchDepthZero`（43ec9d3）：`scanIsZero (cField w k) = true ↔ k = 0`（一般 w），帧级版 `scanIsZero_frame_iff`；状态账 108 → 116（未接 δ）。
- `SavitchDepthBranch`（98f7b33）：**`realTM16`（116 = 29×4）立起**，旧 108 状态 δ 逐字复用；新增 `depthTst`(108..111) / `depthBr`(112..115)；`delta16g` 才有 `descend→depthTst`。
- 仍未接：① `descend→depthTst` 只在 `delta16g`；② `depthBr` 的 k>0 → `pushRd` 只在 spec 层；③ `scanIsZero` 全称判据未进 δ（L12v/L12v2 正在补）。

### 6.4 上升段入口（新死点 → 已补边，带面未修）
- `SavitchLapRun`（395c1bd）：单圈 run 成立 `run (k+11)`；但 `bkJoin` 的像只有 `mergeAll/mergeAny`，`peekGo` 唯一入口 `backOpen` 唯一入口 `base` → **`bkJoin → base` 这条控制边不存在**（`bkJoin_next_ne_peek`）。
- `SavitchAscendEntry`（7cabc4a）：`realTM15q` 把 `bkJoin` 出口改 `base`，一条边差异、旧边逐字不变（`delta15q_elsewhere` / `delta15q_only_one_edge`，差异状态恰 4 个）；可达链实测 **107 → 44 → 32 → 84**。
- 带面仍差：`base` 支每步写 `symOf bl = 0` 并右移，三步后右带空、`md` 不在带上（`writeback_gap`：`0 ≠ 4`）→ L12x/L12x2 在修（回写 `md`）。

### 6.5 回归基准（改机必跑）
- `SavitchSegAudit`（b04e8aa）：三条段全挂 `realTM15`，代码 0 处挂 15p；**三条段在 15p 上逐字成立**（`*_15p`）；15 vs 15p 差 1 条相位臂（postPush stay→left），表项差 20。
- `SavitchRegression`（c7508d3）：`|x|=1/2/3` → 8/10/12 步；15 落点 `(47,1)/(46,2)/(47,3)`，15p `(23,0)/(22,1)/(23,2)`；**首分歧在第 2|x|+5 步**（状态字同、左带差 1）。

### 6.6 当前未证清单（更新）
1. `descend` 读 k 进 δ（`delta16g` → `delta16` 的迁移未做）；
2. `depthBr` 的 k>0 → `pushRd` 进 δ；
3. `scanIsZero` 全称判据接到扫描机（L12v2 在修）；
4. 上升入口带面（md 上带，L12x2 在修）；
5. 整机 run 总线：单圈 + 上升已通但**未拼成一条整机定理**；
6. 接受面：`halt` 仅 `eval2→halt` 可达，`eval1` 无入边 → 从入口永不可达（2f05872）。
