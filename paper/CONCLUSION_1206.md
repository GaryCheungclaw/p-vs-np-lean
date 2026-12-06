# 结论（2026-12-06）

本节收束整个仓库能机检地说的东西。

所有陈述只引仓库里已编译、零 `sorry`、零新增 `axiom` 的定理，每条后面给文件与定理名。

数字照抄源文件。

本节的唯一目标：说清楚哪些结论现在真的成立，哪些是有前提的条件式，哪些是证明技术的屏障，哪些根本不计入。

判定口径固定为四条：

- 无条件闭式命题算成立；
- 有前件且前件可满足性未证的，只算条件式；
- 量化某一族证明技术的，只算屏障；
- 前提已被机检为矛盾的，一律剔除，不计入。

## §1 主结论

本仓库能无条件交付的那一条，是 oracle 世界里的分离见证。

存在一个 oracle `A`，使得 `P^A ≠ NP^A`。

这一条是 `PvsNP.bgs_separation : ∃ B, OracleP B ≠ OracleNP B`，定义在 `PvsNP/Verifier.lean:75`。

同一命题在 `PvsNP/BGSStage.lean` 里以 `bgs_separation_stage`（第 134 行）与 `bgs_separation_unconditional`（第 146 行）两条接口重证一遍，用来绕开同名常量的 import 冲突。

它的公理依赖只有三条，`propext`、`Classical.choice`、`Quot.sound`，文件末尾 `#print axioms` 自检（`PvsNP/BGSStage.lean` §4）。

前提是空的：定理是 `∃ B, ...` 的闭式命题，没有任何 `→` 前件，因此不存在「前提可否满足」的问题，空前提天然可满足。

这一条的证明骨架是 BGS 对角化，`PvsNP/BGSStage.lean` 把三块硬骨头逐条对上：

- 可数枚举：`Enumeration.enumDecider` 与 `enumDecider_surjective`；
- 新长度存在：`PolyBound.poly_lt_two_pow_infinitely_often` 配 `OTM.unfold_depth`；
- 有限修改相容：`QueryDiag.exists_oracle_diag` 与 `diagState_frozen`。

所以这不是一条假设，是一条无条件的分离见证。

与之对称的另一半在 `PvsNP/BarrierWitness.lean`。

`barrier_pair_of_sliceGap`（第 114 行）说，若 `SliceGapFor codeOracle2` 成立，则同时有「某个 oracle 上 `P = NP`」与「某个 oracle 上 `P ≠ NP`」。

前件 `SliceGapFor codeOracle2` 的可满足性未证，所以这半条只能算条件式，不是主结论。

`SliceGapFor` 的定义分散在 `PvsNP/SavitchGapClose.lean:9`、`PvsNP/SliceGapProbe.lean:29`、`PvsNP/TqbfRoute.lean:130`，仓库没有任何一条定理给出它的实例。

## §2 三条支撑

### 支撑一：PARITY 的 DNF 与 CNF 界都紧（无条件）

DNF 侧，`parity_dnf_exact`（`PvsNP/ParityDnfTight.lean:173`）给出 `(parityDNF n).length = 2^(n-1)`。

字面量数由 `parity_size_exact`（同文件第 179 行）给出，等于 `n·2^(n-1)`。

CNF 侧，下界是 `parity_clause_lower`（`PvsNP/ParityCnfLower.lean:249`）与 `parity_size_lower`（同文件第 268 行）。

上界构造是 `parityCNF_tight`（第 374 行），紧性总结是 `parity_cnf_sharp`（第 380 行），子句数真最小值恰为 `2^(n-1)`。

公理依赖均为 `propext`、`Classical.choice`、`Quot.sound`，无前件。

### 支撑二：有界扇入 AC⁰ 算不出 PARITY（无条件）

`acc0_no_parity_of_depth`（`PvsNP/ACC0NoParity.lean:125`）在域 `F`、`(2:F) ≠ 0`、深度受限的设定下证明 PARITY 不在该类。

门集扩到二元 XOR 仍成立：`acc0_binXor_no_parity_of_depth`（`PvsNP/ACC0BinaryXor.lean:361`）。

封闭读数是 `binXor_no_parity_at_1025`（同文件第 370 行），取 `F = ℚ`、深度 10、`n = 1025`。

门槛护栏另见 `PvsNP/ACC0UnboundedGuard.lean`，无界扇入不计入该类。

公理依赖同上，无前件。

### 支撑三：Resolution 侧的机检屏障与结构机器（无条件，但只是中间产物）

宽度侧，`php_width_ge`（`PvsNP/ResolutionWidth.lean:216`）说 `php n` 的任何反驳宽至少为 `n`。

这是无条件的宽度下界，但没有规模后果。

结构侧，`struct_width_ge_k`（`PvsNP/HakenStructWidth.lean:206`）在结构残余上给出宽下界 `k`。

障碍侧，`no_single_step_contradiction`（`PvsNP/HakenTwoXBarrier.lean:188`）说明单步限制转移离 `n` 还差 2 倍，压不到。

结构不变量本身是机检的：`restrictCNF_ρS_eq_php` 与 `HakenStructureLemma_holds`（均在 `PvsNP/HakenStructureProof.lean`）。

前者给出逐字相等 `restrictCNF (ρS k) (php n) = php k`，后者给出残差仍不可满足且子句数严格变小。

这些是屏障与中间产物，不是 size 下界，绝不能写成 `2^Ω(n)`。

## §3 四条结论形状：现在能否成立

把候选结论按形状分四类，逐类判定，不混用。

| 形状 | 代表对象 | 现在能否成立 | 依据与缺口 |
|---|---|---|---|
| 分离型 | `bgs_separation` | ✅ 无条件成立 | `PvsNP/Verifier.lean:75`，空前提，公理三条 |
| 坍缩型 | `barrier_pair_of_sliceGap` | ⚠️ 仅条件式 | 前件 `SliceGapFor codeOracle2` 可满足性未证 |
| 屏障型 | `php_width_ge`、`natural_barrier_single` | ✅ 引理已机检 | 量化的是证明技术，非命题本身 |
| 条件型 | `HakenConditionalSize` 旧条件式 | ❌ 不计入 | 前提互相矛盾，已机检空真 |

### 分离型：✅

`bgs_separation` 是无条件闭式命题，无前件，公理 `propext`、`Classical.choice`、`Quot.sound`。

这是本节唯一可以对外说「无条件成立」的头条。

它的具体见证是 `stageOracle`，`stageOracle_sep`（`PvsNP/BGSStage.lean:127`）与 `testLang_not_mem_OracleP_stage`（第 106 行）给出切片不被吞掉的实例。

### 坍缩型：条件式，前提未证

`barrier_pair_of_sliceGap`（`PvsNP/BarrierWitness.lean:114`）与 `oracleP_eq_oracleNP_codeOracle2_of_sliceGap_final`（第 106 行）都以 `SliceGapFor codeOracle2` 为前件。

仓库没有任何定理构造它的实例，所以只能读成「若该具名缺口成立，则坍缩世界存在」。

相关的弱化版 `oracleNP_eq_oracleP_of_sliceInPSPACE`（`PvsNP/BarrierSingle.lean:93`）把前提收到「每个切片语言在 `P^A` 里」，前提更弱，但仍是前件，不是无条件结论。

坍缩方向必须永远带这个条件式标签。

### 屏障型：机器检验的引理已有什么

屏障类定理量化的是某一族证明技术，不是 `P vs NP` 命题。

自然证明侧，`natural_barrier_single`（`PvsNP/BarrierSingle.lean:47`）给出只吃一层的头条，`natural_barrier_both_of_single`（第 76 行）是它的直接特例。

Resolution 侧，`php_width_ge`（`PvsNP/ResolutionWidth.lean:216`）给宽度下界，`struct_width_ge_k`（`PvsNP/HakenStructWidth.lean:206`）给结构残余宽度下界，`no_single_step_contradiction`（`PvsNP/HakenTwoXBarrier.lean:188`）给单步转移的 2 倍障碍。

这些引理都已机检，但它们的作用是「这条路线走不通」，不是「命题成立」。

### 条件型：无满足性证明不得计入

旧条件式 size 界的前提已被机检互相矛盾，`no_nonvacuous_witness`（`PvsNP/HakenConditionalSize` 线）说明那批定理是空真，已从结论表剔除。

更广地说，任何「具名前提但前提可满足性未证」的定理，只能算条件式，必须在正文写明，不许挪进无条件栏。

这条纪律适用于坍缩型与任何未来的条件式。

## §4 边界声明

这不是 `P ≠ NP`。

本节所有机检结论中，没有一条无条件断言真实世界（无 oracle）的 `P` 与 `NP` 不等。

能无条件说的是 oracle 分离见证、PARITY 的 DNF/CNF 紧界、有界扇入 AC⁰ 的 PARITY 下界，以及 Resolution 侧的宽度与屏障结构。

坍缩方向仍是条件式，前提可满足性未证。

Resolution 的 PHP 指数规模下界仍未证，`PHP.HakenLowerBound` 与 `ResolutionWidth.HakenLowerBound` 仍是未证的 `def`。

把这些读成 `P ≠ NP` 是过度声明。

## §5 引用清单

本节引用的定理，按首次出现顺序列举。

- `bgs_separation`（`PvsNP/Verifier.lean:75`）
- `bgs_separation_stage`、`bgs_separation_unconditional`（`PvsNP/BGSStage.lean:134,146`）
- `barrier_pair_of_sliceGap`、`oracleP_eq_oracleNP_codeOracle2_of_sliceGap_final`（`PvsNP/BarrierWitness.lean:114,106`）
- `parity_dnf_exact`、`parity_size_exact`（`PvsNP/ParityDnfTight.lean:173,179`）
- `parity_clause_lower`、`parity_size_lower`、`parityCNF_tight`、`parity_cnf_sharp`（`PvsNP/ParityCnfLower.lean:249,268,374,380`）
- `acc0_no_parity_of_depth`（`PvsNP/ACC0NoParity.lean:125`）
- `acc0_binXor_no_parity_of_depth`、`binXor_no_parity_at_1025`（`PvsNP/ACC0BinaryXor.lean:361,370`）
- `php_width_ge`（`PvsNP/ResolutionWidth.lean:216`）
- `struct_width_ge_k`（`PvsNP/HakenStructWidth.lean:206`）
- `no_single_step_contradiction`（`PvsNP/HakenTwoXBarrier.lean:188`）
- `restrictCNF_ρS_eq_php`、`HakenStructureLemma_holds`（`PvsNP/HakenStructureProof.lean`）
- `natural_barrier_single`、`natural_barrier_both_of_single`（`PvsNP/BarrierSingle.lean:47,76`）
- `oracleNP_eq_oracleP_of_sliceInPSPACE`（`PvsNP/BarrierSingle.lean:93`）

共约二十条，全部零 `sorry`、零新增 `axiom`，公理依赖不超过 `{propext, Classical.choice, Quot.sound}`。

## §6 三条必须记住的话

第一，无条件能说的是 oracle 分离，不是 `P ≠ NP`。

第二，坍缩方向是条件式，`SliceGapFor codeOracle2` 的可满足性未证，引用时必须带前件。

第三，屏障类定理量化的是证明技术，不是命题，写成 `2^Ω(n)` 就是过度声明。

这三条写死在结论里，防止后续引用把它读歪。
