# FINAL_CLAIM.md · P vs NP 关系的机检结论（2026-12-06）

## 主结论（无条件的那一条）

**存在一个 oracle `A`，使得 `P^A ≠ NP^A`。**

与之对称的另一侧（坍缩）只在具名前提 `SliceGapFor codeOracle2` 下成立，属条件项，不计入主结论。

拆成可检验的两句：

| 句 | 定理名 | 文件 | 公理依赖 | 前提 |
|---|---|---|---|---|
| `∃ A, OracleP A ≠ OracleNP A` | `bgs_separation` | `PvsNP/Verifier.lean:75` | `propext, Classical.choice, Quot.sound` | 无（无条件） |
| `SliceGapFor codeOracle2 → ∃ B, OracleP B = OracleNP B` | `barrier_pair_of_sliceGap` | `PvsNP/BarrierWitness.lean:114` | 同上 | `SliceGapFor codeOracle2`，全前提**可满足性未证**；小规模上已机检为真且非空真（`SliceGap_small_true`，`PvsNP/SliceGapDecide.lean`），等价形式 `SliceGapFor A ↔ ∀ j q, oracleSliceLang A j q ∈ PSPACE`（`sliceGapFor_iff_slice_mem_PSPACE`） |

**这条主结论说的是 oracle 世界**：`P vs NP` 的答案依赖 oracle，一侧有分离见证（无条件），一侧有坍缩见证（条件式）。它**不是** `P ≠ NP`。

## 三条支撑

1. **PARITY 的 DNF 与 CNF 界都紧**（无条件）
   - `parity_dnf_exact : (parityDNF n).length = 2^(n-1)`，`PvsNP/ParityDnfTight.lean`
   - `parity_cnf_sharp`（同文件另给 `parityCNF_tight`），`PvsNP/ParityCnfLower.lean`，子句数最小值 `2^(n-1)`
   - 公理依赖：`propext, Classical.choice, Quot.sound`；唯一前提是 `0 < n`（平凡，非空真）。

2. **有界扇入 AC⁰ 算不出 PARITY**（无条件）
   - `acc0_no_parity_of_depth`，`PvsNP/ACC0NoParity.lean`
   - `acc0_binXor_no_parity_of_depth`，`PvsNP/ACC0BinaryXor.lean`（门集扩到二元 XOR 仍成立）
   - `binXor_no_parity_at_1025`：`F = ℚ`、深度 10、n = 1025 的封闭例
   - 公理依赖同上；前提是电路结构与正确性假设（`h2`、`WellFormed`、`ModTrivial`/`BinXorSet`、`2^d < n` 这一类），不是空前提，也不是“无条件”。

3. **Resolution 侧的机检屏障与结构机器**（无条件，但只是中间产物）
   - `php_width_ge`：`php n` 的任何反驳宽 ≥ n（`PvsNP/ResolutionWidth.lean:216`，仅公理宽度，无规模后果）
   - `struct_width_ge_k`：结构残余上的宽 ≥ k（`PvsNP/HakenStructWidth.lean`）
   - `no_single_step_contradiction`：单步限制转移要求 `n(k+1)/k < n`，在 `n ≤ 2k` 时不可能（`PvsNP/HakenTwoXBarrier.lean`；n=8、k=4 时界为 10）
   - 这些是**屏障**，不是 size 下界；不能写成 `2^Ω(n)`。

## 什么叫「不算结论」

- 空真的一律不算。`HakenConditionalSize` 已机检旧条件式 size 界的前提互相矛盾（`no_nonvacuous_witness`），那批定理是空真，已从结论表中剔除。
- 具名前提但前提可满足性未证的，只能算**条件式**，必须写明。上面第二句就是这种，所以它不是主结论，是支撑里的条件项。
- 屏障类定理量化的是**某一族证明技术**，不是 `P vs NP` 命题本身。`paper/BARRIER_php_restriction.md` 已写明边界。

## 边界声明（一句）

**这不是 `P ≠ NP`。** 本文所有机检结论中，没有一条无条件断言真实世界（无 oracle）的 `P` 与 `NP` 不等；能无条件说的是 oracle 分离见证、PARITY 的 DNF/CNF 紧界、有界扇入 AC⁰ 的 PARITY 下界、以及 Resolution 侧的宽度与屏障结构。

## 全库干净度（可引用的体检数字）

按 `paper/AXIOM_SWEEP_1206.md`（12-07 00:50 复测，清单 157 个文件）：148 个文件完全干净（只依赖 `propext / Classical.choice / Quot.sound`，4096 条常量）；9 个文件 / 62 条常量依赖 `native_decide` 的私有公理，全部集中在 `Width3Capacity7*` 家族及其继承者；`sorryAx` 与自定义 `axiom` 全库 0 条。Haken 尾界、TermCapacity、BadCountGap 等 7 个文件已退出 native 类（不同 `ax_*` 从 168 降到 27）。

仓库里原有的 `PvsNP/Main.lean` 曾用一个 `P_ne_NP := sorry` 占位记录这个开问题，2026-12-06 已删除（无任何模块 import 它），所以现在全库不含这条假声明。
