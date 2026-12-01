# RELATIVIZATION.md —— 相对化屏障：到哪了、差什么、为什么停在这

> 更新：2026-12-01 16:30 ｜ 全部内容可机检（`lake env lean` 零 error、零 `sorry`、零新公理）

## 一句话

BGS 两条**一条已证、一条卡在一台机器上**，而那一台机器今天被机检证明**不能靠"嵌入子机器"抄近路**。

## 二、两条方向

| 方向 | 状态 | 定理 |
|---|---|---|
| `∃ B, P^B ≠ NP^B` | ✅ **已证** | `PvsNP.bgs_separation`（`Verifier.lean:75`，走 `exists_oracle_diag` + `enumTree`）|
| `∃ A, P^A = NP^A` | ⬜ **只剩一格** | 需 `SliceGapFor codeOracle2`；`exists_collapse_of_sliceGap`（`RelativizationBarrier.lean:182`）已机检"一格就够" |

## 三、那一格到底是什么

```lean
def SliceGapFor (A : List Bool → Bool) : Prop :=
  ∀ (j : ℕ) (q : ℕ[X]), ∃ s : SpaceDecider,
    ∀ x : List Bool, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true
                      ↔ x ∈ oracleSliceLang A j q
```

对每个 `(j, q)` 造一台**不带 oracle 的**判定机，空间 `|x|^d + d`。

## 四、今天把这一格拆开了（四件零件 + 一门不行的近路）

| 零件 | 文件 | 状态 |
|---|---|---|
| 空间账 `certPeak ≤ n^D + D` | `SliceGapCert.lean` | ✅ 机检（`certPeak_le_pow`，`q`、`K` 全称）|
| 加法版峰值（`max` 被证伪后的替代） | `PhaseSpaceFix.lean` | ✅ 机检（`enumPeakAdd = certPeak + 1`，`D` 只加一）|
| 求值机 + 枚举机 | `CertEnumTM.lean` | ✅ 机检（显式步数/空间界）|
| 内联应答机 `certVerify` | `CertVerifyTM.lean` | ✅ 机检（精确 `↔` 规格）|
| 语义桥 `acceptsInSpace ↔ run` | `AcceptBridge.lean` | ✅ 机检 |
| 解码砖（从带子读编码） | `TapeDecoder.lean` | ✅ 机检（`unaryScanTM` 固定 3 状态 4 符号）|
| **组合器** | `CertSearchAssemble.lean` | ❌ **写不出来，且已证** |

## 五、为什么组合器写不出来（这是今天的硬结论）

```lean
theorem no_clean_tape_for_verify :
    Wires (certEnumTM m) M' → Wires V M' →
    M'.run K₀ (M'.init x) = certEnumFinal 的像 → K₀ ≤ t₀ →
    M'.run t₀ (M'.init x) = (V.init W) 的像 → |W| = m → False
```

- `TM` 结构只有 `start/accept/reject/blank/inp/δ`，**没有"调用子机器"字段**
- 唯一可证的子机器形态是忠实嵌入 `Wires`，但它的含义是"**整条带子都是子机器的像**"
- 于是验证相起步就 `space = |W| = m`，而枚举相收尾已占 `m+2` 格，`space` 沿时间单调不降 ⇒ 矛盾

配套：`wires_delta_agree` 证明两相**不能共用控制**（撞在同一个 `(态,符号)` 像上，`δ` 必须逐字一致）。

## 六、两条路

| 路 | 代价 | 判断 |
|---|---|---|
| 写解释器（code 在带子上，`δ` 是固定通用表） | 1500–3000 行；`S2-N80` 实测：解码这半**偏悲观**（288 行收口，仓库现有件够多），模拟这半**若要求精确步数账一定超 3000** | 暂不做 |
| **留作具名条件** | 0 行 | ✅ **当前选择** |

**当前口径**：`SliceGapFor codeOracle2` 与 `UpspaceSliceGap` 同级，作为**具名条件**写在定理前提里。
一经有人补上解释器，`exists_collapse_of_sliceGap` 直接把它接成 `∃ A, P^A = NP^A`。

## 七、今天被审计打掉的（记账，别再吹）

| 说法 | 实况 |
|---|---|
| "`enumPeak` 的 `max` 撑起整条链" | `enumPeak`（max 版）**全库无消费者**，是孤儿定理；`growTM` 反例只推翻一种误用 |
| "`certVerify_cost` 能接进 `certPeak` 的 `(u+1)` 槽" | ❌ 那一项是 `(S+1) + k(S+1)(m+1)^S`，**关于 `S` 指数**，远大于 `u+1` |
| "`enumPeakAdd = certPeak + 1` 是成果" | 定义换写法的算术，`ring` 级，**零数学内容** |
| "`machineStatement` 的非真空分离" | `Asked` 项有通用包装，任意 `¬Sharp` 例子都能免费拼出 |
| "`natural_barrier_both` 合并两条无穷" | `∀N` 只用 `N=1`、`∀f` 只用给定 `F`；真正的头条是 `natural_barrier_single`（单层）|

## 八、没接线的（下一步的活）

`AcceptBridge.lean` / `CertVerifyTM.lean` / `CertEnumTM.lean` 等**全库无 import**，是孤儿模块。
要么接进 `Regression` 的护栏，要么在文档里明确标"零件未接线"。
