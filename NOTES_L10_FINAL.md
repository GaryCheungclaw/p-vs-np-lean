# NOTES · L10 终局收口（2026-11-29 21:0x）

## 一句话

`PvsNP/FinalAssembly.lean` 已绿（EXIT=0，零 error / 零 sorry，公理只
`propext / Classical.choice / Quot.sound`）。**链上只剩两条前提**：

| 编号 | 前提 | 状态 |
|---|---|---|
| **P1** | `PSPACE ⊆ OracleP codeOracle2` | L6；`PspaceOracle.lean` 已拆到 `PSPACEHalting` |
| **P2** | `SliceGapPoly codeOracle2`（= 逐切片多项式口径判定器）| L8 要在造的那台证书枚举机的 PT 版 |

合并形状：`def FinalObligations := P1 ∧ P2'`，`collapse_of_finalObligations : FinalObligations → ∃ A, P^A = NP^A`。

## 两条定理各自的「前提个数」

| 定理 | 前提数 | 前提 |
|---|---|---|
| `sliceGapStrictForO_codeOracle2_of_certSearch` | **1** | `∀ j q, CertSearchable codeOracle2 j q` |
| `sliceGapPoly_slice_mem` | **1** | `SliceGapPoly A` |
| `collapse_of_sliceP` | **2** | 切片全在 `P^A`；`PSPACE ⊆ P^A` |
| `collapse_of_sliceO` | **2** | `SliceGapPoly A`；`PSPACE ⊆ P^A` |
| `collapse_of_sliceO_codeOracle2` | **2** | 同上，`A = codeOracle2` |
| `collapse_of_certSearch` | **2** | `∀ j q, CertSearchablePT codeOracle2 j q`；`PSPACE ⊆ P^A` |
| `collapse_of_finalObligations` | **2**（一个 `∧`）| `FinalObligations` |

## 跟交接卡差的那一格（必须知道）

卡上要求：`SliceGapStrictForO` + `PSPACE ⊆ P^A` ⇒ 坍缩（BREAKPOINT 口径第四条同）。
**这条单独不成立，不是漏写**：

1. `SliceGapStrictForO`（`OracleInline.lean:138`）的时间预算是
   `configCount k m (|x|^d+d)`，在 `|x|^d+d` 上**指数**
   （`OSliceGlue.not_oconfigCount_poly`，`OSliceGlue.lean:36`，已证）。
2. `∈ OracleP A` 要的是**多项式**时间。
3. 所以本文件把切片前提写成 `SliceGapPoly` = **`SliceGapStrictForO` ⊕ 时间界 `hTime`**
   （定义在 `FinalAssembly.lean` §2，逐字就是
   `OSliceGlue.bgs_collapse_of_pspace_and_sliceO_of_time` 的 `hW` 起了个名字）。
   删掉 `hTime` 那一条，剩下的字面就是 `SliceGapStrictForO` 的形状。
4. 同一条事实在 `CertSearch.lean` §4/§5 已写死：PT 版证书搜索
   （`CertSearchablePT`）与整个 BGS 坍缩**等硬**，不能当顺手引理证掉。

⇒ 对外可说的最强陈述 = 「P1 ∧ P2 ⇒ 坍缩」，其中 P2 要么写成
`SliceGapPoly codeOracle2`，要么写成 `∀ j q, CertSearchablePT codeOracle2 j q`。
裸 `SliceGapStrictForO` / 裸 `CertSearchable` **只能到空间侧**（§1），不能当 P2。

## 复现

```
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/FinalAssembly.lean
# EXIT=0，尾部 #print axioms 三行均为 propext / Classical.choice / Quot.sound
```

依赖（都是已提交、已编译的）：`OSliceGlue`（`bgs_collapse_of_pspace_and_sliceO`、
`..._of_time`、`slice_mem_oracleP_of_witness`）、`CodeOracleRoute`（`codeOracle2`）、
`CertSearch`（`CertSearchable` / `CertSearchablePT` / `oracleP_of_certSearchPT` /
`codeOracle2_sliceGap_of_certSearch`）。**没有** import `HaltWitness` / `CertEnum`
（在跑的文件）。

## 未做 / 边界

- 未跑 `lake build` / `tools/gate.sh`（按卡）。
- 未改任何已存在 `.lean`。
- `CertSearch.olean` 不在 build 目录时需先 `lake env lean PvsNP/CertSearch.lean`
  生成一次（本次已做，EXIT=0，11s）。
