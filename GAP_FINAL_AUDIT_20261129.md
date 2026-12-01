# GAP_FINAL_AUDIT_20261129 · L12 前提终检（只读，不改代码）

**一句话**：装配链实际只需 **1 条**前提（切片 ∈ `P^A`），而这条**与结论等价**；
`hPS`（`PSPACE ⊆ P^A`）在证明体里**一次都没被引用**（形参名就是 `_hPS`）。
所以「只剩 2 条前提」是**账面 2、实际 1**，且那 1 条不是中间站。

## 0. 三条照抄代码的事实

1. `OSliceGlue.bgs_collapse_of_pspace_and_sliceO` 首参写作 `(_hPS : PSPACE ⊆ OracleP A)`，
   证明体只引 `hSliceP` 与 `OracleP.exists_enum`。
2. `Relativization.lean:141`：`OracleNP A = OracleP A ∪ OracleNPSlice A`；
   `OracleNPSlice` 的元素正是 `{x | ∃y, |y| = q(|x|) ∧ y ∈ W}`，`W ∈ P^A`。
3. 故每片 `oracleSliceLang A j q ∈ OracleNP A`，于是
   **`(∀ j q, oracleSliceLang A j q ∈ OracleP A)` ⟺ `OracleP A = OracleNP A`**
   （正向 = `bgs_collapse…`；反向 = 片 ⊆ `NP^A` = `P^A`）。

## 1. 前提表

| # | 前提 | 现在由谁提供 | 需要多少行 | 有人在造 | 风险 | 比需要更强？ |
|---|---|---|---|---|---|---|
| 1 | `hPS : PSPACE ⊆ OracleP codeOracle2`（P1） | `CodeOracleStrict.DSPACEStrict_subset_…` 已绿；`PSPACE ⊆ DSPACEStrict` 未证 | clocked 解释器 ≈2–5k；打印机路线 ≈1–2k | `ExactPrinter.lean`（接口层绿、机器未造）；`OracleInPSPACE.lean` **不存在** | 中（工程大） | **是，且证明里未使用** |
| 2 | `PSPACEHalting` | `PspaceOracle §4`（⟺ `PSPACE ⊆ DSPACEStrict`） | 一台全停机判定机 | 否 | 中高 | 是（被 1 绕开） |
| 3 | `ExactQueryPrinter s`（P1 另一路） | `PspaceOracle §5` + `ExactPrinter.exactQueryPrinterAt_of_prints` 已绿 | `PrintsExactQueryAt` 机器 ≈1–2k | 是，`ExactPrinter.lean` | 中 | 是（P1 可删） |
| 4 | **`hSliceP`：∀j q, 片 ∈ `P^A`**（唯一真前提） | 无（只有等价改写） | 无上限（= 整题） | 无 | **极高** | 否，但**等价于结论** |
| 5 | `SliceGapPoly`（=`SliceGapStrictForO`⊕`hTime`） | `FinalAssembly §2` | — | 否，且**不该造** | **已死** | `hTime` 荒谬地强（见 §3.1） |
| 6 | `hTime : configCount k m (n^d+d) ≤ p(n)` | 无人能提供 | — | 否 | **已证否** | 是：不可满足 |
| 7 | `CertSearchable`（空间侧档） | `CertEnum.lean`（`certEnum_halts_space` 等已绿） | 余：字母表编码桥 + 输入打印机 + §4 | 是，造中 | 低，但**对本链零贡献**（只喂 §1 死路） | 否 |
| 8 | `CertSearchablePT` | 无 | = 整题 | 否 | 极高（循环，见 §3.3） | 否，但即结论 |
| 9 | `hSpace`：每步带长 ≤ `|x|^d+d` | 见证机实际满足；`SliceGapStrictForO` **未含** | 随机器 | `CertSearch`/`CertEnum` | 低 | 否（真需要） |
| 10 | `hHalt`：`configCount` 内停机（判负侧也要） | `SliceGapStrictForO` **未含**；空间界推不出 | 随机器 | `certEnum_halts_space` | 低 | 否（真需要） |
| 11 | `OracleP codeOracle2 ⊆ PSPACE`（替代路才要） | 无 | 查表机在 PSPACE ≈1–3k | **未开始，文件不存在** | 中 | 否 |

## 2. 可删掉的前提（1 条，连坐 5 处签名）

1. `hPS` —— `_hPS` 带下划线、证明体零引用（L4 的 `hPS` 白挂事故**重演了一次**）。
2. 连坐：`FinalObligations` 第一分量、`collapse_of_sliceP`、`collapse_of_sliceO`、
   `collapse_of_certSearch`、`codeOracle_collapse_of_strict` 的 `hStrict`。
3. 后果：`PspaceOracle` 全档 + 「裸 `CertSearchable` 只到空间侧」那一节，
   对本装配**贡献 0 行**；它们只在替代路（`NP^A ⊆ PSPACE ⊆ P^A`）里有用。

## 3. 可能是假的（一条已经是假的）

1. `hTime` **已假**（`not_oconfigCount_poly`：`k,m,d ≥ 1 ⇒ ¬∃p, configCount k m (n^d+d) ≤ p(n)`）
   ⇒ `SliceGapPoly` 不可满足 ⇒ `collapse_of_sliceO` **空真**。这条别再造。
2. 「`SliceGapStrictForO` 再补一格就到 `P^A`」：差的那格就是 1，已证否，不是漏写。
3. `CertSearchablePT` ⇒ 目标（`oracleP_of_certSearchPT`）：并行于 4，**循环**。
4. 4 若为假（`codeOracle2` 某片不在 `P^A`）⇒ 结论假、整路作废 —— 这是唯一真缺口。

## 4. 最短闭合链（4 步，未开始 1 步）

1. `OracleNP A = OracleP A ∪ OracleNPSlice A`（定义，`Relativization:141`）— **已绿**
2. 每片 ∈ `OracleNPSlice A`（`exists_enum` + 见证机）— **已绿**
3. `∀ j q, oracleSliceLang codeOracle2 j q ∈ OracleP codeOracle2` — **未开始**（= 结论）
4. 2 + 3 ⇒ `OracleP codeOracle2 = OracleNP codeOracle2` ⇒ `∃A, P^A = NP^A` — **已绿**

替代路（若不走 4，需 3′）：`OracleP codeOracle2 ⊆ PSPACE`（未开始）+ `PSPACE ⊆ P^A`（1/3，未完成）
+ 片 ∈ `PSPACE`（= `CertSearchable`，造中）——四段全未完成，比 4 长。
