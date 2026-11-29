/-
# L10 · 终局收口（纯装配）：两条前提 ⇒ `∃ A, OracleP A = OracleNP A`

## FINAL_STATUS（对外可说的最强陈述，2026-11-29）

整条链现在**只剩两条前提**，其余全绿。本文件零新数学、零新机器，只做装配：

* **P1 · 空间侧**：`PSPACE ⊆ OracleP codeOracle2`
  —— L6 的活；`PspaceOracle.lean` 已把它拆到 `PSPACEHalting` / clocked 机那一步。
* **P2 · 切片侧**：`SliceGapPoly codeOracle2`
  —— 每个切片 `(j,q)` 有一台 oracle 判定器：空间 `|x|^d+d`、
  **时间 `configCount` 且被多项式 `p` 压住**、到点真停机、接受 ⟺ 属于切片。

`collapse_of_finalObligations` 就是这两条的**合并形状**（一个 `∧`，一眼数得出 2）。

### ⚠️ 卡上那条语句为什么必须多写一格（别被名字骗）

卡上写「`SliceGapStrictForO` + `PSPACE ⊆ P^A` ⇒ 坍缩」。**这条单独不成立**：

* `SliceGapStrictForO`（`OracleInline.lean:138`）只给「空间 `|x|^d+d`、
  时间给到 `configCount`」的见证；`configCount k m (n^d+d)` 在 `n^d+d` 上是
  **指数**（`OSliceGlue.not_oconfigCount_poly`）。
* 而 `∈ OracleP A` 要的是**多项式**时间（`Relativization.lean:115`）。

差额恰好一格：本文件的 `SliceGapPoly` = `SliceGapStrictForO` **⊕ 时间界 `hTime`**。
把 `SliceGapPoly` 的时间界那一条删掉，剩下的就是 `SliceGapStrictForO` 的形状。
所以「裸 `SliceGapStrictForO` ⇒ 坍缩」缺的正是 `not_oconfigCount_poly` 证否的那一条，
不是漏写：见 `CertSearch.lean` §4/§5（`CertSearchablePT` 与整个 BGS 等硬）。

推论（也是本文件的结论）：`SliceGapStrictForO` / 裸 `CertSearchable` 只能把链送到
**空间侧**（§1），接不上坍缩；能接上坍缩的最小切片口径是 `SliceGapPoly`
（或等价的 `CertSearchablePT`，§5）。

零 sorry / 零 admit。公理只 `propext / Quot.sound / Classical.choice`。
-/
import PvsNP.OSliceGlue
import PvsNP.CodeOracleRoute
import PvsNP.CertSearch

set_option synthInstance.maxSize 4000

namespace PvsNP

open Polynomial

/-! ## 1. 空间侧：裸 `CertSearchable` 全档只到 `SliceGapStrictForO`

这一条是链上「已到手的那一半」：证书搜索机的**规格**一旦有实例，
`(j,q)` 就有空间 `|x|^d+d` 的判定器（时间仍是 `configCount` 指数档）。
它**不**直接给 `∈ OracleP`，见文件头。 -/
theorem sliceGapStrictForO_codeOracle2_of_certSearch
    (h : ∀ (j : ℕ) (q : ℕ[X]), CertSearchable codeOracle2 j q) :
    SliceGapStrictForO codeOracle2 :=
  codeOracle2_sliceGap_of_certSearch h

/-! ## 2. P2 的定义：`SliceGapPoly` = `SliceGapStrictForO` ⊕ 多项式时间界

逐字对应 `OSliceGlue.bgs_collapse_of_pspace_and_sliceO_of_time` 的 `hW` 形状，
只把那个匿名 `∧∧∧∧` 起个名字，让「前提个数」在定理语句里看得见。 -/
def SliceGapPoly (A : List Bool → Bool) : Prop :=
  ∀ (j : ℕ) (q : ℕ[X]), ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (d : ℕ) (p : ℕ[X]),
    (∀ n : ℕ, configCount k m (n ^ d + d) ≤ p.eval n) ∧
    (∀ x : List Bool, OAcceptsInSpace M A x (x.length ^ d + d)
      (configCount k m (x.length ^ d + d)) ↔ x ∈ oracleSliceLang A j q) ∧
    (∀ x : List Bool, ∀ t ≤ configCount k m (x.length ^ d + d),
      (M.orun A t (M.oinit x)).cfg.space ≤ x.length ^ d + d) ∧
    (∀ x : List Bool,
      M.toTM.halted (M.orun A (configCount k m (x.length ^ d + d)) (M.oinit x)).cfg)

/-- **P2 ⇒ 逐切片 `∈ P^A`**（无条件，直接用 `OSliceGlue.slice_mem_oracleP_of_witness`）。 -/
theorem sliceGapPoly_slice_mem (A : List Bool → Bool) (h : SliceGapPoly A) :
    ∀ (j : ℕ) (q : ℕ[X]), oracleSliceLang A j q ∈ OracleP A := by
  intro j q
  obtain ⟨k, m, M, d, p, hT, hA, hS, hH⟩ := h j q
  exact slice_mem_oracleP_of_witness A j q M d p hT hA hS hH

/-! ## 3. 两条前提的合并形状（FINAL_STATUS 的可证形式） -/

/-- 链上**剩余的**全部内容：两条 `Prop`，一个 `∧`。 -/
def FinalObligations : Prop :=
  PSPACE ⊆ OracleP codeOracle2 ∧
    (∀ (j : ℕ) (q : ℕ[X]), oracleSliceLang codeOracle2 j q ∈ OracleP codeOracle2)

/-- **总装（2 前提）**：`P1 ∧ P2'` ⇒ BGS 坍缩。零新数学。 -/
theorem collapse_of_finalObligations (h : FinalObligations) :
    ∃ A : List Bool → Bool, OracleP A = OracleNP A :=
  bgs_collapse_of_pspace_and_sliceO codeOracle2 h.1 h.2

/-! ## 4. 逐条版本（前提个数写进语句） -/

/-- **`collapse_of_sliceP`（2 前提）**：切片全在 `P^A` + `PSPACE ⊆ P^A` ⇒ 坍缩。 -/
theorem collapse_of_sliceP (A : List Bool → Bool)
    (hSliceP : ∀ (j : ℕ) (q : ℕ[X]), oracleSliceLang A j q ∈ OracleP A)
    (hPS : PSPACE ⊆ OracleP A) :
    ∃ A' : List Bool → Bool, OracleP A' = OracleNP A' :=
  bgs_collapse_of_pspace_and_sliceO A hPS hSliceP

/-- **`collapse_of_sliceO`（2 前提）**：`SliceGapPoly A` + `PSPACE ⊆ P^A` ⇒ 坍缩。

注意第一个前提是 `SliceGapPoly`（= `SliceGapStrictForO` ⊕ 时间界），不是裸
`SliceGapStrictForO`——原因见文件头与 `not_oconfigCount_poly`。 -/
theorem collapse_of_sliceO (A : List Bool → Bool)
    (h : SliceGapPoly A) (hPS : PSPACE ⊆ OracleP A) :
    ∃ A' : List Bool → Bool, OracleP A' = OracleNP A' :=
  bgs_collapse_of_pspace_and_sliceO_of_time A hPS h

/-- **`collapse_of_sliceO_codeOracle2`（2 前提，实例版）**。 -/
theorem collapse_of_sliceO_codeOracle2
    (h : SliceGapPoly codeOracle2) (hPS : PSPACE ⊆ OracleP codeOracle2) :
    ∃ A' : List Bool → Bool, OracleP A' = OracleNP A' :=
  collapse_of_sliceO codeOracle2 h hPS

/-! ## 5. `CertSearchablePT` 口径（卡上 `collapse_of_certSearch` 的可证版本） -/

/-- **`collapse_of_certSearch`（2 前提）**：`CertSearchablePT` 全档 + `PSPACE ⊆ P^A`
⇒ 坍缩。经 `CertSearch.oracleP_of_certSearchPT` 落到 §4 的 `collapse_of_sliceP`。

卡上写的是裸 `CertSearchable`——那条只能到 §1（空间侧），**不能**坍缩；
换成 PT 口径才「装得上」，而 PT 口径与整个 BGS 等硬（`CertSearch.lean` §4 障碍）。 -/
theorem collapse_of_certSearch
    (hCert : ∀ (j : ℕ) (q : ℕ[X]), CertSearchablePT codeOracle2 j q)
    (hPS : PSPACE ⊆ OracleP codeOracle2) :
    ∃ A' : List Bool → Bool, OracleP A' = OracleNP A' :=
  collapse_of_sliceP codeOracle2 (oracleP_of_certSearchPT codeOracle2 hCert) hPS

end PvsNP

#print axioms PvsNP.sliceGapStrictForO_codeOracle2_of_certSearch
#print axioms PvsNP.sliceGapPoly_slice_mem
#print axioms PvsNP.collapse_of_finalObligations
#print axioms PvsNP.collapse_of_sliceP
#print axioms PvsNP.collapse_of_sliceO
#print axioms PvsNP.collapse_of_sliceO_codeOracle2
#print axioms PvsNP.collapse_of_certSearch
