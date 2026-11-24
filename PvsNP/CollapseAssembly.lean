import PvsNP.Collapse

/-!
# BGS 塌缩的**组装骨架**（任务 B 的入口）

`bgs_collapse` 的经典证明只有两个输入：

1. `PSPACE ⊆ P^A`（`A` 足够强，PSPACE 里的事都能在多项式时间里问出来）
2. `NP^A ⊆ PSPACE`（`A` 的查询能在多项式空间里**自己算**出来，不需要解释器以外的帮助）

这个文件把这两条抽成**显式假设**，证明它们合起来就推出 `P^A = NP^A`，
从而把「还差什么」从一团模糊变成两个可以分别攻的点。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

open Polynomial

/-- `NP^A ⊆ PSPACE` 只需管住「切片那一半」：`P^A ⊆ PSPACE` 是现成的。 -/
theorem oracleNP_subset_pspace_of_slice {A : List Bool → Bool}
    (hP : OracleP A ⊆ PSPACE) (hS : OracleNPSlice A ⊆ PSPACE) :
    OracleNP A ⊆ PSPACE := by
  intro L hL
  rcases hL with hL | hL
  · exact hP hL
  · exact hS hL

/-- **组装**：`PSPACE ⊆ P^A` 且 `NP^A ⊆ PSPACE` ⇒ `P^A = NP^A`。 -/
theorem oracleP_eq_oracleNP_of_pspace {A : List Bool → Bool}
    (hPSPACE : PSPACE ⊆ OracleP A) (hNP : OracleNP A ⊆ PSPACE) :
    OracleP A = OracleNP A := by
  refine Set.Subset.antisymm (OracleP_subset_OracleNP A) ?_
  exact Set.Subset.trans hNP hPSPACE

/-- 与上一条同义，但输入换成「切片形式」，方便直接对接 `sliceLang` 的成果。 -/
theorem oracleP_eq_oracleNP_of_slice {A : List Bool → Bool}
    (hPSPACE : PSPACE ⊆ OracleP A) (hP : OracleP A ⊆ PSPACE)
    (hS : OracleNPSlice A ⊆ PSPACE) :
    OracleP A = OracleNP A :=
  oracleP_eq_oracleNP_of_pspace hPSPACE (oracleNP_subset_pspace_of_slice hP hS)

end PvsNP

#print axioms PvsNP.oracleNP_subset_pspace_of_slice
#print axioms PvsNP.oracleP_eq_oracleNP_of_pspace
#print axioms PvsNP.oracleP_eq_oracleNP_of_slice
