/-
  PvsNP/Width3Capacity7Coverage.lean — 306 上界的两分支划分是完备的

  `Width3Capacity7Exact.assembly_25_le_306` 的证明按 `arithF (p0,p1,p2,p3) ≤ 306`
  分两支：
  * 粗界支：`same_blk / cross_adj5 / cross_adj4 / cross_diag`（对任意块大小成立）；
  * 细化支：`arith_dichotomy` 得 `308 ≤ arithF`，`size_mem` 得四块大小全在
    `{1,2,4,5,7,8}`，再用 `boundF_le_306`（按类查表）收口。

  该划分的**完备性**原先只隐含在证明的 `by_cases` 里（`by_cases` 本身是重言式，
  实质内容是「¬(≤306) ⇒ 308 ≤ arithF ⇒ 四块大小可查表」这两步）。本文件把
  「任何 `Σ = 25` 的四元组必落两支之一」单独打包成一条定理，便于审计与复用。

  证明只调用既有的 `arith_dichotomy` / `size_mem`，**不新增** `native_decide`
  公理，也不改任何既有文件。
-/
import PvsNP.Width3Capacity7Exact
open Finset

namespace PvsNP.Width3Capacity7Coverage

open PvsNP.Width3Capacity7Exact

/-- **划分完备**：`p0+p1+p2+p3 = 25`、各 `pi ≤ 16` 时，要么 `arithF ≤ 306`
（粗界支，对任意块大小有效），要么 `308 ≤ arithF` 且四块大小全在
`{1,2,4,5,7,8}`（细化支，`boundF_le_306` 的定义域）。 -/
theorem partition_complete :
    ∀ p0 ∈ Finset.range 17, ∀ p1 ∈ Finset.range 17, ∀ p2 ∈ Finset.range 17,
      ∀ p3 ∈ Finset.range 17, p0 + p1 + p2 + p3 = 25 →
        arithF p0 p1 p2 p3 ≤ 306 ∨
          (308 ≤ arithF p0 p1 p2 p3 ∧ isSize p0 = true ∧ isSize p1 = true ∧
            isSize p2 = true ∧ isSize p3 = true) := by
  intro p0 h0 p1 h1 p2 h2 p3 h3 hs
  rcases arith_dichotomy p0 h0 p1 h1 p2 h2 p3 h3 hs with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, size_mem p0 h0 p1 h1 p2 h2 p3 h3 hs h⟩

/-- 推论：`arithF ≥ 307` 时必是细化支（即不存在 307 这类中间值，且四块可查表）。 -/
theorem refine_branch_of_not_coarse :
    ∀ p0 ∈ Finset.range 17, ∀ p1 ∈ Finset.range 17, ∀ p2 ∈ Finset.range 17,
      ∀ p3 ∈ Finset.range 17, p0 + p1 + p2 + p3 = 25 →
        ¬ arithF p0 p1 p2 p3 ≤ 306 →
          308 ≤ arithF p0 p1 p2 p3 ∧ isSize p0 = true ∧ isSize p1 = true ∧
            isSize p2 = true ∧ isSize p3 = true := by
  intro p0 h0 p1 h1 p2 h2 p3 h3 hs hnot
  rcases partition_complete p0 h0 p1 h1 p2 h2 p3 h3 hs with h | h
  · exact absurd h hnot
  · exact h

end PvsNP.Width3Capacity7Coverage
