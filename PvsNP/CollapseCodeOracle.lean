/-
# L270 · 塌缩定理「新文件版」：用 `codeOracle2` 把两条腿组装成完整定理

本文件**不改 `Collapse.lean`**，只在新文件里把最终定理证绿，并给出替换说明
（见 `NOTES_L270_COLLAPSE.md`）。

## 结论形状（逐字照 `Collapse.bgs_collapse`）

`Collapse.lean` 的塌缩定理陈述是 `∃ A, OracleP A = OracleNP A`。本文件给同形的
`collapse_codeOracle2`，并以 `codeOracle2` 为**指名**见证给出强形式
`OracleP codeOracle2 = OracleNP codeOracle2`。

## 两条腿（前提全部显式）

* **腿一** `PSPACE ⊆ P^{codeOracle2}`：`CollapsePrinterExact.pspace_subset_OracleP_unconditional`，
  条件为两条命名工程义务 `ExactGapSmallD`（`d ∈ {0,2}`）与 `ExactGapBigD`（`3 ≤ d`）；
  `d = 1` 已闭。

* **腿二**（NP 侧），两条可验收接口：
  1. **切片口径** `SliceGapFor codeOracle2`（`TqbfRoute`）⇒ `bgs_collapse_of_pspace_and_slice`；
  2. **机器口径** `CodeQuerySim ⇒ codeOracle2Lang ∈ PSPACE` ⇒ `SpaceInterpB codeOracle2`
     （`FinalBGS.supply_interpB` + `InlineSimSpecB`）⇒ `FinalBGS.collapse_of_premises'`。
     `CodeQuerySim` 的供给是 L258 的 `CollapseCodeQuerySim.codeQuerySim_of_inline`
     （`InlineSimSpec ⇒ CodeQuerySim`）。**故本文件不直接 import `CollapseCodeQuerySim`**：
     它的 `PvsNP.InlineSimSpec` 与 `SpaceInterp.InlineSimSpec` **同名相撞**
     （两个不同版本，见 NOTES §3）；桥接在 NOTES 里写清。

判据：零 sorry / 零 admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

import PvsNP.CollapsePrinterExact
import PvsNP.TqbfRoute
import PvsNP.FinalBGS

namespace PvsNP

/-! ## §1 腿一的转手 -/

/-- 腿一：两条工程义务 ⇒ `PSPACE ⊆ P^{codeOracle2}`。 -/
theorem codeOracle2_pspace_subset_oracleP
    (hA : ExactGapSmallD) (hB : ExactGapBigD) :
    PSPACE ⊆ OracleP codeOracle2 :=
  pspace_subset_OracleP_unconditional hA hB

/-! ## §2 口径 A（切片）：`SliceGapFor codeOracle2` 作显式前提

`TqbfRoute.SliceGapFor A` 逐字为
```
∀ (j : ℕ) (q : ℕ[X]), ∃ s : SpaceDecider,
  ∀ x, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ oracleSliceLang A j q
```
即 `Collapse.lean:106` 那句 `exists_slice_space_decider`（`upspaceOracle` 版）的机器无关形状。
对 `A = codeOracle2` 仓库**尚未证**（缺 Savitch / 通用模拟机）⇒ 本文件写成显式前提。 -/

/-- 口径 A 的前提名。 -/
def SliceGap_codeOracle2 : Prop := SliceGapFor codeOracle2

/-- **组装（切片路线，`∃` 形）**：逐字同 `Collapse.bgs_collapse` 的陈述。 -/
theorem collapse_codeOracle2_of_slice
    (hA : ExactGapSmallD) (hB : ExactGapBigD) (hSlice : SliceGapFor codeOracle2) :
    ∃ A : List Bool → Bool, OracleP A = OracleNP A :=
  bgs_collapse_of_pspace_and_slice codeOracle2
    (codeOracle2_pspace_subset_oracleP hA hB) hSlice

-- 注：`bgs_collapse_of_pspace_and_slice` 的见证在 `∃` 里，`obtain` 之后不可归约到 `codeOracle2`，
-- 故不单独给「`OracleP codeOracle2 = OracleNP codeOracle2`」的切片版强形式；
-- 机器路线（§3/§4）给的就是指名强形式。

/-! ## §3 口径 B（机器）：`CodeQuerySim` ⇒ `SpaceInterpB codeOracle2`

`FinalBGS.supply_interpB (hA : oracleLang A ∈ PSPACE) (hSim : InlineSimSpecB) : SpaceInterpB A`。
其中 `hA` 由 `OracleInPSPACE.codeOracle2_in_PSPACE : CodeQuerySim → codeOracle2Lang ∈ PSPACE`
供给；`codeOracle2Lang` 与 `oracleLang codeOracle2` 逐字同一定义。 -/

/-- `codeOracle2Lang = oracleLang codeOracle2`（定义相同，转手）。 -/
theorem codeOracle2Lang_eq_oracleLang : codeOracle2Lang = oracleLang codeOracle2 := rfl

/-- **`hInterpB` 的供给**：`CodeQuerySim` + `InlineSimSpecB` ⇒ `SpaceInterpB codeOracle2`。
这就是腿二在 `codeOracle2` 下**真正缺的两条**（一条语义 + 一条机器义务）。 -/
theorem interpB_codeOracle2_of_codeQuerySim
    (hQ : CodeQuerySim) (hSimB : InlineSimSpecB) :
    SpaceInterpB codeOracle2 := by
  refine supply_interpB (A := codeOracle2) ?_ hSimB
  rw [← codeOracle2Lang_eq_oracleLang]
  exact codeOracle2_in_PSPACE hQ

/-- **组装（机器路线）**：腿一 + `CodeQuerySim` + `InlineSimSpecB` + L16 机族（`sel` 指名）
+ `hNP` + `hBufBdd` ⇒ `OracleP codeOracle2 = OracleNP codeOracle2`。

与 `FinalBGS.collapse_d1` 同形；唯一差别：`hPS` 不再要 `∀ s, s.d = 1`，
而由腿一的两条工程义务 `ExactGapSmallD ∧ ExactGapBigD` 供给。 -/
theorem collapse_codeOracle2_inline
    (hA : ExactGapSmallD) (hB : ExactGapBigD)
    (hQ : CodeQuerySim) (hSimB : InlineSimSpecB)
    (sel : (W : Language) → Polynomial ℕ → SliceMachine)
    (hNP : SliceFamilyCorrect codeOracle2 sel)
    (hBufBdd : SliceFamilyBudget codeOracle2 sel) :
    OracleP codeOracle2 = OracleNP codeOracle2 :=
  collapse_of_premises'
    { A := codeOracle2
      hPS := codeOracle2_pspace_subset_oracleP hA hB
      hInterpB := interpB_codeOracle2_of_codeQuerySim hQ hSimB
      sel := sel
      hNP := hNP
      hBufBdd := hBufBdd }

/-! ## §4 终稿：`∃ A, OracleP A = OracleNP A`（逐字同 `Collapse.bgs_collapse`） -/

/-- **`collapse_codeOracle2`（机器路线，`∃` 形）**：陈述逐字同 `Collapse.bgs_collapse`。 -/
theorem collapse_codeOracle2
    (hA : ExactGapSmallD) (hB : ExactGapBigD)
    (hQ : CodeQuerySim) (hSimB : InlineSimSpecB)
    (sel : (W : Language) → Polynomial ℕ → SliceMachine)
    (hNP : SliceFamilyCorrect codeOracle2 sel)
    (hBufBdd : SliceFamilyBudget codeOracle2 sel) :
    ∃ A : List Bool → Bool, OracleP A = OracleNP A :=
  ⟨codeOracle2, collapse_codeOracle2_inline hA hB hQ hSimB sel hNP hBufBdd⟩

end PvsNP

#print axioms PvsNP.collapse_codeOracle2_of_slice
#print axioms PvsNP.interpB_codeOracle2_of_codeQuerySim
#print axioms PvsNP.collapse_codeOracle2_inline
#print axioms PvsNP.collapse_codeOracle2
