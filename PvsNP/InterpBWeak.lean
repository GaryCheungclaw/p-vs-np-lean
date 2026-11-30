/-
# L104 · `hInterpB` 的弱形式 —— 判定（只做判断 + 一条机检装配）

本文件**不改任何已存在 `.lean`**，只新增本文件。

定位（务必按字面读）：本文件**没有**证明「`hInterpB` 已被替掉」。
它证明的是两件事：

1. `SpaceInterpSlice A`（= 「`W ∈ P^A` 的切片语言 `sliceOf W q` 落在 `PSPACE`」）
   **足够**走完 `collapse_d1` 里 `hInterpB` 撑着的那一步（`OracleNP A ⊆ OracleP A`）；
2. `SpaceInterpB A` 在 `(hNP, hBufBdd)` 下**蕴含** `SpaceInterpSlice A`
   —— 即它是强形式的**推论**，所以它是真正的弱化，不是换名。

`SpaceInterpSlice` **本身未被证**（与 `hInterpB` 同一缺口）；本文件也不声称它可证。

⚠️ 诚实标注（见 `NOTES_L104_WEAKINTERPB.md` §4）：`d = 1` 时 `PSPACE ⊆ P^A` 是免费的
（`free_pspace_subset_oracleP_d1`），所以 `SpaceInterpSlice` 配免费 `hPS` 就推出
`OracleNPSlice A ⊆ OracleP A` —— 离结论只剩一层免费的桥。这是它的**硬伤**，
本文件如实把它算作「弱化」而不是「新前提」。

零 sorry / 零 admit；公理应只有 `propext / Classical.choice / Quot.sound`。
-/

import PvsNP.FinalBGS
import PvsNP.PSPACEWithB

namespace PvsNP

/-! ## §1 弱形式：切片语言落在 `PSPACE` -/

/-- **候选 1（本文件主推的「弱形式」）**：`W ∈ P^A` 的每个切片语言都落在 `PSPACE`。

只谈**语言**、不谈机器，也不谈 `∀ k m M d`。
⚠️ 它**不是**结论的换皮（结论是 `∈ OracleP A`），但离结论很近（见文件头警告）。 -/
def SpaceInterpSlice (A : List Bool → Bool) : Prop :=
  ∀ (W : Language) (q : Polynomial ℕ), W ∈ OracleP A → sliceOf W q ∈ PSPACE

/-- **候选 2（机器级预算受限）**：`SpaceInterpB` 只对带 `BufBudgetRun` 见证的机器要求。

严格弱于 `SpaceInterpB`（少一个 `∀` 域）；只在 `PSPACEWithB` 上用得上
（`PSPACEWithRunB` 不带预算见证，见 NOTES §3 的负面结论）。 -/
def SpaceInterpBud (A : List Bool → Bool) : Prop :=
  ∀ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (d : ℕ), BufBudgetRun M A d →
    ∃ s : SpaceDecider, ∀ x : List Bool,
      OAcceptsInSpaceB M A x (x.length ^ d + d) (configCount k m (x.length ^ d + d))
        ↔ acceptsInSpace s.M x (x.length ^ s.d + s.d) = true

/-- 候选 2 是 `SpaceInterpB` 的推论（真弱化，非换名）。 -/
theorem spaceInterpBud_of_spaceInterpB {A : List Bool → Bool}
    (hI : SpaceInterpB A) : SpaceInterpBud A :=
  fun k m M d _ => hI k m M d

/-! ## §2 候选 1 是强形式的推论 -/

/-- `SpaceInterpB A`（+ 切片的 `hNP` / `hBufBdd`）⇒ `SpaceInterpSlice A`。

用到的只有：切片机带预算 ⇒ 落在 `PSPACEWithB`；`PSPACEWithB ⊆ PSPACEWithRunB`（免费）；
`SpaceInterpB` ⇒ `PSPACEWithRunB ⊆ PSPACE`。 -/
theorem spaceInterpSlice_of_interpB {A : List Bool → Bool}
    {sel : (W : Language) → Polynomial ℕ → SliceMachine}
    (hI : SpaceInterpB A) (hNP : SliceFamilyCorrect A sel)
    (hB : SliceFamilyBudget A sel) : SpaceInterpSlice A := by
  intro W q hW
  refine pspaceWithRunB_subset_pspace_of_interpB hI (free_globB_subset_runB A ?_)
  refine mem_spaceWithB_of_bufBudget (sel W q).M (sel W q).d (hB W q hW) ?_
  exact (SliceMachine.accepts_unfold (sel W q) A (sliceOf W q)).mp (hNP W q hW)

/-! ## §3 候选 1 足够：`hInterpB` 撑着的那一步被替掉 -/

/-- `OracleNPSlice A ⊆ OracleP A`（`hPS` 免费给 `PSPACE ⊆ P^A`）。 -/
theorem oracleNPSlice_subset_oracleP_of_interpSlice {A : List Bool → Bool}
    (hPS : PSPACE ⊆ OracleP A) (hslice : SpaceInterpSlice A) :
    OracleNPSlice A ⊆ OracleP A := by
  rintro L ⟨W, hWmem, q, hLq⟩
  obtain rfl : L = sliceOf W q := Set.ext hLq
  exact hPS (hslice W q hWmem)

/-- **`OracleNP A ⊆ OracleP A`**：`collapse_d1` 里 `hInterpB` 唯一的用处就在这里。 -/
theorem oracleNP_subset_oracleP_of_interpSlice {A : List Bool → Bool}
    (hPS : PSPACE ⊆ OracleP A) (hslice : SpaceInterpSlice A) :
    OracleNP A ⊆ OracleP A := by
  rintro L (hL | hL)
  · exact hL
  · exact oracleNPSlice_subset_oracleP_of_interpSlice hPS hslice hL

/-- **弱形式版崩解**：`OracleP codeOracle2 = OracleNP codeOracle2`，
前提里**没有** `hInterpB`，只有 `hd` + `SpaceInterpSlice codeOracle2`。 -/
theorem collapse_d1_interpSlice (hd : ∀ s : SpaceDecider, s.d = 1)
    (hslice : SpaceInterpSlice codeOracle2) :
    OracleP codeOracle2 = OracleNP codeOracle2 :=
  Set.Subset.antisymm (OracleP_subset_OracleNP codeOracle2)
    (oracleNP_subset_oracleP_of_interpSlice
      (free_pspace_subset_oracleP_d1 hd) hslice)

end PvsNP

#print axioms PvsNP.spaceInterpBud_of_spaceInterpB
#print axioms PvsNP.spaceInterpSlice_of_interpB
#print axioms PvsNP.oracleNPSlice_subset_oracleP_of_interpSlice
#print axioms PvsNP.oracleNP_subset_oracleP_of_interpSlice
#print axioms PvsNP.collapse_d1_interpSlice
