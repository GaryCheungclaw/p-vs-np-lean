import PvsNP.ClockStrict
import PvsNP.TqbfRoute
import PvsNP.CodeOracleRoute

/-!
# 严格口径的切片义务与坍缩装配

把 `SliceGapFor` 的见证机加一条 `HaltsInSpace`（标准 `DSPACE` 口径），得到
`SliceGapStrictFor`；装配定理 `bgs_collapse_of_dspace_and_slice` 与
`TqbfRoute.bgs_collapse_of_pspace_and_slice` 逐字同构，只把 `PSPACE ⊆ P^A` 换成
`DSPACEStrict ⊆ P^A`。

意义：走严格口径以后，坍缩路线的两条剩余义务变成

1. `DSPACEStrict ⊆ OracleP A`（`codeOracle2` 那条打印机器线，G6）
2. `SliceGapStrictFor A`（解释器 / 应答机本体，G5 + G7）

弱口径的旧结论一条都不用重证。

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/

namespace PvsNP

open Polynomial

/-- `SliceGapFor` 的**停机版**：见证机必须在 `|x|^s.d + s.d` 内真停机。 -/
def SliceGapStrictFor (A : List Bool → Bool) : Prop :=
  ∀ (j : ℕ) (q : ℕ[X]), ∃ s : SpaceDecider,
    (∀ x : List Bool, HaltsInSpace s.M x (x.length ^ s.d + s.d)) ∧
      (∀ x : List Bool, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔
        x ∈ oracleSliceLang A j q)

/-- 严格 ⇒ 弱：多出来的只有 `HaltsInSpace` 那一条合取项。 -/
theorem sliceGapStrictFor_imp (A : List Bool → Bool) (h : SliceGapStrictFor A) :
    SliceGapFor A := by
  intro j q
  obtain ⟨s, -, hs⟩ := h j q
  exact ⟨s, hs⟩

/-- **严格口径的装配**：`bgs_collapse_of_pspace_and_slice` 的逐字搬运，
只把 `hPS` 的输入换成严格见证（`DSPACEStrict` 的定义就多带一条 `HaltsInSpace`）。 -/
theorem bgs_collapse_of_dspace_and_slice (A : List Bool → Bool)
    (hPS : DSPACEStrict ⊆ OracleP A) (hSlice : SliceGapStrictFor A) :
    ∃ A' : List Bool → Bool, OracleP A' = OracleNP A' := by
  classical
  refine ⟨A, ?_⟩
  ext L
  constructor
  · intro h; exact Or.inl h
  · intro h
    rcases h with hP | hS
    · exact hP
    · obtain ⟨W, hW, q, hq⟩ := hS
      obtain ⟨j, hdec⟩ := OracleP.exists_enum hW
      have hL : L = oracleSliceLang A j q := by
        ext x
        constructor
        · intro hx
          obtain ⟨y, hy, hyW⟩ := (hq x).1 hx
          have hacc := (hdec y).2.2 hyW
          simp only [oracleSliceLang, Set.mem_ofPred_eq, QueryKind.eval]
          exact decide_eq_true ⟨y, hy, hacc⟩
        · intro hev
          simp only [oracleSliceLang, Set.mem_ofPred_eq, QueryKind.eval] at hev
          obtain ⟨y, hy, hacc⟩ := of_decide_eq_true hev
          have hyW : y ∈ W := (hdec y).2.1 hacc
          exact (hq x).2 ⟨y, hy, hyW⟩
      rw [hL]
      obtain ⟨s, hhalt, hs⟩ := hSlice j q
      exact hPS ⟨s, fun x => ⟨hhalt x, (hs x).symm⟩⟩

/-- 严格口径下两条义务的名字（`CodeOracleObligations` 的严格版）。 -/
def CodeOracleObligationsStrict : Prop :=
  DSPACEStrict ⊆ OracleP codeOracle2 ∧ SliceGapStrictFor codeOracle2

/-- **坍缩路线（严格口径）**：两条义务 ⇒ BGS 坍缩。 -/
theorem codeOracle_route_of_obligations_strict (h : CodeOracleObligationsStrict) :
    ∃ A : List Bool → Bool, OracleP A = OracleNP A :=
  bgs_collapse_of_dspace_and_slice codeOracle2 h.1 h.2

end PvsNP
