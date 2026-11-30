import PvsNP.Collapse

/-!
# L239 · `exists_slice_space_decider` 缺口判定（只证真引理，零 sorry）

入口：`PvsNP.Collapse`（`SpaceDecider` / `sliceLang` / `PSPACE` / `spaceLang` / `enumSpaceDecider`）。
出口（只陈述形状，数字指回定理名）：

- `exists_spaceDecider_degree_gt` / `no_uniform_degree_bound`：
  `enumSpaceDecider` 的度量 `SpaceDecider.d` **无上界** ⇒ 一台固定次数的 `SpaceDecider`
  无法内联 `upspaceOracle` 的全部标记询问。
- `sliceSpaceWitness_iff_mem_PSPACE`：那条 `sorry` 的每条目标 ⇔ `sliceLang j q ∈ PSPACE`。
- `sliceGap_iff_pspace`：`Collapse.lean` 里 `exists_slice_space_decider` 的假设
  ⇔ `∀ j q, sliceLang j q ∈ PSPACE`。
- `spaceLang_mem_PSPACE`：每条 `spaceLang i` 各自都在 `PSPACE`（各自拿自己的次数）。

不改任何已存在 `.lean`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP

open Polynomial

/-- 判定（真引理）：`enumSpaceDecider` 的度量无上界。取 `d = K+1` 的 `SpaceDecider` 的原像。 -/
theorem exists_spaceDecider_degree_gt (K : ℕ) : ∃ i : ℕ, K < (enumSpaceDecider i).d := by
  classical
  let s : SpaceDecider := { (Classical.arbitrary SpaceDecider) with d := K + 1 }
  obtain ⟨i, hi⟩ := enumSpaceDecider_surjective s
  refine ⟨i, ?_⟩
  rw [hi]
  simp [s]

/-- 推论：不存在一个次数能压下所有 `spaceLang` 的次数。 -/
theorem no_uniform_degree_bound : ¬ ∃ d : ℕ, ∀ i : ℕ, (enumSpaceDecider i).d ≤ d := by
  rintro ⟨d, hd⟩
  obtain ⟨i, hi⟩ := exists_spaceDecider_degree_gt d
  exact absurd (hd i) (not_le.mpr hi)

/-- 那条 `sorry` 的目标，单独写成 `Prop`。 -/
def SliceSpaceWitness (j : ℕ) (q : ℕ[X]) : Prop :=
  ∃ s : SpaceDecider,
    ∀ x, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ sliceLang j q

/-- 每条目标 ⇔ 语言本身在 `PSPACE`。 -/
theorem sliceSpaceWitness_iff_mem_PSPACE (j : ℕ) (q : ℕ[X]) :
    SliceSpaceWitness j q ↔ sliceLang j q ∈ PSPACE := by
  constructor <;> rintro ⟨s, hs⟩ <;> exact ⟨s, fun x => (hs x).symm⟩

/-- **缺口就是 `NP^{upspaceOracle} ⊆ PSPACE`**：`Collapse.lean` 假设的逐条形状 ⇔ 全体切片语言在 `PSPACE`。 -/
theorem sliceGap_iff_pspace :
    (∀ j : ℕ, ∀ q : ℕ[X], ∃ s : SpaceDecider,
        ∀ x, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ sliceLang j q)
      ↔ (∀ j : ℕ, ∀ q : ℕ[X], sliceLang j q ∈ PSPACE) := by
  constructor
  · intro h j q
    exact (sliceSpaceWitness_iff_mem_PSPACE j q).1 (h j q)
  · intro h j q
    exact (sliceSpaceWitness_iff_mem_PSPACE j q).2 (h j q)

/-- 正向对照：每条 `spaceLang i` 各自都在 `PSPACE`（用它自己的次数）。 -/
theorem spaceLang_mem_PSPACE (i : ℕ) : spaceLang i ∈ PSPACE := by
  refine ⟨enumSpaceDecider i, fun x => ?_⟩
  simp [spaceLang]

end PvsNP

#print axioms PvsNP.exists_spaceDecider_degree_gt
#print axioms PvsNP.no_uniform_degree_bound
#print axioms PvsNP.sliceSpaceWitness_iff_mem_PSPACE
#print axioms PvsNP.sliceGap_iff_pspace
#print axioms PvsNP.spaceLang_mem_PSPACE
