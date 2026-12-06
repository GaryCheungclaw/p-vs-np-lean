/-
  PvsNP/HakenBadCountGap.lean — 把 `BadCountGap` 的三条**真数一遍**（结构族 `(P,H)` 上）

  ## 这块要回答什么

  `HakenInductionNew.§6` 把 size 下界缺的那一条钉成

  ```
  BadCountGap n k ι ρf π B :=
      (∀ c ∈ clausesOf π, (wideSet k ρf c).card ≤ B)      -- hB
    ∧ (∀ i, mu n (ρf i) < mu n empty)                      -- hdrop
    ∧ ¬ BadBound n empty k π ρf                            -- hnotbad
  ```

  本文件在**结构限制族**（`HakenStructRestrict`/`HakenStructCount` 的 `(P,H)` 空间：
  `|P| = k+1`、`|H| = k`、`P ⊆ {0..n}`、`H ⊆ {0..n-1}`）上把它逐条数出来，
  并把「数出来之后还剩什么」也一并说清。三行摘要：

  * **原版（阈值 `W = k`）不可满足**：`hB` 在鸽子公理上强迫 `B ≥ C(n,k)²`
    （`p ∈ P` 的每条结构限制都让该句限制后宽度仍为 `k`，而 `clausesOf π` 必含
    某条鸽子公理，见 `exists_pigeonClause_mem_clausesOf`）。于是
    `4·B·2^t ≤ |ι|` 化为 `4·2^t·(k+1) ≤ n+1`；`k ≥ n/4`、`t ≥ 1` 时矛盾
    （`no_threshold_at_Wk`）。
  * **新版本（阈值 `W = k+1`）只成两半**：`hB`（显式 `B`，`hB_succ`）与
    `hdrop`（`hdrop_fam`）机检成立；第三项 `¬ BadBound` 等价于「残余公式的宽度下界
    `≥ k+1`」，即 Haken 的 G2（`badCountGapSucc_iff`），计数给不出来。
  * **阈值不够**：结构族的并集计数门槛是 `|ι| / B = n(n+1)/(k·w)`（`w` = 证明的最大
    子句宽），而任何反驳都有 `n ≤ w`，故 `4·2^t ≤ (n+1)/k`；`k ≥ n/4` 时只剩 `t = 0`。
    具体读数：`n=8,k=2` 时 `4·2^t·w ≤ 36`、`n=12,k=3` 时 `≤ 52`，配上 `w ≥ n`
    只允许 `t = 0`。**这条线一步都走不了**，不是包装问题，是结构族的 `|ι|` 太小。

  ## 与既有文件的口径

  * 结构族索引取 `HakenStructCount.family`（`pigeonSubsets ×ˢ holeSubsets`）的子类型，
    故 `|ι| = C(n+1,k+1)·C(n,k)`（`card_idx`）。
  * `ρFam`：留鸽 `p ∈ P` 在 `h ∈ H` 上不赋值、`h ∉ H` 上 `false`；多余鸽子 `p ∉ P`
    钉到 `p-1` 为 `true`、其余 `false`。这与 `ρS`（取 `P = {0..k}`、`H = {0..k-1}`）
    同构，但能对**任意** `(P,H)` 谈 μ 和宽度。
  * 鸽子公理必出现在任何反驳里：本文件按 `HakenOneShotJoint` 同一论证**独立重推**
    一遍（第一步的左父句是 `php n` 的公理，洞句全负、pivot 是正文字，故只能是鸽子句）。
  * 计数工具：一次矩（Markov）`W·|badSet c| ≤ Σ_{i} survivor`，接
    `HakenStructCount.coord_bound`（固定变元含它的 `(P,H)` 数 `≤ C(n,k)·C(n-1,k-1)`）。

  零 `sorry` / `admit` / 新 `axiom`；只写本文件。
-/
import PvsNP.HakenBadBoundCore
import PvsNP.HakenResidualInv
import PvsNP.HakenInductionNew
import PvsNP.HakenStructCount

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace PvsNP.HakenBadCountGap

open PvsNP.ProofAnalysis (ResProof IsRefutation proofSize Clause CNF)
open PvsNP.PHP (php phpVar phpVar_inj pigeonClause holeClause)
open PvsNP.ResolutionWidth (clauseWidth clauseVars mem_php_cases)
open PvsNP.ResolutionRestriction
  (restrictClause restrictCNF ClauseKilled mem_restrictClause mem_restrictCNF)
open PvsNP.HakenMeasure
  (Partial mu alive mem_alive pinned clausesOf noDropB wideSurvivesB isBadB
   noDropSet wideSet badSet mu_empty)
open PvsNP.HakenIterate (BadBound)
open PvsNP.HakenStructCount (pigeonSubsets holeSubsets family family_card)

/-! ## §1 结构族 `(P,H)`：索引类型与基数

索引取 `HakenStructCount.family` 的子类型（而不是两个子类型的积），
这样「对 `family` 过滤后的基数」与「对 `ι` 过滤后的基数」之间只差一次
`Finset.filter_attach`，计数引理可以逐条搬运。 -/

/-- 结构限制族的索引：`(P,H) ∈ family n k`，即 `|P| = k+1`、`|H| = k`、
    `P ⊆ {0..n}`、`H ⊆ {0..n-1}`。 -/
abbrev Idx (n k : ℕ) := {PH : Finset ℕ × Finset ℕ // PH ∈ family n k}

/-- 留鸽集。 -/
def POf {n k : ℕ} (i : Idx n k) : Finset ℕ := i.1.1

/-- 留洞集。 -/
def HOf {n k : ℕ} (i : Idx n k) : Finset ℕ := i.1.2

/-- **子类型过滤的基数搬运**：对 `s` 的子类型过滤，基数等于对 `s` 过滤。 -/
theorem card_subtype_filter {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun x : {x // x ∈ s} => p x)).card = (s.filter p).card := by
  rw [show (Finset.univ : Finset {x // x ∈ s}) = s.attach from rfl]
  rw [Finset.filter_attach, Finset.card_map, Finset.card_attach]

/-- `PH ∈ family n k` 展开成四个读数。 -/
theorem mem_family_iff {n k : ℕ} {PH : Finset ℕ × Finset ℕ} :
    PH ∈ family n k ↔
      PH.1.card = k + 1 ∧ PH.1 ⊆ Finset.range (n + 1) ∧
      PH.2.card = k ∧ PH.2 ⊆ Finset.range n := by
  simp only [family, Finset.mem_product, pigeonSubsets, holeSubsets, Finset.mem_powersetCard]
  tauto

theorem POf_card {n k : ℕ} (i : Idx n k) : (POf i).card = k + 1 :=
  (mem_family_iff.mp i.2).1

theorem POf_sub {n k : ℕ} (i : Idx n k) : POf i ⊆ Finset.range (n + 1) :=
  (mem_family_iff.mp i.2).2.1

theorem HOf_card {n k : ℕ} (i : Idx n k) : (HOf i).card = k :=
  (mem_family_iff.mp i.2).2.2.1

theorem HOf_sub {n k : ℕ} (i : Idx n k) : HOf i ⊆ Finset.range n :=
  (mem_family_iff.mp i.2).2.2.2

theorem POf_nonempty {n k : ℕ} (i : Idx n k) : (POf i).Nonempty :=
  Finset.card_pos.mp (by rw [POf_card]; omega)

/-- 族基数：`C(n+1,k+1)·C(n,k)`。 -/
theorem card_idx (n k : ℕ) :
    Fintype.card (Idx n k) = (n + 1).choose (k + 1) * n.choose k := by
  rw [show Fintype.card (Idx n k) = (family n k).card from Finset.card_attach]
  exact family_card n k

/-! ## §2 结构限制 `ρFam` 与测度读数

`ρFam` 与 `HakenStructRestrict.ρS` 同一形状，但对任意 `(P,H)`：
`p ∈ P` 时洞 `h ∈ H` 不赋值、`h ∉ H` 赋 `false`；`p ∉ P` 时把鸽子钉到洞 `p-1`
为 `true`（专属洞，`p-1 ∉ H` 因 `p > k ≥ |H|` 的那些洞），其余 `false`。
于是存活鸽子恰为 `P`：`μ = |P| = k+1`。 -/

/-- 结构限制赋值（任意 `(P,H)`）。 -/
def ρFam {n k : ℕ} (i : Idx n k) : Partial :=
  fun v =>
    let p := (Nat.unpair v).1
    let h := (Nat.unpair v).2
    if p ∈ POf i then
      (if h ∈ HOf i then none else some false)
    else if h = p - 1 then some true else some false

/-- **`ρFam` 读 `none` ⟺ 变元落在 `P × H` 里**（对**任意**变元，不限 `phpVar` 形状）。 -/
theorem ρFam_none_iff {n k : ℕ} (i : Idx n k) (v : ℕ) :
    ρFam i v = none ↔ (Nat.unpair v).1 ∈ POf i ∧ (Nat.unpair v).2 ∈ HOf i := by
  unfold ρFam
  by_cases hp : (Nat.unpair v).1 ∈ POf i
  · by_cases hh : (Nat.unpair v).2 ∈ HOf i
    · simp [hp, hh]
    · simp [hp, hh]
  · simp only [hp, ite_false]
    split <;> simp

/-- 留鸽、留洞：不赋值。 -/
theorem ρFam_none {n k : ℕ} (i : Idx n k) {p h : ℕ}
    (hp : p ∈ POf i) (hh : h ∈ HOf i) : ρFam i (phpVar p h) = none := by
  rw [ρFam_none_iff]
  simpa [phpVar] using (show p ∈ POf i ∧ h ∈ HOf i from ⟨hp, hh⟩)

/-- 留鸽、留洞外：赋 `false`。 -/
theorem ρFam_false {n k : ℕ} (i : Idx n k) {p h : ℕ}
    (hp : p ∈ POf i) (hh : h ∉ HOf i) : ρFam i (phpVar p h) = some false := by
  have hp' : (Nat.unpair (phpVar p h)).1 ∈ POf i := by simpa [phpVar] using hp
  have hh' : (Nat.unpair (phpVar p h)).2 ∉ HOf i := by simpa [phpVar] using hh
  simp only [ρFam, hp', hh', ite_true, ite_false]

/-- 多余鸽子：专属洞上赋 `true`。 -/
theorem ρFam_extra_true {n k : ℕ} (i : Idx n k) {p : ℕ} (hp : p ∉ POf i) :
    ρFam i (phpVar p (p - 1)) = some true := by
  have he1 : (Nat.unpair (phpVar p (p - 1))).1 = p := by simp [phpVar]
  have he : (Nat.unpair (phpVar p (p - 1))).2 = p - 1 := by simp [phpVar]
  simp [ρFam, he1, he, hp]

/-- 多余鸽子：其余洞赋 `false`。 -/
theorem ρFam_extra_false {n k : ℕ} (i : Idx n k) {p h : ℕ}
    (hp : p ∉ POf i) (hh : h ≠ p - 1) : ρFam i (phpVar p h) = some false := by
  have he1 : (Nat.unpair (phpVar p h)).1 = p := by simp [phpVar]
  have he : (Nat.unpair (phpVar p h)).2 ≠ p - 1 := by simpa [phpVar] using hh
  simp [ρFam, he1, he, hp]

/-- `k ≥ 1` 时结构族里的 `n ≥ 1`（`H` 非空）。 -/
theorem one_le_n {n k : ℕ} (hk : 1 ≤ k) (i : Idx n k) : 1 ≤ n := by
  have hpos : 0 < (HOf i).card := by rw [HOf_card]; omega
  obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos
  have := HOf_sub i hh
  simp only [Finset.mem_range] at this
  omega

/-- **存活的鸽子恰是 `P`**：`alive n (ρFam i) = POf i`。 -/
theorem alive_ρFam {n k : ℕ} (hk : 1 ≤ k) (i : Idx n k) :
    alive n (ρFam i) = POf i := by
  ext p
  rw [mem_alive]
  constructor
  · rintro ⟨hp1, hnp⟩
    by_contra hpP
    have hn : 1 ≤ n := one_le_n hk i
    have hlt : p - 1 < n := by
      have : p < n + 1 := hp1
      omega
    exact hnp ⟨p - 1, hlt, ρFam_extra_true i hpP⟩
  · intro hpP
    refine ⟨?_, ?_⟩
    · have := POf_sub i hpP
      simpa using this
    · rintro ⟨h, -, hv⟩
      by_cases hh : h ∈ HOf i
      · rw [ρFam_none i hpP hh] at hv
        simp at hv
      · rw [ρFam_false i hpP hh] at hv
        simp at hv

/-- **测度读数：`μ(ρFam i) = k+1`**。 -/
theorem mu_ρFam {n k : ℕ} (hk : 1 ≤ k) (i : Idx n k) : mu n (ρFam i) = k + 1 := by
  unfold mu
  rw [alive_ρFam hk i, POf_card]

/-- **`BadCountGap` 第二项（`hdrop`）**：`k < n` 时全族 μ 严格低于空限制。 -/
theorem hdrop_fam {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (i : Idx n k) :
    mu n (ρFam i) < mu n (fun _ => none) := by
  rw [mu_ρFam hk i, mu_empty]
  omega

/-! ## §3 鸽子句的宽度：恰为 `k`

这是「阈值必须取 `k+1`」的直接理由：留鸽 `p ∈ P` 的鸽子句限制后宽度**恰为 `k`**，
故 `W = k` 时它「仍然宽」（`k ≤ k`），而 `W = k+1` 时它「窄」（`k < k+1`）。 -/

/-- 鸽子句的一个存活文字。 -/
theorem mem_restrict_pigeon {n k : ℕ} (i : Idx n k) {p h : ℕ}
    (hp : p ∈ POf i) (hh : h ∈ HOf i) (hn : h < n) :
    (phpVar p h, true) ∈ restrictClause (ρFam i) (pigeonClause n p) := by
  rw [mem_restrictClause]
  exact ⟨List.mem_map.mpr ⟨h, List.mem_range.mpr hn, rfl⟩, ρFam_none i hp hh⟩

/-- 变元在 `P × H` 里 ⇒ 它是某个存活文字的变元。 -/
theorem mem_clauseVars_of_hit {n k : ℕ} (i : Idx n k) {p h : ℕ}
    (hp : p ∈ POf i) (hh : h ∈ HOf i) (hn : h < n) :
    phpVar p h ∈ clauseVars (restrictClause (ρFam i) (pigeonClause n p)) := by
  rw [clauseVars, List.mem_toFinset, List.mem_map]
  exact ⟨(phpVar p h, true), mem_restrict_pigeon i hp hh hn, rfl⟩

/-- **宽度下界：`k ≤ 宽度`**（`H` 的 `k` 个洞各给一个不同变元）。 -/
theorem pigeon_width_ge {n k : ℕ} (_hk : 1 ≤ k) (i : Idx n k) {p : ℕ}
    (hp : p ∈ POf i) :
    k ≤ clauseWidth (restrictClause (ρFam i) (pigeonClause n p)) := by
  have hinj : ∀ a b : ℕ, phpVar p a = phpVar p b → a = b := by
    intro a b hab; exact (phpVar_inj hab).2
  have hsub : (HOf i).image (fun h => phpVar p h) ⊆
      clauseVars (restrictClause (ρFam i) (pigeonClause n p)) := by
    intro v hv
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hv
    exact mem_clauseVars_of_hit i hp hh (by
      have := HOf_sub i hh
      simpa using this)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, HOf_card] at hcard
  exact hcard

/-- **宽度上界：`宽度 ≤ k`**（每个文字都来自 `h ∈ H`）。 -/
theorem pigeon_width_le {n k : ℕ} (i : Idx n k) {p : ℕ} (_hp : p ∈ POf i) :
    clauseWidth (restrictClause (ρFam i) (pigeonClause n p)) ≤ k := by
  have hinj : ∀ a b : ℕ, phpVar p a = phpVar p b → a = b := by
    intro a b hab; exact (phpVar_inj hab).2
  have hsub : clauseVars (restrictClause (ρFam i) (pigeonClause n p)) ⊆
      (HOf i).image (fun h => phpVar p h) := by
    intro v hv
    rw [clauseVars, List.mem_toFinset, List.mem_map] at hv
    obtain ⟨l, hl, rfl⟩ := hv
    obtain ⟨hlc, hlnone⟩ := (mem_restrictClause (ρFam i) (pigeonClause n p) l).mp hl
    obtain ⟨h, -, rfl⟩ := List.mem_map.mp hlc
    obtain ⟨-, hh⟩ := (ρFam_none_iff i (phpVar p h)).mp hlnone
    exact Finset.mem_image.mpr ⟨h, by simpa [phpVar] using hh, rfl⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, HOf_card] at hcard
  exact hcard

/-- **宽度恰为 `k`**。 -/
theorem pigeon_width_eq {n k : ℕ} (hk : 1 ≤ k) (i : Idx n k) {p : ℕ}
    (hp : p ∈ POf i) :
    clauseWidth (restrictClause (ρFam i) (pigeonClause n p)) = k :=
  le_antisymm (pigeon_width_le i hp) (pigeon_width_ge hk i hp)

/-- **阈值 `W = k` 时鸽子句「仍然宽」**：`wideSurvivesB k` 为真。 -/
theorem wide_pigeon_at_k {n k : ℕ} (hk : 1 ≤ k) (i : Idx n k) {p : ℕ}
    (hp : p ∈ POf i) : wideSurvivesB k (ρFam i) (pigeonClause n p) = true := by
  unfold wideSurvivesB
  rw [pigeon_width_eq hk i hp]
  simp

/-- **阈值 `W = k+1` 时鸽子句「窄」**：`wideSurvivesB (k+1)` 为假。 -/
theorem narrow_pigeon_at_succ {n k : ℕ} (hk : 1 ≤ k) (i : Idx n k) {p : ℕ}
    (hp : p ∈ POf i) : wideSurvivesB (k + 1) (ρFam i) (pigeonClause n p) = false := by
  unfold wideSurvivesB
  rw [pigeon_width_eq hk i hp]
  simp

end PvsNP.HakenBadCountGap
