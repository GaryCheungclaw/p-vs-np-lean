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
    具体读数（**纸面**，本文件未单独立定理：`4B2^t ≤ |ι|` 配 `B = wM/(k+1)`
    推出 `4·2^t·k·w ≤ n(n+1)`）：`n=8,k=2` 给 `2^t·w ≤ 9`、
    `n=12,k=3` 给 `2^t·w ≤ 13`，故 `t = 0`；最理想的 `w = n` 下 `t=1` 也已被
    `t1_fails_n8`/`t1_fails_n12` 机检否掉（`4·522·2 = 4176 > 2352`、
    `4·36300·2 = 290400 > 157300`）。**这条线一步都走不了**，不是包装问题，
    是结构族的 `|ι|` 太小。

  * **三段分解（B2 口径）在结构族上直接退化**：`μ` 一次降 `n-k`，
    `n-k ≥ 2` 时 `badSet2 = univ`、`¬ BadBound2`（§5b）——「降 ≥2」分支吞掉全族。
    旧口径 `badSet ⊆ noDropSet ∪ wideUnion` 在 B2 上失效的根源就在这里，
    不是计数能修的；本文件也没有沿用那条假的包含（§6 走的是 `hdrop` 下的等价改写
    `¬BadBound ⟺ 逐限制宽度 ≥ W`）。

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

open PvsNP.ProofAnalysis (ResProof IsRefutation proofSize Clause CNF ValidFrom)
open PvsNP.PHP (php phpVar phpVar_inj pigeonClause holeClause)
open PvsNP.ResolutionWidth (clauseWidth clauseVars mem_php_cases)
open PvsNP.ResolutionRestriction
  (restrictClause restrictCNF ClauseKilled mem_restrictClause mem_restrictCNF)
open PvsNP.HakenMeasure
  (Partial mu alive mem_alive pinned clausesOf noDropB wideSurvivesB isBadB
   noDropSet wideSet badSet mu_empty)
open PvsNP.HakenIterate (BadBound)
open PvsNP.HakenStructCount (pigeonSubsets holeSubsets family family_card
  card_P_contains card_H_contains survivor hitVar sum_survivor_le)
open PvsNP.HakenBadBoundCore (GoodB2 IsBadB2 isBadB2 badSet2 mem_badSet2
  isBadB2_true_iff_not_good BadBound2)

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

/-! ## §4 鸽子公理必在 `clausesOf π` 里 —— `W = k` 的致命一击

任何 `php n` 的反驳，其第一步的左父句是 `php n` 的公理；`Legal` 要求 pivot 的**正**文字
在该句里，而洞子句全是负文字，所以该公理是鸽子句。于是 `clausesOf π` 里必有一条
`pigeonClause n p`（`p < n+1`）。它限制后的宽度恰为 `k`（§3），故阈值 `W = k` 时
**所有**含 `p` 的结构限制都「仍然宽」；这样的 `(P,H)` 有 `C(n,k)·C(n,k)` 个。 -/

/-- `php n` 中含正文字的公有化出「有界鸽子句」（`mem_php_cases` 的有界版）。 -/
theorem exists_pigeon_bounded {n : ℕ} {c : Clause} (hc : c ∈ php n) {v : ℕ}
    (hv : (v, true) ∈ c) : ∃ p, p < n + 1 ∧ c = pigeonClause n p := by
  rcases mem_php_cases hc with ⟨p, hp, hpc⟩ | ⟨a, b, h, -, -, -, hpc⟩
  · exact ⟨p, hp, hpc⟩
  · rw [hpc] at hv
    simp [holeClause] at hv

/-- **鸽子公理在反驳里**：`∃ p < n+1, pigeonClause n p ∈ clausesOf π`。 -/
theorem exists_pigeonClause_mem_clausesOf {n : ℕ} {π : ResProof}
    (href : IsRefutation π (php n)) :
    ∃ p, p < n + 1 ∧ pigeonClause n p ∈ clausesOf π := by
  obtain ⟨hvalid, hlast⟩ := href
  cases π with
  | nil => simp [ResProof.lastOut] at hlast
  | cons s rest =>
      unfold ValidFrom at hvalid
      obtain ⟨hleg, hleft, -, -⟩ := hvalid
      obtain ⟨p, hp, hpc⟩ := exists_pigeon_bounded hleft hleg.1
      exact ⟨p, hp, by rw [← hpc]; simp [clausesOf]⟩

/-- **含 `p` 的结构限制数**：`C(n,k)·C(n,k)`（`P` 的 `p` 已定、其余 `C(n,k)` 种，乘 `H` 的 `C(n,k)` 种）。 -/
theorem card_POf_hits {n k : ℕ} {p : ℕ} (hp : p < n + 1) :
    (Finset.univ.filter (fun i : Idx n k => p ∈ i.1.1)).card = n.choose k * n.choose k := by
  rw [card_subtype_filter (family n k) (fun PH => p ∈ PH.1)]
  have hset : (family n k).filter (fun PH => p ∈ PH.1)
      = ((pigeonSubsets n k).filter (fun P => p ∈ P)) ×ˢ holeSubsets n k := by
    ext PH
    obtain ⟨P, H⟩ := PH
    simp only [family, Finset.mem_filter, Finset.mem_product]
    tauto
  rw [hset, Finset.card_product, card_P_contains hp]
  simp [holeSubsets]

/-- **`W = k` 时坏集至少 `C(n,k)²` 大**：`wideSet k` 在鸽子公理上装满 `p ∈ P` 的全部限制。 -/
theorem exists_wideSet_at_Wk_ge {n k : ℕ} (hk : 1 ≤ k) {π : ResProof}
    (href : IsRefutation π (php n)) :
    ∃ c ∈ clausesOf π, n.choose k * n.choose k ≤
      (wideSet k (fun i : Idx n k => ρFam i) c).card := by
  obtain ⟨p, hp, hc⟩ := exists_pigeonClause_mem_clausesOf href
  refine ⟨pigeonClause n p, hc, ?_⟩
  have hsub : (Finset.univ.filter (fun i : Idx n k => p ∈ POf i)) ⊆
      wideSet k (fun i : Idx n k => ρFam i) (pigeonClause n p) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [wideSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact wide_pigeon_at_k hk i hi
  calc n.choose k * n.choose k
      = (Finset.univ.filter (fun i : Idx n k => p ∈ i.1.1)).card := by rw [card_POf_hits hp]
    _ ≤ _ := Finset.card_le_card hsub


/-! ## §5 `W = k+1` 的计数：`hB` 成立（显式 `B`）

一次矩：`(k+1)·|wideSet c| ≤ Σ_i survivor(c)`，而 `Σ_i survivor ≤ |V|·C(n,k)C(n-1,k-1)`。
后者直接搬 `HakenStructCount.sum_survivor_le`（我们的索引是它的子类型，只差一次 `sum_attach`）。 -/

/-- 限制后子句的变元只在「`P × H` 以内的原变元」里。 -/
theorem clauseVars_restrict_subset {n k : ℕ} (i : Idx n k) (c : Clause) :
    clauseVars (restrictClause (ρFam i) c) ⊆
      (clauseVars c).filter (fun v => hitVar (POf i) (HOf i) v) := by
  intro v hv
  rw [clauseVars, List.mem_toFinset, List.mem_map] at hv
  obtain ⟨l, hl, rfl⟩ := hv
  obtain ⟨hlc, hlnone⟩ := (mem_restrictClause (ρFam i) c l).mp hl
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · rw [clauseVars, List.mem_toFinset, List.mem_map]
    exact ⟨l, hlc, rfl⟩
  · exact (ρFam_none_iff i l.1).mp hlnone

/-- **宽度 ≤ 存活变元数**。 -/
theorem width_le_survivor {n k : ℕ} (i : Idx n k) (c : Clause) :
    clauseWidth (restrictClause (ρFam i) c) ≤ survivor (clauseVars c) i.1 := by
  unfold survivor clauseWidth
  exact Finset.card_le_card (clauseVars_restrict_subset i c)

/-- **对子类型索引的一次矩**（搬运 `sum_survivor_le`）。 -/
theorem sum_survivor_idx {n k : ℕ} (hk : 1 ≤ k) (V : Finset ℕ) :
    ∑ i : Idx n k, survivor V i.1
      ≤ V.card * (n.choose k * (n - 1).choose (k - 1)) := by
  rw [show (Finset.univ : Finset (Idx n k)) = (family n k).attach from rfl]
  rw [Finset.sum_attach]
  exact sum_survivor_le n k hk V

/-- **逐子句 Markov 界**：`W · |wideSet c| ≤ 宽度 × C(n,k)C(n-1,k-1)`。 -/
theorem wideSet_card_mul_le {n k : ℕ} (hk : 1 ≤ k) (W : ℕ) (c : Clause) :
    W * (wideSet W (fun i : Idx n k => ρFam i) c).card
      ≤ clauseWidth c * (n.choose k * (n - 1).choose (k - 1)) := by
  have hterm : ∀ i ∈ wideSet W (fun i : Idx n k => ρFam i) c,
      W ≤ survivor (clauseVars c) i.1 := by
    intro i hi
    simp only [wideSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact le_trans (of_decide_eq_true hi) (width_le_survivor i c)
  calc W * (wideSet W (fun i : Idx n k => ρFam i) c).card
      = ∑ i ∈ wideSet W (fun i : Idx n k => ρFam i) c, W := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ wideSet W (fun i : Idx n k => ρFam i) c, survivor (clauseVars c) i.1 :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ i : Idx n k, survivor (clauseVars c) i.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _)
    _ ≤ clauseWidth c * (n.choose k * (n - 1).choose (k - 1)) := by
        rw [clauseWidth]; exact sum_survivor_idx hk (clauseVars c)

/-- 整条证明的最大子句宽（可在 `clausesOf π` 上算）。 -/
def maxClauseWidth (π : ResProof) : ℕ :=
  (clausesOf π).foldr (fun c m => max (clauseWidth c) m) 0

theorem le_foldr_max_width : ∀ (l : List Clause) (c : Clause), c ∈ l →
    clauseWidth c ≤ l.foldr (fun c m => max (clauseWidth c) m) 0 := by
  intro l
  induction l with
  | nil => intro c hc; simp at hc
  | cons d t ih =>
      intro c hc
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact le_max_left _ _
      · exact le_trans (ih c hc') (le_max_right _ _)

theorem clauseWidth_le_maxClauseWidth {π : ResProof} {c : Clause}
    (hc : c ∈ clausesOf π) : clauseWidth c ≤ maxClauseWidth π :=
  le_foldr_max_width (clausesOf π) c hc

/-- **`hB`（`W = k+1`，显式 `B`）**：每条子句的坏限制数 ≤ `(w·C(n,k)C(n-1,k-1))/(k+1)`。 -/
theorem hB_succ {n k : ℕ} (hk : 1 ≤ k) (π : ResProof) :
    ∀ c ∈ clausesOf π, (wideSet (k + 1) (fun i : Idx n k => ρFam i) c).card
      ≤ (maxClauseWidth π * (n.choose k * (n - 1).choose (k - 1))) / (k + 1) := by
  intro c hc
  have h1 := wideSet_card_mul_le (n := n) (k := k) hk (k + 1) c
  have h2 : (k + 1) * (wideSet (k + 1) (fun i : Idx n k => ρFam i) c).card
      ≤ maxClauseWidth π * (n.choose k * (n - 1).choose (k - 1)) :=
    le_trans h1 (Nat.mul_le_mul_right _ (clauseWidth_le_maxClauseWidth (π := π) hc))
  refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
  rwa [mul_comm]



/-! ## §5b B2（μ 恰降 1）口径在结构族上直接退化

`GoodB2` 的第一条是「μ 恰降 1」，而结构族一次降 `n - k`（`mu_drop_fam`）。
所以 `n - k ≥ 2` 时**每个** `i` 都是 B2-坏的：`badSet2 = univ`、`¬ BadBound2`。
三段分解（μ 没降 / 降 ≥2 / 降 1 但不窄或结构不保）里的「降 ≥2」分支吞掉全族——
`HakenBadBoundCore` 里「旧口径覆盖不到 badSet2」的严格包含见证，正是这种
「一次降 2」的限制。这不是计数能修的：结构族天生不是「逐层降 1」的族，
Haken 的归纳每步只降 1，所以 `(P,H)` 族不能直接当归纳链的载体。 -/

/-- 结构族一步降 `n - k`（不是 1）。 -/
theorem mu_drop_fam {n k : ℕ} (hk : 1 ≤ k) (i : Idx n k) :
    mu n (ρFam i) + (n - k) = mu n (fun _ => none) := by
  have hkn : k ≤ n := by
    have h := Finset.card_le_card (HOf_sub i)
    rw [HOf_card] at h
    simpa using h
  rw [mu_ρFam hk i, mu_empty]
  omega

/-- **`n - k ≥ 2` 时 `badSet2` 是满的**：`μ` 恰降 1 对每个 `i` 都假。 -/
theorem badSet2_univ_of_drop_ge_two {n k : ℕ} (hk : 1 ≤ k) (h2 : 2 ≤ n - k)
    (W : ℕ) (π : ResProof) :
    badSet2 n (fun _ => none) W π (fun i : Idx n k => ρFam i) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro i
  rw [mem_badSet2, isBadB2_true_iff_not_good]
  intro hg
  have h1 : mu n (ρFam i) + 1 = mu n (fun _ => none) := hg.1
  have h3 : mu n (ρFam i) = k + 1 := mu_ρFam hk i
  have h4 : mu n (fun _ => none) = n + 1 := mu_empty n
  omega

/-- `n - k ≥ 2` 时 `BadBound2` 对结构族恒假（坏界本身不成立）。 -/
theorem not_badBound2_fam {n k : ℕ} (hk : 1 ≤ k) (h2 : 2 ≤ n - k)
    (W : ℕ) (π : ResProof) :
    ¬ BadBound2 n (fun _ => none) W π (fun i : Idx n k => ρFam i) := by
  unfold BadBound2
  rw [badSet2_univ_of_drop_ge_two hk h2 W π, Finset.card_univ]
  exact lt_irrefl _

/-! ## §6 第三项（`hnotbad`）：它到底在说什么

`¬ BadBound` 是「坏集满员」。把 `isBadB` 的两个分支拆开（`hdrop` 让 `noDropB` 恒假），
它就**恰好**等价于「每个结构限制都有一条子句限制后仍 `≥ W` 宽」——即 Haken 的 G2
（残余公式的宽度下界）。这不是计数能给的，本文件只把它钉成等价形式，不假装证明。 -/

/-- `BadCountGap` 的阈值参数版（`W` 显式）。 -/
def BadCountGapW (n W B : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (ρf : ι → Partial) (π : ResProof) : Prop :=
  (∀ c ∈ clausesOf π, (wideSet W ρf c).card ≤ B) ∧
  (∀ i : ι, mu n (ρf i) < mu n (fun _ => none)) ∧
  ¬ BadBound n (fun _ => none) W π ρf

/-- **新版本**：阈值取 `W = k+1`（残余鸽子句宽度恰 `k`，故它算「窄」）。 -/
def BadCountGapSucc (n k B : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (ρf : ι → Partial) (π : ResProof) : Prop :=
  BadCountGapW n (k + 1) B ι ρf π

/-- **第三项的准确形状**：`hdrop` 之下，`¬ BadBound` ⟺ 逐限制的宽度下界 `≥ W`。 -/
theorem hnotbad_iff_wide {n W : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρf : ι → Partial} {π : ResProof}
    (hdrop : ∀ i : ι, mu n (ρf i) < mu n (fun _ => none)) :
    ¬ BadBound n (fun _ => none) W π ρf ↔
      ∀ i : ι, ∃ c ∈ clausesOf π, W ≤ clauseWidth (restrictClause (ρf i) c) := by
  constructor
  · intro hnb i
    unfold BadBound at hnb
    have hge : Fintype.card ι ≤ (badSet n (fun _ => none) W π ρf).card :=
      Nat.le_of_not_lt hnb
    have hmem : i ∈ badSet n (fun _ => none) W π ρf := by
      by_contra hi
      have hsub : badSet n (fun _ => none) W π ρf ⊆ Finset.univ.erase i := by
        intro j hj
        exact Finset.mem_erase.mpr ⟨fun hji => hi (hji ▸ hj), Finset.mem_univ j⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at hc
      have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
      omega
    simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hnd : noDropB n (fun _ => none) (ρf i) = false := by
      simp [noDropB, hdrop i]
    have hany : (clausesOf π).any (fun c => wideSurvivesB W (ρf i) c) = true := by
      simpa [isBadB, hnd] using hmem
    obtain ⟨c, hc, hw⟩ := List.any_eq_true.mp hany
    exact ⟨c, hc, of_decide_eq_true hw⟩
  · intro hw hbad
    have hfull : badSet n (fun _ => none) W π ρf = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      obtain ⟨c, hc, hle⟩ := hw i
      have hwd : wideSurvivesB W (ρf i) c = true := by
        unfold wideSurvivesB
        exact decide_eq_true hle
      have h1 : (clausesOf π).any (fun c => wideSurvivesB W (ρf i) c) = true :=
        List.any_eq_true.mpr ⟨c, hc, hwd⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [isBadB, h1]⟩
    unfold BadBound at hbad
    rw [hfull, Finset.card_univ] at hbad
    exact absurd hbad (lt_irrefl _)

/-- **`BadCountGapSucc` 的展开**：`hB ∧ hdrop ∧ 宽度下界`。第三项就是 G2@`k+1`。 -/
theorem badCountGapSucc_iff {n k B : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρf : ι → Partial} {π : ResProof} :
    BadCountGapSucc n k B ι ρf π ↔
      (∀ c ∈ clausesOf π, (wideSet (k + 1) ρf c).card ≤ B) ∧
      (∀ i : ι, mu n (ρf i) < mu n (fun _ => none)) ∧
      (∀ i : ι, ∃ c ∈ clausesOf π, k + 1 ≤ clauseWidth (restrictClause (ρf i) c)) := by
  unfold BadCountGapSucc BadCountGapW
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (hnotbad_iff_wide h2).mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (hnotbad_iff_wide h2).mpr h3⟩

/-- **`BadCountGapSucc` 的形状是对的**：照抄 `HakenIterate` 主定理，能直接消费它。 -/
theorem size_lower_of_badCountGapSucc {n k B t : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρf : ι → Partial} {π : ResProof}
    (href : IsRefutation π (php n))
    (hgap : BadCountGapSucc n k B ι ρf π)
    (hcard : 4 * B * 2 ^ t ≤ Fintype.card ι) (hpos : 0 < B) :
    2 ^ t ≤ proofSize π := by
  obtain ⟨hB, hdrop, hnotbad⟩ := hgap
  exact PvsNP.HakenIterate.size_lower_of_iteration n (fun _ => none) (k + 1) (php n) π ρf
    href hdrop hB hcard hpos hnotbad

/-! ## §7 阈值算术：结构族 + union bound 一步都走不了

`|ι| / B ≈ n(n+1)/(k·w)`（`w` = 最大子句宽）。任何 `php n` 的反驳都有宽度 `≥ n`
（`php_width_ge`），所以最理想的情况是 `w = n`，此时（**纸面**）`4·2^t ≤ (n+1)/k`；
`k ≥ n/4` 时右边 `≤ 4(1+1/n) < 8`，`t = 1` 都过不去 —— 这一步本文件没有立成
一般定理（除法取整的 `±1` 边界），只保留 §8 的 `n=8/12` 机检实例。**结构族太小**：
`|ι| ≈ C(n+1,k+1)C(n,k)`（指数底数约 `2^{2H(k/n)}`），而 `B ≈ C(n,k)C(n-1,k-1)`，
两者同阶 —— 比值只有 `n(n+1)/(kw) ≈ 4`，与 iid 族的 `(3/2)^W` 差一个指数因子。
这不是参数没调好，是这条路线本身不够。 -/

/-- `(k+1)·C(n+1,k+1) = (n+1)·C(n,k)`。 -/
theorem choose_succ_mul (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  rw [mul_comm, Nat.add_one_mul_choose_eq]

/-- `n·C(n-1,k-1) = k·C(n,k)`（`choose_mul` 取 `s = 1`）。 -/
theorem choose_pred_mul {n k : ℕ} (hk : 1 ≤ k) :
    n * (n - 1).choose (k - 1) = k * n.choose k := by
  have h := Nat.choose_mul (n := n) (k := k) (s := 1) hk
  rw [Nat.choose_one_right, Nat.choose_one_right] at h
  rw [mul_comm] at h
  exact h.symm

/-- **族基数 × `(k+1)`**：`(k+1)·|ι| = (n+1)·C(n,k)²`。 -/
theorem idx_card_mul (n k : ℕ) :
    (k + 1) * Fintype.card (Idx n k) = (n + 1) * (n.choose k * n.choose k) := by
  rw [card_idx]
  calc (k + 1) * ((n + 1).choose (k + 1) * n.choose k)
      = ((k + 1) * (n + 1).choose (k + 1)) * n.choose k := (Nat.mul_assoc _ _ _).symm
    _ = ((n + 1) * n.choose k) * n.choose k := by rw [choose_succ_mul]
    _ = (n + 1) * (n.choose k * n.choose k) := Nat.mul_assoc _ _ _

/-- **`n·M = k·C(n,k)²`**（`M = C(n,k)C(n-1,k-1)`）。 -/
theorem M_mul {n k : ℕ} (hk : 1 ≤ k) :
    n * (n.choose k * (n - 1).choose (k - 1)) = k * (n.choose k * n.choose k) := by
  have h := choose_pred_mul (n := n) hk
  calc n * (n.choose k * (n - 1).choose (k - 1))
      = n.choose k * (n * (n - 1).choose (k - 1)) := by ring
    _ = n.choose k * (k * n.choose k) := by rw [h]
    _ = k * (n.choose k * n.choose k) := by ring

/-- **比值恒等式（无除法形式）**：`n(n+1)·M = k(k+1)·|ι|`，即 `|ι|/M = n(n+1)/(k(k+1))`。
    配合 `B ≈ w·M/(k+1)` 得 `|ι|/B ≈ n(n+1)/(k·w)` —— 只有 `~4`（`w ≥ n`、`k ≈ n/4`），
    与 iid 族的 `(3/2)^W` 差一个指数；这就是「结构族不够」的算术原因。
    （一般 `k` 的 `4·2^t ≤ (n+1)/k` 这一步本文件没有单独证，只给 §8 的 `n=8/12` 机检实例。） -/
theorem ratio_identity {n k : ℕ} (hk : 1 ≤ k) :
    n * (n + 1) * (n.choose k * (n - 1).choose (k - 1)) = k * (k + 1) * Fintype.card (Idx n k) := by
  have h1 := idx_card_mul n k
  have h2 := M_mul (n := n) (k := k) hk
  calc n * (n + 1) * (n.choose k * (n - 1).choose (k - 1))
      = (n + 1) * (n * (n.choose k * (n - 1).choose (k - 1))) := by ring
    _ = (n + 1) * (k * (n.choose k * n.choose k)) := by rw [h2]
    _ = k * ((n + 1) * (n.choose k * n.choose k)) := by ring
    _ = k * ((k + 1) * Fintype.card (Idx n k)) := by rw [h1]
    _ = k * (k + 1) * Fintype.card (Idx n k) := (Nat.mul_assoc _ _ _).symm

/-- **`W = k` 的版本不可满足**：`hB`（`W = k`）迫使 `B ≥ C(n,k)²`，
    于是 `4·B·2^t ≤ |ι|` 与 `t ≥ 1`（`k ≥ 2`、`n ≤ 4k`）不相容。 -/
theorem no_threshold_at_Wk {n k t B : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) (hk4 : n ≤ 4 * k)
    (ht : 1 ≤ t) {π : ResProof} (href : IsRefutation π (php n))
    (hB : ∀ c ∈ clausesOf π, (wideSet k (fun i : Idx n k => ρFam i) c).card ≤ B) :
    ¬ (4 * B * 2 ^ t ≤ Fintype.card (Idx n k)) := by
  obtain ⟨c, hc, hge⟩ := exists_wideSet_at_Wk_ge (n := n) (k := k) (by omega) href
  have hBge : n.choose k * n.choose k ≤ B := le_trans hge (hB c hc)
  intro hcard
  set C := n.choose k with hC
  have hCpos : 0 < C := Nat.choose_pos hkn
  have h1 : 4 * (C * C) * 2 ^ t ≤ (n + 1).choose (k + 1) * C := by
    calc 4 * (C * C) * 2 ^ t ≤ 4 * B * 2 ^ t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hBge)
      _ ≤ Fintype.card (Idx n k) := hcard
      _ = (n + 1).choose (k + 1) * C := by rw [hC, card_idx]
  have h2 : 4 * C * 2 ^ t ≤ (n + 1).choose (k + 1) := by
    have h := h1
    rw [show 4 * (C * C) * 2 ^ t = (4 * C * 2 ^ t) * C from by ring] at h
    exact Nat.le_of_mul_le_mul_right h hCpos
  have h3 : (k + 1) * (4 * 2 ^ t) ≤ n + 1 := by
    have h := Nat.mul_le_mul_left (k + 1) h2
    rw [choose_succ_mul] at h
    rw [show (k + 1) * (4 * C * 2 ^ t) = ((k + 1) * (4 * 2 ^ t)) * C from by ring] at h
    exact Nat.le_of_mul_le_mul_right h hCpos
  have h4 : (k + 1) * (4 * 2 ^ t) ≤ (k + 1) * 4 := by
    calc (k + 1) * (4 * 2 ^ t) ≤ n + 1 := h3
      _ ≤ 4 * (k + 1) := by omega
      _ = (k + 1) * 4 := by ring
  have h5 : 4 * 2 ^ t ≤ 4 := Nat.le_of_mul_le_mul_left h4 (by omega)
  have h6 : 2 ^ t ≤ 1 := by
    have h5' : 2 ^ t * 4 ≤ 1 * 4 := by
      rw [mul_comm (2 ^ t) 4, one_mul]
      exact h5
    exact Nat.le_of_mul_le_mul_right h5' (by norm_num)
  have h7 : 2 ≤ 2 ^ t := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  omega

/-! ## §8 读数（数字，不是证明） -/

-- `ρFam` 的 μ 读数：`n = 8` 上任意 `(P,H)` 都给 `k+1`
#eval mu 8 (ρFam (⟨({0, 1, 2}, {0, 1}), by native_decide⟩ : Idx 8 2))
-- 族基数与两个具体阈值：`n = 8, k = 2`、`n = 12, k = 3`
#eval (Nat.choose (8+1) (2+1) * Nat.choose 8 2, Nat.choose (12+1) (3+1) * Nat.choose 12 3)

/-- `n = 8, k = 2`：`w = n`（最理想的窄反驳）时 `B = (8·28·7)/3 = 522`，
    `4·B·2 = 4176 > 2352 = |ι|` —— **`t = 1` 都不行**。 -/
theorem t1_fails_n8 :
    4 * ((8 * (Nat.choose 8 2 * Nat.choose (8 - 1) (2 - 1))) / (2 + 1)) * 2 ^ 1
      > (8 + 1).choose (2 + 1) * Nat.choose 8 2 := by native_decide

/-- `n = 12, k = 3`：`w = n` 时 `B = (12·220·55)/4 = 36300`，
    `4·B·2 = 290400 > 157300 = |ι|` —— 同样 `t = 1` 不行。 -/
theorem t1_fails_n12 :
    4 * ((12 * (Nat.choose 12 3 * Nat.choose (12 - 1) (3 - 1))) / (3 + 1)) * 2 ^ 1
      > (12 + 1).choose (3 + 1) * Nat.choose 12 3 := by native_decide

/-- `W = k` 的死法（`n = 8, k = 2`）：`B ≥ C(8,2)² = 784`，`4·784·2 = 6272 > 2352`。 -/
theorem t1_fails_Wk_n8 : 4 * (Nat.choose 8 2 * Nat.choose 8 2) * 2 ^ 1 > (8 + 1).choose (2 + 1) * Nat.choose 8 2 := by
  native_decide


end PvsNP.HakenBadCountGap
