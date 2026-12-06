/-
  PvsNP/HakenUnitStepFam.lean — 「μ 逐层恰降 1」的单步限制族

  `HakenBadCountGap.§5b` 的判决：结构族 `(P,H)`（`ρFam`）**一步降 `n-k`**，
  故 `n-k ≥ 2` 时「μ 恰降 1」对每个成员都假、`badSet2 = univ`，Haken 归纳
  （每步降 1）用不了它。这不是计数能修的，是族的形状问题。本文件造形状对的族
  `unitFam n k`：每个成员在 `unitBase` 上**只多一格 `true`**（钉一只鸽子到一个洞），
  于是 `μ` 恰降 1，而残余仍**逐字**含 `php k`。

  ## 为什么单钉一格还能逐字保留 `php k`

  `ρS k`（=`StructAt n k`）让留鸽 `p ≤ k` 的洞 `h ≥ k` 全钉 `false`，故其鸽子句
  限制后恰是 `pigeonClause k p`。单步族取

      unitBase k p    := ρS k 把多余鸽 `p` 的专属针（`p ↦ p-1`）放回未定
      unitRho  k p h0 := unitBase k p 再把 `(p, h0)` 一格钉成 `true`

  行 `q ≤ k` 没被碰 ⇒ `php k` 每条公理逐字保留；`p > k` 的鸽子句本不属于 `php k`，
  被新针（或原专属针）整句满足。故 `μ` 从 `k+2` 降到 `k+1`（**恰降 1**），
  而 `php k` 的 `k+1` 只鸽子一只不少（正好够 `embeds_le_mu` 的下界）。

  `h0 = p-1` 的成员逐字等于 `ρS k`（`unitRho_designated`），故旧结构族是本族特例、
  `embeds_of_struct` 接得上；其余 `h0` 使 `StructAt` 失效（`extraTrue` 要求钉在
  `p-1`），但嵌入仍成立，故 §4 直接证。

  ## 层与层的边界（不包装）

  本族是**每层一族**：固定 `k`，成员 `μ = k+1`、残余含 `php k`。从第 `k` 层到
  `k-1` 层还要把「行 `q ≤ k-1`、洞 `k-1`」这 `k` 格 `none → false`——正是结构族
  `n-k` 大步的来源。不声称单针能跨层，只声称**层内下降恰为 1**。

  ## 坏集（直接在本族上过滤，不借旧 `badSet` 包含）

  * `badStep`（μ 不恰降 1）：机检为**空**；对比结构族 `badSet2 = univ`。
  * `badWide W c`（`c` 限制后仍 ≥ W 宽），取 `c` = 鸽子公理：`W = k` 时**整族都宽**
    （100% > 1/3，旧阈值不可用）；`W = k+1` 时**空**。洞句同读数（k ≥ 2 空；
    k = 1 时宽 2 = k+1 整族宽——`php 1` 的真障碍）。
  * 诚实边界：数的是 `php k` 的**公理**；反驳 `π` 里行 `> k` 的子句取决于 `π`，不数。

  零 `sorry` / 零新增 `axiom`；只读 import 三个既有模块；只写本文件。
-/
import PvsNP.HakenBadCountGap
import PvsNP.HakenResidualInv
import PvsNP.HakenStructCount

set_option linter.unusedVariables false
set_option maxHeartbeats 400000

namespace PvsNP.HakenUnitStepFam

open PvsNP.ProofAnalysis (Clause)
open PvsNP.PHP (php phpVar phpVar_inj pigeonClause holeClause
  pigeonClause_mem_php holeClause_mem_php)
open PvsNP.HakenMeasure (Partial mu alive mem_alive pinned)
open PvsNP.ResolutionWidth (clauseWidth mem_php_cases)
open PvsNP.ResolutionRestriction
  (ClauseKilled restrictClause restrictCNF mem_restrictCNF)
open PvsNP.HakenStructRestrict
  (ρS ρS_mem ρS_mem_ge ρS_extra_true ρS_extra_false filter_range_lt)
open PvsNP.HakenResidualInv (EmbedsPhp StructAt embeds_of_struct structAt_rhoS)

/-- 第一分量不同 ⇒ `phpVar` 不同。 -/
theorem phpVar_ne_of_fst_ne {p q h h' : ℕ} (hpq : q ≠ p) :
    phpVar q h' ≠ phpVar p h :=
  fun hv => hpq (phpVar_inj hv).1

/-! ## §1 单步族的两个限制与基本读数 -/

/-- **钉之前**：`ρS k` 把多余鸽 `p` 的专属针 `(p, p-1)` 放回未定，其余不动。 -/
def unitBase (k p : ℕ) : Partial :=
  fun v => if v = phpVar p (p - 1) then none else ρS k v

/-- **单步**：在 `unitBase` 上只把 `(p, h0)` 一格钉成 `true`。 -/
def unitRho (k p h0 : ℕ) : Partial :=
  fun v => if v = phpVar p h0 then some true else unitBase k p v

theorem unitBase_eq_of_ne {k p v : ℕ} (hv : v ≠ phpVar p (p - 1)) :
    unitBase k p v = ρS k v := by
  unfold unitBase; simp [hv]

theorem unitBase_at {k p : ℕ} : unitBase k p (phpVar p (p - 1)) = none := by
  unfold unitBase; simp
theorem unitRho_pin {k p h0 : ℕ} : unitRho k p h0 (phpVar p h0) = some true := by
  unfold unitRho; simp
theorem unitRho_eq_base {k p h0 v : ℕ} (hv : v ≠ phpVar p h0) :
    unitRho k p h0 v = unitBase k p v := by
  unfold unitRho; simp [hv]

/-- 两处都不碰时退回 `ρS k`。 -/
theorem unitRho_eq_rhoS {k p h0 v : ℕ}
    (h1 : v ≠ phpVar p h0) (h2 : v ≠ phpVar p (p - 1)) :
    unitRho k p h0 v = ρS k v := by
  rw [unitRho_eq_base h1, unitBase_eq_of_ne h2]

/-! ## §2 结构读数：留鸽的行原封不动（`none` / `false`） -/

/-- 留鸽 `q ≤ k`：洞 `h < k` 不赋值、`h ≥ k` 钉 `false`（后者就是边界）。 -/
theorem unitRho_free {k p h0 q h : ℕ} (hkp : k < p) (hq : q ≤ k) (hh : h < k) :
    unitRho k p h0 (phpVar q h) = none := by
  have hqp : q ≠ p := by omega
  exact (unitRho_eq_rhoS (phpVar_ne_of_fst_ne hqp) (phpVar_ne_of_fst_ne hqp)).trans
    (ρS_mem hq hh)

theorem unitRho_false {k p h0 q h : ℕ} (hkp : k < p) (hq : q ≤ k) (hh : k ≤ h) :
    unitRho k p h0 (phpVar q h) = some false := by
  have hqp : q ≠ p := by omega
  exact (unitRho_eq_rhoS (phpVar_ne_of_fst_ne hqp) (phpVar_ne_of_fst_ne hqp)).trans
    (ρS_mem_ge hq hh)

theorem unitBase_free {k p q h : ℕ} (hkp : k < p) (hq : q ≤ k) (hh : h < k) :
    unitBase k p (phpVar q h) = none := by
  have hqp : q ≠ p := by omega
  exact (unitBase_eq_of_ne (phpVar_ne_of_fst_ne hqp)).trans (ρS_mem hq hh)

theorem unitBase_false {k p q h : ℕ} (hkp : k < p) (hq : q ≤ k) (hh : k ≤ h) :
    unitBase k p (phpVar q h) = some false := by
  have hqp : q ≠ p := by omega
  exact (unitBase_eq_of_ne (phpVar_ne_of_fst_ne hqp)).trans (ρS_mem_ge hq hh)

/-- 多余鸽自己的行（`unitBase`）：专属洞归 `none`，其余 `false`。 -/
theorem unitBase_row_tail {k p h : ℕ} (hkp : k < p) (hh : h ≠ p - 1) :
    unitBase k p (phpVar p h) = some false := by
  have hne : phpVar p h ≠ phpVar p (p - 1) := fun hv => hh (phpVar_inj hv).2
  exact (unitBase_eq_of_ne hne).trans (ρS_extra_false hkp hh)

/-! ## §3 测度：`μ(unitRho) = k+1`、`μ(unitBase) = k+2`（恰降 1） -/

/-- 单步后活鸽**恰是** `{0,…,k}`。 -/
theorem unitRho_alive {k p h0 n : ℕ} (hkp : k < p) (hpn : p ≤ n) (hh0 : h0 < n) :
    alive n (unitRho k p h0) = Finset.range (k + 1) := by
  ext q
  rw [mem_alive, Finset.mem_range]
  constructor
  · rintro ⟨hq1, hnp⟩
    by_contra hqk
    have hkq : k < q := by omega
    by_cases hqp : q = p
    · exact hnp ⟨h0, hh0, by rw [hqp]; exact unitRho_pin⟩
    · refine hnp ⟨q - 1, by omega, ?_⟩
      exact (unitRho_eq_rhoS (phpVar_ne_of_fst_ne hqp) (phpVar_ne_of_fst_ne hqp)).trans
        (ρS_extra_true hkq)
  · intro hqk
    have hqk' : q ≤ k := by omega
    refine ⟨by omega, ?_⟩
    rintro ⟨h, _hh, hv⟩
    rcases Nat.lt_or_ge h k with hlt | hge
    · rw [unitRho_free hkp hqk' hlt] at hv
      exact absurd hv (by simp)
    · rw [unitRho_false hkp hqk' hge] at hv
      exact absurd hv (by simp)

theorem unitRho_mu {k p h0 n : ℕ} (hkp : k < p) (hpn : p ≤ n) (hh0 : h0 < n) :
    mu n (unitRho k p h0) = k + 1 := by
  unfold mu
  rw [unitRho_alive hkp hpn hh0, Finset.card_range]

/-- 钉之前活鸽恰是 `{0,…,k} ∪ {p}`。 -/
theorem unitBase_alive {k p n : ℕ} (hkp : k < p) (hpn : p ≤ n) :
    alive n (unitBase k p) = insert p (Finset.range (k + 1)) := by
  ext q
  rw [mem_alive, Finset.mem_insert, Finset.mem_range]
  constructor
  · rintro ⟨hq1, hnp⟩
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hqp, hqk⟩ := hcon
    have hkq : k < q := by omega
    refine hnp ⟨q - 1, by omega, ?_⟩
    exact (unitBase_eq_of_ne (phpVar_ne_of_fst_ne hqp)).trans (ρS_extra_true hkq)
  · intro hmem
    rcases hmem with heq | hqk
    · refine ⟨by omega, ?_⟩
      rintro ⟨h, _hh, hv⟩
      rw [heq] at hv
      by_cases hpe : h = p - 1
      · rw [hpe, unitBase_at] at hv
        exact absurd hv (by simp)
      · rw [unitBase_row_tail hkp hpe] at hv
        exact absurd hv (by simp)
    · have hqk' : q ≤ k := by omega
      refine ⟨by omega, ?_⟩
      rintro ⟨h, _hh, hv⟩
      rcases Nat.lt_or_ge h k with hlt | hge
      · rw [unitBase_free hkp hqk' hlt] at hv
        exact absurd hv (by simp)
      · rw [unitBase_false hkp hqk' hge] at hv
        exact absurd hv (by simp)

theorem unitBase_mu {k p n : ℕ} (hkp : k < p) (hpn : p ≤ n) :
    mu n (unitBase k p) = k + 2 := by
  unfold mu
  rw [unitBase_alive hkp hpn,
    Finset.card_insert_of_notMem (by rw [Finset.mem_range]; omega),
    Finset.card_range]

/-- **主目标①：`μ` 恰降 1**（`ρ₀ = unitBase`，`μ(ρ₀) = μ(ρ) + 1`）。 -/
theorem unit_mu_drop {k p h0 n : ℕ} (hkp : k < p) (hpn : p ≤ n) (hh0 : h0 < n) :
    mu n (unitBase k p) = mu n (unitRho k p h0) + 1 := by
  rw [unitBase_mu hkp hpn, unitRho_mu hkp hpn hh0]

/-! ## §4 残余逐字含 `php k` -/

/-- 留鸽 `q ≤ k` 的鸽子句限制后**逐字**是 `pigeonClause k q`（行读数的直接后果）。 -/
theorem unitRho_pigeon_clause {k p h0 n q : ℕ} (hkp : k < p) (hkn : k ≤ n)
    (hq : q ≤ k) :
    restrictClause (unitRho k p h0) (pigeonClause n q) = pigeonClause k q := by
  rw [PvsNP.HakenBipolar.restrictClause_pigeonClause]
  have hpred : (List.range n).filter (fun h => (unitRho k p h0 (phpVar q h)).isNone)
      = (List.range n).filter (fun h => decide (h < k)) := by
    apply List.filter_congr
    intro h hmem
    have hn : h < n := List.mem_range.mp hmem
    by_cases hlt : h < k
    · rw [unitRho_free hkp hq hlt]; simp [hlt]
    · rw [unitRho_false hkp hq (by omega)]; simp [hlt]
  rw [hpred, filter_range_lt hkn]
  rfl

/-- 留鸽的鸽子句没被满足。 -/
theorem unitRho_pigeon_notKilled {k p h0 n q : ℕ} (hkp : k < p) (hq : q ≤ k) :
    ¬ ClauseKilled (unitRho k p h0) (pigeonClause n q) := by
  rintro ⟨l, hl, hv⟩
  obtain ⟨h, _hh, rfl⟩ := List.mem_map.mp hl
  rcases Nat.lt_or_ge h k with hlt | hge
  · rw [unitRho_free hkp hq hlt] at hv; simp at hv
  · rw [unitRho_false hkp hq hge] at hv; simp at hv

/-- 两只留鸽、留下洞的洞句逐字不变；且没被满足。 -/
theorem unitRho_hole_unchanged {k p h0 a b h : ℕ} (hkp : k < p)
    (ha : a ≤ k) (hb : b ≤ k) (hh : h < k) :
    restrictClause (unitRho k p h0) (holeClause a b h) = holeClause a b h := by
  apply List.filter_eq_self.mpr
  intro l hl
  simp only [holeClause, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl
  · simp [unitRho_free hkp ha hh]
  · simp [unitRho_free hkp hb hh]

theorem unitRho_hole_notKilled {k p h0 a b h : ℕ} (hkp : k < p)
    (ha : a ≤ k) (hb : b ≤ k) (hh : h < k) :
    ¬ ClauseKilled (unitRho k p h0) (holeClause a b h) := by
  rintro ⟨l, hl, hv⟩
  simp only [holeClause, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl
  · rw [unitRho_free hkp ha hh] at hv; simp at hv
  · rw [unitRho_free hkp hb hh] at hv; simp at hv

/-- **主目标②：残余逐字嵌入 `php k`**（对**任意** `h0`，不需要 `StructAt`）。 -/
theorem unitRho_embeds {k p h0 n : ℕ} (hkp : k < p) (hkn : k ≤ n) :
    EmbedsPhp n k (unitRho k p h0) := by
  intro c hc
  rw [mem_restrictCNF]
  rcases mem_php_cases hc with ⟨q, hq, rfl⟩ | ⟨a, b, h, hab, hb, hn, rfl⟩
  · exact ⟨pigeonClause n q, pigeonClause_mem_php (by omega),
      unitRho_pigeon_notKilled hkp (by omega),
      (unitRho_pigeon_clause hkp hkn (by omega)).symm⟩
  · exact ⟨holeClause a b h, holeClause_mem_php (by omega) (by omega) hab (by omega),
      unitRho_hole_notKilled hkp (by omega) (by omega) (by omega),
      (unitRho_hole_unchanged hkp (by omega) (by omega) (by omega)).symm⟩

/-! ## §4b `php k` 公理宽度：`clauseWidth (pigeonClause k q) = k` -/
theorem clauseWidth_pigeonClause (k q : ℕ) : clauseWidth (pigeonClause k q) = k := by
  have h := PvsNP.HakenBipolar.pigeonClause_width_eq (fun _ => none) k q
  have h1 : restrictClause (fun _ => none) (pigeonClause k q) = pigeonClause k q := by
    simp [restrictClause]
  have h2 : PvsNP.HakenBipolar.assignedPigeon (fun _ => none) k q = 0 := by
    simp [PvsNP.HakenBipolar.assignedPigeon]
  rw [h1, h2] at h
  simpa using h

/-! ## §5 与旧结构族的接口：`h0 = p-1` 那一个成员就是 `ρS k` -/
theorem unitRho_designated {k p : ℕ} (hkp : k < p) :
    unitRho k p (p - 1) = ρS k := by
  funext v
  by_cases h : v = phpVar p (p - 1)
  · rw [h, unitRho_pin, ρS_extra_true hkp]
  · rw [unitRho_eq_base h, unitBase_eq_of_ne h]

/-- **特例走 `embeds_of_struct`**：`p = k+1`、`h0 = k` 的成员就是 `ρS k`。 -/
theorem unit_embeds_via_struct {k n : ℕ} (hkn : k ≤ n) :
    EmbedsPhp n k (unitRho k (k + 1) k) := by
  have h1 : EmbedsPhp n k (ρS k) := embeds_of_struct hkn (structAt_rhoS n k)
  have h2 : unitRho k (k + 1) ((k + 1) - 1) = ρS k := unitRho_designated (by omega)
  rw [Nat.succ_sub_one] at h2
  rwa [h2]

/-! ## §6 族：`(p, h0)` 网格、基数、逐成员读数 -/

/-- 单步族的索引：`p ∈ {k+1,…,n}`（钉哪只多余鸽）、`h0 ∈ {0,…,n-1}`（钉到哪个洞）。 -/
def unitFam (n k : ℕ) : Finset (ℕ × ℕ) := Finset.Icc (k + 1) n ×ˢ Finset.range n

theorem mem_unitFam {n k : ℕ} {i : ℕ × ℕ} :
    i ∈ unitFam n k ↔ k + 1 ≤ i.1 ∧ i.1 ≤ n ∧ i.2 < n := by
  simp only [unitFam, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-- **族基数**：`(n - k) * n`（索引集；`h0 = p-1` 的 `n-k` 个成员都塌成 `ρS k`）。 -/
theorem unitFam_card {n k : ℕ} (hkn : k ≤ n) :
    (unitFam n k).card = (n - k) * n := by
  rw [unitFam, Finset.card_product, Finset.card_range, Nat.card_Icc]
  have hsub : n + 1 - (k + 1) = n - k := by omega
  rw [hsub]

/-- 逐成员：`μ` 恰降 1。 -/
theorem unitFam_mu_drop {n k : ℕ} (hkn : k ≤ n) {i : ℕ × ℕ} (hi : i ∈ unitFam n k) :
    mu n (unitBase k i.1) = mu n (unitRho k i.1 i.2) + 1 := by
  rw [mem_unitFam] at hi
  exact unit_mu_drop (by omega) hi.2.1 hi.2.2

/-- 逐成员：残余逐字嵌入 `php k`。 -/
theorem unitFam_embeds {n k : ℕ} (hkn : k ≤ n) {i : ℕ × ℕ} (hi : i ∈ unitFam n k) :
    EmbedsPhp n k (unitRho k i.1 i.2) := by
  rw [mem_unitFam] at hi
  exact unitRho_embeds (by omega) hkn

/-! ## §7 坏集：直接在本族上过滤（不借旧 `badSet` 包含） -/

/-- 「`μ` 不恰降 1」的成员集。 -/
def badStep (n k : ℕ) : Finset (ℕ × ℕ) :=
  (unitFam n k).filter (fun i => ¬ (mu n (unitBase k i.1) = mu n (unitRho k i.1 i.2) + 1))

/-- **`badStep` 为空**：对比结构族 `badSet2 = univ`（`HakenBadCountGap.§5b`）。 -/
theorem badStep_empty {n k : ℕ} (hkn : k ≤ n) : badStep n k = ∅ := by
  unfold badStep
  refine Finset.filter_false_of_mem ?_
  intro i hi
  rw [mem_unitFam] at hi
  exact not_not.mpr (unit_mu_drop (by omega) hi.2.1 hi.2.2)

/-- 宽坏集：子句 `c` 限制后仍 `≥ W` 宽的成员。 -/
def badWide (n k W : ℕ) (c : Clause) : Finset (ℕ × ℕ) :=
  (unitFam n k).filter (fun i => W ≤ clauseWidth (restrictClause (unitRho k i.1 i.2) c))

/-- 鸽子公理在族上的宽度恰是 `k`。 -/
theorem unitRho_pigeon_width {k p h0 n q : ℕ} (hkp : k < p) (hkn : k ≤ n)
    (hq : q ≤ k) :
    clauseWidth (restrictClause (unitRho k p h0) (pigeonClause n q)) = k := by
  rw [unitRho_pigeon_clause hkp hkn hq, clauseWidth_pigeonClause]

/-- **旧阈值 `W = k`：鸽子公理使整族都宽**（100% > 1/3，这就是 `W=k` 不可用的原因）。 -/
theorem badWide_pigeon_at_Wk {n k q : ℕ} (hkn : k ≤ n) (hq : q ≤ k) :
    badWide n k k (pigeonClause n q) = unitFam n k := by
  unfold badWide
  refine Finset.filter_true_of_mem ?_
  intro i hi
  rw [mem_unitFam] at hi
  show k ≤ clauseWidth (restrictClause (unitRho k i.1 i.2) (pigeonClause n q))
  rw [unitRho_pigeon_width (by omega) hkn hq]

/-- **新阈值 `W = k+1`：鸽子公理在整族上都窄**（0% ≤ 1/3）。 -/
theorem badWide_pigeon_at_succ_empty {n k q : ℕ} (hkn : k ≤ n) (hq : q ≤ k) :
    badWide n k (k + 1) (pigeonClause n q) = ∅ := by
  unfold badWide
  refine Finset.filter_false_of_mem ?_
  intro i hi
  rw [mem_unitFam] at hi
  rw [unitRho_pigeon_width (by omega) hkn hq]
  omega

/-! ## §8 具体读数：`n = 8`、`n = 12` -/

-- 族基数（应为 48 / 108）与「μ 恰降 1」在全族上的通过数（应等于族基数）。
#eval (unitFam 8 2).card
#eval (unitFam 12 3).card
#eval ((unitFam 8 2).filter (fun i => mu 8 (unitRho 2 i.1 i.2) + 1 == mu 8 (unitBase 2 i.1))).card
#eval ((unitFam 12 3).filter (fun i => mu 12 (unitRho 3 i.1 i.2) + 1 == mu 12 (unitBase 3 i.1))).card
-- 逐成员嵌入读数（应全为 true；用 `List.range` 枚举，避开 `Finset.toList` 的不可计算性）。
#eval (List.range (8 - 2)).all (fun t => (List.range 8).all (fun h0 =>
  let r := restrictCNF (unitRho 2 (3 + t) h0) (php 8)
  (php 2).all (fun c => r.any (fun d => decide (c = d)))))
#eval (List.range (12 - 3)).all (fun t => (List.range 12).all (fun h0 =>
  let r := restrictCNF (unitRho 3 (4 + t) h0) (php 12)
  (php 3).all (fun c => r.any (fun d => decide (c = d)))))
-- 坏读数：`W = k` 时鸽子公理宽（= 族基数）；`W = k+1` 时窄（= 0）。
#eval ((unitFam 8 2).filter (fun i =>
  2 ≤ clauseWidth (restrictClause (unitRho 2 i.1 i.2) (pigeonClause 8 0)))).card
#eval ((unitFam 8 2).filter (fun i =>
  3 ≤ clauseWidth (restrictClause (unitRho 2 i.1 i.2) (pigeonClause 8 0)))).card
#eval ((unitFam 12 3).filter (fun i =>
  3 ≤ clauseWidth (restrictClause (unitRho 3 i.1 i.2) (pigeonClause 12 0)))).card
#eval ((unitFam 12 3).filter (fun i =>
  4 ≤ clauseWidth (restrictClause (unitRho 3 i.1 i.2) (pigeonClause 12 0)))).card
-- 洞句读数：`W=k+1` 下 0 个坏（k ≥ 2）；末两行是 `k = 1` 的例外（整族宽）。
#eval ((unitFam 8 2).filter (fun i =>
  3 ≤ clauseWidth (restrictClause (unitRho 2 i.1 i.2) (holeClause 0 1 0)))).card
#eval ((unitFam 12 3).filter (fun i =>
  4 ≤ clauseWidth (restrictClause (unitRho 3 i.1 i.2) (holeClause 0 1 0)))).card
#eval ((unitFam 8 1).filter (fun i =>
  2 ≤ clauseWidth (restrictClause (unitRho 1 i.1 i.2) (holeClause 0 1 0)))).card
#eval (unitFam 8 1).card

/-- 族基数：`n = 8, k = 2` 给 `48`；`n = 12, k = 3` 给 `108`。 -/
example : (unitFam 8 2).card = 48 := by
  have h := unitFam_card (n := 8) (k := 2) (by norm_num); simpa using h
example : (unitFam 12 3).card = 108 := by
  have h := unitFam_card (n := 12) (k := 3) (by norm_num); simpa using h

end PvsNP.HakenUnitStepFam
