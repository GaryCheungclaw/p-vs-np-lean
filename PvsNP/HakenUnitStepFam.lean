/-
  PvsNP/HakenUnitStepFam.lean — 「μ 逐层恰降 1」的单步限制族

  ## 这块要修什么

  `HakenBadCountGap.§5b` 的判决：结构族 `(P,H)`（`ρFam`）**一步降 `n-k`**，
  故 `n-k ≥ 2` 时「μ 恰降 1」（B2 的第一条）对**每个** `i` 都假、
  `badSet2 = univ`、`¬ BadBound2` ——「降 ≥2」分支吞掉全族，
  Haken 归纳（每步降 1）用不了这个族。这不是计数能修的，是族的形状问题。

  本文件造一个形状对的族：**单步族** `unitFam n k`。
  每个成员只在 `unitBase` 上**多加一个 `true` 格**（钉一只鸽子到一个洞），
  于是 `μ` 恰降 1（`unit_mu_drop`），而残余仍**逐字**含 `php k`（`unitRho_embeds`）。

  ## 为什么"单钉一格"还能逐字保留 `php k`

  关键在**先把边界准备好**。`ρS k`（= `StructAt n k`）已经让留鸽 `p ≤ k` 的
  洞 `h ≥ k` 全部钉 `false`，所以它的鸽子句限制后**恰是** `pigeonClause k p`。
  单步族取

      unitBase k p  :=  ρS k 把多余鸽子 `p` 的专属针（`p ↦ p-1`）放回未定
      unitRho  k p h0 := unitBase k p 再把 `(p, h0)` 钉成 `true`

  * 行 `q ≤ k` 完全没被碰，边界照旧 ⇒ `php k` 的**每条**公理逐字保留；
  * `p > k` 的鸽子句本来就不属于 `php k`，被新针（或原来的专属针）整句满足；
  * 于是 `μ` 从 `k+2`（`unitBase`，`p` 与留鸽都活）降到 `k+1`（`p` 被钉死），
    **恰降 1**，而 `php k` 一只鸽子不少（`k+1` 只，刚好够 `embeds_le_mu` 的下界）。

  `h0 = p-1` 那一个成员**逐字等于** `ρS k`（`unitRho_designated`），
  所以旧结构族/`StructAt` 是本族的特例：`embeds_of_struct` 直接接得上
  （`unit_embeds_via_struct`）。其余 `h0`（`n` 个洞任选）给出**新**的限制，
  `StructAt` 不再成立（`extraTrue` 要求钉在 `p-1`），但嵌入照样成立——
  故 §3 的嵌入是直接证的，不靠 `StructAt`。

  ## 层与层的边界（说清楚，不包装）

  本族是**每层一族**：固定 `k`，成员的 `μ` 都是 `k+1`、残余都含 `php k`。
  从第 `k` 层走到第 `k-1` 层，除了钉一只鸽子，还要把「行 `q ≤ k-1`、洞 `k-1`」
  这 `k` 个格子从 `none` 改成 `false`（边界下移一格）。这一步**不是单钉**，
  正是结构族 `n-k` 大步的来源。本文件不声称单个针能跨层；
  它声称的是：**每层内部的下降恰是 1**，这正是 B2 要的口径。

  ## 坏集（不借旧 `badSet` 包含，直接在本族上过滤）

  * `badStep n k`：「`μ` 不恰降 1」的成员集 —— 机检为**空**
    （`badStep_empty`）；对比结构族的 `badSet2 = univ`。
  * `badWide n k W c`：子句 `c` 限制后仍 `≥ W` 宽。取 `c` = 鸽子公理：
    - `W = k`（旧阈值）：**整族都宽**（`badWide_pigeon_at_Wk`），占 100% > 1/3；
    - `W = k+1`（HakenBadCountGap 采用的新阈值）：**空**（`badWide_pigeon_at_succ_empty`）。
    洞子句同读数（k ≥ 2 时空、k = 1 时满，见 `badWide_hole_*`——`k = 1` 是真障碍：
    `php 1` 的洞句宽 2 = `k+1`）。
  * 诚实边界：上面数的是 **`php k` 的公理**（鸽句 + 洞句）。反驳 `π` 里其它子句
    （行 `> k`）的坏数取决于 `π`，本文件不数、不假装数了。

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
open PvsNP.HakenMeasure
  (Partial mu alive mem_alive pinned mu_empty)
open PvsNP.ResolutionWidth (clauseWidth mem_php_cases)
open PvsNP.ResolutionRestriction
  (ClauseKilled restrictClause restrictCNF mem_restrictCNF)
open PvsNP.HakenStructRestrict
  (ρS ρS_mem ρS_mem_ge ρS_extra_true ρS_extra_false filter_range_lt)
open PvsNP.HakenResidualInv (EmbedsPhp StructAt embeds_of_struct structAt_rhoS)

/-! ## §0 两行工具：行号不同 ⇒ 变元不同 -/

/-- 第一分量不同 ⇒ `phpVar` 不同。 -/
theorem phpVar_ne_of_fst_ne {p q h h' : ℕ} (hpq : q ≠ p) :
    phpVar q h' ≠ phpVar p h :=
  fun hv => hpq (phpVar_inj hv).1

/-! ## §1 单步族的两个限制：`unitBase`（钉之前）与 `unitRho`（钉一只鸽子） -/

/-- **钉之前**：`ρS k` 把多余鸽子 `p` 的专属针 `(p, p-1)` 放回未定，其余不动。
    于是 `p` 与全部留鸽都是活的：`μ = k+2`（`unitBase_mu`）。 -/
def unitBase (k p : ℕ) : Partial :=
  fun v => if v = phpVar p (p - 1) then none else ρS k v

/-- **单步**：在 `unitBase` 上只把 `(p, h0)` 一格钉成 `true`。 -/
def unitRho (k p h0 : ℕ) : Partial :=
  fun v => if v = phpVar p h0 then some true else unitBase k p v

theorem unitBase_eq_of_ne {k p v : ℕ} (hv : v ≠ phpVar p (p - 1)) :
    unitBase k p v = ρS k v := by
  unfold unitBase
  simp [hv]

theorem unitBase_at {k p : ℕ} : unitBase k p (phpVar p (p - 1)) = none := by
  unfold unitBase
  simp

theorem unitRho_pin {k p h0 : ℕ} : unitRho k p h0 (phpVar p h0) = some true := by
  unfold unitRho
  simp

theorem unitRho_eq_base {k p h0 v : ℕ} (hv : v ≠ phpVar p h0) :
    unitRho k p h0 v = unitBase k p v := by
  unfold unitRho
  simp [hv]

/-- 两处都不碰时退回 `ρS k`。 -/
theorem unitRho_eq_rhoS {k p h0 v : ℕ}
    (h1 : v ≠ phpVar p h0) (h2 : v ≠ phpVar p (p - 1)) :
    unitRho k p h0 v = ρS k v := by
  rw [unitRho_eq_base h1, unitBase_eq_of_ne h2]

/-! ## §2 结构读数：留鸽的行原封不动（`none` / `false`） -/

/-- 留鸽 `q ≤ k`、留洞 `h < k`：不赋值。 -/
theorem unitRho_free {k p h0 q h : ℕ} (hkp : k < p) (hq : q ≤ k) (hh : h < k) :
    unitRho k p h0 (phpVar q h) = none := by
  have hqp : q ≠ p := by omega
  exact (unitRho_eq_rhoS (phpVar_ne_of_fst_ne hqp) (phpVar_ne_of_fst_ne hqp)).trans
    (ρS_mem hq hh)

/-- 留鸽 `q ≤ k`、`H` 外的洞：钉 `false`（这就是边界）。 -/
theorem unitRho_false {k p h0 q h : ℕ} (hkp : k < p) (hq : q ≤ k) (hh : k ≤ h) :
    unitRho k p h0 (phpVar q h) = some false := by
  have hqp : q ≠ p := by omega
  exact (unitRho_eq_rhoS (phpVar_ne_of_fst_ne hqp) (phpVar_ne_of_fst_ne hqp)).trans
    (ρS_mem_ge hq hh)

/-- 同一读数对 `unitBase` 也成立（钉之前，留鸽的行已经定好）。 -/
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

/-- 单步后 `μ = k+1`。 -/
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

/-- 钉之前 `μ = k+2`。 -/
theorem unitBase_mu {k p n : ℕ} (hkp : k < p) (hpn : p ≤ n) :
    mu n (unitBase k p) = k + 2 := by
  unfold mu
  rw [unitBase_alive hkp hpn,
    Finset.card_insert_of_notMem (by rw [Finset.mem_range]; omega),
    Finset.card_range]

/-- **主目标①：`μ` 恰降 1**（`μ(ρ₀) = μ(ρ) + 1`，`ρ₀ = unitBase`）。 -/
theorem unit_mu_drop {k p h0 n : ℕ} (hkp : k < p) (hpn : p ≤ n) (hh0 : h0 < n) :
    mu n (unitBase k p) = mu n (unitRho k p h0) + 1 := by
  rw [unitBase_mu hkp hpn, unitRho_mu hkp hpn hh0]

/-! ## §4 残余逐字含 `php k` -/

/-- 留鸽 `q ≤ k` 的鸽子句限制后**逐字**是 `pigeonClause k q`。
    证明与 `StructAt` 版同形：行 `q` 的读数是「`h < k` ⇒ `none`、`h ≥ k` ⇒ `false`」。 -/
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
    · rw [unitRho_free hkp hq hlt]
      simp [hlt]
    · rw [unitRho_false hkp hq (by omega)]
      simp [hlt]
  rw [hpred, filter_range_lt hkn]
  rfl

/-- 留鸽的鸽子句没被满足。 -/
theorem unitRho_pigeon_notKilled {k p h0 n q : ℕ} (hkp : k < p) (hq : q ≤ k) :
    ¬ ClauseKilled (unitRho k p h0) (pigeonClause n q) := by
  rintro ⟨l, hl, hv⟩
  obtain ⟨h, _hh, rfl⟩ := List.mem_map.mp hl
  rcases Nat.lt_or_ge h k with hlt | hge
  · rw [unitRho_free hkp hq hlt] at hv
    simp at hv
  · rw [unitRho_false hkp hq hge] at hv
    simp at hv

/-- 两只留鸽、留下洞的洞句逐字不变。 -/
theorem unitRho_hole_unchanged {k p h0 a b h : ℕ} (hkp : k < p)
    (ha : a ≤ k) (hb : b ≤ k) (hh : h < k) :
    restrictClause (unitRho k p h0) (holeClause a b h) = holeClause a b h := by
  apply List.filter_eq_self.mpr
  intro l hl
  simp only [holeClause, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl
  · simp [unitRho_free hkp ha hh]
  · simp [unitRho_free hkp hb hh]

/-- 该洞句没被满足。 -/
theorem unitRho_hole_notKilled {k p h0 a b h : ℕ} (hkp : k < p)
    (ha : a ≤ k) (hb : b ≤ k) (hh : h < k) :
    ¬ ClauseKilled (unitRho k p h0) (holeClause a b h) := by
  rintro ⟨l, hl, hv⟩
  simp only [holeClause, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl
  · rw [unitRho_free hkp ha hh] at hv
    simp at hv
  · rw [unitRho_free hkp hb hh] at hv
    simp at hv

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

/-! ## §4b `php k` 公理宽度的小工具（只用 `HakenBipolar` 的精确公式） -/

/-- 未赋值的鸽子句宽度 = `k`。 -/
theorem clauseWidth_pigeonClause (k q : ℕ) : clauseWidth (pigeonClause k q) = k := by
  have h := PvsNP.HakenBipolar.pigeonClause_width_eq (fun _ => none) k q
  have h1 : restrictClause (fun _ => none) (pigeonClause k q) = pigeonClause k q := by
    simp [restrictClause]
  have h2 : PvsNP.HakenBipolar.assignedPigeon (fun _ => none) k q = 0 := by
    simp [PvsNP.HakenBipolar.assignedPigeon]
  rw [h1, h2] at h
  simpa using h

/-! ## §5 与旧结构族的接口：`h0 = p-1` 那一个成员就是 `ρS k` -/

/-- 钉在专属洞上的成员逐字等于 `ρS k`。 -/
theorem unitRho_designated {k p : ℕ} (hkp : k < p) :
    unitRho k p (p - 1) = ρS k := by
  funext v
  by_cases h : v = phpVar p (p - 1)
  · rw [h, unitRho_pin, ρS_extra_true hkp]
  · rw [unitRho_eq_base h, unitBase_eq_of_ne h]

/-- **特例走 `embeds_of_struct`**：`p = k+1`、`h0 = k` 的成员就是 `ρS k`，
    由 `StructAt` 得嵌入。这是与 `HakenResidualInv` 机检链的接点。 -/
theorem unit_embeds_via_struct {k n : ℕ} (hkn : k ≤ n) :
    EmbedsPhp n k (unitRho k (k + 1) k) := by
  have h1 : EmbedsPhp n k (ρS k) := embeds_of_struct hkn (structAt_rhoS n k)
  have h2 : unitRho k (k + 1) ((k + 1) - 1) = ρS k :=
    unitRho_designated (by omega)
  rw [Nat.succ_sub_one] at h2
  rwa [h2]

/-! ## §6 族：`(p, h0)` 网格、基数、逐成员读数 -/

/-- 单步族的索引：`p ∈ {k+1,…,n}`（钉哪只多余鸽）、`h0 ∈ {0,…,n-1}`（钉到哪个洞）。 -/
def unitFam (n k : ℕ) : Finset (ℕ × ℕ) := Finset.Icc (k + 1) n ×ˢ Finset.range n

theorem mem_unitFam {n k : ℕ} {i : ℕ × ℕ} :
    i ∈ unitFam n k ↔ k + 1 ≤ i.1 ∧ i.1 ≤ n ∧ i.2 < n := by
  simp only [unitFam, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩

/-- **族基数**：`(n - k) * n`。 -/
theorem unitFam_card {n k : ℕ} (hkn : k ≤ n) :
    (unitFam n k).card = (n - k) * n := by
  rw [unitFam, Finset.card_product, Finset.card_range, Nat.card_Icc]
  have hsub : n + 1 - (k + 1) = n - k := by omega
  rw [hsub]

/-- 逐成员：`μ` 恰降 1（`ρ₀ = unitBase k i.1`）。 -/
theorem unitFam_mu_drop {n k : ℕ} (hkn : k ≤ n) {i : ℕ × ℕ} (hi : i ∈ unitFam n k) :
    mu n (unitBase k i.1) = mu n (unitRho k i.1 i.2) + 1 := by
  rw [mem_unitFam] at hi
  exact unit_mu_drop (by omega) hi.2.1 hi.2.2

/-- 逐成员：钉之前 `μ = k+2`。 -/
theorem unitFam_base_mu {n k : ℕ} (hkn : k ≤ n) {i : ℕ × ℕ} (hi : i ∈ unitFam n k) :
    mu n (unitBase k i.1) = k + 2 := by
  rw [mem_unitFam] at hi
  exact unitBase_mu (by omega) hi.2.1

/-- 逐成员：`μ = k+1`。 -/
theorem unitFam_mu {n k : ℕ} (hkn : k ≤ n) {i : ℕ × ℕ} (hi : i ∈ unitFam n k) :
    mu n (unitRho k i.1 i.2) = k + 1 := by
  rw [mem_unitFam] at hi
  exact unitRho_mu (by omega) hi.2.1 hi.2.2

/-- 逐成员：残余逐字嵌入 `php k`。 -/
theorem unitFam_embeds {n k : ℕ} (hkn : k ≤ n) {i : ℕ × ℕ} (hi : i ∈ unitFam n k) :
    EmbedsPhp n k (unitRho k i.1 i.2) := by
  rw [mem_unitFam] at hi
  exact unitRho_embeds (by omega) hkn

/-- 专属洞那一格在钉之前是 `none`（成员钉在别的洞上时）。 -/
theorem unitRho_designated_none {k p h0 : ℕ} (hne : h0 ≠ p - 1) :
    unitRho k p h0 (phpVar p (p - 1)) = none :=
  (unitRho_eq_base (k := k) (p := p) (h0 := h0) (v := phpVar p (p - 1))
    (fun hv => hne (phpVar_inj hv).2.symm)).trans unitBase_at

/-- 别的行、专属洞上的读数：`true`（`ρS` 的多余鸽针没被碰）。 -/
theorem unitRho_other_true {k p h0 q : ℕ} (hqp : q ≠ p) (hkq : k < q) :
    unitRho k p h0 (phpVar q (q - 1)) = some true :=
  (unitRho_eq_rhoS (phpVar_ne_of_fst_ne hqp) (phpVar_ne_of_fst_ne hqp)).trans
    (ρS_extra_true hkq)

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

/-- 鸽子公理在族上的宽度恰是 `k`（与 `HakenBadCountGap.§3` 同读数）。 -/
theorem unitRho_pigeon_width {k p h0 n q : ℕ} (hkp : k < p) (hkn : k ≤ n)
    (hq : q ≤ k) :
    clauseWidth (restrictClause (unitRho k p h0) (pigeonClause n q)) = k := by
  rw [unitRho_pigeon_clause hkp hkn hq, clauseWidth_pigeonClause]

/-- **旧阈值 `W = k`：鸽子公理使整族都宽**（100% > 1/3 —— 这就是 `W=k` 不可用的原因）。 -/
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

/-! ## §9 具体读数：`n = 8`、`n = 12` -/

-- 族基数：`n=8,k=2` 应为 `(8-2)*8 = 48`；`n=12,k=3` 应为 `9*12 = 108`。
#eval (unitFam 8 2).card
#eval (unitFam 12 3).card
-- 「μ 恰降 1」在全族上的通过数（应分别等于族基数）。
#eval ((unitFam 8 2).filter (fun i => mu 8 (unitRho 2 i.1 i.2) + 1 == mu 8 (unitBase 2 i.1))).card
#eval ((unitFam 12 3).filter (fun i => mu 12 (unitRho 3 i.1 i.2) + 1 == mu 12 (unitBase 3 i.1))).card
-- 逐成员嵌入读数（应全为 true）。用 `List.range` 直接枚举，避开 `Finset.toList` 的不可计算性。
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
-- 洞句读数：`n=8,k=2` 在 `W=3` 下 0 个坏；`n=12,k=3` 在 `W=4` 下 0 个坏。
#eval ((unitFam 8 2).filter (fun i =>
  3 ≤ clauseWidth (restrictClause (unitRho 2 i.1 i.2) (holeClause 0 1 0)))).card
#eval ((unitFam 12 3).filter (fun i =>
  4 ≤ clauseWidth (restrictClause (unitRho 3 i.1 i.2) (holeClause 0 1 0)))).card
-- `k = 1` 的诚实例外：洞句在 `W = k+1 = 2` 下整族都宽。
#eval ((unitFam 8 1).filter (fun i =>
  2 ≤ clauseWidth (restrictClause (unitRho 1 i.1 i.2) (holeClause 0 1 0)))).card
#eval (unitFam 8 1).card

/-- `n = 8, k = 2`：族基数 `48`。 -/
example : (unitFam 8 2).card = 48 := by
  have h := unitFam_card (n := 8) (k := 2) (by norm_num)
  simpa using h

/-- `n = 12, k = 3`：族基数 `108`。 -/
example : (unitFam 12 3).card = 108 := by
  have h := unitFam_card (n := 12) (k := 3) (by norm_num)
  simpa using h

/-- `n = 8, k = 2`：全族 `μ = 3`、基线 `μ = 4`。 -/
example (i : ℕ × ℕ) (hi : i ∈ unitFam 8 2) :
    mu 8 (unitRho 2 i.1 i.2) = 3 ∧ mu 8 (unitBase 2 i.1) = 4 :=
  ⟨unitFam_mu (by norm_num) hi, unitFam_base_mu (by norm_num) hi⟩

/-- `n = 12, k = 3`：全族 `μ = 4`、基线 `μ = 5`。 -/
example (i : ℕ × ℕ) (hi : i ∈ unitFam 12 3) :
    mu 12 (unitRho 3 i.1 i.2) = 4 ∧ mu 12 (unitBase 3 i.1) = 5 :=
  ⟨unitFam_mu (by norm_num) hi, unitFam_base_mu (by norm_num) hi⟩

/-- `n = 8, k = 2`：`badStep` 空、旧阈值鸽子宽集满族、新阈值空。 -/
example : badStep 8 2 = ∅ ∧ badWide 8 2 2 (pigeonClause 8 0) = unitFam 8 2 ∧
    badWide 8 2 3 (pigeonClause 8 0) = ∅ :=
  ⟨badStep_empty (by norm_num), badWide_pigeon_at_Wk (by norm_num) (by norm_num),
    badWide_pigeon_at_succ_empty (by norm_num) (by norm_num)⟩

/-- `n = 12, k = 3`：同样三条读数。 -/
example : badStep 12 3 = ∅ ∧ badWide 12 3 3 (pigeonClause 12 0) = unitFam 12 3 ∧
    badWide 12 3 4 (pigeonClause 12 0) = ∅ :=
  ⟨badStep_empty (by norm_num), badWide_pigeon_at_Wk (by norm_num) (by norm_num),
    badWide_pigeon_at_succ_empty (by norm_num) (by norm_num)⟩

end PvsNP.HakenUnitStepFam
