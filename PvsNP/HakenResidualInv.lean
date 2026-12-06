/-
  PvsNP/HakenResidualInv.lean — 「μ 降 1 后残余仍含 php k」，对任意 k 的版本
  `HakenGoodRestrict` 只做 `k = n-1`；本文件推到任意 k，并机检掉任务书那句**字面陈述为假**：
  `php k` 有 `k+1` 只鸽子，残差的每条鸽子句都源自 `php n` 的同名鸽子句、正文字一个不少，
  故嵌入 `php k` 必需 `k+1` 只活鸽（`embeds_le_mu`）。正确口径是 `μ n ρ = k+1` ⟹ 嵌入 `php k`
  （且 `1 ≤ k` ⟹ 无空句）；与特例 `μ = n = (n-1)+1` 一致。
  §0 `EmbedsPhp`；§1「差 1」（`embeds_le_mu`/`mu_eq_not_embeds`/显式反例）；§2 结构不变量
  `StructAt` ⟹ `μ = k+1`、`EmbedsPhp`、`noDoubleTrue`（推论）、无空句；§3 `ρS (k+1) → ρS k`
  只动「鸽子 k+1 的整行 + 留鸽在洞 k」（`rhoS_succ_diff`）且是细化（`rhoS_succ_ext`）；
  §4 链 `ρS n → … → ρS k`：`walk_mu`、`walk_embeds`；§5 `n = 8` 逐格 `#eval` + 对表。
  零 `sorry` / 零新增 `axiom`；只读 import 两个既有模块；只写本文件。
-/
import PvsNP.HakenGoodRestrict
import PvsNP.HakenStructRestrict
set_option linter.unusedVariables false
namespace PvsNP.HakenResidualInv
open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.HakenMeasure (mu pinned pinnedB alive mem_alive)
open PvsNP.ResolutionRestriction
  (ClauseKilled restrictClause restrictCNF mem_restrictCNF mem_restrictClause)
open PvsNP.ResolutionWidth (mem_php_cases pigeon_of_pos_mem)
open PvsNP.HakenStructRestrict (ρS ρS_mem ρS_mem_ge ρS_extra_true ρS_extra_false filter_range_lt)

/-! ## §0 定义：残差逐字包含 `php k` -/
/-- **残差仍含 `php k`**：`php k` 的每条公理都逐字是 `restrictCNF ρ (php n)` 的一条子句
    （任务书原样；`HakenGoodRestrict.PhpEmbeds` 是 `k = n-1` 的特例）。 -/
def EmbedsPhp (n k : ℕ) (ρ : Partial) : Prop :=
  ∀ c ∈ php k, c ∈ restrictCNF ρ (php n)

/-! ## §1 「差 1」：`php k` 要 `k+1` 只活鸽，`μ = k` 时嵌不进去 -/
/-- 鸽子句里第 `h` 个正文字在不在（`h < n` 才算）。 -/
theorem mem_pigeonClause {n p h : ℕ} :
    (phpVar p h, true) ∈ pigeonClause n p ↔ h < n := by
  unfold pigeonClause
  rw [List.mem_map]
  constructor
  · rintro ⟨h', hh', he⟩
    have hv : phpVar p h' = phpVar p h := by simpa using congrArg Prod.fst he
    rw [← (phpVar_inj hv).2]; exact List.mem_range.mp hh'
  · intro hh; exact ⟨h, List.mem_range.mpr hh, by simp⟩
/-- **嵌入 ⇒ 前 `k+1` 只鸽子全活着**：`php k` 里鸽子 `p` 的鸽子句，来源只能是
    `pigeonClause n p` 本身（正文字只来自同名鸽子句），而它没被满足 ⇒ `p` 没被钉 `true`。
    `k ≥ 1` 保证那条鸽子句非空、确有正文字可追。 -/
theorem embeds_implies_alive {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {ρ : Partial}
    (h : EmbedsPhp n k ρ) : ∀ p ≤ k, p ∈ alive n ρ := by
  intro p hpk
  have hpc : pigeonClause k p ∈ php k := pigeonClause_mem_php (by omega)
  obtain ⟨c, hc, hnk, hres⟩ :=
    (mem_restrictCNF ρ (php n) (pigeonClause k p)).mp (h _ hpc)
  -- 第一个正文字 `(p,0)` 必须留在残差里，也就必须在来源子句 `c` 里
  have hpos : (phpVar p 0, true) ∈ restrictClause ρ c := by
    rw [← hres]; exact mem_pigeonClause.mpr hk1
  obtain ⟨h0c, _⟩ := (mem_restrictClause ρ c (phpVar p 0, true)).mp hpos
  obtain ⟨q, rfl⟩ := pigeon_of_pos_mem hc h0c
  unfold pigeonClause at h0c
  obtain ⟨h', _, he⟩ := List.mem_map.mp h0c
  have hpq : p = q :=
    (phpVar_inj (by simpa using (congrArg Prod.fst he).symm)).1
  rw [hpq]
  refine mem_alive.mpr ⟨by omega, ?_⟩
  rintro ⟨h, hh, hv⟩
  exact hnk ⟨(phpVar q h, true), mem_pigeonClause.mpr hh, hv⟩
/-- **差 1 的定量版**：嵌入 `php k` 至少要 `k+1` 只活鸽。 -/
theorem embeds_le_mu {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {ρ : Partial}
    (h : EmbedsPhp n k ρ) : k + 1 ≤ mu n ρ := by
  have hsub : Finset.range (k + 1) ⊆ alive n ρ := fun p hp =>
    embeds_implies_alive hk1 hkn h p (by have hp' := Finset.mem_range.mp hp; omega)
  simpa [mu] using Finset.card_le_card hsub
/-- **`μ = k` 时嵌不进 `php k`**：任务书字面陈述的正面否证。 -/
theorem mu_eq_not_embeds {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {ρ : Partial}
    (hmu : mu n ρ = k) : ¬ EmbedsPhp n k ρ := by
  intro h; have := embeds_le_mu hk1 hkn h; omega

/-! ## §2 结构不变量：一般 k 的「残差 ≡ `php k`」 -/
/-- **结构限制（任意 k）**：`free` 留鸽的留洞不赋值、`outFalse` 留鸽的洞外洞钉 false、
    `extraTrue` 多余鸽子在专属洞 `p-1` 上钉 true、`extraFalse` 多余鸽子别处钉 false。
    只谈 `php` 变元；`extraFalse` 不设界，`ρS` 可直接当实例。 -/
structure StructAt (n k : ℕ) (ρ : Partial) : Prop where
  free : ∀ p h, p ≤ k → h < k → ρ (phpVar p h) = none
  outFalse : ∀ p h, p ≤ k → k ≤ h → h < n → ρ (phpVar p h) = some false
  extraTrue : ∀ p, k < p → p < n + 1 → ρ (phpVar p (p - 1)) = some true
  extraFalse : ∀ p h, k < p → h ≠ p - 1 → ρ (phpVar p h) = some false
/-- 结构限制下「哪一格是 `true`」的完全刻画：只有多余鸽子在专属洞上。 -/
theorem struct_true_iff {n k p h : ℕ} {ρ : Partial} (S : StructAt n k ρ) (hh : h < n) :
    ρ (phpVar p h) = some true ↔ k < p ∧ h = p - 1 := by
  constructor
  · intro hv
    by_cases hpk : p ≤ k
    · rcases Nat.lt_or_ge h k with hlt | hge
      · rw [S.free p h hpk hlt] at hv; exact absurd hv (by simp)
      · rw [S.outFalse p h hpk hge hh] at hv; exact absurd hv (by simp)
    · have hkp : k < p := by omega
      by_cases he : h = p - 1
      · exact ⟨hkp, he⟩
      · rw [S.extraFalse p h hkp he] at hv; exact absurd hv (by simp)
  · rintro ⟨hkp, rfl⟩
    exact S.extraTrue p hkp (by omega)
/-- 留鸽的鸽子句逐字变成 `pigeonClause k p`。 -/
theorem struct_pigeon_clause {n k p : ℕ} {ρ : Partial} (S : StructAt n k ρ)
    (hp : p ≤ k) (hkn : k ≤ n) :
    restrictClause ρ (pigeonClause n p) = pigeonClause k p := by
  rw [PvsNP.HakenBipolar.restrictClause_pigeonClause]
  have hpred : ((List.range n).filter (fun h => (ρ (phpVar p h)).isNone))
      = (List.range n).filter (fun h => decide (h < k)) := by
    apply List.filter_congr
    intro h hmem
    have hn : h < n := List.mem_range.mp hmem
    by_cases hlt : h < k
    · simp [hlt, S.free p h hp hlt]
    · simp [hlt, S.outFalse p h hp (by omega) hn]
  rw [hpred, filter_range_lt hkn]
  rfl
/-- 留鸽的鸽子句没被满足。 -/
theorem struct_pigeon_notKilled {n k p : ℕ} {ρ : Partial} (S : StructAt n k ρ)
    (hp : p ≤ k) : ¬ ClauseKilled ρ (pigeonClause n p) := by
  rintro ⟨l, hl, hv⟩
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hl
  have hn : h < n := List.mem_range.mp hh
  rcases Nat.lt_or_ge h k with hlt | hge
  · rw [S.free p h hp hlt] at hv; simp at hv
  · rw [S.outFalse p h hp hge hn] at hv; simp at hv
/-- 多余鸽子的鸽子句被满足（专属洞上钉了 `true`）。 -/
theorem struct_pigeon_killed {n k p : ℕ} {ρ : Partial} (S : StructAt n k ρ)
    (hkp : k < p) (hp : p < n + 1) : ClauseKilled ρ (pigeonClause n p) :=
  ⟨(phpVar p (p - 1), true), mem_pigeonClause.mpr (by omega), S.extraTrue p hkp hp⟩
/-- 两只留鸽、留下洞的洞句逐字不变。 -/
theorem struct_hole_unchanged {n k a b h : ℕ} {ρ : Partial} (S : StructAt n k ρ)
    (ha : a ≤ k) (hb : b ≤ k) (hh : h < k) :
    restrictClause ρ (holeClause a b h) = holeClause a b h := by
  apply List.filter_eq_self.mpr
  intro l hl
  simp only [holeClause, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl
  · simp [S.free a h ha hh]
  · simp [S.free b h hb hh]
/-- 两只留鸽、留下洞的洞句没被满足。 -/
theorem struct_hole_notKilled {n k a b h : ℕ} {ρ : Partial} (S : StructAt n k ρ)
    (ha : a ≤ k) (hb : b ≤ k) (hh : h < k) : ¬ ClauseKilled ρ (holeClause a b h) := by
  rintro ⟨l, hl, hv⟩
  simp only [holeClause, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl
  · rw [S.free a h ha hh] at hv; simp at hv
  · rw [S.free b h hb hh] at hv; simp at hv
/-- 其余洞句全被满足：必有一个负文字的变元被钉 `false`。 -/
theorem struct_hole_killed {n k a b h : ℕ} {ρ : Partial} (S : StructAt n k ρ)
    (hab : a < b) (hn : h < n) (hbnd : b < n + 1)
    (hcond : k ≤ h ∨ k < a ∨ k < b) : ClauseKilled ρ (holeClause a b h) := by
  rcases hcond with hh | ha | hb
  · by_cases ha' : a ≤ k
    · exact ⟨(phpVar a h, false), by simp [holeClause], S.outFalse a h ha' hh hn⟩
    · by_cases heq : h = a - 1
      · refine ⟨(phpVar b h, false), by simp [holeClause], ?_⟩
        exact S.extraFalse b h (by omega) (by omega)
      · exact ⟨(phpVar a h, false), by simp [holeClause], S.extraFalse a h (by omega) heq⟩
  · by_cases heq : h = a - 1
    · refine ⟨(phpVar b h, false), by simp [holeClause], ?_⟩
      exact S.extraFalse b h (by omega) (by omega)
    · exact ⟨(phpVar a h, false), by simp [holeClause], S.extraFalse a h ha heq⟩
  · by_cases heq : h = b - 1
    · by_cases ha' : a ≤ k
      · exact ⟨(phpVar a h, false), by simp [holeClause], S.outFalse a h ha' (by omega) hn⟩
      · exact ⟨(phpVar a h, false), by simp [holeClause], S.extraFalse a h (by omega) (by omega)⟩
    · exact ⟨(phpVar b h, false), by simp [holeClause], S.extraFalse b h hb heq⟩
/-- **主不变量（任意 k）**：结构限制下残差逐字嵌入 `php k`。 -/
theorem embeds_of_struct {n k : ℕ} {ρ : Partial} (hkn : k ≤ n) (S : StructAt n k ρ) :
    EmbedsPhp n k ρ := by
  intro c hc
  rw [mem_restrictCNF]
  rcases mem_php_cases hc with ⟨p, hp, rfl⟩ | ⟨a, b, h, hab, hb, hn, rfl⟩
  · exact ⟨pigeonClause n p, pigeonClause_mem_php (by omega),
      struct_pigeon_notKilled S (by omega), (struct_pigeon_clause S (by omega) hkn).symm⟩
  · exact ⟨holeClause a b h, holeClause_mem_php (by omega) (by omega) hab (by omega),
      struct_hole_notKilled S (by omega) (by omega) (by omega),
      (struct_hole_unchanged S (by omega) (by omega) (by omega)).symm⟩
/-- **`noDoubleTrue` 是结构限制的推论**（不必当假设）。 -/
theorem struct_noDouble {n k : ℕ} {ρ : Partial} (S : StructAt n k ρ) :
    PvsNP.HakenGoodRestrict.noDoubleTrue n ρ := by
  intro h hh p q hp hq hv1 hv2
  obtain ⟨hkp, hpe⟩ := (struct_true_iff S hh).mp hv1
  obtain ⟨hkq, hqe⟩ := (struct_true_iff S hh).mp hv2
  omega
/-- 结构限制的活鸽恰是 `{0,…,k}`。 -/
theorem struct_alive {n k : ℕ} {ρ : Partial} (S : StructAt n k ρ) (hkn : k ≤ n) :
    alive n ρ = Finset.range (k + 1) := by
  ext p
  rw [mem_alive, Finset.mem_range]
  constructor
  · rintro ⟨hp, hnp⟩
    by_contra hpk
    have hkp : k < p := by omega
    exact hnp ⟨p - 1, by omega, S.extraTrue p hkp hp⟩
  · intro hp
    refine ⟨by omega, ?_⟩
    rintro ⟨h, hh, hv⟩
    have := (struct_true_iff S hh).mp hv
    omega
/-- **结构限制的 `μ` 恰为 `k+1`**（「差 1」的另一半）。 -/
theorem struct_mu {n k : ℕ} {ρ : Partial} (S : StructAt n k ρ) (hkn : k ≤ n) :
    mu n ρ = k + 1 := by
  unfold mu
  rw [struct_alive S hkn, Finset.card_range]
/-- **任意 k 的无空句版本**：`1 ≤ k` 时残差里没有 `[]`。 -/
theorem not_mem_empty_of_struct {n k : ℕ} {ρ : Partial} (S : StructAt n k ρ)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) : [] ∉ restrictCNF ρ (php n) := by
  intro hmem
  obtain ⟨c, hc, hnk, hres⟩ := (mem_restrictCNF ρ (php n) []).mp hmem
  rcases mem_php_cases hc with ⟨p, hp, rfl⟩ | ⟨a, b, h, hab, hb, hn, rfl⟩
  · by_cases hpk : p ≤ k
    · rw [struct_pigeon_clause S hpk hkn] at hres
      have hlen := congrArg List.length hres
      simp [pigeonClause] at hlen
      omega
    · exact hnk (struct_pigeon_killed S (by omega) hp)
  · by_cases hhk : h < k
    · by_cases hak : a ≤ k
      · by_cases hbk : b ≤ k
        · rw [struct_hole_unchanged S hak hbk hhk] at hres
          have hlen := congrArg List.length hres
          simp [holeClause] at hlen
        · exact hnk (struct_hole_killed S hab hn hb (Or.inr (Or.inr (by omega))))
      · exact hnk (struct_hole_killed S hab hn hb (Or.inr (Or.inl (by omega))))
    · exact hnk (struct_hole_killed S hab hn hb (Or.inl (by omega)))

/-! ## §3 `ρS` 是结构限制；`ρS (k+1) → ρS k` 是一步 -/
/-- `ρS k` 满足结构条件。 -/
theorem structAt_rhoS (n k : ℕ) : StructAt n k (ρS k) where
  free := fun p h hp hh => ρS_mem hp hh
  outFalse := fun p h hp hh _ => ρS_mem_ge hp hh
  extraTrue := fun p hkp _ => ρS_extra_true hkp
  extraFalse := fun p h hkp hne => ρS_extra_false hkp hne
/-- 多余鸽子在 `ρS k` 下的取值（`if` 形式，便于比较两级）。 -/
theorem rhoS_extra_ite {k p h : ℕ} (hp : ¬ p ≤ k) :
    ρS k (phpVar p h) = if h = p - 1 then some true else some false := by
  simp [ρS, phpVar, hp]
/-- **单步只动两处**：`ρS k` 与 `ρS (k+1)` 不同 ⟺ 「留鸽 `p ≤ k` 在洞 `k` 上」或
    「鸽子 `k+1` 的整行（洞 `0..k`）」——即「整行钉一只鸽子 + 钉一行洞」。 -/
theorem rhoS_succ_diff {k p h : ℕ}
    (hne : ρS k (phpVar p h) ≠ ρS (k + 1) (phpVar p h)) :
    (p ≤ k ∧ h = k) ∨ (p = k + 1 ∧ h ≤ k) := by
  by_cases hpk : p ≤ k
  · have hp1 : p ≤ k + 1 := by omega
    have hh : h = k := by
      by_contra hne'
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
      · exact hne ((ρS_mem hpk hlt).trans (ρS_mem hp1 (by omega)).symm)
      · exact hne ((ρS_mem_ge hpk (by omega)).trans (ρS_mem_ge hp1 (by omega)).symm)
    exact Or.inl ⟨hpk, hh⟩
  · by_cases hp1 : p = k + 1
    · have hle : h ≤ k := by
        by_contra hgt
        have h1 : ρS k (phpVar p h) = some false := by
          rw [rhoS_extra_ite (k := k) (by omega)]
          have : ¬ h = p - 1 := by omega
          simp [this]
        have h2 : ρS (k + 1) (phpVar p h) = some false := ρS_mem_ge (by omega) (by omega)
        exact hne (h1.trans h2.symm)
      exact Or.inr ⟨hp1, hle⟩
    · have hp2 : ¬ p ≤ k + 1 := by omega
      have h1 : ρS k (phpVar p h) = (if h = p - 1 then some true else some false) :=
        rhoS_extra_ite (k := k) (by omega)
      have h2 : ρS (k + 1) (phpVar p h) = (if h = p - 1 then some true else some false) :=
        rhoS_extra_ite (k := k + 1) hp2
      exact absurd (h1.trans h2.symm) hne
/-- **单步是细化**：`ρS (k+1)` 赋过的值 `ρS k` 一个不改。 -/
theorem rhoS_succ_ext {k p h : ℕ}
    (hnone : ρS (k + 1) (phpVar p h) ≠ none) :
    ρS k (phpVar p h) = ρS (k + 1) (phpVar p h) := by
  by_cases hpk : p ≤ k
  · have hp1 : p ≤ k + 1 := by omega
    have hge : k + 1 ≤ h := by
      by_contra hlt
      exact hnone (ρS_mem hp1 (by omega))
    exact (ρS_mem_ge hpk (by omega)).trans (ρS_mem_ge hp1 hge).symm
  · by_cases hp1 : p = k + 1
    · have hp1' : p ≤ k + 1 := by omega
      have hge : k + 1 ≤ h := by
        by_contra hlt
        exact hnone (ρS_mem hp1' (by omega))
      have h1 : ρS k (phpVar p h) = some false := by
        rw [hp1, rhoS_extra_ite (k := k) (p := k + 1) (by omega), ite_eq_right (by omega)]
      have h2 : ρS (k + 1) (phpVar p h) = some false := by
        rw [hp1]; exact ρS_mem_ge (le_refl (k + 1)) hge
      rw [h1, h2]
    · have hp2 : ¬ p ≤ k + 1 := by omega
      have h1 : ρS k (phpVar p h) = (if h = p - 1 then some true else some false) :=
        rhoS_extra_ite (k := k) (by omega)
      have h2 : ρS (k + 1) (phpVar p h) = (if h = p - 1 then some true else some false) :=
        rhoS_extra_ite (k := k + 1) hp2
      rw [h1, h2]

/-! ## §4 链：`ρS n → … → ρS k`，μ 每步恰降 1 -/
/-- 链的第 `t` 步：`ρS (n - t)`。 -/
def rhoChain (n t : ℕ) : Partial := ρS (n - t)
/-- 第 `t` 步的 `μ = n+1-t`。 -/
theorem chain_mu {n t : ℕ} (ht : t ≤ n) : mu n (rhoChain n t) = n - t + 1 := by
  unfold rhoChain
  exact struct_mu (structAt_rhoS n (n - t)) (by omega)
/-- 链路读数：`μ + t = n + 1`。 -/
theorem walk_mu {n t : ℕ} (ht : t ≤ n) : mu n (rhoChain n t) + t = n + 1 := by
  rw [chain_mu ht]; omega
/-- **链式主结论**：走 `n-k` 步（`μ` 从 `n+1` 降到 `k+1`）后，末态残差嵌入 `php k`。 -/
theorem walk_embeds {n k : ℕ} (hkn : k ≤ n) : EmbedsPhp n k (rhoChain n (n - k)) := by
  have h1 : EmbedsPhp n k (ρS k) := embeds_of_struct hkn (structAt_rhoS n k)
  have h2 : n - (n - k) = k := by omega
  unfold rhoChain
  rw [h2]
  exact h1

/-! ## §5 `n = 8`：递减链逐步读数 -/
/-- 可计算的嵌入检查（`#eval` 用）。 -/
def embedsB (n k : ℕ) (ρ : Partial) : Bool :=
  let r := restrictCNF ρ (php n)
  (php k).all (fun c => r.any (fun d => decide (c = d)))
-- `php 8`：9 只鸽子、8 个洞。
#eval (php 8).length
-- 递减链 `t = 0..8`：`(k, |php k|, μ)`，`μ` 应为 `9,8,…,1`。
#eval (List.range 9).map (fun t => (8 - t, (php (8 - t)).length, mu 8 (rhoChain 8 t)))
-- 残差条数与空句数（`k ≥ 1` 时空句恒 0；`k = 0` 那格是 1，即 `php 0 = [[]]`）。
#eval (List.range 9).map (fun t =>
  ((restrictCNF (rhoChain 8 t) (php 8)).length,
   ((restrictCNF (rhoChain 8 t) (php 8)).filter (fun c => c.isEmpty)).length))
-- 逐步嵌入读数：`t = 0..8` 全为 `true`（第 0 步残差就是 `php 8` 本身）。
#eval (List.range 9).map (fun t => embedsB 8 (8 - t) (rhoChain 8 t))
/-- n=8, k=4：与 `HakenStructRestrict.php_k_embeds` **逐字对上**（口径一致）。 -/
example : EmbedsPhp 8 4 (ρS 4) := PvsNP.HakenStructRestrict.php_k_embeds (by norm_num) (by norm_num)
/-- n=8, k=4：走 4 步后末态嵌入 `php 4`。 -/
example : EmbedsPhp 8 4 (rhoChain 8 4) := walk_embeds (by norm_num)
/-- n=8, k=1：最小的非平凡末态，残差无空句。 -/
example : [] ∉ restrictCNF (rhoChain 8 7) (php 8) :=
  not_mem_empty_of_struct (structAt_rhoS 8 1) (by norm_num) (by norm_num)
/-- **任务书字面陈述的机检反例**：`n = 8, k = 2, ρ = ρS 1` 满足 `μ = 2` 与
    `noDoubleTrue`，却嵌不进 `php 2`（需要 3 只活鸽）。 -/
theorem literal_step_embeds_refuted :
    ¬ ∀ (n k : ℕ) (ρ : Partial), mu n ρ = k →
        PvsNP.HakenGoodRestrict.noDoubleTrue n ρ → EmbedsPhp n k ρ := by
  intro h
  have hmu : mu 8 (ρS 1) = 2 := struct_mu (structAt_rhoS 8 1) (by norm_num)
  have hnd : PvsNP.HakenGoodRestrict.noDoubleTrue 8 (ρS 1) := struct_noDouble (structAt_rhoS 8 1)
  exact mu_eq_not_embeds (n := 8) (k := 2) (by norm_num) (by norm_num) hmu (h 8 2 _ hmu hnd)
end PvsNP.HakenResidualInv