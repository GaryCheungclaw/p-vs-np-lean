/-
  PvsNP/ResolutionRestriction.lean
  ## Resolution 的**限制（restriction）**：PHP 宽度下界第二块地基
  对随机部分赋值 `ρ` 限制反驳 `π`、再数「还剩多宽」，是宽度下界的标准流水线。本文件给出
  可机检的三块：步级合法性保持、语义级不可满足保持、宽度不增 + 子句计数。
  §1 语法：`Assignment = ℕ → Option Bool`、`ClauseKilled`（被 ρ 满足 ⇒ 子句消失）、
     `restrictClause`、`restrictCNF`、`restrictStep`、`restrictProof`。
  §2 步级真关系：ρ 不碰 pivot ⇒ 限制后一步仍合法（`restrictStep_legal`）。
  §3 语义真关系（无条件）：`Satisfiable (restrictCNF ρ φ) → Satisfiable φ`（显式 `extend ρ τ`），逆否即不可满足保持。
  §4 宽度（沿用 `PvsNP.ResolutionWidth` 的 `clauseWidth` / `stepWidth` / `proofWidth`）：不增。
  §5 计数：`剩下的 + 被杀的 = 原来的`（`length_restrictCNF_add_killed`）。
  §6 反驳级（两个显式前提）：`IsRefutation π φ → IsRefutation (restrict ρ π) (restrict ρ φ)`，
     前提 (i) ρ 不碰任何 pivot、(ii) ρ 不杀任何公理；辅助事实「被杀父句向前传播」。
  §7 **无条件版本是假的**：`(x₀) ∧ (¬x₀)` 在 `ρ = {x₀ ↦ 真}` 下变成 `[[]]`，而 `[[]]` 在严格
     「末步为空」口径下没有反驳（`no_refutation_emptyFormula`）。这是口径边界：文献靠「空句
     已在公式中」收尾，所以 §6 只能给条件版。
  §8 `#eval`：具体数字（1 ≠ 2 的子句数、0 ≠ 1 的步数、宽度 1 = 1）。口径：`Lit` / `Clause` /
  `ValidFrom` / `IsRefutation` 沿用 `ProofAnalysis.lean`，宽度沿用 `ResolutionWidth.lean`。零 sorry / 零新 axiom。
-/
import PvsNP.ResolutionWidth
namespace PvsNP.ResolutionRestriction
open PvsNP.ProofAnalysis
open PvsNP.ResolutionWidth (stepWidth proofWidth stepWidth_le_proofWidth foldr_max_le
  clauseWidth clauseWidth_filter_le)
/-! ## §1 定义 -/
abbrev Assignment := ℕ → Option Bool
def ClauseKilled (ρ : Assignment) (c : Clause) : Prop := ∃ l ∈ c, ρ l.1 = some l.2
def killedB (ρ : Assignment) (c : Clause) : Bool := c.any (fun l => ρ l.1 == some l.2)
theorem killedB_iff (ρ : Assignment) (c : Clause) : killedB ρ c = true ↔ ClauseKilled ρ c := by simp [killedB, ClauseKilled, List.any_eq_true, beq_iff_eq]
def restrictClause (ρ : Assignment) (c : Clause) : Clause := c.filter (fun l => (ρ l.1).isNone)
theorem mem_restrictClause (ρ : Assignment) (c : Clause) (l : Lit) : l ∈ restrictClause ρ c ↔ l ∈ c ∧ ρ l.1 = none := by
  simp only [restrictClause, List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by cases h : ρ l.1 with | none => rfl | some b => simp [h] at h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by simp [h2]⟩
theorem restrictClause_nil (ρ : Assignment) : restrictClause ρ [] = [] := rfl
def restrictCNF (ρ : Assignment) (φ : CNF) : CNF := φ.filterMap (fun c => if killedB ρ c then none else some (restrictClause ρ c))
theorem mem_restrictCNF (ρ : Assignment) (φ : CNF) (c' : Clause) : c' ∈ restrictCNF ρ φ ↔ ∃ c ∈ φ, ¬ ClauseKilled ρ c ∧ c' = restrictClause ρ c := by
  simp only [restrictCNF, List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, hf⟩
    by_cases hk : killedB ρ c = true
    · simp [hk] at hf
    · simp only [hk] at hf
      exact ⟨c, hc, fun h => hk (killedB_iff ρ c |>.mpr h), (Option.some.inj hf).symm⟩
  · rintro ⟨c, hc, hk, rfl⟩
    exact ⟨c, hc, by simp [killedB_iff, hk]⟩
def restrictStep (ρ : Assignment) (s : ResStep) : ResStep :=
  ⟨s.pivot, restrictClause ρ s.left, restrictClause ρ s.right, restrictClause ρ s.out⟩
def keepB (ρ : Assignment) (s : ResStep) : Bool := (ρ s.pivot).isNone && !killedB ρ s.left && !killedB ρ s.right
theorem keepB_eq_true_iff (ρ : Assignment) (s : ResStep) : keepB ρ s = true ↔ ρ s.pivot = none ∧ killedB ρ s.left = false ∧ killedB ρ s.right = false := by simp [keepB, Bool.and_eq_true, and_assoc]
def tryRestrict (ρ : Assignment) (s : ResStep) : Option ResStep := if keepB ρ s then some (restrictStep ρ s) else none
theorem tryRestrict_eq_some_iff (ρ : Assignment) (s s' : ResStep) : tryRestrict ρ s = some s' ↔ keepB ρ s = true ∧ s' = restrictStep ρ s := by
  unfold tryRestrict
  by_cases h : keepB ρ s = true
  · simp [h, eq_comm]
  · simp [h]
theorem tryRestrict_eq_none_iff (ρ : Assignment) (s : ResStep) : tryRestrict ρ s = none ↔ keepB ρ s = false := by
  unfold tryRestrict
  by_cases h : keepB ρ s = true <;> simp [h]
def restrictProof (ρ : Assignment) (π : ResProof) : ResProof := π.filterMap (tryRestrict ρ)
/-! ## §2 步级：限制不破坏合法性 -/
theorem mem_resolventLits_restrict {ρ : Assignment} {s : ResStep} {l : Lit} (hl : l ∈ (restrictStep ρ s).resolventLits) : l ∈ s.resolventLits ∧ ρ l.1 = none := by
  have hl' := hl
  simp only [ResStep.resolventLits, restrictStep] at hl'
  rcases List.mem_append.mp hl' with h | h
  · obtain ⟨hmem, hne⟩ := List.mem_filter.mp h
    obtain ⟨hlc, hn⟩ := (mem_restrictClause ρ s.left l).mp hmem
    exact ⟨List.mem_append_left _ (List.mem_filter.mpr ⟨hlc, hne⟩), hn⟩
  · obtain ⟨hmem, hne⟩ := List.mem_filter.mp h
    obtain ⟨hlc, hn⟩ := (mem_restrictClause ρ s.right l).mp hmem
    exact ⟨List.mem_append_right _ (List.mem_filter.mpr ⟨hlc, hne⟩), hn⟩
/-- **真关系 1（步级）**：`s` 合法且 `ρ` 不赋值 pivot ⇒ 限制后仍合法。 -/
theorem restrictStep_legal {ρ : Assignment} {s : ResStep} (hleg : s.Legal) (hp : ρ s.pivot = none) : (restrictStep ρ s).Legal := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hleg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (mem_restrictClause ρ s.left (s.pivot, true)).mpr ⟨h1, hp⟩
  · intro hmem; exact h2 ((mem_restrictClause ρ s.left (s.pivot, false)).mp hmem).1
  · exact (mem_restrictClause ρ s.right (s.pivot, false)).mpr ⟨h3, hp⟩
  · intro hmem; exact h4 ((mem_restrictClause ρ s.right (s.pivot, true)).mp hmem).1
  · apply List.all_eq_true.mpr; intro l hl
    rw [decide_eq_true_eq]
    obtain ⟨hmem, hn⟩ := mem_resolventLits_restrict hl
    exact (mem_restrictClause ρ s.out l).mpr
      ⟨decide_eq_true_eq.mp (List.all_eq_true.mp h5 l hmem), hn⟩
theorem killed_out_of_killed_parent {ρ : Assignment} {s : ResStep} (hleg : s.Legal) (hp : ρ s.pivot = none) (h : ClauseKilled ρ s.left ∨ ClauseKilled ρ s.right) : ClauseKilled ρ s.out := by
  have hne : ∀ {l : Lit}, ρ l.1 = some l.2 → l.1 ≠ s.pivot := by
    intro l hlt hEq; rw [hEq, hp] at hlt; simp at hlt
  rcases h with ⟨l, hl, hlt⟩ | ⟨l, hl, hlt⟩
  · exact ⟨l, hleg.mem_out (List.mem_append_left _
      (List.mem_filter.mpr ⟨hl, by simp [hne hlt]⟩)), hlt⟩
  · exact ⟨l, hleg.mem_out (List.mem_append_right _
      (List.mem_filter.mpr ⟨hl, by simp [hne hlt]⟩)), hlt⟩
/-! ## §3 语义：限制保持不可满足（无条件） -/
def extend (ρ : Assignment) (τ : ℕ → Bool) : ℕ → Bool := fun v => (ρ v).getD (τ v)
theorem extend_eq_of_none {ρ : Assignment} {τ : ℕ → Bool} {v : ℕ} (h : ρ v = none) : extend ρ τ v = τ v := by simp [extend, h]
theorem extend_eq_of_some {ρ : Assignment} {τ : ℕ → Bool} {v : ℕ} {b : Bool} (h : ρ v = some b) : extend ρ τ v = b := by simp [extend, h]
theorem clauseSat_of_killed {ρ : Assignment} {τ : ℕ → Bool} {c : Clause} (h : ClauseKilled ρ c) : ClauseSat c (extend ρ τ) := by obtain ⟨l, hl, hv⟩ := h; exact ⟨l, hl, extend_eq_of_some hv⟩
theorem clauseSat_of_restrict {ρ : Assignment} {τ : ℕ → Bool} {c : Clause} (_hk : ¬ ClauseKilled ρ c) (h : ClauseSat (restrictClause ρ c) τ) : ClauseSat c (extend ρ τ) := by
  obtain ⟨l, hl, hsat⟩ := h
  obtain ⟨hlc, hn⟩ := (mem_restrictClause ρ c l).mp hl
  exact ⟨l, hlc, by rw [extend_eq_of_none hn]; exact hsat⟩
/-- **真关系 2（语义，无条件）**：限制后公式的满足赋值可补全为原公式的满足赋值。 -/
theorem cnfsat_extend_of_restrictCNF {ρ : Assignment} {τ : ℕ → Bool} {φ : CNF} (h : CNFSat (restrictCNF ρ φ) τ) : CNFSat φ (extend ρ τ) := by
  intro c hc
  by_cases hk : ClauseKilled ρ c
  · exact clauseSat_of_killed hk
  · exact clauseSat_of_restrict hk
      (h (restrictClause ρ c) ((mem_restrictCNF ρ φ (restrictClause ρ c)).mpr ⟨c, hc, hk, rfl⟩))
theorem satisfiable_of_restrictCNF {ρ : Assignment} {φ : CNF} (h : Satisfiable (restrictCNF ρ φ)) : Satisfiable φ := by obtain ⟨τ, hτ⟩ := h; exact ⟨extend ρ τ, cnfsat_extend_of_restrictCNF hτ⟩
theorem unsatisfiable_of_restrictCNF {ρ : Assignment} {φ : CNF} (h : Unsatisfiable φ) : Unsatisfiable (restrictCNF ρ φ) :=
  fun hsat => h (satisfiable_of_restrictCNF hsat)
/-! ## §4 宽度：限制不增宽 -/
theorem restrictClause_width_le (ρ : Assignment) (c : Clause) : clauseWidth (restrictClause ρ c) ≤ clauseWidth c := clauseWidth_filter_le c _
theorem stepWidth_restrictStep_le (ρ : Assignment) (s : ResStep) : stepWidth (restrictStep ρ s) ≤ stepWidth s := by
  simp only [stepWidth, restrictStep]
  refine max_le (le_trans (restrictClause_width_le ρ s.left) (le_max_left _ _)) ?_
  refine max_le ?_ ?_
  · exact le_trans (le_trans (restrictClause_width_le ρ s.right) (le_max_left _ _)) (le_max_right _ _)
  · exact le_trans (le_trans (restrictClause_width_le ρ s.out) (le_max_right _ _)) (le_max_right _ _)
/-- **宽度引理**：限制后的证明宽度不超过原证明。 -/
theorem proofWidth_restrictProof_le (ρ : Assignment) (π : ResProof) : proofWidth (restrictProof ρ π) ≤ proofWidth π := by
  apply foldr_max_le
  intro a ha
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
  obtain ⟨t, ht, hts⟩ := (List.mem_filterMap.mp hs : _)
  by_cases hp : keepB ρ t = true
  · rw [tryRestrict_eq_some_iff] at hts; rw [hts.2]
    exact le_trans (stepWidth_restrictStep_le ρ t) (stepWidth_le_proofWidth ht)
  · have hnone : tryRestrict ρ t = none := (tryRestrict_eq_none_iff ρ t).mpr (by simpa using hp); rw [hnone] at hts
    exact absurd hts (by simp)
/-! ## §5 计数：被杀的子句消失、其余只变短 -/
theorem length_restrictCNF_add_killed (ρ : Assignment) (φ : CNF) :
    (restrictCNF ρ φ).length + (φ.filter (fun c => killedB ρ c)).length = φ.length := by
  induction φ with
  | nil => simp [restrictCNF]
  | cons c t ih =>
      by_cases h : killedB ρ c = true
      · simp [restrictCNF, h] at *; omega
      · simp [restrictCNF, h] at *; omega

/-! ## §6 反驳级：两个显式前提下的 restriction 定理 -/
theorem ValidFrom_legal_of_mem {avail : CNF} {steps : List ResStep} (hv : ValidFrom avail steps) : ∀ s ∈ steps, s.Legal := by
  induction steps generalizing avail with
  | nil => intro s hs; simp at hs
  | cons t rest ih =>
      intro s hs
      obtain ⟨hleg, _, _, hvrest⟩ := hv
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact hleg
      · exact ih hvrest s hmem
theorem validFrom_restrict_aux (ρ : Assignment) : ∀ (steps : List ResStep) (avail avail' : CNF), (∀ c ∈ avail, ClauseKilled ρ c ∨ restrictClause ρ c ∈ avail') → (∀ s ∈ steps, ρ s.pivot = none) → ValidFrom avail steps → ValidFrom avail' (steps.filterMap (tryRestrict ρ)) := by
  intro steps
  induction steps with
  | nil => intro avail avail' _ _ _; trivial
  | cons s rest ih =>
      intro avail avail' hinv hpiv hvalid
      obtain ⟨hleg, hl, hr, hvrest⟩ := hvalid
      have hp : ρ s.pivot = none := hpiv s (by simp)
      have hpiv' : ∀ t ∈ rest, ρ t.pivot = none := fun t ht => hpiv t (by simp [ht])
      have hdrop : ∀ (hout : ClauseKilled ρ s.out), tryRestrict ρ s = none →
          ValidFrom avail' ((s :: rest).filterMap (tryRestrict ρ)) := by
        intro hout hk
        have hinv' : ∀ c ∈ avail ++ [s.out], ClauseKilled ρ c ∨ restrictClause ρ c ∈ avail' := by
          intro c hc
          rcases List.mem_append.mp hc with h | h
          · exact hinv c h
          · exact Or.inl (List.mem_singleton.mp h ▸ hout)
        simpa [hk] using ih (avail ++ [s.out]) avail' hinv' hpiv' hvrest
      by_cases hkl : killedB ρ s.left = true
      · have hout := killed_out_of_killed_parent hleg hp (Or.inl ((killedB_iff ρ s.left).mp hkl))
        have hkeep : tryRestrict ρ s = none :=
          (tryRestrict_eq_none_iff ρ s).mpr (by simp [keepB, hp, hkl])
        exact hdrop hout hkeep
      · by_cases hkr : killedB ρ s.right = true
        · have hout := killed_out_of_killed_parent hleg hp (Or.inr ((killedB_iff ρ s.right).mp hkr))
          have hkeep : tryRestrict ρ s = none :=
            (tryRestrict_eq_none_iff ρ s).mpr (by simp [keepB, hp, hkl, hkr])
          exact hdrop hout hkeep
        · have hklf : killedB ρ s.left = false := by simpa using hkl
          have hkrf : killedB ρ s.right = false := by simpa using hkr
          have hlin : restrictClause ρ s.left ∈ avail' := by
            rcases hinv s.left hl with hk | hm
            · exact absurd ((killedB_iff ρ s.left).mpr hk) (by simp [hkl])
            · exact hm
          have hrin : restrictClause ρ s.right ∈ avail' := by
            rcases hinv s.right hr with hk | hm
            · exact absurd ((killedB_iff ρ s.right).mpr hk) (by simp [hkr])
            · exact hm
          have hinv' : ∀ c ∈ avail ++ [s.out], ClauseKilled ρ c ∨
              restrictClause ρ c ∈ avail' ++ [restrictClause ρ s.out] := by
            intro c hc
            rcases List.mem_append.mp hc with h | h
            · rcases hinv c h with hk | hm
              · exact Or.inl hk
              · exact Or.inr (List.mem_append_left _ hm)
            · exact Or.inr (List.mem_append_right _
                (List.mem_singleton.mp h ▸ List.mem_singleton_self _))
          have hkeep : tryRestrict ρ s = some (restrictStep ρ s) :=
            (tryRestrict_eq_some_iff ρ s (restrictStep ρ s)).mpr
              ⟨(keepB_eq_true_iff ρ s).mpr ⟨hp, hklf, hkrf⟩, rfl⟩
          rw [List.filterMap_cons, hkeep]
          exact ⟨restrictStep_legal hleg hp, hlin, hrin,
            ih (avail ++ [s.out]) (avail' ++ [restrictClause ρ s.out]) hinv' hpiv' hvrest⟩
theorem validFrom_restrict {ρ : Assignment} {φ : CNF} {π : ResProof} (haxiom : ∀ c ∈ φ, ¬ ClauseKilled ρ c) (hpiv : ∀ s ∈ π, ρ s.pivot = none) (h : ValidFrom φ π) : ValidFrom (restrictCNF ρ φ) (restrictProof ρ π) := by
  have hinv : ∀ c ∈ φ, ClauseKilled ρ c ∨ restrictClause ρ c ∈ restrictCNF ρ φ :=
    fun c hc => Or.inr
      ((mem_restrictCNF ρ φ (restrictClause ρ c)).mpr ⟨c, hc, haxiom c hc, rfl⟩)
  simpa [restrictProof] using validFrom_restrict_aux ρ π φ (restrictCNF ρ φ) hinv hpiv h
theorem getLast?_filterMap_of_getLast {α β : Type} {l : List α} {a : α} (h : l.getLast? = some a) {f : α → Option β} {b : β} (hf : f a = some b) : (l.filterMap f).getLast? = some b := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h
  rw [List.filterMap_append]
  simp [hf]
theorem lastOut_restrictProof {ρ : Assignment} {π : ResProof} {s : ResStep} (h : π.getLast? = some s) (hk : keepB ρ s = true) : (restrictProof ρ π).lastOut = some (restrictClause ρ s.out) := by
  have hf : tryRestrict ρ s = some (restrictStep ρ s) :=
    (tryRestrict_eq_some_iff ρ s (restrictStep ρ s)).mpr ⟨hk, rfl⟩
  have hg := getLast?_filterMap_of_getLast h hf
  unfold ResProof.lastOut
  show Option.map ResStep.out ((π.filterMap (tryRestrict ρ)).getLast?) = _
  rw [hg]; rfl
theorem lit_var_eq_pivot_of_out_nil {s : ResStep} (hleg : s.Legal) (hout : s.out = []) {l : Lit} (hl : l ∈ s.left) : l.1 = s.pivot := by
  by_contra hne
  have := hleg.mem_out (List.mem_append_left _
    (List.mem_filter.mpr ⟨hl, by simp [hne]⟩))
  rw [hout] at this; simp at this
theorem lit_var_eq_pivot_of_out_nil_right {s : ResStep} (hleg : s.Legal) (hout : s.out = []) {l : Lit} (hl : l ∈ s.right) : l.1 = s.pivot := by
  by_contra hne
  have := hleg.mem_out (List.mem_append_right _
    (List.mem_filter.mpr ⟨hl, by simp [hne]⟩))
  rw [hout] at this; simp at this
theorem killedB_eq_false_of_forall_none {ρ : Assignment} {c : Clause} (h : ∀ l ∈ c, ρ l.1 = none) : killedB ρ c = false := by
  by_contra hk
  obtain ⟨l, hl, hlt⟩ := (killedB_iff ρ c).mp (by simpa using hk)
  rw [h l hl] at hlt; simp at hlt
/-- **真关系 3（反驳级）**：两个显式前提下，限制后的证明反驳限制后的公式。 -/
theorem restrict_isRefutation {ρ : Assignment} {φ : CNF} {π : ResProof} (haxiom : ∀ c ∈ φ, ¬ ClauseKilled ρ c) (hpiv : ∀ s ∈ π, ρ s.pivot = none) (h : IsRefutation π φ) : IsRefutation (restrictProof ρ π) (restrictCNF ρ φ) := by
  obtain ⟨hvalid, hlast⟩ := h
  refine ⟨validFrom_restrict haxiom hpiv hvalid, ?_⟩
  unfold ResProof.lastOut at hlast
  cases hg : π.getLast? with
  | none => rw [hg] at hlast; simp at hlast
  | some s =>
      rw [hg] at hlast
      have hso : s.out = [] := by simpa using hlast
      have hmem : s ∈ π := by
        obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hg
        exact List.mem_append_right _ (List.mem_singleton_self s)
      have hleg : s.Legal := ValidFrom_legal_of_mem hvalid s hmem
      have hp : ρ s.pivot = none := hpiv s hmem
      have hkl : killedB ρ s.left = false := by
        apply killedB_eq_false_of_forall_none
        intro l hl; rw [lit_var_eq_pivot_of_out_nil hleg hso hl]; exact hp
      have hkr : killedB ρ s.right = false := by
        apply killedB_eq_false_of_forall_none
        intro l hl; rw [lit_var_eq_pivot_of_out_nil_right hleg hso hl]; exact hp
      have hk : keepB ρ s = true := (keepB_eq_true_iff ρ s).mpr ⟨hp, hkl, hkr⟩
      rw [lastOut_restrictProof hg hk, hso, restrictClause_nil]
/-! ## §7 无条件版本是**假**的：反例 -/
theorem no_refutation_emptyFormula (π : ResProof) : ¬ IsRefutation π [[]] := by
  rintro ⟨hvalid, hlast⟩
  cases π with
  | nil => unfold ResProof.lastOut at hlast; simp at hlast
  | cons s rest =>
      obtain ⟨hleg, hl, _, _⟩ := hvalid
      have hsl : s.left = [] := List.mem_singleton.mp hl
      obtain ⟨hp, _⟩ := hleg
      rw [hsl] at hp; simp at hp
def cnfPair : CNF := [[(0, true)], [(0, false)]]
def ρkill0 : Assignment := fun v => if v = 0 then some true else none
theorem restrictCNF_cnfPair_kill0 : restrictCNF ρkill0 cnfPair = [[]] := by simp [restrictCNF, killedB, restrictClause, cnfPair, ρkill0]
/-! ## §8 具体实例与 `#eval` -/
def proofPair : ResProof :=
  [{ pivot := 0, left := [(0, true)], right := [(0, false)], out := [] }]
def ρaway : Assignment := fun v => if v = 5 then some true else none
/-- **非空真实例**：`ρaway` 满足两个前提，限制后仍是反驳。 -/
theorem restrictPair_isRefutation : IsRefutation (restrictProof ρaway proofPair) (restrictCNF ρaway cnfPair) := by
  refine restrict_isRefutation (ρ := ρaway) ?_ ?_ (h := isRefutationB_iff proofPair cnfPair |>.mp (by decide))
  · intro c hc; simp only [cnfPair, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rintro ⟨l, hl, hv⟩ <;>
      exact absurd (List.mem_singleton.mp hl ▸ hv) (by simp [ρaway])
  · intro s hs; simp only [proofPair, List.mem_singleton] at hs
    subst hs; simp [ρaway]
-- 反例：2 条子句被杀 1 条（1 ≠ 2）；唯一一步被丢（0 ≠ 1），`[[]]` 无从反驳
#eval (restrictCNF ρkill0 cnfPair).length
#eval (restrictProof ρkill0 proofPair).length
-- 正例：不碰 pivot 时一步全保留（1 = 1）；宽度限制前后都是 1（不增，此处取等）
#eval (restrictProof ρaway proofPair).length
#eval proofWidth (restrictProof ρaway proofPair)
#eval proofWidth proofPair
end PvsNP.ResolutionRestriction
