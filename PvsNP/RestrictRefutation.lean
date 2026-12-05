/-
  PvsNP/RestrictRefutation.lean — Haken 路线缺件 (i)：restriction 的**定义缺口**

  `ResolutionRestriction.lean`（99840a0）已有条件版 `restrict_isRefutation`（ρ 不碰 pivot、
  不杀公理）、`restrictProof`、`proofWidth_restrictProof_le`——本文件不重证，只补**无条件**版缺的定义：

  * `WStep` 给每步打标签：`res`（标准归结，两父句都在 avail）或 `weakL`/`weakR`
    （单亲 weakening：父句在 avail 且父句 ⊆ 结论）；`IsRefutationW` 另允许 `[] ∈ φ`。
    旧口径 `IsRefutation` 正是本口径的 `res`-特例（`annotate_isRefutation`）。
  * **无条件** `restriction_of_refutationW`：pivot 被赋值时 `res` 步退化为 `weakR`/`weakL`
    （被证伪那侧父句不被满足，其限制仍在 avail），父句被满足时整步丢弃且结论句也被满足
    （`keepWB_false_imp_killed`）。空句永不被满足，故末步必存活。
  * 旧口径**不可能**无条件：`(x₀)∧(¬x₀)` 经 `ρ={x₀↦真}` 得 `[[]]`，`no_refutation_emptyFormula`
    说它没有旧反驳（`restriction_unconditional_false`）；同一限制在新口径下合法
    （`restrictPair_isRefutationW`，非空真实例）。

  零 `sorry` / `admit` / 新 `axiom`；只写本文件。
-/
import PvsNP.ResolutionRestriction
import PvsNP.PHPRestriction
namespace PvsNP.RestrictRefutation
open PvsNP.ProofAnalysis
open PvsNP.ResolutionWidth (stepWidth foldr_max_le le_foldr_max)
open PvsNP.ResolutionRestriction
  (ClauseKilled killedB killedB_iff restrictClause restrictCNF restrictStep
   mem_restrictClause restrictClause_nil mem_restrictCNF restrictProof
   restrictStep_legal killed_out_of_killed_parent getLast?_filterMap_of_getLast
   restrictCNF_cnfPair_kill0
   cnfPair ρkill0 proofPair no_refutation_emptyFormula)
abbrev Assignment := ℕ → Option Bool
inductive WKind where
  | res
  | weakL
  | weakR
  deriving DecidableEq, Repr
structure WStep where
  step : ResStep
  kind : WKind
  deriving DecidableEq, Repr
def subClause (c d : Clause) : Prop := ∀ l ∈ c, l ∈ d
theorem subClause_filter {ρ : Assignment} {c d : Clause} (h : subClause c d) :
    subClause (restrictClause ρ c) (restrictClause ρ d) := by
  intro l hl
  obtain ⟨hc, hn⟩ := (mem_restrictClause ρ c l).mp hl
  exact (mem_restrictClause ρ d l).mpr ⟨h l hc, hn⟩
def WStep.OK (w : WStep) (avail : CNF) : Prop :=
  match w.kind with
  | .res => w.step.Legal ∧ w.step.left ∈ avail ∧ w.step.right ∈ avail
  | .weakL => w.step.left ∈ avail ∧ subClause w.step.left w.step.out
  | .weakR => w.step.right ∈ avail ∧ subClause w.step.right w.step.out
def ValidFromW (avail : CNF) : List WStep → Prop
  | [] => True
  | w :: rest => w.OK avail ∧ ValidFromW (avail ++ [w.step.out]) rest
def lastOutW (π : List WStep) : Option Clause := π.getLast?.map (fun w => w.step.out)
def IsRefutationW (π : List WStep) (φ : CNF) : Prop :=
  ValidFromW φ π ∧ (lastOutW π = some [] ∨ [] ∈ φ)
def annotate (π : ResProof) : List WStep := π.map (fun s => ⟨s, .res⟩)
def restrictWStep (ρ : Assignment) (w : WStep) : WStep :=
  match w.kind with
  | .res =>
      match ρ w.step.pivot with
      | none => ⟨restrictStep ρ w.step, .res⟩
      | some true => ⟨restrictStep ρ w.step, .weakR⟩
      | some false => ⟨restrictStep ρ w.step, .weakL⟩
  | k => ⟨restrictStep ρ w.step, k⟩
def keepWB (ρ : Assignment) (w : WStep) : Bool :=
  match w.kind with
  | .res =>
      match ρ w.step.pivot with
      | none => !killedB ρ w.step.left && !killedB ρ w.step.right
      | some true => !killedB ρ w.step.right
      | some false => !killedB ρ w.step.left
  | .weakL => !killedB ρ w.step.left
  | .weakR => !killedB ρ w.step.right
def tryRestrictW (ρ : Assignment) (w : WStep) : Option WStep :=
  if keepWB ρ w then some (restrictWStep ρ w) else none
def restrictProofW (ρ : Assignment) (π : List WStep) : List WStep :=
  π.filterMap (tryRestrictW ρ)

theorem restrictProofW_length_le (ρ : Assignment) (π : List WStep) :
    (restrictProofW ρ π).length ≤ π.length := List.length_filterMap_le _ _
theorem restrictWStep_step (ρ : Assignment) (w : WStep) :
    (restrictWStep ρ w).step = restrictStep ρ w.step := by
  obtain ⟨s, k⟩ := w
  cases k
  · cases hp : ρ s.pivot with
    | none => simp [restrictWStep, hp]
    | some b => cases b <;> simp [restrictWStep, hp]
  · simp [restrictWStep]
  · simp [restrictWStep]
theorem assigned_subset_out {ρ : Assignment} {s : ResStep} {b : Bool} {c : Clause}
    (hleg : s.Legal) (hc : c = s.left ∨ c = s.right) (hp : ρ s.pivot = some b) :
    subClause (restrictClause ρ c) (restrictClause ρ s.out) := by
  intro l hl
  obtain ⟨v, bb⟩ := l
  obtain ⟨hm, hn⟩ := (mem_restrictClause ρ c (v, bb)).mp hl
  have hne : v ≠ s.pivot := by intro he; rw [he, hp] at hn; simp at hn
  have hres : (v, bb) ∈ s.resolventLits := by
    rcases hc with rfl | rfl
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hm, by simp [hne]⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hm, by simp [hne]⟩)
  exact (mem_restrictClause ρ s.out (v, bb)).mpr ⟨hleg.mem_out hres, hn⟩
theorem killed_out_of_assigned {ρ : Assignment} {s : ResStep} {b : Bool} {c : Clause}
    (hleg : s.Legal) (hc : c = s.left ∨ c = s.right) (hp : ρ s.pivot = some b)
    (hnot : (s.pivot, b) ∉ c) (h : ClauseKilled ρ c) : ClauseKilled ρ s.out := by
  obtain ⟨l, hl, hv⟩ := h
  obtain ⟨v, bb⟩ := l
  have hne : v ≠ s.pivot := by
    intro he
    have hb : bb = b := by
      have h' := hv; rw [he, hp] at h'; simpa using h'.symm
    exact hnot (by
      have : (v, bb) = (s.pivot, b) := by rw [he, hb]
      rwa [this] at hl)
  have hres : (v, bb) ∈ s.resolventLits := by
    rcases hc with rfl | rfl
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hl, by simp [hne]⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hl, by simp [hne]⟩)
  exact ⟨(v, bb), hleg.mem_out hres, hv⟩
theorem keepWB_false_imp_killed {ρ : Assignment} {w : WStep} {avail : CNF}
    (hk : keepWB ρ w = false) (hok : w.OK avail) : ClauseKilled ρ w.step.out := by
  obtain ⟨s, k⟩ := w
  cases k
  · obtain ⟨hleg, _, _⟩ := hok
    cases hp : ρ s.pivot with
    | none =>
        have hklr : killedB ρ s.left = true ∨ killedB ρ s.right = true := by
          cases hl : killedB ρ s.left <;> cases hr : killedB ρ s.right <;>
            simp [keepWB, hp, hl, hr] at hk ⊢
        rcases hklr with h | h
        · exact killed_out_of_killed_parent hleg hp (Or.inl ((killedB_iff ρ s.left).mp h))
        · exact killed_out_of_killed_parent hleg hp (Or.inr ((killedB_iff ρ s.right).mp h))
    | some b =>
        cases b
        · have hh : killedB ρ s.left = true := by simpa [keepWB, hp] using hk
          exact killed_out_of_assigned hleg (Or.inl rfl) hp hleg.2.1 ((killedB_iff ρ s.left).mp hh)
        · have hh : killedB ρ s.right = true := by simpa [keepWB, hp] using hk
          exact killed_out_of_assigned hleg (Or.inr rfl) hp hleg.2.2.2.1
            ((killedB_iff ρ s.right).mp hh)
  · obtain ⟨_, hsub⟩ := hok
    obtain ⟨l, hl, hv⟩ := (killedB_iff ρ s.left).mp (by simpa [keepWB] using hk)
    exact ⟨l, hsub l hl, hv⟩
  · obtain ⟨_, hsub⟩ := hok
    obtain ⟨l, hl, hv⟩ := (killedB_iff ρ s.right).mp (by simpa [keepWB] using hk)
    exact ⟨l, hsub l hl, hv⟩
theorem mem_avail'_of_not_killed {ρ : Assignment} {avail avail' : CNF}
    (hinv : ∀ c ∈ avail, ClauseKilled ρ c ∨ restrictClause ρ c ∈ avail')
    {c : Clause} (hc : c ∈ avail) (hk : killedB ρ c = false) :
    restrictClause ρ c ∈ avail' := by
  rcases hinv c hc with hk' | hm
  · exact absurd ((killedB_iff ρ c).mpr hk') (by simp [hk])
  · exact hm
theorem restrict_OK {ρ : Assignment} {w : WStep} {avail avail' : CNF}
    (hinv : ∀ c ∈ avail, ClauseKilled ρ c ∨ restrictClause ρ c ∈ avail')
    (hok : w.OK avail) (hk : keepWB ρ w = true) : (restrictWStep ρ w).OK avail' := by
  obtain ⟨s, k⟩ := w
  cases k
  · obtain ⟨hleg, hl, hr⟩ := hok
    cases hp : ρ s.pivot with
    | none =>
        have hklr : killedB ρ s.left = false ∧ killedB ρ s.right = false := by
          simpa [keepWB, hp, Bool.and_eq_true] using hk
        have hleft' := mem_avail'_of_not_killed hinv hl hklr.1
        have hright' := mem_avail'_of_not_killed hinv hr hklr.2
        simp only [restrictWStep, hp]
        exact ⟨restrictStep_legal hleg hp, hleft', hright'⟩
    | some b =>
        cases b
        · have hh : killedB ρ s.left = false := by simpa [keepWB, hp] using hk
          have hleft' := mem_avail'_of_not_killed hinv hl hh
          simp only [restrictWStep, hp]
          exact ⟨hleft', assigned_subset_out hleg (Or.inl rfl) hp⟩
        · have hh : killedB ρ s.right = false := by simpa [keepWB, hp] using hk
          have hright' := mem_avail'_of_not_killed hinv hr hh
          simp only [restrictWStep, hp]
          exact ⟨hright', assigned_subset_out hleg (Or.inr rfl) hp⟩
  · obtain ⟨hl, hsub⟩ := hok
    simp only [restrictWStep]
    exact ⟨mem_avail'_of_not_killed hinv hl (by simpa [keepWB] using hk), subClause_filter hsub⟩
  · obtain ⟨hr, hsub⟩ := hok
    simp only [restrictWStep]
    exact ⟨mem_avail'_of_not_killed hinv hr (by simpa [keepWB] using hk), subClause_filter hsub⟩
theorem invariant_append {ρ : Assignment} {avail avail' : CNF} {c : Clause}
    (hinv : ∀ d ∈ avail, ClauseKilled ρ d ∨ restrictClause ρ d ∈ avail')
    (hnew : ClauseKilled ρ c ∨ restrictClause ρ c ∈ avail') :
    ∀ d ∈ avail ++ [c], ClauseKilled ρ d ∨ restrictClause ρ d ∈ avail' := by
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · exact hinv d h
  · rw [List.mem_singleton] at h; subst h; exact hnew

theorem validFromW_restrict_aux (ρ : Assignment) :
    ∀ (steps : List WStep) (avail avail' : CNF),
      (∀ c ∈ avail, ClauseKilled ρ c ∨ restrictClause ρ c ∈ avail') →
      ValidFromW avail steps → ValidFromW avail' (restrictProofW ρ steps) := by
  intro steps
  induction steps with
  | nil => intro avail avail' _ _; trivial
  | cons w rest ih =>
      intro avail avail' hinv hvalid
      obtain ⟨hok, hrest⟩ := hvalid
      cases hk : keepWB ρ w with
      | true =>
          have hstep : tryRestrictW ρ w = some (restrictWStep ρ w) := by simp [tryRestrictW, hk]
          have hinv' : ∀ d ∈ avail, ClauseKilled ρ d ∨
              restrictClause ρ d ∈ avail' ++ [restrictClause ρ w.step.out] :=
            fun d hd => (hinv d hd).imp id (fun h => List.mem_append_left _ h)
          have hnew : ClauseKilled ρ w.step.out ∨
              restrictClause ρ w.step.out ∈ avail' ++ [restrictClause ρ w.step.out] := by
            by_cases hkill : killedB ρ w.step.out = true
            · exact Or.inl ((killedB_iff ρ w.step.out).mp hkill)
            · exact Or.inr (List.mem_append_right _ (List.mem_singleton_self _))
          have hrec := ih (avail ++ [w.step.out]) (avail' ++ [restrictClause ρ w.step.out])
            (invariant_append hinv' hnew) hrest
          rw [restrictProofW, List.filterMap_cons, hstep]
          refine ⟨restrict_OK hinv hok hk, ?_⟩
          simpa [restrictProofW, restrictWStep_step, restrictStep] using hrec
      | false =>
          have hstep : tryRestrictW ρ w = none := by simp [tryRestrictW, hk]
          rw [restrictProofW, List.filterMap_cons, hstep]
          exact ih (avail ++ [w.step.out]) avail'
            (invariant_append hinv (Or.inl (keepWB_false_imp_killed hk hok))) hrest

theorem mem_restrictCNF_nil {ρ : Assignment} {φ : CNF} (h : [] ∈ φ) : [] ∈ restrictCNF ρ φ :=
  (mem_restrictCNF ρ φ []).mpr ⟨[], h, by simp [ClauseKilled], by simp [restrictClause]⟩
theorem OK_of_mem {avail : CNF} {steps : List WStep} {w : WStep}
    (h : ValidFromW avail steps) (hm : w ∈ steps) : ∃ av, w.OK av := by
  induction steps generalizing avail with
  | nil => simp at hm
  | cons b rest ih =>
      obtain ⟨hok, hrest⟩ := h
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨avail, hok⟩
      · exact ih hrest hm
theorem lastOutW_restrict {ρ : Assignment} {π : List WStep} {w : WStep}
    (h : π.getLast? = some w) (hk : keepWB ρ w = true) :
    lastOutW (restrictProofW ρ π) = some (restrictClause ρ w.step.out) := by
  have hf : tryRestrictW ρ w = some (restrictWStep ρ w) := by simp [tryRestrictW, hk]
  have hg := getLast?_filterMap_of_getLast h hf
  unfold lastOutW restrictProofW
  rw [hg]
  simp only [Option.map_some]
  rw [restrictWStep_step]
  rfl
theorem restriction_of_refutationW {ρ : Assignment} {φ : CNF} {π : List WStep}
    (h : IsRefutationW π φ) : IsRefutationW (restrictProofW ρ π) (restrictCNF ρ φ) := by
  obtain ⟨hvalid, hend⟩ := h
  refine ⟨validFromW_restrict_aux ρ π φ (restrictCNF ρ φ) ?_ hvalid, ?_⟩
  · intro c hc
    by_cases hk : killedB ρ c = true
    · exact Or.inl ((killedB_iff ρ c).mp hk)
    · refine Or.inr ((mem_restrictCNF ρ φ (restrictClause ρ c)).mpr
        ⟨c, hc, fun hkc => hk ((killedB_iff ρ c).mpr hkc), rfl⟩)
  · rcases hend with hlast | hempty
    · cases hg : π.getLast? with
      | none =>
          exfalso
          have hnone : lastOutW π = none := by simp [lastOutW, hg]
          rw [hnone] at hlast
          simp at hlast
      | some w =>
          have hout : w.step.out = [] := by
            have h2 : lastOutW π = some w.step.out := by simp [lastOutW, hg]
            rw [h2] at hlast
            simpa using hlast
          have hmem : w ∈ π := List.mem_of_getLast? hg
          obtain ⟨av, hok⟩ := OK_of_mem hvalid hmem
          have hk : keepWB ρ w = true := by
            by_contra hkb
            have hkill := keepWB_false_imp_killed (by simpa using hkb) hok
            rw [hout] at hkill; obtain ⟨l, hl, _⟩ := hkill; simp at hl
          exact Or.inl (by
            have := lastOutW_restrict hg hk
            rw [this, hout, restrictClause_nil])
    · exact Or.inr (mem_restrictCNF_nil hempty)
theorem validFromW_annotate {φ : CNF} {π : ResProof} (h : ValidFrom φ π) :
    ValidFromW φ (annotate π) := by
  induction π generalizing φ with
  | nil => trivial
  | cons s rest ih =>
      obtain ⟨hleg, hl, hr, hrest⟩ := h
      exact ⟨⟨hleg, hl, hr⟩, ih hrest⟩
theorem lastOutW_annotate (π : ResProof) : lastOutW (annotate π) = π.lastOut := by
  unfold lastOutW annotate ResProof.lastOut
  rw [List.getLast?_map, Option.map_map]
  congr 1
theorem annotate_isRefutation {φ : CNF} {π : ResProof} (h : IsRefutation π φ) :
    IsRefutationW (annotate π) φ := ⟨validFromW_annotate h.1, Or.inl (by rw [lastOutW_annotate, h.2])⟩
theorem restriction_unconditional_false :
    ¬ (∀ (ρ : Assignment) (φ : CNF) (π : ResProof),
        IsRefutation π φ → IsRefutation (restrictProof ρ π) (restrictCNF ρ φ)) := by
  intro h
  have h' := h ρkill0 cnfPair proofPair (isRefutationB_iff proofPair cnfPair |>.mp (by decide))
  rw [restrictCNF_cnfPair_kill0] at h'
  exact no_refutation_emptyFormula _ h'
theorem restrictPair_isRefutationW :
    IsRefutationW (restrictProofW ρkill0 (annotate proofPair)) (restrictCNF ρkill0 cnfPair) :=
  restriction_of_refutationW
    (annotate_isRefutation (isRefutationB_iff proofPair cnfPair |>.mp (by decide)))
theorem emptyFormula_isRefutationW : IsRefutationW [] [[]] := ⟨trivial, Or.inr (by simp)⟩
example : (restrictProofW ρkill0 (annotate proofPair)).length = 1 := by decide

/-! ## §9 弱证明宽度 / 规模：restriction 不增（过滤只删步，单步不增宽/不增符号） -/

def stepSizeW (s : ResStep) : ℕ := s.left.length + s.right.length + s.out.length

def proofWidthW (π : List WStep) : ℕ := (π.map (fun w => stepWidth w.step)).foldr max 0

def proofSizeW (π : List WStep) : ℕ := (π.map (fun w => stepSizeW w.step)).sum

theorem restrictClause_length_le (ρ : Assignment) (c : Clause) :
    (restrictClause ρ c).length ≤ c.length := List.length_filter_le _ _

theorem restrictWStep_of_try {ρ : Assignment} {w w' : WStep}
    (h : tryRestrictW ρ w = some w') : w' = restrictWStep ρ w := by
  by_cases hk : keepWB ρ w = true
  · have hsome : tryRestrictW ρ w = some (restrictWStep ρ w) := by simp [tryRestrictW, hk]
    rw [hsome] at h; cases h; rfl
  · have hnone : tryRestrictW ρ w = none := by simp [tryRestrictW, hk]
    rw [hnone] at h; exact absurd h (by simp)

theorem stepSizeW_restrictWStep_le (ρ : Assignment) {w w' : WStep}
    (h : tryRestrictW ρ w = some w') : stepSizeW w'.step ≤ stepSizeW w.step := by
  rw [restrictWStep_of_try h, restrictWStep_step]
  simp only [stepSizeW, restrictStep]
  have h1 := restrictClause_length_le ρ w.step.left
  have h2 := restrictClause_length_le ρ w.step.right
  have h3 := restrictClause_length_le ρ w.step.out
  omega

theorem proofWidthW_restrictProofW_le (ρ : Assignment) (π : List WStep) :
    proofWidthW (restrictProofW ρ π) ≤ proofWidthW π := by
  unfold proofWidthW
  apply foldr_max_le
  intro a ha
  obtain ⟨w', hw', rfl⟩ := List.mem_map.mp ha
  obtain ⟨w, hw, htry⟩ := List.mem_filterMap.mp hw'
  rw [restrictWStep_of_try htry, restrictWStep_step]
  exact le_trans (PvsNP.ResolutionRestriction.stepWidth_restrictStep_le ρ w.step)
    (le_foldr_max (List.mem_map.mpr ⟨w, hw, rfl⟩))

theorem sum_map_filterMap_le {α : Type} (f : α → ℕ) (g : α → Option α)
    (l : List α) (h : ∀ a b, g a = some b → f b ≤ f a) :
    ((l.filterMap g).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      cases hg : g a with
      | none => simp [hg]; omega
      | some b =>
          have hb := h a b hg
          simp [hg]
          omega

theorem proofSizeW_restrictProofW_le (ρ : Assignment) (π : List WStep) :
    proofSizeW (restrictProofW ρ π) ≤ proofSizeW π := by
  unfold proofSizeW restrictProofW
  exact sum_map_filterMap_le (fun w => stepSizeW w.step) (tryRestrictW ρ) π
    (fun _ _ h => stepSizeW_restrictWStep_le ρ h)

/-! ## §10 weakening 步保满足：父句满足 ⇒ 结论句满足（子句满足对加文字单调） -/

theorem clauseSat_mono {c d : Clause} {σ : ℕ → Bool} (h : subClause c d)
    (hc : ClauseSat c σ) : ClauseSat d σ := by
  obtain ⟨l, hl, hv⟩ := hc
  exact ⟨l, h l hl, hv⟩

theorem weakL_sat {σ : ℕ → Bool} {avail : CNF} {w : WStep} (hok : w.OK avail)
    (hk : w.kind = WKind.weakL) (h : ClauseSat w.step.left σ) :
    ClauseSat w.step.out σ := by
  obtain ⟨s, k⟩ := w
  cases k
  · simp at hk
  · simp only [WStep.OK] at hok; exact clauseSat_mono hok.2 h
  · simp at hk

theorem weakR_sat {σ : ℕ → Bool} {avail : CNF} {w : WStep} (hok : w.OK avail)
    (hk : w.kind = WKind.weakR) (h : ClauseSat w.step.right σ) :
    ClauseSat w.step.out σ := by
  obtain ⟨s, k⟩ := w
  cases k
  · simp at hk
  · simp at hk
  · simp only [WStep.OK] at hok; exact clauseSat_mono hok.2 h

/-! ## §11 与 `PHPRestriction.applyCNF` 的桥：两者逐句同一分派（满足⇒丢，否则收缩） -/

theorem litVal_some_true_iff (ρ : Assignment) (l : Lit) :
    PvsNP.litVal ρ l = some true ↔ ρ l.1 = some l.2 := by
  obtain ⟨v, b⟩ := l
  simp only [PvsNP.litVal]
  cases h : ρ v with
  | none => simp
  | some c => simp [beq_iff_eq]

theorem killedB_iff_restrictDNF_true (ρ : Assignment) (c : Clause) :
    killedB ρ c = true ↔ PvsNP.restrictDNF ρ c = some true := by
  rw [killedB_iff, PvsNP.restrictDNF_some_true]
  constructor
  · rintro ⟨l, hl, hv⟩; exact ⟨l, hl, (litVal_some_true_iff ρ l).mpr hv⟩
  · rintro ⟨l, hl, hv⟩; exact ⟨l, hl, (litVal_some_true_iff ρ l).mp hv⟩

theorem shrinkClause_eq_restrictClause (ρ : Assignment) (c : Clause) :
    PvsNP.PHPRestriction.shrinkClause ρ c = restrictClause ρ c := by
  unfold PvsNP.PHPRestriction.shrinkClause restrictClause
  apply List.filter_congr
  intro l _
  cases h : ρ l.1 <;> simp [PvsNP.litVal, h]

theorem restrictOne_eq (ρ : Assignment) (c : Clause) :
    PvsNP.PHPRestriction.restrictOne ρ c =
      (if killedB ρ c then none else some (restrictClause ρ c)) := by
  by_cases hk : killedB ρ c = true
  · have hdnf := (killedB_iff_restrictDNF_true ρ c).mp hk
    simp [PvsNP.PHPRestriction.restrictOne, hdnf, hk]
  · have hkf : killedB ρ c = false := by simpa using hk
    have hne : PvsNP.restrictDNF ρ c ≠ some true :=
      fun hd => hk ((killedB_iff_restrictDNF_true ρ c).mpr hd)
    cases hd : PvsNP.restrictDNF ρ c with
    | none => simp [PvsNP.PHPRestriction.restrictOne, hd, hkf, shrinkClause_eq_restrictClause]
    | some b =>
        cases b
        · have hsh := PvsNP.PHPRestriction.shrinkClause_eq_nil_of_falsified (ρ := ρ) hd
          rw [shrinkClause_eq_restrictClause] at hsh
          simp [PvsNP.PHPRestriction.restrictOne, hd, hkf, hsh]
        · exact absurd hd hne

theorem applyCNF_eq_restrictCNF (ρ : Assignment) (φ : CNF) :
    PvsNP.PHPRestriction.applyCNF ρ φ = restrictCNF ρ φ := by
  induction φ with
  | nil => rfl
  | cons c t _ =>
      simp [PvsNP.PHPRestriction.applyCNF, restrictCNF, restrictOne_eq]

example : proofSizeW (restrictProofW ρkill0 (annotate proofPair)) = 0 := by decide
example : proofSizeW (annotate proofPair) = 2 := by decide
example : proofWidthW (restrictProofW ρkill0 (annotate proofPair)) = 0 := by decide
example : proofWidthW (annotate proofPair) = 1 := by decide

/-! ## §12 旧口径 → 新口径入口 -/

theorem annotate_refutation {φ : CNF} {π : ResProof} (h : IsRefutation π φ) :
    IsRefutationW (annotate π) φ := annotate_isRefutation h

end PvsNP.RestrictRefutation
