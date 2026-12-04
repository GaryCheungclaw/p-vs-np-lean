/-
  PvsNP/Depth3DNFPart.lean — §D1 收口（二）：电路 → DNF3 的提取与计数（DNF 半边）。

  `okD`/`dnfOfC`：把 DNF 读法下的（归一化）深度 ≤3 电路读成 DNF3；`dnfOfC_eval/_size/
  dnfOfC_mem_width` 给出求值、字面量数、宽度三条桥。`dnf_bound_of_ok`：宽 ≤2 且算 PARITY
  ⇒ 字面量数 ≥ `2^(n-1-⌊n/2⌋)`。死项（含空 clause）在前述下过滤掉（`liveT`）。
-/
import PvsNP.Depth3LowerCNF
import Mathlib.Tactic

namespace PvsNP.Depth3Capstone
open PvsNP.ShortClause PvsNP.Cnf3Parity PvsNP.Parity3Construct PvsNP.Depth3Normalize
open PvsNP.Target (Circuit evalC evalAll evalAny depthC depthL sizeC sizeL isLitC allLit allLit_of_depthL_zero depthC_le_depthL isLitC_spec)
variable {n : ℕ}

def toLit (i0 : Fin n) : Circuit n → Lit n
  | .lit i b => (i, b)
  | _ => (i0, false)
def litsOfC (i0 : Fin n) : Circuit n → Clause n
  | .lit i b => [(i, b)]
  | .or cs => cs.map (toLit i0)
  | .and _ => []
mutual
def okD : Circuit n → Bool
  | .lit _ _ => true
  | .and cs => cs.all (fun c => isLitC c || isClauseC c)
  | .or cs => okDL cs
def okDL : List (Circuit n) → Bool
  | [] => true
  | c :: cs => okD c && okDL cs
end
mutual
def dnfOfC (i0 : Fin n) : Circuit n → DNF3 n
  | .lit i b => [[[(i, b)]]]
  | .and cs => [cs.map (litsOfC i0)]
  | .or cs => dnfOfL i0 cs
def dnfOfL (i0 : Fin n) : List (Circuit n) → DNF3 n
  | [] => []
  | c :: cs => dnfOfC i0 c ++ dnfOfL i0 cs
end
lemma dnfOfL_cons (i0 : Fin n) (c : Circuit n) (cs : List (Circuit n)) : dnfOfL i0 (c :: cs) = dnfOfC i0 c ++ dnfOfL i0 cs := rfl
def widthOK : Circuit n → Prop
  | .lit _ _ => True
  | .and cs => (cs.all isLitC = true → cs.length ≤ 2) ∧ ∀ c ∈ cs, widthOK c
  | .or cs => (cs.all isLitC = true → cs.length ≤ 2) ∧ ∀ c ∈ cs, widthOK c
lemma widthOK_or {cs : List (Circuit n)} (hw : widthOK (.or cs)) : (cs.all isLitC = true → cs.length ≤ 2) ∧ ∀ c ∈ cs, widthOK c := by
  simpa only [widthOK] using hw
lemma widthOK_and {cs : List (Circuit n)} (hw : widthOK (.and cs)) : (cs.all isLitC = true → cs.length ≤ 2) ∧ ∀ c ∈ cs, widthOK c := by
  simpa only [widthOK] using hw
lemma okDL_eq : ∀ (cs : List (Circuit n)), okDL cs = cs.all (fun c => okD c)
  | [] => rfl
  | c :: cs => by simp [okDL, okDL_eq cs]
def tSz (T : Term3 n) : ℕ := (T.map List.length).sum def dSz (D : DNF3 n) : ℕ := (D.map tSz).sum
lemma evalAll_eq : ∀ (cs : List (Circuit n)) (x : Fin n → Bool), evalAll cs x = cs.all (fun c => evalC c x)
  | [], _ => rfl
  | c :: cs, x => by simp [PvsNP.Target.evalAll, evalAll_eq cs x]
lemma evalAny_eq : ∀ (cs : List (Circuit n)) (x : Fin n → Bool), evalAny cs x = cs.any (fun c => evalC c x)
  | [], _ => rfl
  | c :: cs, x => by simp [PvsNP.Target.evalAny, evalAny_eq cs x]
lemma litEval_toLit (i0 : Fin n) {c : Circuit n} (h : isLitC c = true) (x : Fin n → Bool) : litEval x (toLit i0 c) = evalC c x := by
  obtain ⟨i, b, rfl⟩ := PvsNP.Target.isLitC_spec h
  simp [toLit, litEval, PvsNP.Target.evalC]
lemma sizeC_of_isLit {c : Circuit n} (h : isLitC c = true) : sizeC c = 1 := by
  obtain ⟨i, b, rfl⟩ := PvsNP.Target.isLitC_spec h
  rfl
lemma sizeL_eq_length : ∀ {cs : List (Circuit n)}, cs.all isLitC = true → sizeL cs = cs.length
  | [], _ => rfl
  | c :: cs, h => by
      have h1 : isLitC c = true := (List.all_eq_true.mp h) c (by simp)
      have h2 : cs.all isLitC = true :=
        List.all_eq_true.mpr (fun a ha => (List.all_eq_true.mp h) a (by simp [ha]))
      rw [PvsNP.Target.sizeL, sizeC_of_isLit h1, sizeL_eq_length h2, List.length_cons]; omega
lemma litsOfC_len (i0 : Fin n) {c : Circuit n} (h : isLitC c = true ∨ isClauseC c = true) : (litsOfC i0 c).length = sizeC c := by
  rcases h with h | h
  · obtain ⟨i, b, rfl⟩ := PvsNP.Target.isLitC_spec h; rfl
  · cases c with
    | lit i b => simp [isClauseC] at h
    | and cs => simp [isClauseC] at h
    | or cs =>
        have hc : cs.all isLitC = true := by simpa [isClauseC] using h
        show (cs.map (toLit i0)).length = sizeC (.or cs)
        rw [List.length_map, show sizeC (.or cs) = sizeL cs from rfl, sizeL_eq_length hc]
lemma litsOfC_eval (i0 : Fin n) {c : Circuit n} (h : isLitC c = true ∨ isClauseC c = true) (x : Fin n → Bool) : clauseEval x (litsOfC i0 c) = evalC c x := by
  rcases h with h | h
  · obtain ⟨i, b, rfl⟩ := PvsNP.Target.isLitC_spec h
    simp [litsOfC, clauseEval, litEval, PvsNP.Target.evalC]
  · cases c with
    | lit i b => simp [isClauseC] at h
    | and cs => simp [isClauseC] at h
    | or cs =>
        have hc : cs.all isLitC = true := by simpa [isClauseC] using h
        show (cs.map (toLit i0)).any (litEval x) = evalAny cs x
        rw [any_map', evalAny_eq]
        exact any_congr_mem _ _ _ (fun d hd => litEval_toLit i0 (List.all_eq_true.mp hc d hd) x)
lemma litsOfC_width (i0 : Fin n) {c : Circuit n} (h : isLitC c = true ∨ isClauseC c = true) (hw : widthOK c) :
    (litsOfC i0 c).length ≤ 2 := by
  rcases h with h | h
  · obtain ⟨i, b, rfl⟩ := PvsNP.Target.isLitC_spec h; simp [litsOfC]
  · cases c with
    | lit i b => simp [isClauseC] at h
    | and cs => simp [isClauseC] at h
    | or cs =>
        have hc : cs.all isLitC = true := by simpa [isClauseC] using h
        show (cs.map (toLit i0)).length ≤ 2
        rw [List.length_map]
        exact (widthOK_or hw).1 hc
lemma dnf3Eval_append (x : Fin n → Bool) : ∀ (a b : DNF3 n), dnf3Eval x (a ++ b) = (dnf3Eval x a || dnf3Eval x b)
  | [], b => by simp [dnf3Eval]
  | a :: as, b => by
      simp [dnf3Eval, Bool.or_assoc]
lemma dSz_append : ∀ (a b : DNF3 n), dSz (a ++ b) = dSz a + dSz b
  | [], b => by simp [dSz]
  | a :: as, b => by simp [dSz, Nat.add_assoc]
lemma dSz_cons (T : Term3 n) (D : DNF3 n) : dSz (T :: D) = tSz T + dSz D := by
  unfold dSz; rw [List.map_cons, List.sum_cons]
lemma tSz_map_litsOfC (i0 : Fin n) : ∀ (cs : List (Circuit n)), (∀ c ∈ cs, isLitC c = true ∨ isClauseC c = true) → tSz (cs.map (litsOfC i0)) = sizeL cs
  | [], _ => rfl
  | c :: cs, h => by
      have h' : ∀ x ∈ cs, isLitC x = true ∨ isClauseC x = true := fun x hx => h x (by simp [hx])
      have ih := tSz_map_litsOfC i0 cs h'
      have hc := litsOfC_len i0 (h c (by simp))
      calc tSz ((c :: cs).map (litsOfC i0))
          = tSz (litsOfC i0 c :: cs.map (litsOfC i0)) := by rw [List.map_cons]
        _ = (litsOfC i0 c).length + tSz (cs.map (litsOfC i0)) := by
              rw [tSz, List.map_cons, List.sum_cons]; rfl
        _ = sizeC c + sizeL cs := by rw [hc, ih]
        _ = sizeL (c :: cs) := rfl
mutual
lemma dnfOfC_eval (i0 : Fin n) : ∀ (c : Circuit n), okD c = true → ∀ x : Fin n → Bool, dnf3Eval x (dnfOfC i0 c) = evalC c x
  | .lit i b, _, x => by simp [dnfOfC, dnf3Eval, term3Eval, clauseEval, litEval, PvsNP.Target.evalC]
  | .and cs, h, x => by
      have h' : ∀ c ∈ cs, isLitC c = true ∨ isClauseC c = true := by
        intro c hc; have := (List.all_eq_true.mp h) c hc; simpa using this
      simp only [dnfOfC, dnf3Eval, List.any_cons, List.any_nil, Bool.or_false, term3Eval]
      rw [show evalC (.and cs) x = evalAll cs x from rfl, evalAll_eq, all_map']
      exact all_congr_mem _ _ _ (fun c hc => litsOfC_eval i0 (h' c hc) x)
  | .or cs, h, x => dnfOfC_evalL i0 cs (by rw [← okDL_eq]; exact h) x
lemma dnfOfC_evalL (i0 : Fin n) : ∀ (cs : List (Circuit n)), cs.all okD = true → ∀ x : Fin n → Bool, dnf3Eval x (dnfOfL i0 cs) = evalAny cs x
  | [], _, x => rfl
  | c :: cs, h, x => by
      have hc : okD c = true := (List.all_eq_true.mp h) c (by simp)
      have hcs : cs.all okD = true :=
        List.all_eq_true.mpr (fun a ha => (List.all_eq_true.mp h) a (by simp [ha]))
      rw [dnfOfL_cons, dnf3Eval_append, dnfOfC_eval i0 c hc x, dnfOfC_evalL i0 cs hcs x,
        evalAny_eq, evalAny_eq]
      rfl
end
mutual
lemma dnfOfC_size (i0 : Fin n) : ∀ (c : Circuit n), okD c = true → dSz (dnfOfC i0 c) = sizeC c
  | .lit i b, _ => rfl
  | .and cs, h => by
      have h' : ∀ c ∈ cs, isLitC c = true ∨ isClauseC c = true := by
        intro c hc; have := (List.all_eq_true.mp h) c hc; simpa using this
      show dSz [cs.map (litsOfC i0)] = sizeL cs
      simp [dSz, tSz_map_litsOfC i0 cs h']
  | .or cs, h => dnfOfC_sizeL i0 cs (by rw [← okDL_eq]; exact h)
lemma dnfOfC_sizeL (i0 : Fin n) : ∀ (cs : List (Circuit n)), cs.all okD = true → dSz (dnfOfL i0 cs) = sizeL cs
  | [], _ => rfl
  | c :: cs, h => by
      have hc : okD c = true := (List.all_eq_true.mp h) c (by simp)
      have hcs : cs.all okD = true :=
        List.all_eq_true.mpr (fun a ha => (List.all_eq_true.mp h) a (by simp [ha]))
      rw [dnfOfL_cons, dSz_append, dnfOfC_size i0 c hc, dnfOfC_sizeL i0 cs hcs]
      rfl
end
lemma mem_dnfOfL (i0 : Fin n) : ∀ (cs : List (Circuit n)) (T : Term3 n), T ∈ dnfOfL i0 cs → ∃ c ∈ cs, T ∈ dnfOfC i0 c
  | [], T, hT => by simp [dnfOfL] at hT
  | c :: cs, T, hT => by
      rw [dnfOfL_cons, List.mem_append] at hT
      rcases hT with hT | hT
      · exact ⟨c, by simp, hT⟩
      · obtain ⟨c', hc', hT'⟩ := mem_dnfOfL i0 cs T hT
        exact ⟨c', by simp [hc'], hT'⟩
lemma dnfOfC_mem_width (i0 : Fin n) : ∀ (c : Circuit n), okD c = true → widthOK c → ∀ T, T ∈ dnfOfC i0 c → ∀ cl, cl ∈ T → cl.length ≤ 2
  | .lit i b, _, _, T, hT, cl, hcl => by
      simp [dnfOfC] at hT
      subst hT
      simp at hcl
      subst hcl
      simp
  | .and cs, h, hw, T, hT, cl, hcl => by
      have h' : ∀ c ∈ cs, isLitC c = true ∨ isClauseC c = true := by
        intro c hc; have := (List.all_eq_true.mp h) c hc; simpa using this
      simp only [dnfOfC, List.mem_singleton] at hT
      subst hT
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcl
      exact litsOfC_width i0 (h' c hc) ((widthOK_and hw).2 c hc)
  | .or cs, h, hw, T, hT, cl, hcl => by
      have h' : cs.all okD = true := by rw [← okDL_eq]; exact h
      obtain ⟨c, hc, hT'⟩ := mem_dnfOfL i0 cs T hT
      exact dnfOfC_mem_width i0 c ((List.all_eq_true.mp h') c hc) ((widthOK_or hw).2 c hc) T hT' cl hcl
def liveT (T : Term3 n) : Bool := T.all (fun cl => !cl.isEmpty)
lemma liveT_false {T : Term3 n} (h : liveT T = false) : ∃ cl ∈ T, cl = [] := by
  by_contra hc
  have h1 : liveT T = true := by
    rw [liveT, List.all_eq_true]
    intro cl hcl
    have hne : cl ≠ [] := fun hnil => hc ⟨cl, hcl, hnil⟩
    have hz : cl.isEmpty = false := by
      cases hcl' : cl.isEmpty
      · rfl
      · exact absurd (List.isEmpty_iff.mp hcl') hne
    simp [hz]
  rw [h1] at h
  exact Bool.false_ne_true h.symm
lemma term_false_of_live_false {T : Term3 n} (h : liveT T = false) (x : Fin n → Bool) : term3Eval x T = false := by
  obtain ⟨cl, hcl, hnil⟩ := liveT_false h
  exact List.all_eq_false.mpr ⟨cl, hcl, by simp [hnil, clauseEval]⟩
lemma dnf3Eval_filter_live (x : Fin n → Bool) (D : DNF3 n) : dnf3Eval x (D.filter liveT) = dnf3Eval x D :=
  (any_eq_any_filter D (term3Eval x) liveT (fun _ _ hf => term_false_of_live_false hf x)).symm
lemma dSz_filter_le (D : DNF3 n) (p : Term3 n → Bool) : dSz (D.filter p) ≤ dSz D := by
  induction D with
  | nil => simp [dSz]
  | cons T D ih =>
      by_cases hp : p T = true
      · rw [List.filter_cons_of_pos hp, dSz, dSz, List.map_cons, List.map_cons,
          List.sum_cons, List.sum_cons]
        exact Nat.add_le_add_left ih _
      · rw [List.filter_cons_of_neg (by simpa using hp), dSz, dSz, List.map_cons, List.sum_cons]
        exact le_trans ih (Nat.le_add_left _ _)
lemma one_le_tSz {T : Term3 n} (hne : T ≠ []) (hlive : liveT T = true) : 1 ≤ tSz T := by
  cases T with
  | nil => exact absurd rfl hne
  | cons cl cls =>
      have hz : cl.isEmpty = false := by
        have h1 := hlive
        simp only [liveT, List.all_cons, Bool.and_eq_true] at h1
        have h2 := h1.1
        cases hc : cl.isEmpty
        · rfl
        · simp [hc] at h2
      have hpos : 0 < cl.length := by
        rw [List.length_pos_iff]
        intro hnil
        have : cl.isEmpty = true := by simp [hnil]
        rw [hz] at this; exact Bool.false_ne_true this
      simp [tSz]; omega
lemma length_le_dSz (D : DNF3 n) (h : ∀ T ∈ D, 1 ≤ tSz T) : D.length ≤ dSz D := by
  induction D with
  | nil => simp [dSz]
  | cons T D ih =>
      have h1 : 1 ≤ tSz T := h T (by simp)
      have h2 := ih (fun T' hT' => h T' (by simp [hT']))
      have hd : dSz (T :: D) = tSz T + dSz D := by rw [dSz, dSz, List.map_cons, List.sum_cons]
      rw [List.length_cons, hd]
      omega
lemma parity_false_zero (hn : 1 ≤ n) : PvsNP.ParityDnf.parity (fun _ : Fin n => false) = false := by
  unfold PvsNP.ParityDnf.parity
  have h : PvsNP.ParityDnf.psum (fun _ : Fin n => false) = 0 := by
    unfold PvsNP.ParityDnf.psum; simp
  rw [h]; decide
lemma exists_parity_true (hn : 1 ≤ n) : ∃ x : Fin n → Bool, PvsNP.ParityDnf.parity x = true := by
  refine ⟨PvsNP.ParityDnf.flip ⟨0, hn⟩ (fun _ => false), ?_⟩
  unfold PvsNP.ParityDnf.parity
  have h : PvsNP.ParityDnf.psum (fun _ : Fin n => false) = 0 := by
    unfold PvsNP.ParityDnf.psum; simp
  rw [PvsNP.ParityDnf.psum_flip, h]; decide
lemma no_nil_term {D : DNF3 n} (hD : ∀ x : Fin n → Bool, dnf3Eval x D = PvsNP.ParityDnf.parity x) (hn : 1 ≤ n) :
    ∀ T ∈ D, T ≠ [] := by
  intro T hT hnil
  have h1 : dnf3Eval (fun _ => false) D = true := by
    refine List.any_eq_true.mpr ⟨T, hT, ?_⟩
    rw [hnil]; rfl
  rw [hD (fun _ => false), parity_false_zero hn] at h1
  exact Bool.false_ne_true h1
theorem dnf_bound_of_ok (hn : 2 ≤ n) (c : Circuit n) (hok : okD c = true) (hw : widthOK c) (h : ∀ x : Fin n → Bool, evalC c x = PvsNP.ParityDnf.parity x) :
    2 ^ (n - 1 - n / 2) ≤ sizeC c := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let D : DNF3 n := dnfOfC i0 c
  have hev : ∀ x : Fin n → Bool, dnf3Eval x D = PvsNP.ParityDnf.parity x := by
    intro x
    show dnf3Eval x (dnfOfC i0 c) = _
    rw [dnfOfC_eval i0 c hok x, h x]
  have hwidth : ∀ T ∈ D, ∀ cl ∈ T, cl.length ≤ 2 := dnfOfC_mem_width i0 c hok hw
  let D' : DNF3 n := D.filter liveT
  have hev' : ∀ x : Fin n → Bool, dnf3Eval x D' = PvsNP.ParityDnf.parity x := by
    intro x
    show dnf3Eval x (D.filter liveT) = _
    rw [dnf3Eval_filter_live x D, hev x]
  have hw' : ∀ T ∈ D', ∀ cl ∈ T, cl.length ≤ 2 :=
    fun T hT => hwidth T (List.mem_of_mem_filter hT)
  have hne : ∀ T ∈ D', T ≠ [] := no_nil_term hev' (by omega)
  have hval : ∀ T ∈ D', ∀ x : Fin n → Bool, term3Eval x T = true →
      PvsNP.TermCapacity.odd x = true := by
    intro T hT x hx
    have h1 : dnf3Eval x D' = true := List.any_eq_true.mpr ⟨T, hT, hx⟩
    rw [hev' x, parity_eq_odd] at h1
    exact h1
  have hcov : ∀ x : Fin n → Bool, PvsNP.TermCapacity.odd x = true →
      ∃ T ∈ D', term3Eval x T = true := by
    intro x hx
    have h1 : dnf3Eval x D' = true := by rw [hev' x, parity_eq_odd]; exact hx
    exact List.any_eq_true.mp h1
  have hb := PvsNP.MajorityParity.depth3_lower_sharp hn hw' hval hcov
  calc 2 ^ (n - 1 - n / 2) ≤ D'.length := hb
    _ ≤ dSz D' := length_le_dSz D' (fun T hT => one_le_tSz (hne T hT) (List.mem_filter.mp hT).2)
    _ ≤ dSz D := dSz_filter_le D liveT
    _ = sizeC c := by
        show dSz (dnfOfC i0 c) = sizeC c
        exact dnfOfC_size i0 c hok

end PvsNP.Depth3Capstone
