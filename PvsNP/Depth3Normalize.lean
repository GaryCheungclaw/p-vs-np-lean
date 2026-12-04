/-
  PvsNP/Depth3Normalize.lean — §S6：深度 ≤3 电路的规范化（把混排门形状消掉）
  同型父子门合并保持求值、不增规模；深度 ≤3 时根为 ∨ ⇒ DNF3（∨∘∧∘∨），根为 ∧ ⇒ CNF3（∧∘∨∘∧），
  文字根 ⇒ 深度 0。故「∨(∨(∧)) / ∧(∧(∨))」经结合律直接塌成深度 2，只有严格交替的两种是真深度 3。
  零 sorry / admit / 新 axiom（只用 `allLit_of_depthL_zero`、`depthC_le_depthL`）。
-/
import PvsNP.Target
namespace PvsNP.Depth3Normalize
open PvsNP.Target
variable {n : ℕ}
mutual
def normA : Circuit n → Circuit n
  | .lit i b => .lit i b
  | .and cs => .and (normLA cs)
  | .or cs => .or (normLO cs)
def normLA : List (Circuit n) → List (Circuit n)
  | [] => []
  | c :: cs => (match normA c with | .and ds => ds | d => [d]) ++ normLA cs
def normLO : List (Circuit n) → List (Circuit n)
  | [] => []
  | c :: cs => (match normA c with | .or ds => ds | d => [d]) ++ normLO cs
end
def flatAndKids (c : Circuit n) : List (Circuit n) :=
  match normA c with | .and ds => ds | d => [d]
def flatOrKids (c : Circuit n) : List (Circuit n) :=
  match normA c with | .or ds => ds | d => [d]
lemma normLA_cons (c : Circuit n) (cs : List (Circuit n)) : normLA (c :: cs) = flatAndKids c ++ normLA cs := rfl
lemma normLO_cons (c : Circuit n) (cs : List (Circuit n)) : normLO (c :: cs) = flatOrKids c ++ normLO cs := rfl
lemma mem_flatAndKids {d : Circuit n} {c : Circuit n} (h : d ∈ flatAndKids c) :
    (∃ ds, normA c = .and ds ∧ d ∈ ds) ∨ d = normA c := by
  unfold flatAndKids at h
  cases hA : normA c with
  | lit i b => simp [hA] at h; exact Or.inr (by simpa [hA] using h)
  | and ds => simp [hA] at h; exact Or.inl ⟨ds, rfl, h⟩
  | or ds => simp [hA] at h; exact Or.inr (by simpa [hA] using h)
lemma mem_flatOrKids {d : Circuit n} {c : Circuit n} (h : d ∈ flatOrKids c) :
    (∃ ds, normA c = .or ds ∧ d ∈ ds) ∨ d = normA c := by
  unfold flatOrKids at h
  cases hA : normA c with
  | lit i b => simp [hA] at h; exact Or.inr (by simpa [hA] using h)
  | and ds => simp [hA] at h; exact Or.inr (by simpa [hA] using h)
  | or ds => simp [hA] at h; exact Or.inl ⟨ds, rfl, h⟩
lemma mem_normLA {d : Circuit n} :
    ∀ {cs : List (Circuit n)}, d ∈ normLA cs → ∃ c ∈ cs, d ∈ flatAndKids c
  | [], h => by simp [normLA] at h
  | c :: cs, h => by
      rw [normLA_cons, List.mem_append] at h; rcases h with h | h
      · exact ⟨c, by simp, h⟩
      · obtain ⟨c', hc', hd⟩ := mem_normLA h; exact ⟨c', by simp [hc'], hd⟩
lemma mem_normLO {d : Circuit n} :
    ∀ {cs : List (Circuit n)}, d ∈ normLO cs → ∃ c ∈ cs, d ∈ flatOrKids c
  | [], h => by simp [normLO] at h
  | c :: cs, h => by
      rw [normLO_cons, List.mem_append] at h; rcases h with h | h
      · exact ⟨c, by simp, h⟩
      · obtain ⟨c', hc', hd⟩ := mem_normLO h; exact ⟨c', by simp [hc'], hd⟩
lemma evalAll_append : ∀ (a b : List (Circuit n)) (x : Fin n → Bool),
    evalAll (a ++ b) x = (evalAll a x && evalAll b x)
  | [], b, x => by simp [evalAll]
  | a :: as, b, x => by simp [evalAll, evalAll_append as b x, Bool.and_assoc]
lemma evalAny_append : ∀ (a b : List (Circuit n)) (x : Fin n → Bool),
    evalAny (a ++ b) x = (evalAny a x || evalAny b x)
  | [], b, x => by simp [evalAny]
  | a :: as, b, x => by simp [evalAny, evalAny_append as b x, Bool.or_assoc]
lemma evalAll_single (c : Circuit n) (x : Fin n → Bool) : evalAll [c] x = evalC c x := by
  simp [evalAll]
lemma evalAny_single (c : Circuit n) (x : Fin n → Bool) : evalAny [c] x = evalC c x := by
  simp [evalAny]
mutual
lemma evalC_norm : ∀ (c : Circuit n) (x : Fin n → Bool), evalC (normA c) x = evalC c x
  | .lit i b, x => rfl
  | .and cs, x => by show evalAll (normLA cs) x = evalAll cs x; exact evalAll_normLA cs x
  | .or cs, x => by show evalAny (normLO cs) x = evalAny cs x; exact evalAny_normLO cs x
lemma evalAll_normLA : ∀ (cs : List (Circuit n)) (x : Fin n → Bool),
    evalAll (normLA cs) x = evalAll cs x
  | [], x => rfl
  | c :: cs, x => by
      rw [normLA_cons, evalAll_append, evalAll_normLA cs x]; congr 1
      cases hA : normA c with
      | lit i b => rw [show flatAndKids c = [Circuit.lit i b] by simp [flatAndKids, hA],
            evalAll_single, ← evalC_norm c x, hA]
      | and ds => rw [show flatAndKids c = ds by simp [flatAndKids, hA], ← evalC_norm c x, hA]; rfl
      | or ds => rw [show flatAndKids c = [Circuit.or ds] by simp [flatAndKids, hA],
            evalAll_single, ← evalC_norm c x, hA]
lemma evalAny_normLO : ∀ (cs : List (Circuit n)) (x : Fin n → Bool),
    evalAny (normLO cs) x = evalAny cs x
  | [], x => rfl
  | c :: cs, x => by
      rw [normLO_cons, evalAny_append, evalAny_normLO cs x]; congr 1
      cases hA : normA c with
      | lit i b => rw [show flatOrKids c = [Circuit.lit i b] by simp [flatOrKids, hA],
            evalAny_single, ← evalC_norm c x, hA]
      | and ds => rw [show flatOrKids c = [Circuit.and ds] by simp [flatOrKids, hA],
            evalAny_single, ← evalC_norm c x, hA]
      | or ds => rw [show flatOrKids c = ds by simp [flatOrKids, hA], ← evalC_norm c x, hA]; rfl
end
lemma sizeL_append : ∀ (a b : List (Circuit n)), sizeL (a ++ b) = sizeL a + sizeL b
  | [], b => by simp [sizeL]
  | a :: as, b => by simp [sizeL, sizeL_append as b, Nat.add_assoc]
mutual
lemma sizeC_norm : ∀ (c : Circuit n), sizeC (normA c) = sizeC c
  | .lit i b => rfl
  | .and cs => by show sizeL (normLA cs) = sizeL cs; exact sizeL_normLA cs
  | .or cs => by show sizeL (normLO cs) = sizeL cs; exact sizeL_normLO cs
lemma sizeL_normLA : ∀ (cs : List (Circuit n)), sizeL (normLA cs) = sizeL cs
  | [] => rfl
  | c :: cs => by
      rw [normLA_cons, sizeL_append, sizeL_normLA cs]; congr 1
      cases hA : normA c with
      | lit i b => rw [show flatAndKids c = [Circuit.lit i b] by simp [flatAndKids, hA],
            show sizeL [Circuit.lit i b] = sizeC (.lit i b) from rfl, ← sizeC_norm c, hA]
      | and ds => rw [show flatAndKids c = ds by simp [flatAndKids, hA]]; have h1 : sizeL ds = sizeC (normA c) := (by rw [hA]; rfl); exact h1.trans (sizeC_norm c)
      | or ds => rw [show flatAndKids c = [Circuit.or ds] by simp [flatAndKids, hA],
            show sizeL [Circuit.or ds] = sizeC (.or ds) from rfl, ← sizeC_norm c, hA]
lemma sizeL_normLO : ∀ (cs : List (Circuit n)), sizeL (normLO cs) = sizeL cs
  | [] => rfl
  | c :: cs => by
      rw [normLO_cons, sizeL_append, sizeL_normLO cs]; congr 1
      cases hA : normA c with
      | lit i b => rw [show flatOrKids c = [Circuit.lit i b] by simp [flatOrKids, hA],
            show sizeL [Circuit.lit i b] = sizeC (.lit i b) from rfl, ← sizeC_norm c, hA]
      | and ds => rw [show flatOrKids c = [Circuit.and ds] by simp [flatOrKids, hA],
            show sizeL [Circuit.and ds] = sizeC (.and ds) from rfl, ← sizeC_norm c, hA]
      | or ds => rw [show flatOrKids c = ds by simp [flatOrKids, hA]]; have h1 : sizeL ds = sizeC (normA c) := (by rw [hA]; rfl); exact h1.trans (sizeC_norm c)
end
lemma allLit_mem {cs : List (Circuit n)} (h : allLit cs = true) :
    ∀ c ∈ cs, isLitC c = true := by
  intro c hc
  induction cs with
  | nil => simp at hc
  | cons a as ih =>
      simp [allLit] at h
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact ih h.2 hc
lemma isLit_normLA {cs : List (Circuit n)} (h : allLit cs = true) :
    ∀ d ∈ normLA cs, isLitC d = true := by
  intro d hd
  obtain ⟨e', he', hd'⟩ := mem_normLA hd
  have hl : isLitC e' = true := allLit_mem h e' he'
  rcases mem_flatAndKids hd' with ⟨ds, hA, _⟩ | hd''
  · cases e' <;> simp [normA, isLitC] at hA hl
  · cases e' with
    | lit i b =>
        rw [show normA (.lit i b) = .lit i b from rfl] at hd''
        subst hd''; rfl
    | and _ => simp [isLitC] at hl
    | or _ => simp [isLitC] at hl
lemma isLit_normLO {cs : List (Circuit n)} (h : allLit cs = true) :
    ∀ d ∈ normLO cs, isLitC d = true := by
  intro d hd
  obtain ⟨e', he', hd'⟩ := mem_normLO hd
  have hl : isLitC e' = true := allLit_mem h e' he'
  rcases mem_flatOrKids hd' with ⟨ds, hA, _⟩ | hd''
  · cases e' <;> simp [normA, isLitC] at hA hl
  · cases e' with
    | lit i b =>
        rw [show normA (.lit i b) = .lit i b from rfl] at hd''
        subst hd''; rfl
    | and _ => simp [isLitC] at hl
    | or _ => simp [isLitC] at hl
def isClauseC : Circuit n → Bool
  | .or cs => cs.all isLitC
  | _ => false
def isTermC : Circuit n → Bool
  | .lit _ _ => true
  | .and cs => cs.all (fun c => isLitC c || isClauseC c)
  | .or _ => false
def isDNF3C : Circuit n → Bool
  | .or cs => cs.all isTermC
  | _ => false
def isTermLitC : Circuit n → Bool
  | .and cs => cs.all isLitC
  | _ => false
def isClause3C : Circuit n → Bool
  | .lit _ _ => true
  | .or cs => cs.all (fun c => isLitC c || isTermLitC c)
  | .and _ => false
def isCNF3C : Circuit n → Bool
  | .and cs => cs.all (fun c => isLitC c || isClause3C c)
  | _ => false
lemma one_or_gen {e : Circuit n} (he : depthC e ≤ 1) :
    ∀ d ∈ flatOrKids e, isLitC d = true ∨ isTermLitC d = true := by
  intro d hd
  cases e with
  | lit i b => rw [show flatOrKids (.lit i b) = [Circuit.lit i b] by simp [flatOrKids, normA]] at hd; simp at hd; subst hd; exact Or.inl rfl
  | and es =>
      have hall : allLit es = true := allLit_of_depthL_zero es (by have : 1 + depthL es ≤ 1 := he; omega)
      rw [show flatOrKids (.and es) = [Circuit.and (normLA es)] by simp [flatOrKids, normA]] at hd
      simp at hd; subst hd
      exact Or.inr (show (normLA es).all isLitC = true from
        List.all_eq_true.mpr (fun x hx => isLit_normLA hall x hx))
  | or es =>
      have hall : allLit es = true := allLit_of_depthL_zero es (by have : 1 + depthL es ≤ 1 := he; omega)
      rw [show flatOrKids (.or es) = normLO es by simp [flatOrKids, normA]] at hd
      obtain ⟨e', he', hd'⟩ := mem_normLO hd
      have hl : isLitC e' = true := allLit_mem hall e' he'
      cases e' with
      | lit i b => rw [show flatOrKids (.lit i b) = [Circuit.lit i b] by simp [flatOrKids, normA]] at hd'; simp at hd'; subst hd'; exact Or.inl rfl
      | and _ => simp [isLitC] at hl
      | or _ => simp [isLitC] at hl
lemma one_and_gen {e : Circuit n} (he : depthC e ≤ 1) :
    ∀ d ∈ flatAndKids e, isLitC d = true ∨ (isClauseC d = true ∧ isClause3C d = true) := by
  intro d hd
  cases e with
  | lit i b => rw [show flatAndKids (.lit i b) = [Circuit.lit i b] by simp [flatAndKids, normA]] at hd; simp at hd; subst hd; exact Or.inl rfl
  | and es =>
      have hall : allLit es = true := allLit_of_depthL_zero es (by have : 1 + depthL es ≤ 1 := he; omega)
      rw [show flatAndKids (.and es) = normLA es by simp [flatAndKids, normA]] at hd
      obtain ⟨e', he', hd'⟩ := mem_normLA hd
      have hl : isLitC e' = true := allLit_mem hall e' he'
      cases e' with
      | lit i b => rw [show flatAndKids (.lit i b) = [Circuit.lit i b] by simp [flatAndKids, normA]] at hd'; simp at hd'; subst hd'; exact Or.inl rfl
      | and _ => simp [isLitC] at hl
      | or _ => simp [isLitC] at hl
  | or es =>
      have hall : allLit es = true := allLit_of_depthL_zero es (by have : 1 + depthL es ≤ 1 := he; omega)
      rw [show flatAndKids (.or es) = [Circuit.or (normLO es)] by simp [flatAndKids, normA]] at hd
      simp at hd; subst hd
      refine Or.inr ⟨?_, ?_⟩
      · show (normLO es).all isLitC = true
        exact List.all_eq_true.mpr (fun x hx => isLit_normLO hall x hx)
      · show (normLO es).all (fun c => isLitC c || isTermLitC c) = true
        exact List.all_eq_true.mpr (fun x hx => by
          have := isLit_normLO hall x hx; simp [this])
lemma isTermC_of_isLit {d : Circuit n} (h : isLitC d = true) : isTermC d = true := by
  cases d <;> simp [isLitC, isTermC] at h ⊢
lemma isTermC_of_termLit {d : Circuit n} (h : isTermLitC d = true) : isTermC d = true := by
  cases d with
  | lit i b => rfl
  | and cs =>
      have h' : cs.all isLitC = true := by simpa [isTermLitC] using h
      simp only [isTermC]
      exact List.all_eq_true.mpr (fun x hx => by
        have h2 := List.all_eq_true.mp h' x hx; simp [h2])
  | or cs => simp [isTermLitC] at h
lemma head_dnf_or (c : Circuit n) (h : depthC c ≤ 2) :
    (flatOrKids c).all isTermC = true := by
  cases c with
  | lit i b => rfl
  | and es =>
      have hd : depthL es ≤ 1 := by simp [depthC] at h; omega
      rw [show flatOrKids (.and es) = [Circuit.and (normLA es)] by simp [flatOrKids, normA]]
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      show (normLA es).all (fun c => isLitC c || isClauseC c) = true
      exact List.all_eq_true.mpr (fun x hx => by
        obtain ⟨e', he', hx'⟩ := mem_normLA hx
        have he1 : depthC e' ≤ 1 := le_trans (depthC_le_depthL es e' he') hd
        rcases one_and_gen he1 x hx' with hl | ⟨hc, _⟩
        · simp [hl]
        · simp [hc])
  | or es =>
      have hd : depthL es ≤ 1 := by simp [depthC] at h; omega
      rw [show flatOrKids (.or es) = normLO es by simp [flatOrKids, normA]]
      exact List.all_eq_true.mpr (fun x hx => by
        obtain ⟨e', he', hx'⟩ := mem_normLO hx
        have he1 : depthC e' ≤ 1 := le_trans (depthC_le_depthL es e' he') hd
        rcases one_or_gen he1 x hx' with hl | ht
        · exact isTermC_of_isLit hl
        · exact isTermC_of_termLit ht)
lemma head_cnf_and (c : Circuit n) (h : depthC c ≤ 2) :
    (flatAndKids c).all (fun d => isLitC d || isClause3C d) = true := by
  cases c with
  | lit i b => rfl
  | and es =>
      have hd : depthL es ≤ 1 := by simp [depthC] at h; omega
      rw [show flatAndKids (.and es) = normLA es by simp [flatAndKids, normA]]
      exact List.all_eq_true.mpr (fun x hx => by
        obtain ⟨e', he', hx'⟩ := mem_normLA hx
        have he1 : depthC e' ≤ 1 := le_trans (depthC_le_depthL es e' he') hd
        rcases one_and_gen he1 x hx' with hl | ⟨_, hc⟩
        · simp [hl]
        · simp [hc])
  | or es =>
      have hd : depthL es ≤ 1 := by simp [depthC] at h; omega
      rw [show flatAndKids (.or es) = [Circuit.or (normLO es)] by simp [flatAndKids, normA]]
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      show (normLO es).all (fun c => isLitC c || isTermLitC c) = true
      exact List.all_eq_true.mpr (fun x hx => by
        obtain ⟨e', he', hx'⟩ := mem_normLO hx
        have he1 : depthC e' ≤ 1 := le_trans (depthC_le_depthL es e' he') hd
        rcases one_or_gen he1 x hx' with hl | ht
        · simp [hl]
        · simp [ht])
lemma normLO_all_term : ∀ (cs : List (Circuit n)),
    (∀ c ∈ cs, depthC c ≤ 2) → (normLO cs).all isTermC = true
  | [], _ => rfl
  | c :: cs, h => by
      rw [normLO_cons, List.all_append]; simp only [Bool.and_eq_true]
      exact ⟨head_dnf_or c (h c (by simp)), normLO_all_term cs (fun c' hc' => h c' (by simp [hc']))⟩
lemma normLA_all_clause3 : ∀ (cs : List (Circuit n)),
    (∀ c ∈ cs, depthC c ≤ 2) →
      (normLA cs).all (fun d => isLitC d || isClause3C d) = true
  | [], _ => rfl
  | c :: cs, h => by
      rw [normLA_cons, List.all_append]; simp only [Bool.and_eq_true]
      exact ⟨head_cnf_and c (h c (by simp)), normLA_all_clause3 cs (fun c' hc' => h c' (by simp [hc']))⟩
theorem normal_form3 (c : Circuit n) (h : depthC c ≤ 3) :
    depthC (normA c) ≤ 2 ∨ isDNF3C (normA c) = true ∨ isCNF3C (normA c) = true := by
  cases c with
  | lit i b => left; simp [normA, depthC]
  | and cs =>
      right; right
      have hdl : depthL cs ≤ 2 := by simp [depthC] at h; omega
      have key := normLA_all_clause3 cs (fun c' hc' => by
        have := depthC_le_depthL cs c' hc'; omega)
      simpa [normA, isCNF3C] using key
  | or cs =>
      right; left
      have hdl : depthL cs ≤ 2 := by simp [depthC] at h; omega
      have key := normLO_all_term cs (fun c' hc' => by
        have := depthC_le_depthL cs c' hc'; omega)
      simpa [normA, isDNF3C] using key
/-- 由上推出：任意深度 ≤3 电路都有**同函数、字面量数不更大**的代表，且属于三类形状之一。 -/
theorem depth3_all_shapes (c : Circuit n) (h : depthC c ≤ 3) :
    ∃ d, evalC d = evalC c ∧ sizeC d ≤ sizeC c ∧
      (depthC d ≤ 2 ∨ isDNF3C d = true ∨ isCNF3C d = true) :=
  ⟨normA c, funext (evalC_norm c), le_of_eq (sizeC_norm c), normal_form3 c h⟩
end PvsNP.Depth3Normalize