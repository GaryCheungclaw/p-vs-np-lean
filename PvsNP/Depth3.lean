/-
  PvsNP/Depth3.lean — §R8：深度 3 电路（OR∘AND∘OR = ΣΠΣ）的语法与语义（零 sorry）。深度 3 = OR∘AND∘OR，
  DNF3 = List Term3，Term3 = List Clause，Clause = List Lit3。诚实条款：下界需开关引理或多项式方法，本文件只给语法层，不声称下界。
-/
import Mathlib.Data.List.Basic
import Mathlib.Tactic
namespace PvsNP.Depth3
/-- 文字：`pos i` = xᵢ，`neg i` = ¬xᵢ。 -/
inductive Lit3 where
  | pos (i : ℕ)
  | neg (i : ℕ)
  deriving DecidableEq, Repr
abbrev Clause := List Lit3          -- 子句 = 文字的 OR
abbrev Term3 := List Clause         -- 项 = 子句的 AND
abbrev DNF3 := List Term3           -- 公式 = 项的 OR
def litEval3 (x : ℕ → Bool) : Lit3 → Bool
  | .pos i => x i
  | .neg i => !x i
def clauseEval (x : ℕ → Bool) : Clause → Bool
  | [] => false
  | l :: ls => litEval3 x l || clauseEval x ls
def termEval3 (x : ℕ → Bool) : Term3 → Bool
  | [] => true
  | c :: cs => clauseEval x c && termEval3 x cs
def dnfEval3 (x : ℕ → Bool) : DNF3 → Bool
  | [] => false
  | T :: d => termEval3 x T || dnfEval3 x d
@[simp] theorem dnfEval3_nil (x : ℕ → Bool) : dnfEval3 x [] = false := rfl
@[simp] theorem dnfEval3_cons (x : ℕ → Bool) (T : Term3) (d : DNF3) : dnfEval3 x (T :: d) = (termEval3 x T || dnfEval3 x d) := rfl
/-- 项规模：各子句宽度之和。 -/
def termSize (T : Term3) : ℕ := (T.map List.length).sum
lemma termSize_cons (c : Clause) (cs : Term3) : termSize (c :: cs) = c.length + termSize cs := by simp [termSize]
/-- 字面量总数。 -/
def size3 (d : DNF3) : ℕ := (d.map termSize).sum
/-- 项数。 -/
def terms3 (d : DNF3) : ℕ := d.length
/-- 最大子句宽度。 -/
def maxClauseWidth (d : DNF3) : ℕ := d.foldr (fun T acc => T.foldr (fun c a => max c.length a) acc) 0
/-- 文字在部分赋值 `ρ` 下的值：`some` 已定，`none` 未定。 -/
def litEvalUnder (ρ : ℕ → Option Bool) : Lit3 → Option Bool
  | .pos i => ρ i
  | .neg i => (ρ i).map (fun b => !b)
/-- `ρ` 与完整赋值 `x` 相容。 -/
def Compat (ρ : ℕ → Option Bool) (x : ℕ → Bool) : Prop := ∀ i b, ρ i = some b → x i = b
/-- 子句限制：`none` = 恒真；`some c'` = 化简后的子句。 -/
def restrictClause (ρ : ℕ → Option Bool) : Clause → Option Clause
  | [] => some []
  | l :: ls =>
    match litEvalUnder ρ l with
    | some true => none
    | some false => restrictClause ρ ls
    | none =>
      match restrictClause ρ ls with
      | none => none
      | some c => some (l :: c)
/-- 项限制：`none` = 恒假；`some T'` = 化简后的项。 -/
def restrictTerm (ρ : ℕ → Option Bool) : Term3 → Option Term3
  | [] => some []
  | c :: cs =>
    match restrictClause ρ c with
    | none => restrictTerm ρ cs
    | some [] => none
    | some (l :: ls) =>
      match restrictTerm ρ cs with
      | none => none
      | some T => some ((l :: ls) :: T)
/-- 公式限制：删掉恒假的项。 -/
def restrict3 (ρ : ℕ → Option Bool) (d : DNF3) : DNF3 := d.filterMap (restrictTerm ρ)
lemma litEvalUnder_spec {ρ : ℕ → Option Bool} {x : ℕ → Bool} (hρ : Compat ρ x)
    (l : Lit3) {b : Bool} (h : litEvalUnder ρ l = some b) : litEval3 x l = b := by
  cases l with
  | pos i => simpa [litEvalUnder, litEval3] using hρ i b h
  | neg i =>
    unfold litEvalUnder at h
    cases hr : ρ i with
    | none => simp [hr] at h
    | some b0 =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      have hx : x i = b0 := hρ i b0 hr
      subst h
      simp [litEval3, hx]
lemma restrictClause_none {ρ : ℕ → Option Bool} {x : ℕ → Bool} (hρ : Compat ρ x) : ∀ c : Clause, restrictClause ρ c = none → clauseEval x c = true := by
  intro c
  induction c with
  | nil => intro h; simp [restrictClause] at h
  | cons l ls ih =>
    intro h
    cases hl : litEvalUnder ρ l with
    | some b =>
      cases b with
      | false =>
        simp only [restrictClause, hl] at h
        have hb : litEval3 x l = false := litEvalUnder_spec hρ l hl
        simp [clauseEval, hb, ih h]
      | true =>
        have hb : litEval3 x l = true := litEvalUnder_spec hρ l hl
        simp [clauseEval, hb]
    | none =>
      cases hls : restrictClause ρ ls with
      | none =>
        have hls' : restrictClause ρ ls = none := hls
        simp [clauseEval, ih hls']
      | some c => simp [restrictClause, hl, hls] at h
lemma restrictClause_some {ρ : ℕ → Option Bool} {x : ℕ → Bool} (hρ : Compat ρ x) : ∀ (c c' : Clause), restrictClause ρ c = some c' → clauseEval x c' = clauseEval x c := by
  intro c
  induction c with
  | nil =>
    intro c' h
    simp [restrictClause] at h
    subst h; simp [clauseEval]
  | cons l ls ih =>
    intro c' h
    cases hl : litEvalUnder ρ l with
    | some b =>
      cases b with
      | false =>
        simp only [restrictClause, hl] at h
        have hb : litEval3 x l = false := litEvalUnder_spec hρ l hl
        rw [ih c' h]; simp [clauseEval, hb]
      | true => simp [restrictClause, hl] at h
    | none =>
      cases hls : restrictClause ρ ls with
      | none => simp [restrictClause, hl, hls] at h
      | some c'' =>
        simp only [restrictClause, hl, hls, Option.some.injEq] at h
        subst h
        simp only [clauseEval]
        rw [ih c'' hls]
lemma restrictTerm_none {ρ : ℕ → Option Bool} {x : ℕ → Bool} (hρ : Compat ρ x) : ∀ T : Term3, restrictTerm ρ T = none → termEval3 x T = false := by
  intro T
  induction T with
  | nil => intro h; simp [restrictTerm] at h
  | cons c cs ih =>
    intro h
    cases hc : restrictClause ρ c with
    | none =>
      simp only [restrictTerm, hc] at h
      have h1 : clauseEval x c = true := restrictClause_none hρ c hc
      have h2 : termEval3 x cs = false := ih h
      simp [termEval3, h1, h2]
    | some c' =>
      cases c' with
      | nil =>
        have h1 : clauseEval x [] = clauseEval x c := restrictClause_some hρ c [] hc
        have hc0 : clauseEval x c = false := by simpa [clauseEval] using h1
        simp [termEval3, hc0]
      | cons l ls =>
        cases hts : restrictTerm ρ cs with
        | none =>
          have h2 : termEval3 x cs = false := ih hts
          simp [termEval3, h2]
        | some T'' => simp only [restrictTerm, hc, hts] at h; simp at h
lemma restrictTerm_some {ρ : ℕ → Option Bool} {x : ℕ → Bool} (hρ : Compat ρ x) : ∀ (T T' : Term3), restrictTerm ρ T = some T' → termEval3 x T' = termEval3 x T := by
  intro T
  induction T with
  | nil =>
    intro T' h
    simp [restrictTerm] at h; subst h; simp [termEval3]
  | cons c cs ih =>
    intro T' h
    cases hc : restrictClause ρ c with
    | none =>
      simp only [restrictTerm, hc] at h
      rw [ih T' h]
      have h1 : clauseEval x c = true := restrictClause_none hρ c hc
      simp [termEval3, h1]
    | some c' =>
      cases c' with
      | nil => simp only [restrictTerm, hc] at h; simp at h
      | cons l ls =>
        cases hts : restrictTerm ρ cs with
        | none => simp only [restrictTerm, hc, hts] at h; simp at h
        | some T'' =>
          simp only [restrictTerm, hc, hts, Option.some.injEq] at h
          subst h
          have h1 : clauseEval x (l :: ls) = clauseEval x c := restrictClause_some hρ c (l :: ls) hc
          simp only [termEval3]; rw [h1, ih T'' hts]
lemma restrictClause_length {ρ : ℕ → Option Bool} : ∀ (c c' : Clause), restrictClause ρ c = some c' → c'.length ≤ c.length := by
  intro c
  induction c with
  | nil => intro c' h; simp [restrictClause] at h; subst h; simp
  | cons l ls ih =>
    intro c' h
    cases hl : litEvalUnder ρ l with
    | some b =>
      cases b with
      | false =>
        simp only [restrictClause, hl] at h
        have := ih c' h
        simp only [List.length_cons]; omega
      | true => simp [restrictClause, hl] at h
    | none =>
      cases hls : restrictClause ρ ls with
      | none => simp [restrictClause, hl, hls] at h
      | some c'' =>
        simp only [restrictClause, hl, hls, Option.some.injEq] at h
        subst h
        have := ih c'' hls
        simp only [List.length_cons]; omega
lemma restrictTerm_size {ρ : ℕ → Option Bool} : ∀ (T T' : Term3), restrictTerm ρ T = some T' → termSize T' ≤ termSize T := by
  intro T
  induction T with
  | nil => intro T' h; simp [restrictTerm] at h; subst h; simp [termSize]
  | cons c cs ih =>
    intro T' h
    cases hc : restrictClause ρ c with
    | none =>
      simp only [restrictTerm, hc] at h
      have h2 : termSize T' ≤ termSize cs := ih T' h
      rw [termSize_cons]; omega
    | some c' =>
      cases c' with
      | nil => simp only [restrictTerm, hc] at h; simp at h
      | cons l ls =>
        cases hts : restrictTerm ρ cs with
        | none => simp only [restrictTerm, hc, hts] at h; simp at h
        | some T'' =>
          simp only [restrictTerm, hc, hts, Option.some.injEq] at h
          subst h
          have h1 : (l :: ls).length ≤ c.length := restrictClause_length c (l :: ls) hc
          have h2 : termSize T'' ≤ termSize cs := ih T'' hts
          rw [termSize_cons, termSize_cons]; omega
theorem size3_restrict_le (ρ : ℕ → Option Bool) (d : DNF3) : size3 (restrict3 ρ d) ≤ size3 d := by
  unfold restrict3 size3
  induction d with
  | nil => simp
  | cons T d ih =>
    cases hT : restrictTerm ρ T with
    | none =>
      have hf : (List.filterMap (restrictTerm ρ)) (T :: d)
          = (List.filterMap (restrictTerm ρ)) d := by simp [hT]
      rw [hf]
      simp only [List.map_cons, List.sum_cons] at ih ⊢; omega
    | some T' =>
      have hf : (List.filterMap (restrictTerm ρ)) (T :: d)
          = T' :: (List.filterMap (restrictTerm ρ)) d := by simp [hT]
      rw [hf]
      have hsz : termSize T' ≤ termSize T := restrictTerm_size T T' hT
      simp only [List.map_cons, List.sum_cons] at ih ⊢; omega
theorem restrict3_eval {ρ : ℕ → Option Bool} {x : ℕ → Bool} (hρ : Compat ρ x) (d : DNF3) :
    dnfEval3 x (restrict3 ρ d) = dnfEval3 x d := by
  unfold restrict3
  induction d with
  | nil => rfl
  | cons T d ih =>
    cases hT : restrictTerm ρ T with
    | none =>
      have hf : List.filterMap (restrictTerm ρ) (T :: d) = List.filterMap (restrictTerm ρ) d := by simp [hT]
      rw [hf, ih]; simp [dnfEval3, restrictTerm_none hρ T hT]
    | some T' =>
      have hf : List.filterMap (restrictTerm ρ) (T :: d) = T' :: List.filterMap (restrictTerm ρ) d := by simp [hT]
      rw [hf]; simp only [dnfEval3]; rw [restrictTerm_some hρ T T' hT, ih]
def litVar : Lit3 → ℕ
  | .pos i => i
  | .neg i => i
def clauseVars (c : Clause) : List ℕ := c.map litVar
def termVars (T : Term3) : List ℕ := (T.map clauseVars).flatten
def dnfVars (d : DNF3) : List ℕ := (d.map termVars).flatten
lemma litEval3_congr {x y : ℕ → Bool} (l : Lit3) (h : x (litVar l) = y (litVar l)) : litEval3 x l = litEval3 y l := by
  cases l with
  | pos i => simpa [litVar, litEval3] using h
  | neg i => simpa [litVar, litEval3] using congrArg not h
lemma clauseEval_congr {x y : ℕ → Bool} : ∀ c : Clause, (∀ i ∈ clauseVars c, x i = y i) → clauseEval x c = clauseEval y c := by
  intro c
  induction c with
  | nil => intro h; simp [clauseEval]
  | cons l ls ih =>
    intro h
    have hl : x (litVar l) = y (litVar l) := by
      apply h (litVar l); simp [clauseVars]
    have hls : ∀ i ∈ clauseVars ls, x i = y i := by
      intro i hi
      apply h i
      simp only [clauseVars, List.map_cons, List.mem_cons]; exact Or.inr hi
    simp [clauseEval, litEval3_congr l hl, ih hls]
lemma termEval3_congr {x y : ℕ → Bool} : ∀ T : Term3, (∀ i ∈ termVars T, x i = y i) → termEval3 x T = termEval3 y T := by
  intro T
  induction T with
  | nil => intro h; simp [termEval3]
  | cons c cs ih =>
    intro h
    have hc : ∀ i ∈ clauseVars c, x i = y i := by
      intro i hi
      apply h i
      simp only [termVars, List.map_cons, List.flatten_cons]
      exact List.mem_append_left _ hi
    have hcs : ∀ i ∈ termVars cs, x i = y i := by
      intro i hi
      apply h i
      simp only [termVars, List.map_cons, List.flatten_cons]
      exact List.mem_append_right _ hi
    simp [termEval3, clauseEval_congr c hc, ih hcs]
theorem dnfDNF3_congr {x y : ℕ → Bool} : ∀ d : DNF3, (∀ i ∈ dnfVars d, x i = y i) → dnfEval3 x d = dnfEval3 y d := by
  intro d
  induction d with
  | nil => intro h; simp [dnfEval3]
  | cons T d ih =>
    intro h
    have hT : ∀ i ∈ termVars T, x i = y i := by
      intro i hi; apply h i
      simp only [dnfVars, List.map_cons, List.flatten_cons]
      exact List.mem_append_left _ hi
    have hd : ∀ i ∈ dnfVars d, x i = y i := by
      intro i hi; apply h i
      simp only [dnfVars, List.map_cons, List.flatten_cons]
      exact List.mem_append_right _ hi
    simp [dnfEval3, termEval3_congr T hT, ih hd]
/-- 例：(x₀) ∨ (¬x₀ ∧ x₁)，逐点等于 x₀ ∨ x₁。 -/
def exDNF : DNF3 := [[[Lit3.pos 0]], [[Lit3.neg 0, Lit3.pos 1]]]
/-- 变量 0 固定 true，变量 1 未定。 -/
def exρ : ℕ → Option Bool := fun i => if i = 0 then some true else none
/-- 相容完整赋值：x₀ = true，x₁ = false。 -/
def exX : ℕ → Bool := fun i => if i = 0 then true else false
#eval dnfEval3 exX exDNF                    -- true
#eval dnfEval3 exX (restrict3 exρ exDNF)    -- true
#eval size3 exDNF                           -- 3
#eval size3 (restrict3 exρ exDNF)           -- 1
#eval terms3 exDNF                          -- 2
#eval maxClauseWidth exDNF                  -- 2
end PvsNP.Depth3
