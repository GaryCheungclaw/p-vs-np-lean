/-
  PvsNP/ShortClause.lean — §R10「短 clause」：真实限制法只需要 clause **变短**

  R9（`Depth3Reduce.lean`）要求限制把每个 clause 变成**常数**，结果收缩为常值 DNF，
  接不上深度 2 下界。经典限制法只需 clause 变**短**（残余长度 ≤ 1），残余公式仍是真正的
  深度 2 DNF。本文件（零 sorry / admit / 新 axiom）：
  1. `clause_len_after_one/two`：随机限制（每变量 1/4 取 0、1/4 取 1、1/2 不赋值）下
     长度 k 的 clause 期望残余长度 = k/2（权数 `wNum none=2, wNum (some _)=1`，分母 4）。
  2. `exists_short`（n = 4 穷举 81 个限制）：存在 ρ 使 ① 所有 clause 残余长度 ≤ 1、
     ② `assignedCount ρ ≥ 4/2`。诚实：② 是下界，全赋值恒满足（`exists_short_total`）；
     非平凡的是 `exists_short_economical`（只留 1 个变量自由就够）。
  3. `short_implies_small`：残余长度全 ≤ 1 时，深度 3 公式与深度 2 DNF `shortCollapse ρ d`
     逐点相等（不是 R9 的常值 DNF）。
  诚实条款：只有 n ≤ 4 穷举 + 一般 n 的「全赋值 / 留一变量」两个端点；**不是**一般 n 的
  Håstad 开关引理。
-/
import Mathlib.Tactic
import Mathlib.Data.List.Basic
namespace PvsNP.ShortClause
/-! ## §1 语法与语义 -/
abbrev Lit (n : ℕ) := Fin n × Bool
abbrev Clause (n : ℕ) := List (Lit n)
abbrev Term3 (n : ℕ) := List (Clause n)
abbrev DNF3 (n : ℕ) := List (Term3 n)
abbrev DNF2 (n : ℕ) := List (List (Lit n))
abbrev Restr (n : ℕ) := Fin n → Option Bool
def litEval {n : ℕ} (x : Fin n → Bool) (l : Lit n) : Bool := x l.1 == l.2
def clauseEval {n : ℕ} (x : Fin n → Bool) (c : Clause n) : Bool := c.any (litEval x)
def term3Eval {n : ℕ} (x : Fin n → Bool) (T : Term3 n) : Bool := T.all (clauseEval x)
def dnf3Eval {n : ℕ} (x : Fin n → Bool) (d : DNF3 n) : Bool := d.any (term3Eval x)
def term2Eval {n : ℕ} (x : Fin n → Bool) (t : List (Lit n)) : Bool := t.all (litEval x)
def dnf2Eval {n : ℕ} (x : Fin n → Bool) (D : DNF2 n) : Bool := D.any (term2Eval x)
def Agree {n : ℕ} (ρ : Restr n) (x : Fin n → Bool) : Prop := ∀ i b, ρ i = some b → x i = b
/-! ## §2 限制的化简 -/
/-- 残余 clause：只留未赋值的文字。 -/
def residue {n : ℕ} (ρ : Restr n) (c : Clause n) : Clause n :=
  c.filter (fun l => (ρ l.1).isNone)
def residueLen {n : ℕ} (ρ : Restr n) (c : Clause n) : ℕ := (residue ρ c).length
/-- clause 里有文字被置真（整个 clause 恒真）。 -/
def hasTrueLit {n : ℕ} (ρ : Restr n) (c : Clause n) : Bool := c.any (fun l => ρ l.1 == some l.2)
/-- clause 全部文字被置假（整个 clause 恒假）。 -/
def allFalsified {n : ℕ} (ρ : Restr n) (c : Clause n) : Bool := c.all (fun l => ρ l.1 == some (!l.2))
/-- clause 对深度 2 term 的贡献：恒真 → 空；否则 → 残余文字。 -/
def clauseTerm {n : ℕ} (ρ : Restr n) (c : Clause n) : Clause n :=
  if hasTrueLit ρ c = true then [] else residue ρ c
def termNoFalse {n : ℕ} (ρ : Restr n) (T : Term3 n) : Bool := !(T.any (allFalsified ρ))
/-- 收缩：恒假 clause 的 term 丢弃，其余变成「残余文字的 AND」= 深度 2 项。 -/
def shortCollapse {n : ℕ} (ρ : Restr n) (d : DNF3 n) : DNF2 n :=
  (d.filter (termNoFalse ρ)).map (fun T => T.flatMap (fun c => clauseTerm ρ c))
def assignedCount {n : ℕ} (ρ : Restr n) : ℕ :=
  (Finset.univ.filter (fun i => (ρ i).isSome)).card
/-! ## §3 通用列表引理 -/
lemma any_congr_mem {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.any_cons, List.any_cons, h a (by simp), ih (fun a' ha' => h a' (by simp [ha']))]
lemma all_congr_mem {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.all_cons, List.all_cons, h a (by simp), ih (fun a' ha' => h a' (by simp [ha']))]
/-- 满足 q 的元素之外 p 恒假时，`any p` 只看 `filter q`。 -/
lemma any_eq_any_filter {α : Type*} (l : List α) (p q : α → Bool)
    (hmain : ∀ a ∈ l, q a = false → p a = false) : l.any p = (l.filter q).any p := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      cases hq : q a
      · have hpa : p a = false := hmain a (by simp) hq
        simp only [List.any_cons, hpa, Bool.false_or]
        rw [List.filter_cons_of_neg (by simp [hq])]
        exact ih (fun b hb => hmain b (by simp [hb]))
      · simp only [List.any_cons]
        rw [List.filter_cons_of_pos hq]
        simp only [List.any_cons]
        exact congrArg (fun z => p a || z) (ih (fun b hb => hmain b (by simp [hb])))
/-- `any (!q && f) = (filter (!q)).any f`。 -/
lemma any_and_filter {α : Type*} (l : List α) (q f : α → Bool) :
    l.any (fun a => !(q a) && f a) = (l.filter (fun a => !(q a))).any f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.any_cons]
      cases hq : q a
      · simp only [Bool.not_false, Bool.true_and]
        rw [List.filter_cons_of_pos (by simp [hq]), List.any_cons, ih]
      · simp only [Bool.not_true, Bool.false_and]
        rw [List.filter_cons_of_neg (by simp [hq]), Bool.false_or, ih]
lemma term2Eval_flatMap {n : ℕ} (x : Fin n → Bool) (T : Term3 n) (f : Clause n → Clause n) :
    term2Eval x (T.flatMap f) = T.all (fun c => term2Eval x (f c)) := by
  unfold term2Eval
  induction T with
  | nil => rfl
  | cons c t ih => simp [List.flatMap_cons, List.all_append, ih]
/-! ## §4 文字级 -/
lemma litEval_of_forced {n : ℕ} {ρ : Restr n} {x : Fin n → Bool} (hx : Agree ρ x)
    {l : Lit n} (h : ρ l.1 = some l.2) : litEval x l = true := by
  have hxl : x l.1 = l.2 := hx l.1 l.2 h
  show (x l.1 == l.2) = true
  rw [hxl]; cases l.2 <;> rfl
lemma litEval_of_refuted {n : ℕ} {ρ : Restr n} {x : Fin n → Bool} (hx : Agree ρ x)
    {l : Lit n} (h : ρ l.1 = some (!l.2)) : litEval x l = false := by
  have hxl : x l.1 = !l.2 := hx l.1 (!l.2) h
  show (x l.1 == l.2) = false
  rw [hxl]; cases l.2 <;> rfl
lemma clauseEval_true_of_trueLit {n : ℕ} {ρ : Restr n} {x : Fin n → Bool} {c : Clause n}
    (hx : Agree ρ x) (h : hasTrueLit ρ c = true) : clauseEval x c = true := by
  unfold hasTrueLit at h
  obtain ⟨l, hl, hlt⟩ := List.any_eq_true.mp h
  have h1 : ρ l.1 = some l.2 := by simpa using hlt
  exact List.any_eq_true.mpr ⟨l, hl, litEval_of_forced hx h1⟩
lemma clauseEval_false_of_allFalsified {n : ℕ} {ρ : Restr n} {x : Fin n → Bool} {c : Clause n}
    (hx : Agree ρ x) (h : allFalsified ρ c = true) : clauseEval x c = false := by
  unfold allFalsified at h
  unfold clauseEval
  rw [List.any_eq_false]
  intro l hl
  have h1 : ρ l.1 = some (!l.2) := by simpa using List.all_eq_true.mp h l hl
  rw [litEval_of_refuted hx h1]; simp
/-- 无赋真文字、残余为空 ⟹ 该 clause 全被置假。 -/
lemma allFalsified_of_residue_nil {n : ℕ} {ρ : Restr n} {c : Clause n}
    (ht : hasTrueLit ρ c = false) (h : residue ρ c = []) : allFalsified ρ c = true := by
  unfold allFalsified
  rw [List.all_eq_true]
  intro l hl
  have hnot : ρ l.1 ≠ none := by
    intro hn
    have hmem : l ∈ residue ρ c := by
      unfold residue; rw [List.mem_filter]; exact ⟨hl, by simp [hn]⟩
    rw [h] at hmem; simp at hmem
  have ht' : (ρ l.1 == some l.2) = false := by
    have := List.any_eq_false.mp ht l hl; simpa using this
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hnot
  have hbeq : (b == l.2) = false := by simpa [hb] using ht'
  have hbl : b = !l.2 := by cases b <;> cases hl2 : l.2 <;> simp_all
  rw [hb, hbl]; simp
/-! ## §5 clause 级 -/
lemma clauseEval_eq_residue_any {n : ℕ} {ρ : Restr n} {x : Fin n → Bool} {c : Clause n}
    (hx : Agree ρ x) (ht : hasTrueLit ρ c = false) :
    clauseEval x c = (residue ρ c).any (litEval x) := by
  unfold clauseEval
  refine any_eq_any_filter c (litEval x) (fun l => (ρ l.1).isNone) ?_
  intro l hl hq
  have hnot : ρ l.1 ≠ none := by intro hn; rw [hn] at hq; simp at hq
  have ht' : (ρ l.1 == some l.2) = false := by
    have := List.any_eq_false.mp ht l hl; simpa using this
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hnot
  have hxb : x l.1 = b := hx l.1 b hb
  have hbeq : (b == l.2) = false := by simpa [hb] using ht'
  show (x l.1 == l.2) = false
  rw [hxb]; exact hbeq
lemma clauseEval_residue {n : ℕ} {ρ : Restr n} {x : Fin n → Bool} {c : Clause n}
    (hx : Agree ρ x) (ht : hasTrueLit ρ c = false)
    (hlen : residueLen ρ c ≤ 1) (hne : residue ρ c ≠ []) :
    clauseEval x c = term2Eval x (clauseTerm ρ c) := by
  have hpos : 0 < (residue ρ c).length := List.length_pos_iff.mpr hne
  have hlen1 : (residue ρ c).length = 1 := by unfold residueLen at hlen; omega
  obtain ⟨l, hl⟩ := List.length_eq_one_iff.mp hlen1
  rw [clauseEval_eq_residue_any hx ht]
  have hct : clauseTerm ρ c = residue ρ c := by unfold clauseTerm; rw [ht]; simp
  rw [hct, hl]
  unfold term2Eval; simp
/-! ## §6 term 级 -/
lemma term3Eval_short {n : ℕ} {ρ : Restr n} {x : Fin n → Bool} {T : Term3 n}
    (hx : Agree ρ x) (hshort : ∀ c ∈ T, residueLen ρ c ≤ 1) :
    term3Eval x T = (!(T.any (allFalsified ρ)) &&
      term2Eval x (T.flatMap (fun c => clauseTerm ρ c))) := by
  unfold term3Eval
  by_cases hf : T.any (allFalsified ρ) = true
  · obtain ⟨c, hc, hcf⟩ := List.any_eq_true.mp hf
    have hcE : clauseEval x c = false := clauseEval_false_of_allFalsified hx hcf
    rw [List.all_eq_false.mpr ⟨c, hc, by simpa using hcE⟩]
    simp [hf]
  · have hf' : T.any (allFalsified ρ) = false := by cases hv : T.any (allFalsified ρ) <;> simp_all
    rw [hf']
    simp only [Bool.not_false, Bool.true_and]
    rw [term2Eval_flatMap]
    refine all_congr_mem T (clauseEval x) (fun c => term2Eval x (clauseTerm ρ c)) ?_
    intro c hc
    by_cases ht : hasTrueLit ρ c = true
    · have hct : clauseTerm ρ c = [] := by unfold clauseTerm; rw [ht]; simp
      rw [clauseEval_true_of_trueLit hx ht, hct]; rfl
    · have ht' : hasTrueLit ρ c = false := by cases hv : hasTrueLit ρ c <;> simp_all
      have hcf : allFalsified ρ c = false := by
        have := (List.any_eq_false.mp hf') c hc; simpa using this
      have hne : residue ρ c ≠ [] := by
        intro hnil
        rw [allFalsified_of_residue_nil ht' hnil] at hcf; simp at hcf
      exact clauseEval_residue hx ht' (hshort c hc) hne
/-! ## §7 主定理 -/
/-- 残余长度全 ≤ 1 ⟹ 深度 3 公式 = 深度 2 DNF `shortCollapse ρ d`（逐点）。 -/
theorem short_implies_small {n : ℕ} (d : DNF3 n) (ρ : Restr n)
    (H : ∀ T ∈ d, ∀ c ∈ T, residueLen ρ c ≤ 1)
    (x : Fin n → Bool) (hx : Agree ρ x) :
    dnf3Eval x d = dnf2Eval x (shortCollapse ρ d) := by
  unfold dnf3Eval dnf2Eval shortCollapse
  rw [List.any_map]
  have hcongr : d.any (term3Eval x) =
      d.any (fun T => !(T.any (allFalsified ρ)) &&
        term2Eval x (T.flatMap (fun c => clauseTerm ρ c))) :=
    any_congr_mem d (term3Eval x) _ (fun T hT => term3Eval_short hx (H T hT))
  rw [hcongr, any_and_filter]; rfl
/-! ## §8 期望残余长度 = k/2 -/
/-- 权数：`none ↦ 2/4`，`some _ ↦ 1/4`。 -/
def wNum : Option Bool → ℕ
  | none => 2
  | some _ => 1
def opts : List (Option Bool) := [none, some false, some true]
lemma mem_opts (o : Option Bool) : o ∈ opts := by
  rcases o with _ | b
  · simp [opts]
  · cases b
    · simp [opts]
    · simp [opts]
def rho1 (a : Option Bool) : Restr 1 := ![a]
def rho2 (a b : Option Bool) : Restr 2 := ![a, b]
def allRestr1 : List (Restr 1) := opts.map rho1
def allRestr2 : List (Restr 2) := opts.flatMap fun a => opts.map fun b => rho2 a b
lemma mem_allRestr1 (ρ : Restr 1) : ρ ∈ allRestr1 := by
  have e : ρ = rho1 (ρ 0) := by funext i; fin_cases i; rfl
  rw [e, allRestr1, List.mem_map]; exact ⟨ρ 0, mem_opts _, rfl⟩
/-- k = 1：权数和 2，总权数 4，期望 = 2/4 = 1/2 = k/2。 -/
theorem clause_len_after_one :
    (allRestr1.map (fun ρ => wNum (ρ 0) * residueLen ρ ([(0, true)] : Clause 1))).sum = 2 := by
  decide
/-- k = 2（不同变量）：16/16 = 1 = k/2。 -/
theorem clause_len_after_two :
    (allRestr2.map (fun ρ => wNum (ρ 0) * wNum (ρ 1) *
      residueLen ρ ([(0, true), (1, true)] : Clause 2))).sum = 16 := by
  decide
/-! ## §9 n = 4 穷举（全部 81 个限制） -/
def rho4 (a b c d : Option Bool) : Restr 4 := ![a, b, c, d]
def allRestr4 : List (Restr 4) :=
  opts.flatMap fun a => opts.flatMap fun b => opts.flatMap fun c => opts.map fun d => rho4 a b c d
lemma mem_allRestr4 (ρ : Restr 4) : ρ ∈ allRestr4 := by
  have e : ρ = rho4 (ρ 0) (ρ 1) (ρ 2) (ρ 3) := by funext i; fin_cases i <;> rfl
  rw [e, allRestr4, List.mem_flatMap]
  refine ⟨ρ 0, mem_opts _, ?_⟩
  rw [List.mem_flatMap]; refine ⟨ρ 1, mem_opts _, ?_⟩
  rw [List.mem_flatMap]; refine ⟨ρ 2, mem_opts _, ?_⟩
  rw [List.mem_map]; exact ⟨ρ 3, mem_opts _, rfl⟩
/-- 例子：3 个 clause，宽度 3 / 2 / 2。 -/
def e4 : DNF3 4 :=
  [[[(0, true), (1, true), (2, true)], [(0, false), (3, true)], [(2, true), (3, false)]]]
def shortBool {n : ℕ} (ρ : Restr n) (d : DNF3 n) : Bool :=
  d.all (fun T => T.all (fun c => decide (residueLen ρ c ≤ 1)))
/-- 存在 ρ：① 全 clause 残余 ≤ 1；② 赋值量 ≥ 4/2 = 2。 -/
theorem exists_short :
    ∃ ρ : Restr 4, shortBool ρ e4 = true ∧ 4 / 2 ≤ assignedCount ρ :=
  ⟨rho4 (some true) none (some false) none, by decide⟩
/-- 穷举：任何使 `e4` 全短的 ρ 都至少赋值 2 个变量（= n/2，此处紧）。 -/
theorem min_short_assigned :
    (allRestr4.filter (fun ρ => shortBool ρ e4)).all (fun ρ => 2 ≤ assignedCount ρ) = true := by
  decide
-- 限制总数 / 满足①②的限制数 / 赋值量取值
#eval allRestr4.length
#eval (allRestr4.filter (fun ρ => shortBool ρ e4)).length
#eval ((allRestr4.filter (fun ρ => shortBool ρ e4)).map assignedCount).eraseDups
/-! ## §10 两个一般端点 -/
/-- 平凡端点：全赋值使一切 clause 变常数（残余 0），且赋值量 = n ≥ n/2。
    诚实：② 是下界，故此定理无需穷举 —— 它说明 ② 本身不构成实质限制。 -/
theorem exists_short_total {n : ℕ} (d : DNF3 n) (ρ : Restr n) (hρ : ∀ i, ρ i ≠ none) :
    (∀ T ∈ d, ∀ c ∈ T, residueLen ρ c ≤ 1) ∧ n / 2 ≤ assignedCount ρ := by
  constructor
  · intro T _ c _
    have hnil : residue ρ c = [] := by
      unfold residue; rw [List.filter_eq_nil_iff]
      intro l _ hlt
      exact hρ l.1 (Option.isNone_iff_eq_none.mp hlt)
    unfold residueLen; rw [hnil]; simp
  · have hset : (Finset.univ.filter (fun i => (ρ i).isSome)) = Finset.univ :=
      Finset.filter_true_of_mem (fun i _ => by have := hρ i; cases hv : ρ i <;> simp_all)
    unfold assignedCount
    rw [hset, Finset.card_univ, Fintype.card_fin]; omega
/-- 只留变量 0 自由、其余全赋值。 -/
def leaveFree (n : ℕ) : Restr (n + 1) := fun i => if i = 0 then none else some false
lemma residue_leaveFree {n : ℕ} (c : Clause (n + 1)) :
    residue (leaveFree n) c = c.filter (fun l => l.1 == 0) := by
  unfold residue; congr 1; funext l
  by_cases h : l.1 = 0 <;> simp [leaveFree, h]
/-- 变量互异的 clause，按「变量 = a」过滤后长度 ≤ 1。 -/
lemma filter_var_len_le_one {n : ℕ} (c : Clause n) (hnd : (c.map Prod.fst).Nodup)
    (a : Fin n) : (c.filter (fun l => l.1 == a)).length ≤ 1 := by
  induction c with
  | nil => simp
  | cons l t ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hnot, hnd'⟩ := hnd
      by_cases h : l.1 = a
      · rw [List.filter_cons_of_pos (by simp [h])]
        have hnil : t.filter (fun x => x.1 == a) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hxa
          have hxa' : x.1 = a := by simpa using hxa
          have hm : x.1 ∈ t.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hx
          rw [hxa', ← h] at hm
          exact hnot hm
        rw [hnil]; simp
      · rw [List.filter_cons_of_neg (by simp [h])]
        exact ih hnd'
/-- 非平凡端点：clause 内变量互异时，只留 1 个变量自由（赋值 n 个变量）即足够。 -/
theorem exists_short_economical (n : ℕ) (d : DNF3 (n + 1))
    (hnd : ∀ T ∈ d, ∀ c ∈ T, (c.map Prod.fst).Nodup) :
    (∀ T ∈ d, ∀ c ∈ T, residueLen (leaveFree n) c ≤ 1) ∧ assignedCount (leaveFree n) = n := by
  constructor
  · intro T hT c hc
    unfold residueLen; rw [residue_leaveFree]
    exact filter_var_len_le_one c (hnd T hT c hc) 0
  · have hset : (Finset.univ.filter (fun i : Fin (n + 1) => (leaveFree n i).isSome)) =
        Finset.univ.erase 0 := by ext i; simp [leaveFree]
    unfold assignedCount
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
    omega
end PvsNP.ShortClause