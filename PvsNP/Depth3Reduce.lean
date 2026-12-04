/-
  PvsNP/Depth3Reduce.lean — §R9「深度 3 归约到深度 2」的骨架（限制法）

  经典的限制法：给随机限制 ρ，把深度 3 公式里每个内层 OR（clause）变成**常数**，
  深度 3 就退化成深度 2，再用深度 2 的下界（本仓库 `ParityDnf.lean`）。

  本文件只做这个归约的**骨架**，不做完整下界：
  1. 自带深度 3 语法：`Lit` / `Clause`(OR) / `Term3`(AND of Clause) / `DNF3`(OR of Term3)，
     求值、`size3`；
  2. `clauseEval_eq_constVal`：若 clause 在 ρ 下成常数（某文字被置真，或全部文字被置假），
     则它在任何与 ρ 一致的 `x` 上等于一个**只依赖 ρ 的 Bool** `clauseConstVal`；
  3. `term3Eval_eq_const`（及两条分方向的 `term_true_…` / `term_false_…`）：
     全部 clause 成常数时，term 的求值 = 每个 clause 的常数值的 AND；
  4. 主定理 `restrict_collapses_to_dnf`：若每个 term 的每个 clause 都成常数，则
     `dnf3Eval x d = dnf2Eval x (collapse ρ d)`，其中 `collapse` 把「全部 clause 恒真」
     的 term 收成一个空 term（AND 空 = 真），其余 term 丢弃 —— 得到的是一个**深度 2 DNF**；
  5. `total_forces`：任何**全赋值**限制必然把每个 clause 变常数（保证假设非空）；
  6. 具体例子 `e3`（n = 3，27 个限制）穷举：存在使全部 clause 成常数的限制，且最少赋值量 = 2。

  **诚实条款（本步没做的两件事）**：
  ① 没证明「存在这样的限制且变量损失可控」的一般定理（这里只有 n = 3 的穷举）；
  ② 没把限制后的 DNF 接到深度 2 的 PARITY 下界上 —— 而且注意：**若真的把每个 clause 都
     弄成常数，收缩结果必是一个常值 DNF（恒真或恒假），它给出不了任何下界**。真实的限制法
     只需每个 clause 变「短」而非「常数」，那一步本文件完全没有触及。
  零 sorry / admit / 新 axiom。
-/
import Mathlib.Tactic
import Mathlib.Data.List.Basic

namespace PvsNP.Depth3Reduce

/-! ## §1 深度 3 语法与语义 -/

/-- 文字：变量 `i` 要取的值。 -/
abbrev Lit (n : ℕ) := Fin n × Bool
/-- clause = 文字的析取（OR）。 -/
abbrev Clause (n : ℕ) := List (Lit n)
/-- term = clause 的合取（AND）。 -/
abbrev Term3 (n : ℕ) := List (Clause n)
/-- 深度 3 DNF = term 的析取（OR）。 -/
abbrev DNF3 (n : ℕ) := List (Term3 n)
/-- 深度 2 DNF = 文字的合取项的析取。 -/
abbrev DNF2 (n : ℕ) := List (List (Lit n))

/-- 文字求值。 -/
def litEval {n : ℕ} (x : Fin n → Bool) (l : Lit n) : Bool := x l.1 == l.2
/-- clause 求值（任一文字为真即为真）。 -/
def clauseEval {n : ℕ} (x : Fin n → Bool) (c : Clause n) : Bool := c.any (litEval x)
/-- term 求值（全部 clause 为真才为真）。 -/
def term3Eval {n : ℕ} (x : Fin n → Bool) (T : Term3 n) : Bool := T.all (clauseEval x)
/-- 深度 3 DNF 求值（任一 term 为真即为真）。 -/
def dnf3Eval {n : ℕ} (x : Fin n → Bool) (d : DNF3 n) : Bool := d.any (term3Eval x)
/-- 深度 2 的合取项求值。 -/
def term2Eval {n : ℕ} (x : Fin n → Bool) (t : List (Lit n)) : Bool := t.all (litEval x)
/-- 深度 2 DNF 求值。 -/
def dnf2Eval {n : ℕ} (x : Fin n → Bool) (D : DNF2 n) : Bool := D.any (term2Eval x)
/-- 深度 3 公式的字面量总数。 -/
def size3 {n : ℕ} (d : DNF3 n) : ℕ := (d.map (fun T => (T.map List.length).sum)).sum

/-! ## §2 限制与「成常数」 -/

/-- 限制：`none` = 不赋值，`some b` = 赋成 `b`。 -/
abbrev Restr (n : ℕ) := Fin n → Option Bool

/-- `x` 与限制 `ρ` 一致：凡被赋值的坐标都取指定值。 -/
def Agree {n : ℕ} (ρ : Restr n) (x : Fin n → Bool) : Prop := ∀ i b, ρ i = some b → x i = b

/-- clause 在 ρ 下的「常数值」：有文字被置真则为真，否则（全部被置假）为假。 -/
def clauseConstVal {n : ℕ} (ρ : Restr n) (c : Clause n) : Bool :=
  c.any (fun l => ρ l.1 == some l.2)

/-- clause 成常数：某文字被置真，或全部文字被置假。 -/
def ClauseConst {n : ℕ} (ρ : Restr n) (c : Clause n) : Prop :=
  (∃ l ∈ c, ρ l.1 = some l.2) ∨ (∀ l ∈ c, ρ l.1 = some (!l.2))

/-- 被赋值的变量个数。 -/
def assignedCount {n : ℕ} (ρ : Restr n) : ℕ := (List.finRange n).countP (fun i => (ρ i).isSome)

/-! ## §3 通用列表引理 -/

lemma litEval_eq_true_of_forced {n : ℕ} {ρ : Restr n} {x : Fin n → Bool} (hx : Agree ρ x)
    {l : Lit n} (h : ρ l.1 = some l.2) : litEval x l = true := by
  have hxl : x l.1 = l.2 := hx l.1 l.2 h
  show (x l.1 == l.2) = true
  rw [hxl]; cases l.2 <;> rfl

lemma litEval_eq_false_of_refuted {n : ℕ} {ρ : Restr n} {x : Fin n → Bool} (hx : Agree ρ x)
    {l : Lit n} (h : ρ l.1 = some (!l.2)) : litEval x l = false := by
  have hxl : x l.1 = !l.2 := hx l.1 (!l.2) h
  show (x l.1 == l.2) = false
  rw [hxl]; cases l.2 <;> rfl

/-- 被置假的文字，其「满足指示」为假。 -/
lemma litSat_eq_false_of_refuted {n : ℕ} {ρ : Restr n} {l : Lit n}
    (h : ρ l.1 = some (!l.2)) : (ρ l.1 == some l.2) = false := by
  rw [h]; cases l.2 <;> rfl

lemma any_congr_mem {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.any_cons, List.any_cons, h a (by simp),
        ih (fun a' ha' => h a' (by simp [ha']))]

lemma all_congr_mem {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.all_cons, List.all_cons, h a (by simp),
        ih (fun a' ha' => h a' (by simp [ha']))]

/-- 用 `isEmpty` 表达「any」：`any p` 为真 ⟺ 过滤后非空。 -/
lemma any_eq_not_isEmpty_filter {α : Type*} (l : List α) (p : α → Bool) :
    l.any p = !(l.filter p).isEmpty := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.any_cons]
      by_cases h : p a = true
      · rw [List.filter_cons_of_pos h, h]; rfl
      · rw [List.filter_cons_of_neg h]
        have hf : p a = false := by cases hp : p a <;> simp_all
        rw [hf, ih]; rfl

/-- 恒真的 any = 「非空」。 -/
lemma any_const_true {α : Type*} (l : List α) : l.any (fun _ => true) = !l.isEmpty := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.any_cons]; rfl

/-! ## §4 clause：成常数则等于常数值 -/

theorem clauseEval_eq_constVal {n : ℕ} {ρ : Restr n} {c : Clause n} {x : Fin n → Bool}
    (hx : Agree ρ x) (hc : ClauseConst ρ c) :
    clauseEval x c = clauseConstVal ρ c := by
  rcases hc with ⟨l, hl, hlt⟩ | hfall
  · have h1 : clauseEval x c = true :=
      List.any_eq_true.mpr ⟨l, hl, litEval_eq_true_of_forced hx hlt⟩
    have h2 : clauseConstVal ρ c = true := by
      unfold clauseConstVal
      exact List.any_eq_true.mpr ⟨l, hl, by rw [hlt]; cases l.2 <;> rfl⟩
    rw [h1, h2]
  · have h1 : clauseEval x c = false := by
      unfold clauseEval
      rw [List.any_eq_false]
      intro l hl
      rw [litEval_eq_false_of_refuted hx (hfall l hl)]; simp
    have h2 : clauseConstVal ρ c = false := by
      unfold clauseConstVal
      rw [List.any_eq_false]
      intro l hl
      rw [litSat_eq_false_of_refuted (hfall l hl)]; simp
    rw [h1, h2]

/-! ## §5 term：全部 clause 成常数则整体成常数 -/

theorem term3Eval_eq_const {n : ℕ} {ρ : Restr n} {T : Term3 n} {x : Fin n → Bool}
    (hx : Agree ρ x) (hT : ∀ c ∈ T, ClauseConst ρ c) :
    term3Eval x T = T.all (clauseConstVal ρ) := by
  unfold term3Eval
  exact all_congr_mem T (clauseEval x) (clauseConstVal ρ)
    (fun c hc => clauseEval_eq_constVal hx (hT c hc))

/-- 若某 term 的**全部** clause 恒真，则该 term 恒真。 -/
theorem term_true_of_all_clauses_true {n : ℕ} {ρ : Restr n} {T : Term3 n} {x : Fin n → Bool}
    (hx : Agree ρ x) (h : ∀ c ∈ T, ∃ l ∈ c, ρ l.1 = some l.2) :
    term3Eval x T = true := by
  unfold term3Eval
  rw [List.all_eq_true]
  intro c hc
  obtain ⟨l, hl, hlt⟩ := h c hc
  exact List.any_eq_true.mpr ⟨l, hl, litEval_eq_true_of_forced hx hlt⟩

/-- 若某 term 有**一个** clause 恒假，则该 term 恒假。 -/
theorem term_false_of_clause_false {n : ℕ} {ρ : Restr n} {T : Term3 n} {x : Fin n → Bool}
    (hx : Agree ρ x) (h : ∃ c ∈ T, ∀ l ∈ c, ρ l.1 = some (!l.2)) :
    term3Eval x T = false := by
  obtain ⟨c, hc, hcf⟩ := h
  unfold term3Eval
  rw [List.all_eq_false]
  refine ⟨c, hc, ?_⟩
  have h0 : clauseEval x c = false := by
    unfold clauseEval
    rw [List.any_eq_false]
    intro l hl
    rw [litEval_eq_false_of_refuted hx (hcf l hl)]; simp
  rw [h0]; simp

/-! ## §6 收缩到深度 2：主定理 -/

/-- 收缩：把「全部 clause 恒真」的 term 收成一个空 term（= 真），其余 term 丢弃。 -/
def collapse {n : ℕ} (ρ : Restr n) (d : DNF3 n) : DNF2 n :=
  (d.filter (fun T => T.all (clauseConstVal ρ))).map (fun _ => [])

lemma term2Eval_nil {n : ℕ} (x : Fin n → Bool) : term2Eval x ([] : List (Lit n)) = true := rfl

/-- **主定理**：若限制 ρ 把每个 term 的每个 clause 都变成常数，则深度 3 公式与
    收缩后的**深度 2 DNF** 逐点相等（在与 ρ 一致的 `x` 上）。 -/
theorem restrict_collapses_to_dnf {n : ℕ} (d : DNF3 n) (ρ : Restr n)
    (H : ∀ T ∈ d, ∀ c ∈ T, ClauseConst ρ c) (x : Fin n → Bool) (hx : Agree ρ x) :
    dnf3Eval x d = dnf2Eval x (collapse ρ d) := by
  have hL2 : dnf3Eval x d = d.any (fun T => T.all (clauseConstVal ρ)) := by
    unfold dnf3Eval
    exact any_congr_mem d (term3Eval x) (fun T => T.all (clauseConstVal ρ))
      (fun T hT => term3Eval_eq_const hx (H T hT))
  have hL : d.any (fun T => T.all (clauseConstVal ρ))
      = !(d.filter (fun T => T.all (clauseConstVal ρ))).isEmpty :=
    any_eq_not_isEmpty_filter d _
  have hR : dnf2Eval x (collapse ρ d)
      = !(d.filter (fun T => T.all (clauseConstVal ρ))).isEmpty := by
    unfold dnf2Eval collapse
    rw [List.any_map]
    have hcomp : (term2Eval x ∘ fun (_ : Term3 n) => ([] : List (Lit n))) = (fun _ => true) := by
      funext T; exact term2Eval_nil x
    rw [hcomp]
    exact any_const_true _
  rw [hL2, hL, hR]

/-- 任何**全赋值**限制都必然把每个 clause 变常数（假设总是可满足的，非空真）。 -/
theorem total_forces {n : ℕ} {ρ : Restr n} (hρ : ∀ i, ρ i ≠ none) (c : Clause n) :
    ClauseConst ρ c := by
  by_cases hex : ∃ l ∈ c, ρ l.1 = some l.2
  · exact Or.inl hex
  · right
    intro l hl
    cases h : ρ l.1 with
    | none => exact absurd h (hρ l.1)
    | some b =>
        have hb : ¬ (b = l.2) := fun hbl => hex ⟨l, hl, by rw [h, hbl]⟩
        cases b <;> cases hl2 : l.2 <;> simp_all

/-- 推论：全赋值限制下，主定理的假设自动成立。 -/
theorem restrict_collapses_total {n : ℕ} (d : DNF3 n) (ρ : Restr n)
    (hρ : ∀ i, ρ i ≠ none) (x : Fin n → Bool) (hx : Agree ρ x) :
    dnf3Eval x d = dnf2Eval x (collapse ρ d) :=
  restrict_collapses_to_dnf d ρ (fun _ _ c _ => total_forces hρ c) x hx

/-! ## §7 具体例子：n = 3，穷举 27 个限制

`e3 = ((x₀ ∨ x₁) ∧ ¬x₂)`，一个 term、两个 clause。
clause 1 成常数需 (ρ₀, ρ₁) 中有文字被置真或二者皆置假（6 种组合）；
clause 2 成常数需 ρ₂ 被赋值（2 种）。故共 12 / 27 个限制使其全部成常数，最少赋值量 = 2。 -/

/-- 例子：单 term，两个 clause。 -/
def e3 : DNF3 3 := [[[(0, true), (1, true)], [(2, false)]]]

/-- clause 成常数的 Bool 判据（与 `ClauseConst` 同义）。 -/
def clauseConstBool {n : ℕ} (ρ : Restr n) (c : Clause n) : Bool :=
  clauseConstVal ρ c || c.all (fun l => ρ l.1 == some (!l.2))

/-- 公式的全部 clause 是否都成常数。 -/
def isForcing {n : ℕ} (d : DNF3 n) (ρ : Restr n) : Bool :=
  d.all (fun T => T.all (clauseConstBool ρ))

def opts : List (Option Bool) := [none, some false, some true]
lemma mem_opts (o : Option Bool) : o ∈ opts := by
  rcases o with _ | b
  · simp [opts]
  · cases b <;> simp [opts]

def rho3 (a b c : Option Bool) : Restr 3 := ![a, b, c]

/-- 全部 3³ = 27 个限制（下面 `mem_allRestr3` 证明它确实覆盖了**所有**限制）。 -/
def allRestr3 : List (Restr 3) :=
  opts.flatMap fun a => opts.flatMap fun b => opts.flatMap fun c => [rho3 a b c]

/-- `allRestr3` 是穷举：任何 `Restr 3` 都在其中（不只那 27 个数）。 -/
lemma mem_allRestr3 (ρ : Restr 3) : ρ ∈ allRestr3 := by
  have e : ρ = rho3 (ρ 0) (ρ 1) (ρ 2) := by
    funext i; fin_cases i <;> rfl
  rw [e]
  simp [allRestr3, mem_opts]

/-- 存在一个限制使全部 clause 成常数，且只用 2 个赋值。 -/
theorem exists_forcing_restriction :
    ∃ ρ : Restr 3, isForcing e3 ρ = true ∧ assignedCount ρ = 2 :=
  ⟨rho3 (some true) none (some false), by decide⟩

/-- **最少赋值量 = 2**：任何使全部 clause 成常数的限制至少赋值 2 个变量。 -/
theorem min_forcing_assigned (ρ : Restr 3) (h : isForcing e3 ρ = true) :
    2 ≤ assignedCount ρ := by
  revert ρ
  decide

/-- 穷举计数：27 个限制中恰有 12 个使全部 clause 成常数。 -/
theorem forcing_count : (allRestr3.filter (isForcing e3)).length = 12 := by decide

/-- 使全部 clause 成常数的限制的赋值量只有 2 和 3 两种（最小即 2）。 -/
theorem forcing_assigned_values :
    ((allRestr3.filter (isForcing e3)).map assignedCount).eraseDups = [2, 3] := by decide

-- 三个数字：限制总数 / 使全部 clause 成常数的限制数 / 最少赋值量
#eval allRestr3.length
#eval (allRestr3.filter (isForcing e3)).length
#eval ((allRestr3.filter (isForcing e3)).map assignedCount).eraseDups

end PvsNP.Depth3Reduce
