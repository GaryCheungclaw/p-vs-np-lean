/-
  PvsNP/CanonicalTreeBase.lean — §FFFF1 前半：规范挑选 + 限制改写（语法、长度、语义）

  这一半做三件事（全部机检，零 sorry / 零新公理）：
  1. `chosen`：按枚举顺序确定性挑「第一个最简项」（`IsMinimalB` / `findMin`）；
  2. `restrictDNF`：把「变量 i 赋成 b」的限制写成对 DNF 的改写（删被杀项、删被满足文字）；
  3. `restrictDNF_correct`：相容赋值下改写不改变求值；以及每次改写 size 严格下降
     （`restrictDNF_size_lt`，规范性递归终止性的依据）。

  ⚠️ 纪律：这里只做**机械部分**；为什么随机限制之后大概率变浅（概率/计数）不在本卡。
-/

import PvsNP.TreeToDnfCnf
import PvsNP.RestrictionBase
import Mathlib.Tactic

namespace PvsNP.CanonicalTree

open PvsNP.Dnf
open PvsNP.DecisionTree
open PvsNP.RestrictionBase

variable {n : ℕ}

/-! ## §1 项包含关系与「最简项」的确定性挑选 -/

/-- `TermSubsetB S T`：`S` 的每个文字都在 `T` 里（此时 `S` 蕴含 `T`，`T` 冗余）。 -/
def TermSubsetB (S T : Term) : Bool := S.all (fun l => T.contains l)

/-- 项 `T` 在 `d` 里「最简」：没有别的项 `S` 真包含于它（`S ⊆ T ⇒ T ⊆ S`），
    即 `T` 不被其它项吸收。全 `Bool` 值，便于做确定性挑选。 -/
def IsMinimalB (d : DNF) (T : Term) : Bool :=
  d.all (fun S => !(TermSubsetB S T) || TermSubsetB T S)

/-- 按 `d` 的枚举顺序找**第一个**最简项。 -/
def findMin (d : DNF) : List Term → Option Term
  | [] => none
  | T :: ts => if IsMinimalB d T = true then some T else findMin d ts

lemma findMin_mem (d : DNF) :
    ∀ {l : List Term} {T : Term}, findMin d l = some T → T ∈ l
  | [], T, h => by simp [findMin] at h
  | S :: ts, T, h => by
      rw [show findMin d (S :: ts)
            = (if IsMinimalB d S = true then some S else findMin d ts) from rfl] at h
      by_cases hm : IsMinimalB d S = true
      · rw [if_pos hm] at h
        exact List.mem_cons.mpr (Or.inl (Option.some.inj h).symm)
      · rw [if_neg hm] at h
        exact List.mem_cons_of_mem _ (findMin_mem d h)

/-- 规范挑选：第一个最简项；若一个都没有（理论上不会，兜底）就取第一项。 -/
def chosen (d : DNF) : Term := (findMin d d).getD (d.headD [])

lemma chosen_mem (d : DNF) (hd : d ≠ []) : chosen d ∈ d := by
  unfold chosen
  cases hf : findMin d d with
  | some T => exact findMin_mem d hf
  | none =>
      have hhead : d.headD [] ∈ d := by
        cases d with
        | nil => exact absurd rfl hd
        | cons a t => simp [List.headD]
      simpa [Option.getD, hf] using hhead

/-! ## §2 限制：删掉某个变量的文字 -/

/-- 删掉项里所有变量为 `i` 的文字。 -/
def dropVar (i : ℕ) (t : Term) : Term := t.filter (fun l => decide (l.var ≠ i))

/-- 项里有变量 `i` 且要求值和 `b` 冲突的文字（该项必被证伪）。 -/
def hasConflict (i : ℕ) (b : Bool) (t : Term) : Bool :=
  t.any (fun l => decide (l.var = i ∧ need l ≠ b))

/-- 项在「变量 `i` 赋成 `b`」下的改写：`none` = 被杀，`some` = 幸存残余项。 -/
def restrictTerm (i : ℕ) (b : Bool) (t : Term) : Option Term :=
  if hasConflict i b t = true then none else some (dropVar i t)

/-- 改写后该项贡献的项列表（被杀 ⇒ 空列表）。 -/
def keepTerm (i : ℕ) (b : Bool) (t : Term) : DNF :=
  match restrictTerm i b t with
  | none => []
  | some r => [r]

/-- DNF 在「变量 `i` 赋成 `b`」下的改写：逐项改写，被杀项消失。 -/
def restrictDNF (i : ℕ) (b : Bool) : DNF → DNF
  | [] => []
  | t :: ts => keepTerm i b t ++ restrictDNF i b ts

/-! ## §3 长度的基本事实 -/

/-- 过滤掉至少一个元素则长度严格减少。 -/
lemma length_filter_lt {α : Type*} (p : α → Bool) :
    ∀ {l : List α}, (∃ x ∈ l, p x = false) → (l.filter p).length < l.length
  | [], h => by obtain ⟨x, hx, _⟩ := h; exact absurd hx List.not_mem_nil
  | a :: t, h => by
      obtain ⟨x, hx, hpx⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [List.filter_cons_of_neg (by simp [hpx])]
        have := List.length_filter_le p t
        simp only [List.length_cons]; omega
      · by_cases hpa : p a = false
        · rw [List.filter_cons_of_neg (by simp [hpa])]
          have := List.length_filter_le p t
          simp only [List.length_cons]; omega
        · have hpa' : p a = true := by cases hv : p a <;> simp_all
          rw [List.filter_cons_of_pos hpa']
          have := length_filter_lt p (l := t) ⟨x, hx, hpx⟩
          simp only [List.length_cons]; omega

lemma dropVar_length_le (i : ℕ) (t : Term) : (dropVar i t).length ≤ t.length :=
  List.length_filter_le _ _

lemma dropVar_length_lt (i : ℕ) {t : Term} (h : ∃ l ∈ t, l.var = i) :
    (dropVar i t).length < t.length := by
  obtain ⟨l, hl, hv⟩ := h
  exact length_filter_lt _ ⟨l, hl, by simp [hv]⟩

lemma restrictTerm_some {i : ℕ} {b : Bool} {t r : Term}
    (h : restrictTerm i b t = some r) : r = dropVar i t := by
  unfold restrictTerm at h
  split at h
  · exact absurd h (by simp)
  · exact (Option.some.inj h).symm

lemma size_cons (t : Term) (ts : DNF) : Dnf.size (t :: ts) = t.length + Dnf.size ts := by
  simp [Dnf.size, List.sum_cons]

lemma size_append : ∀ a b : DNF, Dnf.size (a ++ b) = Dnf.size a + Dnf.size b
  | [], b => by simp [Dnf.size]
  | t :: as, b => by
      have ih := size_append as b
      simp only [List.cons_append, Dnf.size, List.map_cons, List.sum_cons] at ih ⊢
      omega

lemma keepTerm_size_le (i : ℕ) (b : Bool) (t : Term) :
    Dnf.size (keepTerm i b t) ≤ t.length := by
  unfold keepTerm
  cases hr : restrictTerm i b t with
  | none => simp [Dnf.size]
  | some r => simp [restrictTerm_some hr, Dnf.size]; exact dropVar_length_le i t

lemma keepTerm_size_lt (i : ℕ) (b : Bool) (t : Term) (h : ∃ l ∈ t, l.var = i) :
    Dnf.size (keepTerm i b t) < t.length := by
  obtain ⟨l, hl, hv⟩ := h
  have hpos : 0 < t.length := List.length_pos_iff_exists_mem.mpr ⟨l, hl⟩
  unfold keepTerm
  cases hr : restrictTerm i b t with
  | none => simp [Dnf.size]; omega
  | some r =>
      simp [restrictTerm_some hr, Dnf.size]
      exact dropVar_length_lt i ⟨l, hl, hv⟩

lemma restrictDNF_size_le (i : ℕ) (b : Bool) :
    ∀ d : DNF, Dnf.size (restrictDNF i b d) ≤ Dnf.size d
  | [] => le_refl 0
  | t :: ts => by
      rw [show restrictDNF i b (t :: ts) = keepTerm i b t ++ restrictDNF i b ts from rfl,
          size_append, size_cons]
      have := keepTerm_size_le i b t
      have := restrictDNF_size_le i b ts
      omega

lemma restrictDNF_size_lt (i : ℕ) (b : Bool) (d : DNF)
    (h : ∃ T ∈ d, ∃ l ∈ T, l.var = i) :
    Dnf.size (restrictDNF i b d) < Dnf.size d := by
  induction d with
  | nil => obtain ⟨T, hT, _⟩ := h; exact absurd hT List.not_mem_nil
  | cons t ts ih =>
      rw [show restrictDNF i b (t :: ts) = keepTerm i b t ++ restrictDNF i b ts from rfl,
          size_append, size_cons]
      obtain ⟨T, hT, l, hl, hv⟩ := h
      rcases List.mem_cons.mp hT with hTt | hT
      · rw [hTt] at hl
        have h1 := keepTerm_size_lt i b t ⟨l, hl, hv⟩
        have h2 := restrictDNF_size_le i b ts
        omega
      · have h1 := keepTerm_size_le i b t
        have h2 := ih ⟨T, hT, l, hl, hv⟩
        omega

/-- 项长不超过整个 DNF 的字面量总数。 -/
lemma length_le_size : ∀ {d : DNF} {T : Term}, T ∈ d → T.length ≤ Dnf.size d
  | [], T, h => by simp at h
  | t :: ts, T, h => by
      rcases List.mem_cons.mp h with rfl | h
      · rw [size_cons]; omega
      · have := length_le_size h; rw [size_cons]; omega

/-! ## §4 限制的语义正确性 -/

lemma dnfEval_append (σ : ℕ → Bool) (a b : DNF) :
    Dnf.dnfEval σ (a ++ b) = (Dnf.dnfEval σ a || Dnf.dnfEval σ b) := by
  simp [Dnf.dnfEval, List.any_append]

/-- 要求值相符的文字为真。 -/
lemma litEval_of_need {σ : ℕ → Bool} {l : Dnf.Lit} {i : ℕ} {b : Bool}
    (hi : l.var = i) (hn : need l = b) (hb : σ i = b) : Dnf.litEval σ l = true := by
  rw [RestrictionBase.litEval_eq_true_iff, hi, hn, hb]

/-- 要求值冲突的文字为假。 -/
lemma litEval_of_conflict {σ : ℕ → Bool} {l : Dnf.Lit} {i : ℕ} {b : Bool}
    (hi : l.var = i) (hn : need l ≠ b) (hb : σ i = b) : Dnf.litEval σ l = false := by
  have hne : σ l.var ≠ need l := by rw [hi, hb]; exact fun h => hn h.symm
  cases h : Dnf.litEval σ l with
  | false => rfl
  | true => exact absurd ((RestrictionBase.litEval_eq_true_iff l).mp h) hne

/-- 删掉被满足的文字不改变合取项的真值。 -/
lemma all_filter_var {σ : ℕ → Bool} {i : ℕ} {b : Bool} (hb : σ i = b) :
    ∀ t : Term, (∀ l ∈ t, l.var = i → need l = b) →
      (dropVar i t).all (Dnf.litEval σ) = t.all (Dnf.litEval σ)
  | [], _ => rfl
  | l :: ls, h => by
      have htail : ∀ x ∈ ls, x.var = i → need x = b :=
        fun x hx hx' => h x (List.mem_cons_of_mem _ hx) hx'
      by_cases hv : l.var = i
      · have hl : Dnf.litEval σ l = true := litEval_of_need hv (h l (by simp) hv) hb
        have ih := all_filter_var hb ls htail
        rw [show dropVar i (l :: ls) = dropVar i ls by simp [dropVar, hv]]
        simp only [List.all_cons, ih, hl, Bool.true_and]
      · have ih := all_filter_var hb ls htail
        have hkeep : dropVar i (l :: ls) = l :: dropVar i ls := by simp [dropVar, hv]
        rw [hkeep]
        simp only [List.all_cons, ih]

/-- 项级正确性：改写一项不改变相容赋值下的真值。 -/
theorem restrictTerm_correct (σ : ℕ → Bool) (i : ℕ) (b : Bool) (hb : σ i = b)
    (t : Term) :
    RestrictionBase.evalTermOpt σ (restrictTerm i b t) = Dnf.termEval σ t := by
  unfold restrictTerm
  cases hc : hasConflict i b t with
  | true =>
      obtain ⟨l, hl, hdec⟩ := List.any_eq_true.mp hc
      rw [decide_eq_true_iff] at hdec
      obtain ⟨hi, hn⟩ := hdec
      have hlf : Dnf.litEval σ l = false := litEval_of_conflict hi hn hb
      have hf : Dnf.termEval σ t = false :=
        List.all_eq_false.mpr ⟨l, hl, by simp [hlf]⟩
      simp [RestrictionBase.evalTermOpt, hf]
  | false =>
      have hall : ∀ l ∈ t, l.var = i → need l = b := by
        intro l hl hlv
        have h1 := (List.any_eq_false.mp hc) l hl
        by_contra hnb
        exact h1 (by simp [hlv, hnb])
      simp only [RestrictionBase.evalTermOpt]
      exact all_filter_var hb t hall

/-- 改写后项列表的求值 = 原项求值。 -/
lemma keepTerm_eval (σ : ℕ → Bool) (i : ℕ) (b : Bool) (hb : σ i = b) (t : Term) :
    Dnf.dnfEval σ (keepTerm i b t) = Dnf.termEval σ t := by
  have ht := restrictTerm_correct σ i b hb t
  unfold keepTerm
  cases hr : restrictTerm i b t with
  | none =>
      have hf : Dnf.termEval σ t = false := by
        simpa [RestrictionBase.evalTermOpt, hr] using ht
      simp [Dnf.dnfEval, hf]
  | some r =>
      have hr2 : Dnf.termEval σ r = Dnf.termEval σ t := by
        simpa [RestrictionBase.evalTermOpt, hr] using ht
      simp [Dnf.dnfEval, hr2]

/-- DNF 级正确性：改写不改变相容赋值下的真值。 -/
theorem restrictDNF_correct (σ : ℕ → Bool) (i : ℕ) (b : Bool) (hb : σ i = b) :
    ∀ d : DNF, Dnf.dnfEval σ (restrictDNF i b d) = Dnf.dnfEval σ d
  | [] => rfl
  | t :: ts => by
      have hk := keepTerm_eval σ i b hb t
      have ih := restrictDNF_correct σ i b hb ts
      rw [show restrictDNF i b (t :: ts) = keepTerm i b t ++ restrictDNF i b ts from rfl,
          dnfEval_append, hk, ih]
      rfl
