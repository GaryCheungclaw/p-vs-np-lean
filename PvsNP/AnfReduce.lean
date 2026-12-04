import PvsNP.Dnf
import Mathlib.Tactic
/-!
  PvsNP/AnfReduce.lean — §R21：把次数上界修正成真的（ANF 化简 `x² = x`）
  `F2Repr.lean` 已证明 `totalDegree ≤ maxTermWidth` 是伪命题（`x∨y`：maxWidth 1
  但含 `x·y`，次数 2）：F₂ 多项式环不知道 `x² = x`。本文件把多项式投影到
  **布尔（多线性）域**（单项式 = 变量集合），再给诚实的次数上界。
  内容：`ANF := Finset (Finset ℕ)`；`evalANF` = 真单项式个数的奇偶；`mono_reduce`
  （幂等）；`or_anf`（`a∨b = a⊕b⊕ab`）；`dnf_anf_spec`（ANF 求值 = DNF 求值）；
  主定理 `dnfANF_degree_le`：次数 ≤ `Dnf.size`（`x∨y` 最高次数 **2** ——
  `≤ maxTermWidth` 仍是假的）。诚实条款：F₂ 上次数对 parity 无约束（线性），
  本卡的次数上界不能产出下界；R-S 需 GF(3) 近似，本卡不做。
-/
namespace PvsNP.AnfReduce
open PvsNP.Dnf
/-! ## 0. 表示 -/
abbrev Mono := Finset ℕ
abbrev ANF := Finset (Finset ℕ)
def monoEval (x : ℕ → Bool) (m : Mono) : Bool := decide (∀ i ∈ m, x i = true)
def evalANF (x : ℕ → Bool) (a : ANF) : Bool :=
  (a.filter (fun m => monoEval x m)).card % 2 == 1
def symmDiff (p q : ANF) : ANF := (p \ q) ∪ (q \ p)
/-! ## 1. `mono_reduce`：为什么用集合而非重数 -/
lemma mono_reduce_union (m : Mono) : m ∪ m = m := Finset.union_self m
theorem mono_reduce (l : List ℕ) : (l ++ l).toFinset = l.toFinset := by simp
/-! ## 2. 求值基本引理 -/
@[simp] lemma monoEval_empty (x : ℕ → Bool) : monoEval x ∅ = true := by simp [monoEval]
lemma monoEval_union (x : ℕ → Bool) (a b : Finset ℕ) : monoEval x (a ∪ b) = (monoEval x a && monoEval x b) := by
  simp only [monoEval, Finset.forall_mem_union]
  by_cases ha : ∀ i ∈ a, x i = true <;> by_cases hb : ∀ i ∈ b, x i = true <;> simp [ha, hb]
@[simp] lemma monoEval_singleton (x : ℕ → Bool) (i : ℕ) :
    monoEval x ({i} : Finset ℕ) = x i := by
  unfold monoEval
  simp only [Finset.mem_singleton, forall_eq]
  exact Bool.decide_eq_true
@[simp] lemma evalANF_empty (x : ℕ → Bool) : evalANF x ∅ = false := by simp [evalANF]
@[simp] lemma evalANF_singleton (x : ℕ → Bool) (m : Mono) :
    evalANF x {m} = monoEval x m := by
  unfold evalANF
  rw [Finset.filter_singleton]
  by_cases h : monoEval x m <;> simp [h]
lemma mem_symmDiff (m : Finset ℕ) (p q : ANF) :
    m ∈ symmDiff p q ↔ (m ∈ p ∧ m ∉ q) ∨ (m ∈ q ∧ m ∉ p) := by
  simp [symmDiff, Finset.mem_union, Finset.mem_sdiff]
lemma card_symmDiff (p q : ANF) : (symmDiff p q).card = p.card + q.card - 2 * (p ∩ q).card := by
  have hdisj : Disjoint (p \ q) (q \ p) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_sdiff] at ha hb
    exact ha.2 hb.1
  have h1 : (p \ q).card = p.card - (q ∩ p).card := Finset.card_sdiff
  have h2 : (q \ p).card = q.card - (p ∩ q).card := Finset.card_sdiff
  have h3 : (q ∩ p).card = (p ∩ q).card := by rw [Finset.inter_comm]
  have hc1 : (p ∩ q).card ≤ p.card := Finset.card_le_card Finset.inter_subset_left
  have hc2 : (p ∩ q).card ≤ q.card := Finset.card_le_card Finset.inter_subset_right
  rw [symmDiff, Finset.card_union_of_disjoint hdisj, h1, h2, h3]
  omega
lemma mod_two_sub_even (S C : ℕ) (h : 2 * C ≤ S) : (S - 2 * C) % 2 = S % 2 := by omega
lemma beq_mul (A B : ℕ) : ((A * B) % 2 == 1) = ((A % 2 == 1) && (B % 2 == 1)) := by
  rw [Nat.mul_mod]
  have hA : A % 2 = 0 ∨ A % 2 = 1 := Nat.mod_two_eq_zero_or_one A
  have hB : B % 2 = 0 ∨ B % 2 = 1 := Nat.mod_two_eq_zero_or_one B
  rcases hA with h | h <;> rcases hB with k | k <;> simp [h, k]
lemma beq_xor' (A B C : ℕ) (h : 2 * C ≤ A + B) : (((A + B - 2 * C) % 2 == 1)) = ((A % 2 == 1) != (B % 2 == 1)) := by
  rw [mod_two_sub_even (A + B) C h]
  have hA : A % 2 = 0 ∨ A % 2 = 1 := Nat.mod_two_eq_zero_or_one A
  have hB : B % 2 = 0 ∨ B % 2 = 1 := Nat.mod_two_eq_zero_or_one B
  rcases hA with h' | h' <;> rcases hB with k | k <;> simp [h', k, Nat.add_mod]
lemma evalANF_symmDiff (x : ℕ → Bool) (p q : ANF) : evalANF x (symmDiff p q) = (evalANF x p != evalANF x q) := by
  unfold evalANF
  have hf : (symmDiff p q).filter (fun m => monoEval x m)
      = symmDiff (p.filter (fun m => monoEval x m)) (q.filter (fun m => monoEval x m)) := by
    ext m
    simp only [mem_symmDiff, Finset.mem_filter]
    tauto
  rw [hf, card_symmDiff]
  refine beq_xor' _ _ _ ?_
  rw [two_mul]
  exact Nat.add_le_add (Finset.card_le_card Finset.inter_subset_left)
    (Finset.card_le_card Finset.inter_subset_right)
/-! ## 3. ANF 乘法（单项式并 + 奇偶消去） -/
def anfMulFold (l : List (Mono × Mono)) : ANF :=
  l.foldr (fun pr acc => symmDiff acc {pr.1 ∪ pr.2}) ∅
noncomputable def anfMul (p q : ANF) : ANF := anfMulFold (p ×ˢ q).toList
lemma length_filter_toList (s : Finset (Mono × Mono)) (f : Mono × Mono → Bool) : (s.toList.filter f).length = (s.filter (fun a => f a = true)).card := by
  have hcoe : ((s.toList.filter f : List (Mono × Mono)) : Multiset (Mono × Mono))
      = Multiset.filter (fun a => f a = true) s.val := by
    have h1 : ((s.toList.filter f : List (Mono × Mono)) : Multiset (Mono × Mono))
        = Multiset.filter (fun a => f a = true) (s.toList : Multiset (Mono × Mono)) := by
      rw [Multiset.filter_coe]
      exact congrArg (fun g => (s.toList.filter g : Multiset (Mono × Mono)))
        (funext (fun a => (Bool.decide_eq_true).symm))
    rw [h1, Finset.coe_toList]
  have hL : (s.val.filter (fun a => f a = true)).card = (s.toList.filter f).length := by
    rw [← hcoe]; simp
  have hcard : (s.filter (fun a => f a = true)).card
      = (s.val.filter (fun a => f a = true)).card := rfl
  rw [hcard, ← hL]
lemma parity_toggle (n : ℕ) (b : Bool) : (((n % 2 == 1) != b)) = (((n + if b then 1 else 0) % 2 == 1)) := by
  cases b with
  | false => simp
  | true =>
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · rw [Nat.add_mod, h]; decide
      · rw [Nat.add_mod, h]; decide
lemma evalANF_anfMulFold (l : List (Mono × Mono)) (x : ℕ → Bool) : evalANF x (anfMulFold l) = ((l.filter (fun pr => monoEval x (pr.1 ∪ pr.2))).length % 2 == 1) := by
  induction l with
  | nil => simp [anfMulFold]
  | cons pr l ih =>
    have hstep : anfMulFold (pr :: l) = symmDiff (anfMulFold l) {pr.1 ∪ pr.2} := rfl
    rw [hstep, evalANF_symmDiff, evalANF_singleton, ih]
    simp only [List.filter_cons]
    rw [parity_toggle]
    by_cases hb : monoEval x (pr.1 ∪ pr.2) <;> simp [hb]
lemma evalANF_anfMul (x : ℕ → Bool) (p q : ANF) : evalANF x (anfMul p q) = (evalANF x p && evalANF x q) := by
  unfold anfMul
  rw [evalANF_anfMulFold, length_filter_toList (f := fun pr => monoEval x (pr.1 ∪ pr.2))]
  have hprod : ((p ×ˢ q).filter (fun pr => monoEval x (pr.1 ∪ pr.2) = true))
      = (p.filter (fun a => monoEval x a = true)) ×ˢ
          (q.filter (fun b => monoEval x b = true)) := by
    rw [← Finset.filter_product (fun a => monoEval x a = true) (fun b => monoEval x b = true)]
    apply Finset.filter_congr
    intro pr _
    rw [monoEval_union]
    exact Bool.and_eq_true_iff
  rw [hprod]
  have hc : ((p.filter (fun a => monoEval x a = true)) ×ˢ
        (q.filter (fun b => monoEval x b = true))).card
      = (p.filter (fun a => monoEval x a = true)).card
        * (q.filter (fun b => monoEval x b = true)).card := Finset.card_product _ _
  rw [hc, beq_mul]
  unfold evalANF
  rfl
/-! ## 4. 文字 / 合取项 / DNF 的 ANF 与语义桥 -/
def litANF : Lit → ANF
  | .pos i => ({ {i} } : ANF)
  | .neg i => ({∅, {i}} : ANF)
noncomputable def termANF (t : Term) : ANF :=
  t.foldr (fun l acc => anfMul (litANF l) acc) {∅}
noncomputable def dnfANF (d : DNF) : ANF :=
  symmDiff {∅} (d.foldr (fun t acc => anfMul (symmDiff {∅} (termANF t)) acc) {∅})
lemma evalANF_litANF (l : Lit) (x : ℕ → Bool) :
    evalANF x (litANF l) = litEval x l := by
  cases l with
  | pos i =>
      show evalANF x ({ {i} } : ANF) = x i
      rw [evalANF_singleton, monoEval_singleton]
  | neg i =>
      have hset : litANF (Lit.neg i) = symmDiff ({∅} : ANF) ({ {i} } : ANF) := by
        ext m
        simp only [litANF, symmDiff, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_union, Finset.mem_sdiff]
        rcases eq_or_ne m ∅ with h | h
        · simp [h]
        · rcases eq_or_ne m ({i} : Finset ℕ) with h2 | h2 <;> simp [h, h2]
      rw [hset, evalANF_symmDiff, evalANF_singleton, evalANF_singleton, monoEval_empty,
        monoEval_singleton]
      show (true != x i) = litEval x (Lit.neg i)
      rw [show litEval x (Lit.neg i) = !(x i) from rfl]
      cases h : x i <;> rfl
lemma evalANF_termANF (t : Term) (x : ℕ → Bool) :
    evalANF x (termANF t) = termEval x t := by
  induction t with
  | nil => simp [termANF, termEval]
  | cons l ls ih =>
      have hstep : termANF (l :: ls) = anfMul (litANF l) (termANF ls) := rfl
      rw [hstep, evalANF_anfMul, evalANF_litANF, ih]
      simp [termEval]
lemma evalANF_termFold (l : List Term) (x : ℕ → Bool) :
    evalANF x (l.foldr (fun t acc => anfMul (symmDiff {∅} (termANF t)) acc) {∅})
      = l.all (fun t => evalANF x (symmDiff {∅} (termANF t))) := by
  induction l with
  | nil => simp
  | cons t ts ih =>
      have hstep : (t :: ts).foldr (fun t acc => anfMul (symmDiff {∅} (termANF t)) acc) {∅} = anfMul (symmDiff {∅} (termANF t)) (ts.foldr (fun t acc => anfMul (symmDiff {∅} (termANF t)) acc) {∅}) := rfl
      rw [hstep, evalANF_anfMul, ih]
      simp [List.all_cons]
lemma true_bne (b : Bool) : (true != b) = !b := by cases b <;> rfl
lemma not_all_not {α : Type} (l : List α) (g : α → Bool) :
    (!(l.all (fun a => !(g a)))) = l.any g := by
  induction l with
  | nil => rfl
  | cons a t ih => cases h : g a <;> simp [h, ih]
theorem dnf_anf_spec (d : DNF) (x : ℕ → Bool) :
    evalANF x (dnfANF d) = dnfEval x d := by
  unfold dnfANF dnfEval
  rw [evalANF_symmDiff, evalANF_singleton, monoEval_empty, evalANF_termFold, true_bne]
  have hcongr : d.all (fun t => evalANF x (symmDiff ({∅} : ANF) (termANF t)))
      = d.all (fun t => !(termEval x t)) := by
    induction d with
    | nil => rfl
    | cons a t ih =>
        have ha : evalANF x (symmDiff ({∅} : ANF) (termANF a)) = !(termEval x a) := by
          rw [evalANF_symmDiff, evalANF_singleton, monoEval_empty, true_bne,
            evalANF_termANF]
        rw [List.all_cons, List.all_cons, ha, ih]
  rw [hcongr, not_all_not]
/-! ## 5. `or_anf`：`a OR b = a ⊕ b ⊕ (a ∧ b)` -/
noncomputable def orANF (a b : ANF) : ANF := symmDiff (symmDiff a b) (anfMul a b)
lemma bool_or_via_xor (a b : Bool) : ((a != b) != (a && b)) = (a || b) := by
  cases a <;> cases b <;> rfl
theorem or_anf (x : ℕ → Bool) (a b : ANF) : evalANF x (orANF a b) = (evalANF x a || evalANF x b) := by
  unfold orANF
  rw [evalANF_symmDiff, evalANF_symmDiff, evalANF_anfMul]
  exact bool_or_via_xor _ _
/-! ## 6. 次数上界（修正卡里的假命题） -/
def AllCardsLE (n : ℕ) (a : ANF) : Prop := ∀ m ∈ a, m.card ≤ n
lemma AllCardsLE_single {n : ℕ} {m : Mono} (h : m.card ≤ n) :
    AllCardsLE n ({m} : ANF) := by
  intro m' hm'
  rw [Finset.mem_singleton] at hm'
  subst hm'
  exact h
lemma AllCardsLE_one (n : ℕ) : AllCardsLE n ({∅} : ANF) :=
  AllCardsLE_single (Nat.zero_le n)
lemma AllCardsLE_symmDiff {n : ℕ} {p q : ANF} (hp : AllCardsLE n p) (hq : AllCardsLE n q) :
    AllCardsLE n (symmDiff p q) := by
  intro m hm
  rcases (mem_symmDiff m p q).1 hm with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hp m h1
  · exact hq m h1
lemma mem_anfMulFold {l : List (Mono × Mono)} {m : Mono} (h : m ∈ anfMulFold l) : ∃ pr ∈ l, pr.1 ∪ pr.2 = m := by
  induction l with
  | nil => simp [anfMulFold] at h
  | cons pr l ih =>
      have hstep : anfMulFold (pr :: l) = symmDiff (anfMulFold l) {pr.1 ∪ pr.2} := rfl
      rw [hstep] at h
      rcases (mem_symmDiff m (anfMulFold l) {pr.1 ∪ pr.2}).1 h with ⟨h1, _⟩ | ⟨h1, _⟩
      · rcases ih h1 with ⟨pr', hpr', hun⟩
        exact ⟨pr', List.mem_cons_of_mem pr hpr', hun⟩
      · rw [Finset.mem_singleton] at h1
        exact ⟨pr, by simp, h1.symm⟩
lemma mem_anfMul {p q : ANF} {m : Mono} (h : m ∈ anfMul p q) : ∃ a ∈ p, ∃ b ∈ q, a ∪ b = m := by
  unfold anfMul at h
  rcases mem_anfMulFold h with ⟨pr, hpr, hun⟩
  rw [Finset.mem_toList] at hpr
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hpr
  exact ⟨pr.1, h1, pr.2, h2, hun⟩
lemma AllCardsLE_anfMul {A B : ℕ} {p q : ANF} (hp : AllCardsLE A p) (hq : AllCardsLE B q) : AllCardsLE (A + B) (anfMul p q) := by
  intro m hm
  rcases mem_anfMul hm with ⟨a, ha, b, hb, rfl⟩
  calc (a ∪ b).card ≤ a.card + b.card := Finset.card_union_le a b
    _ ≤ A + B := Nat.add_le_add (hp a ha) (hq b hb)
lemma AllCardsLE_litANF (l : Lit) : AllCardsLE 1 (litANF l) := by
  cases l with
  | pos i =>
      show AllCardsLE 1 ({ {i} } : ANF)
      apply AllCardsLE_single
      simp
  | neg i =>
      show AllCardsLE 1 ({∅, ({i} : Finset ℕ)} : ANF)
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp
lemma AllCardsLE_termANF (t : Term) : AllCardsLE t.length (termANF t) := by
  induction t with
  | nil =>
      show AllCardsLE 0 ({∅} : ANF)
      exact AllCardsLE_single (by simp : (∅ : Finset ℕ).card ≤ 0)
  | cons l ls ih =>
      have hstep : termANF (l :: ls) = anfMul (litANF l) (termANF ls) := rfl
      rw [hstep]
      have h := AllCardsLE_anfMul (AllCardsLE_litANF l) ih
      have hlen : (1 + ls.length) = (l :: ls).length := by
        simp [List.length_cons, Nat.add_comm]
      rw [← hlen]
      exact h
lemma AllCardsLE_termFold (l : List Term) : AllCardsLE (l.map List.length).sum (l.foldr (fun t acc => anfMul (symmDiff ({∅} : ANF) (termANF t)) acc) ({∅} : ANF)) := by
  induction l with
  | nil => exact AllCardsLE_one 0
  | cons t ts ih =>
      have hstep : (t :: ts).foldr (fun t acc => anfMul (symmDiff ({∅} : ANF) (termANF t)) acc) ({∅} : ANF) = anfMul (symmDiff ({∅} : ANF) (termANF t)) (ts.foldr (fun t acc => anfMul (symmDiff ({∅} : ANF) (termANF t)) acc) ({∅} : ANF)) := rfl
      rw [hstep]
      have ht : AllCardsLE t.length (symmDiff ({∅} : ANF) (termANF t)) :=
        AllCardsLE_symmDiff (AllCardsLE_one _) (AllCardsLE_termANF t)
      have h := AllCardsLE_anfMul ht ih
      have hsum : t.length + (ts.map List.length).sum = ((t :: ts).map List.length).sum := by
        simp [List.map_cons, List.sum_cons]
      rw [← hsum]
      exact h
theorem dnfANF_card_le (d : DNF) : AllCardsLE (Dnf.size d) (dnfANF d) := by
  unfold dnfANF Dnf.size
  exact AllCardsLE_symmDiff (AllCardsLE_one _) (AllCardsLE_termFold d)
def maxDeg (a : ANF) : ℕ := a.sup (fun m : Mono => m.card)
/-- **主定理（修正版）**：ANF 化简后次数 ≤ 字面量总数。
    `≤ maxTermWidth` **仍是假的**（`x∨y`：次数 2，maxWidth 1）。 -/
theorem dnfANF_degree_le (d : DNF) : maxDeg (dnfANF d) ≤ Dnf.size d := by
  apply Finset.sup_le
  intro m hm
  exact dnfANF_card_le d m hm
/-! ## 7. 可执行镜像（`#eval`；`Finset.toList` 不可算，故给同函数的可算实现） -/
def anfMulC (p q : ANF) : ANF :=
  ((p ∪ q).biUnion id).powerset.filter
    (fun m => ((p ×ˢ q).filter (fun pr => pr.1 ∪ pr.2 = m)).card % 2 = 1)
def litANFC : Lit → ANF
  | .pos i => ({ {i} } : ANF)
  | .neg i => ({∅, {i}} : ANF)
def termANFC (t : Term) : ANF := t.foldr (fun l acc => anfMulC (litANFC l) acc) {∅}
def dnfANFC (d : DNF) : ANF :=
  symmDiff {∅} (d.foldr (fun t acc => anfMulC (symmDiff {∅} (termANFC t)) acc) {∅})
def dnfXY : DNF := [[Lit.pos 0], [Lit.pos 1]]
def dnfXYZ : DNF := [[Lit.pos 0], [Lit.pos 1], [Lit.pos 2]]
def dnfXyZ : DNF := [[Lit.pos 0, Lit.pos 1], [Lit.neg 0, Lit.pos 2]]
-- `x ∨ y`：ANF = x + y + xy（3 项，最高次数 2 > maxTermWidth = 1）
#eval (dnfANFC dnfXY).card
#eval maxDeg (dnfANFC dnfXY)
-- `x ∨ y ∨ z`：ANF 7 项，最高次数 3
#eval (dnfANFC dnfXYZ).card
#eval maxDeg (dnfANFC dnfXYZ)
-- `(x∧y) ∨ (¬x∧z)`：ANF = z + xz + xy（3 项，最高次数 2）
#eval (dnfANFC dnfXyZ).card
#eval maxDeg (dnfANFC dnfXyZ)
end PvsNP.AnfReduce
