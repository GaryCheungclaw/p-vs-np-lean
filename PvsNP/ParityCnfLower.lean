/-
  PvsNP/ParityCnfLower.lean — PARITY 的 CNF **子句数**下界（一般 n；`ParityDnfLower` 的对偶）

  ## 这块在 PARITY 下界里补什么

  `ParityDnfLower` 证的是 DNF（OR of ANDs）的项数下界 `2^(n-1)`。这里证对偶的一半：
  **CNF（AND of ORs）的子句数下界**，语法用仓库现成的 `ProofAnalysis`
  （`Lit = ℕ × Bool`、`Clause = List Lit`、`CNF = List Clause`），求值口径与
  `ProofAnalysis.ClauseSat` 一致（`σ l.1 = l.2`），只是写成 Bool 函数。

  ## 主结论

    * `parity_clause_lower`：若 CNF `φ` 在 `{0,1}^n` 上逐点等于 PARITY（`n ≥ 1`），
      则 **子句数** `φ.length ≥ 2^(n-1)`；
    * `parity_size_lower`：于是**字面量总数** `cnfSize φ ≥ 2^(n-1)`；
    * `parityCNF`：显式构造，恰有 `2^(n-1)` 条子句且仍算 PARITY ⇒ 上界也紧
      （`parity_cnf_sharp`）。

  ## 证明路线（题面的立方体论证，逐项落到引理）

  1. `falsifies_flip`：一条子句若**没提**变量 `i`，则「被它证伪」的集合闭于翻转第 `i` 位
     —— 即该子句的证伪集是整个维数 ≥ 1 的**子立方体**（`falsifies_flip_and_parity`）；
  2. `parityN_flip`：parity 在翻转一位后取反 ⇒ 任何维数 ≥ 1 的子立方体上 parity 真假各半；
  3. `clause_mentions_all`：所以若一条子句被**所有偶点**证伪（这是在算 PARITY 的 CNF 里
     能出现证伪的事实），那条「维数 ≥ 1 ⇒ 两侧奇偶都有」的立方体里必有两个同被证伪、
     奇偶相反的点，但 CNF 在奇点上应为真 —— 矛盾。故子句必须**固定全部 n 个变元**
     （维数 0），只排除 1 个赋值（`clause_false_unique`）；
  4. parity 的偶点恰有 `2^(n-1)` 个（`card_evenSet`，由 `ParityDnfLower.card_oddSet` 对偶）；
     每个偶点必被某条子句证伪 ⇒ 偶点 ↪ 子句（单射）⇒ `2^(n-1) ≤ φ.length`
     （`parity_clause_lower`）。

  零 `sorry` / 零 `admit` / 零新增 `axiom` / 不用 `native_decide`。
-/
import Mathlib
import PvsNP.ProofAnalysis
import PvsNP.ParityDnfLower

set_option linter.unusedSectionVars false

namespace PvsNP.ParityCnfLower

open PvsNP.ProofAnalysis (Lit Clause CNF)
open PvsNP.ParityDnfLower
  (extend extend_lt extend_ge oddSet evenSet mem_oddSet mem_evenSet
   card_oddSet card_oddSet_eq_evenSet)
open PvsNP.CircuitDnfBridge (parityN parityN_flip flipAt)

/-! ## §1 现成 CNF 语法上的 Bool 求值 -/

/-- 文字在赋值下为真：`σ v = b`。与 `ProofAnalysis.ClauseSat` 同口径。 -/
def litEval (σ : ℕ → Bool) (l : Lit) : Bool := σ l.1 == l.2

/-- 子句求值：任一文字为真。空子句恒假。 -/
def clauseEval (σ : ℕ → Bool) (c : Clause) : Bool := c.any (litEval σ)

/-- CNF 求值：所有子句为真。 -/
def cnfEval (σ : ℕ → Bool) (φ : CNF) : Bool := φ.all (clauseEval σ)

/-- CNF 的字面量总数（`ParityDnfLower.size` 的对偶口径）。 -/
def cnfSize (φ : CNF) : ℕ := (φ.map List.length).sum

/-- 子句里出现的变量。 -/
def clauseVars (c : Clause) : Finset ℕ := (c.map Prod.fst).toFinset

/-! ## §2 子句求值的两个小工具（对 `List.any` 的通用引理，`Mathlib` 只有 `= true` 版） -/

theorem any_eq_false_imp {α : Type*} {p : α → Bool} {l : List α}
    (h : l.any p = false) {a : α} (ha : a ∈ l) : p a = false := by
  by_contra hh
  have hp : p a = true := by cases hpa : p a <;> simp_all
  have h' : l.any p = true := List.any_eq_true.mpr ⟨a, ha, hp⟩
  rw [h] at h'
  exact Bool.noConfusion h'

theorem any_eq_false_of {α : Type*} {p : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = false) → l.any p = false
  | [], _ => rfl
  | a :: t, h => by
      rw [List.any_cons, h a (by simp), any_eq_false_of (fun b hb => h b (by simp [hb]))]
      rfl

theorem all_eq_false_imp {α : Type*} {p : α → Bool} {l : List α}
    (h : l.all p = false) : ∃ a ∈ l, p a = false := by
  by_contra hc
  push Not at hc
  have hp : ∀ a ∈ l, p a = true := by
    intro a ha
    by_contra hh
    exact hc a ha (by cases hpa : p a <;> simp_all)
  rw [List.all_eq_true.mpr hp] at h
  exact Bool.noConfusion h

/-! ## §3 翻转不出现的变量：子句的证伪集就是子立方体（维数 ≥ 1 的半真半假） -/

theorem litEval_flip_of_ne {σ : ℕ → Bool} {i : ℕ} {l : Lit} (h : l.1 ≠ i) :
    litEval (flipAt σ i) l = litEval σ l := by
  simp [litEval, flipAt, h]

/-- **子句漏掉的变量翻掉不改变求值**：`clauseEval` 只读子句提到的变量。 -/
theorem clauseEval_flip {c : Clause} {σ : ℕ → Bool} {i : ℕ}
    (h : ∀ l ∈ c, l.1 ≠ i) : clauseEval (flipAt σ i) c = clauseEval σ c := by
  induction c with
  | nil => rfl
  | cons l t ih =>
      show (litEval (flipAt σ i) l || clauseEval (flipAt σ i) t)
          = (litEval σ l || clauseEval σ t)
      rw [litEval_flip_of_ne (h l (by simp)),
        ih (fun l' hl' => h l' (by simp [hl']))]

/-- 立方体点的「翻转第 `i` 位」就是 `Function.update`；与 `extend` 相容。 -/
theorem extend_update {n : ℕ} (a : Fin n → Bool) (i : Fin n) :
    extend n (Function.update a i (!(a i))) = flipAt (extend n a) i.1 := by
  funext k
  by_cases hk : k < n
  · by_cases hki : k = i.1
    · have hfin : (⟨k, hk⟩ : Fin n) = i := Fin.ext hki
      rw [extend_lt _ hk, flipAt, if_pos hki, extend_lt a hk, hfin, Function.update_self]
    · have hne : (⟨k, hk⟩ : Fin n) ≠ i := fun h => hki (congrArg Fin.val h)
      rw [extend_lt _ hk, flipAt, if_neg hki, Function.update_of_ne hne, extend_lt a hk]
  · have hki : k ≠ i.1 := fun h => hk (h ▸ i.2)
    rw [extend_ge _ hk, flipAt, if_neg hki, extend_ge a hk]

/-- **子立方体闭包**：子句没提变量 `i` ⇒ 翻转第 `i` 位仍被它证伪。 -/
theorem falsifies_flip {n : ℕ} {c : Clause} {x : Fin n → Bool} {i : Fin n}
    (hi : ∀ b : Bool, (i.1, b) ∉ c) (hx : clauseEval (extend n x) c = false) :
    clauseEval (extend n (Function.update x i (!(x i)))) c = false := by
  rw [extend_update, clauseEval_flip]
  · exact hx
  · intro l hl hli
    obtain ⟨v, b⟩ := l
    refine hi b ?_
    rw [← hli]
    exact hl

/-- **维数 ≥ 1 的子立方体上 parity 真假各半**：翻转一位同时翻转证伪状态与奇偶性。 -/
theorem falsifies_flip_and_parity {n : ℕ} {c : Clause} {x : Fin n → Bool} {i : Fin n}
    (hi : ∀ b : Bool, (i.1, b) ∉ c) (hx : clauseEval (extend n x) c = false) :
    clauseEval (extend n (Function.update x i (!(x i)))) c = false ∧
      parityN n (extend n (Function.update x i (!(x i)))) = !(parityN n (extend n x)) :=
  ⟨falsifies_flip hi hx, by rw [extend_update, parityN_flip i.2]⟩

/-! ## §4 CNF 整体求值的两条基本事实 -/

theorem cnfEval_false_of_mem {φ : CNF} {c : Clause} (hc : c ∈ φ) {σ : ℕ → Bool}
    (h : clauseEval σ c = false) : cnfEval σ φ = false := by
  have h1 : cnfEval σ φ ≠ true := by
    intro ht
    have := List.all_eq_true.mp ht c hc
    rw [h] at this
    exact Bool.noConfusion this
  cases hv : cnfEval σ φ
  · rfl
  · exact absurd hv h1

/-- **维数 0**：固定全部 n 个变元的子句，至多证伪一个立方体点。 -/
theorem clause_false_unique {n : ℕ} {c : Clause} {x y : Fin n → Bool}
    (hm : ∀ i : Fin n, ∃ b : Bool, (i.1, b) ∈ c)
    (hx : clauseEval (extend n x) c = false)
    (hy : clauseEval (extend n y) c = false) : x = y := by
  funext i
  obtain ⟨b, hb⟩ := hm i
  have hx1 : (x i == b) = false := by
    have := any_eq_false_imp hx hb
    simpa [litEval] using this
  have hy1 : (y i == b) = false := by
    have := any_eq_false_imp hy hb
    simpa [litEval] using this
  have e1 : x i = !b := by cases hxi : x i <;> cases hb' : b <;> simp_all
  have e2 : y i = !b := by cases hyi : y i <;> cases hb' : b <;> simp_all
  rw [e1, e2]

/-! ## §5 主引理：算 PARITY 的 CNF 里，任何被证伪的子句必须固定全部变元 -/

theorem clause_mentions_all {n : ℕ} (_hn : 0 < n) {φ : CNF}
    (hpar : ∀ x : Fin n → Bool, cnfEval (extend n x) φ = parityN n (extend n x))
    {c : Clause} (hc : c ∈ φ) {x : Fin n → Bool}
    (hx : clauseEval (extend n x) c = false) :
    ∀ i : Fin n, ∃ b : Bool, (i.1, b) ∈ c := by
  intro i
  by_contra hcon
  push Not at hcon
  have hx' := falsifies_flip (n := n) (c := c) (x := x) (i := i) hcon hx
  have e0 : cnfEval (extend n x) φ = false := cnfEval_false_of_mem hc hx
  have e1 : cnfEval (extend n (Function.update x i (!(x i)))) φ = false :=
    cnfEval_false_of_mem hc hx'
  have p0 : parityN n (extend n x) = false := by rw [← hpar x, e0]
  have p1 : parityN n (extend n (Function.update x i (!(x i)))) = false := by
    rw [← hpar (Function.update x i (!(x i))), e1]
  rw [extend_update, parityN_flip i.2, p0] at p1
  exact Bool.noConfusion p1

/-- 算 PARITY 的 CNF，任何一条子句都非空（否则恒假 ≠ PARITY）。 -/
theorem clause_nonempty {n : ℕ} (hn : 0 < n) {φ : CNF}
    (hpar : ∀ x : Fin n → Bool, cnfEval (extend n x) φ = parityN n (extend n x))
    {c : Clause} (hc : c ∈ φ) : c ≠ [] := by
  intro hnil
  subst hnil
  have hx : clauseEval (extend n (fun _ => false)) ([] : Clause) = false := rfl
  have hb := clause_mentions_all hn hpar hc hx ⟨0, hn⟩
  obtain ⟨b, hb'⟩ := hb
  simp at hb'

/-! ## §6 偶点计数：`2^(n-1)` -/

/-- parity 的偶输入恰有 `2^(n-1)` 个（`card_oddSet` 的对偶）。 -/
theorem card_evenSet {n : ℕ} (hn : 0 < n) : (evenSet n).card = 2 ^ (n - 1) := by
  rw [← card_oddSet_eq_evenSet hn]
  exact card_oddSet hn

/-! ## §7 偶点 ↪ 子句：子句数下界 `2^(n-1)` -/

/-- 给每个偶点选一条证伪它的子句。 -/
noncomputable def pick (n : ℕ) (φ : CNF) (x : Fin n → Bool) : Clause :=
  if h : ∃ c ∈ φ, clauseEval (extend n x) c = false then Classical.choose h else []

theorem pick_mem {n : ℕ} {φ : CNF}
    (hpar : ∀ x : Fin n → Bool, cnfEval (extend n x) φ = parityN n (extend n x))
    {x : Fin n → Bool} (hx : x ∈ evenSet n) : pick n φ x ∈ φ := by
  have hfalse : cnfEval (extend n x) φ = false := by
    rw [hpar x, mem_evenSet.mp hx]
  have hex : ∃ c ∈ φ, clauseEval (extend n x) c = false := all_eq_false_imp hfalse
  unfold pick
  rw [dif_pos hex]
  exact (Classical.choose_spec hex).1

theorem pick_falsifies {n : ℕ} {φ : CNF}
    (hpar : ∀ x : Fin n → Bool, cnfEval (extend n x) φ = parityN n (extend n x))
    {x : Fin n → Bool} (hx : x ∈ evenSet n) :
    clauseEval (extend n x) (pick n φ x) = false := by
  have hfalse : cnfEval (extend n x) φ = false := by
    rw [hpar x, mem_evenSet.mp hx]
  have hex : ∃ c ∈ φ, clauseEval (extend n x) c = false := all_eq_false_imp hfalse
  unfold pick
  rw [dif_pos hex]
  exact (Classical.choose_spec hex).2

/-- 不同的偶点被选到不同的子句（固定全部变元的子句只证伪一个点）。 -/
theorem pick_injOn {n : ℕ} (hn : 0 < n) {φ : CNF}
    (hpar : ∀ x : Fin n → Bool, cnfEval (extend n x) φ = parityN n (extend n x)) :
    Set.InjOn (pick n φ) ↑(evenSet n) := by
  intro x hx y hy hxy
  have hfx := pick_falsifies hpar hx
  have hfy := pick_falsifies hpar hy
  have hfy' : clauseEval (extend n y) (pick n φ x) = false := by rw [hxy]; exact hfy
  have hmem : pick n φ x ∈ φ := pick_mem hpar hx
  exact clause_false_unique (clause_mentions_all hn hpar hmem hfx) hfx hfy'

/-- **主定理（子句数）**：算 PARITY 的 CNF，子句数 `≥ 2^(n-1)`。 -/
theorem parity_clause_lower {n : ℕ} (hn : 0 < n) {φ : CNF}
    (hpar : ∀ x : Fin n → Bool, cnfEval (extend n x) φ = parityN n (extend n x)) :
    2 ^ (n - 1) ≤ φ.length := by
  classical
  have himg : ((evenSet n).image (pick n φ)).card = (evenSet n).card :=
    Finset.card_image_of_injOn (pick_injOn hn hpar)
  have hsub : (evenSet n).image (pick n φ) ⊆ φ.toFinset := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact List.mem_toFinset.mpr (pick_mem hpar hx)
  have hle1 : (evenSet n).card ≤ φ.toFinset.card := by
    rw [← himg]
    exact Finset.card_le_card hsub
  have hle2 : φ.toFinset.card ≤ φ.length := List.toFinset_card_le φ
  calc 2 ^ (n - 1) = (evenSet n).card := (card_evenSet hn).symm
    _ ≤ φ.toFinset.card := hle1
    _ ≤ φ.length := hle2

/-- **主定理（字面量总数）**：`cnfSize φ ≥ 2^(n-1)`（子句非空 ⇒ 子句数 ≤ 字面量数）。 -/
theorem parity_size_lower {n : ℕ} (hn : 0 < n) {φ : CNF}
    (hpar : ∀ x : Fin n → Bool, cnfEval (extend n x) φ = parityN n (extend n x)) :
    2 ^ (n - 1) ≤ cnfSize φ := by
  refine le_trans (parity_clause_lower hn hpar) ?_
  have h1 : φ.length = (φ.map List.length).length := by simp
  have h2 : (φ.map List.length).length ≤ (φ.map List.length).sum := by
    apply List.length_le_sum_of_one_le
    intro k hk
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
    exact List.length_pos_of_ne_nil (clause_nonempty hn hpar hc)
  rw [cnfSize, h1]
  exact h2

/-! ## §8 上界构造：`parityCNF n` 恰有 `2^(n-1)` 条子句且算 PARITY（紧） -/

/-- 偶点 `a` 对应的极大子句：逐位取反，唯一证伪 `a`。 -/
def clauseOf (n : ℕ) (a : Fin n → Bool) : Clause :=
  (List.finRange n).map (fun i => (i.1, !(a i)))

/-- 由全部偶点各造一条极大子句：`2^(n-1)` 条子句的 CNF。 -/
noncomputable def parityCNF (n : ℕ) : CNF :=
  (evenSet n).toList.map (clauseOf n)

theorem clauseOf_length (n : ℕ) (a : Fin n → Bool) : (clauseOf n a).length = n := by
  simp [clauseOf]

theorem bool_eq_not_of_ne {p q : Bool} (h : p ≠ q) : p = !q := by
  cases p <;> cases q <;> simp_all

/-- 极大子句在 `a` 上为假（每位的文字都与 `a` 相反）。 -/
theorem clauseOf_eval_self (n : ℕ) (a : Fin n → Bool) :
    clauseEval (extend n a) (clauseOf n a) = false := by
  apply any_eq_false_of
  intro l hl
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
  have hfi : extend n a i.1 = a i := by simp [extend, i.2]
  simp only [litEval]
  rw [hfi]
  cases a i <;> rfl

/-- 极大子句在 `x ≠ a` 时为真。 -/
theorem clauseOf_eval_true {n : ℕ} {a x : Fin n → Bool} (hne : x ≠ a) :
    clauseEval (extend n x) (clauseOf n a) = true := by
  have hex : ∃ i : Fin n, x i ≠ a i := by
    by_contra hc
    push_neg at hc
    exact hne (funext hc)
  obtain ⟨i, hi⟩ := hex
  have hmem : (i.1, !(a i)) ∈ clauseOf n a :=
    List.mem_map.mpr ⟨i, List.mem_finRange (x := i), rfl⟩
  have hxi : x i = !(a i) := bool_eq_not_of_ne hi
  have hlt : i.1 < n := i.2
  have htrue : litEval (extend n x) (i.1, !(a i)) = true := by
    simp [litEval, hxi, extend, hlt]
  exact List.any_eq_true.mpr ⟨_, hmem, htrue⟩

/-- `parityCNF n` 在 `{0,1}^n` 上逐点等于 PARITY。 -/
theorem parityCNF_computes {n : ℕ} (_hn : 0 < n) (x : Fin n → Bool) :
    cnfEval (extend n x) (parityCNF n) = parityN n (extend n x) := by
  rw [Bool.eq_iff_iff, cnfEval]
  constructor
  · intro hall
    by_contra hp
    have hpf : parityN n (extend n x) = false := by
      cases hv : parityN n (extend n x) <;> simp_all
    have hxmem : x ∈ evenSet n := mem_evenSet.mpr hpf
    have hcl : clauseOf n x ∈ parityCNF n :=
      List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hxmem, rfl⟩
    have hfalse := List.all_eq_true.mp hall _ hcl
    rw [clauseOf_eval_self] at hfalse
    exact Bool.noConfusion hfalse
  · intro hp
    rw [List.all_eq_true]
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    have haeven : parityN n (extend n a) = false :=
      mem_evenSet.mp (Finset.mem_toList.mp ha)
    have hne : x ≠ a := by
      intro hxa
      rw [hxa] at hp
      rw [hp] at haeven
      exact Bool.noConfusion haeven
    exact clauseOf_eval_true hne

theorem parityCNF_length {n : ℕ} (hn : 0 < n) :
    (parityCNF n).length = 2 ^ (n - 1) := by
  rw [parityCNF, List.length_map, Finset.length_toList, card_evenSet hn]

theorem sum_map_const {α : Type*} (k : ℕ) :
    ∀ l : List α, (l.map (fun _ => k)).sum = k * l.length
  | [] => by simp
  | a :: t => by
      rw [List.map_cons, List.sum_cons, sum_map_const k t, List.length_cons, Nat.mul_succ]
      omega

theorem parityCNF_size {n : ℕ} (hn : 0 < n) :
    cnfSize (parityCNF n) = n * 2 ^ (n - 1) := by
  have hone : (List.map (List.length ∘ clauseOf n) (evenSet n).toList)
      = List.map (fun _ => n) (evenSet n).toList := by
    apply List.map_congr_left
    intro a _
    simp [clauseOf_length]
  simp only [cnfSize, parityCNF, List.map_map]
  rw [hone, sum_map_const, Finset.length_toList, card_evenSet hn]

/-- **上界也紧**：`parityCNF n` 正好用 `2^(n-1)` 条子句算 PARITY。 -/
theorem parityCNF_tight {n : ℕ} (hn : 0 < n) :
    (∀ x : Fin n → Bool, cnfEval (extend n x) (parityCNF n) = parityN n (extend n x)) ∧
      (parityCNF n).length = 2 ^ (n - 1) :=
  ⟨parityCNF_computes hn, parityCNF_length hn⟩

/-- **紧性总结**：子句数的真最小值恰为 `2^(n-1)`（下界 + 构造）。 -/
theorem parity_cnf_sharp {n : ℕ} (hn : 0 < n) :
    (∃ φ : CNF, (∀ x : Fin n → Bool, cnfEval (extend n x) φ = parityN n (extend n x)) ∧
        φ.length = 2 ^ (n - 1))
      ∧ ∀ φ : CNF,
          (∀ x : Fin n → Bool, cnfEval (extend n x) φ = parityN n (extend n x)) →
          2 ^ (n - 1) ≤ φ.length :=
  ⟨⟨parityCNF n, parityCNF_computes hn, parityCNF_length hn⟩,
   fun _ hpar => parity_clause_lower hn hpar⟩

/-! ## §9 小实例 n = 1/2/3：定理读数（1/2/4）+ 可计算版 `#eval` -/

-- 定理读数：直接由 `parityCNF_length` 得数，不做任何项求值
example : (parityCNF 1).length = 1 := by rw [parityCNF_length (by norm_num)]; norm_num
example : (parityCNF 2).length = 2 := by rw [parityCNF_length (by norm_num)]; norm_num
example : (parityCNF 3).length = 4 := by rw [parityCNF_length (by norm_num)]; norm_num

example : cnfSize (parityCNF 2) = 4 := by rw [parityCNF_size (by norm_num)]; norm_num
example : cnfSize (parityCNF 3) = 12 := by rw [parityCNF_size (by norm_num)]; norm_num

-- 主定理在这些 n 上的读数（下界 = 构造值 ⇒ 等号）
example : 2 ^ (1 - 1) ≤ (parityCNF 1).length := by rw [parityCNF_length (by norm_num)]
example : 2 ^ (2 - 1) ≤ (parityCNF 2).length := by rw [parityCNF_length (by norm_num)]
example : 2 ^ (3 - 1) ≤ (parityCNF 3).length := by rw [parityCNF_length (by norm_num)]

/-- 可计算枚举 `{0,1}^n`（只为 `#eval` 读数；一般定理走 `evenSet`）。 -/
def allPoints : (n : ℕ) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (allPoints n).flatMap (fun a => [Fin.cons true a, Fin.cons false a])

/-- 与 `parityCNF` 同形的可计算构造（用于 `#eval` 直接打印读数）。 -/
def parityCNFe (n : ℕ) : CNF :=
  ((allPoints n).filter (fun a => parityN n (extend n a) == false)).map (clauseOf n)

#eval (parityCNFe 1).length        -- 1
#eval (parityCNFe 2).length        -- 2
#eval (parityCNFe 3).length        -- 4
#eval cnfSize (parityCNFe 3)       -- 12 = 4 子句 × 3 字面量

end PvsNP.ParityCnfLower
