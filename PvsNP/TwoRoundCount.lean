import PvsNP.ShrinkDepth2
/-!
  PvsNP/TwoRound.lean —— AC⁰ 发动机 R7：把 R4（`ShrinkDepth2.exists_good_restriction`）
  的一层收缩**迭代一次**。复用 R4 的 `Assign / Term / termVars / openInd / openAll /
  termTrue / undetInd`（直接 import，不复制定义）。

  * §1 信息序 `Extends` / 合并 `combine`，`undetInd_mono`：加信息不新增未定项。
  * §2 `saturates`：未定项 ≤ 1 ⇒ 再限制一轮即全定（未定数 = 0）。注意 R6 已机检否定
    「残余 = [] ⇒ some true」，所以结论是「全被定掉」而**不是**「被满足」。
  * §3 `two_round_exists`：第二轮只在第一轮未赋值的坐标上取值（候选集 `cand`）。
    给定 φ（R4 输出）与残余 profile 条件 `2 * residW d φ < A₂ * 4^(n-c₁)`，
    存在 ψ：残余变量 `n' = n - c₁` 中再赋值 ≥ `n'/4`，未定项 < A₂。
  * §4 诚实条款（`k2_no_contract` / `k3_contract`）：逐项宽度记账下**没有一般乘性收缩**
    ——残余宽度 `d'_t = d_t - a_t` 让界里多出 `(4/3)^{a_t}`；只有「宽度恒 = k 且
    k ≥ 3」时因子 `2·3^k/4^k < 1`（k = 2 时 18 > 16 反向）。两轮 ≠ 深度任意 d。
  零 sorry / admit / 新 axiom。
-/
namespace PvsNP.TwoRound
open Finset
open PvsNP.ShrinkDepth2
variable {n m : ℕ}

/-! ## §1 信息序与单调性 -/
def Extends (ψ φ : Assign n) : Prop := ∀ i, (φ i).1 = true → ψ i = φ i
def combine (φ ψ : Assign n) : Assign n := fun i => if (φ i).1 then φ i else ψ i
lemma combine_extends (φ ψ : Assign n) : Extends (combine φ ψ) φ := by
  intro i h; simp [combine, h]
lemma bool_false_of_ne_true {b : Bool} (h : ¬ b = true) : b = false := by cases b <;> simp_all
lemma litOpen_mono {a a' : Bool × Bool} (h : a.1 = true → a' = a) (l : Lit n) :
    litOpen a' l = true → litOpen a l = true := by
  intro h'
  by_cases ha : a.1 = true
  · rwa [h ha] at h'
  · simp [litOpen, bool_false_of_ne_true ha]
lemma prod_map_le_prod_map {α : Type*} (l : List α) {f g : α → ℕ}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
lemma openInd_mono (t : Term n) (i : Fin n) {a a' : Bool × Bool}
    (h : a.1 = true → a' = a) : openInd t i a' ≤ openInd t i a := by
  unfold openInd
  apply prod_map_le_prod_map
  intro l _
  cases hl : litOpen a' l with
  | false => simp [hl]
  | true => have hl' := litOpen_mono h l hl; simp [hl, hl']
lemma openInd_le_one (t : Term n) (i : Fin n) (a : Bool × Bool) : openInd t i a ≤ 1 := by
  unfold openInd
  exact list_prod_le_one _ (fun x hx => by
    obtain ⟨l, _, rfl⟩ := List.mem_map.1 hx
    split_ifs <;> simp)
lemma openAll_mono (t : Term n) {φ ψ : Assign n} (h : Extends ψ φ) :
    openAll t ψ ≤ openAll t φ := by
  unfold openAll
  exact Finset.prod_le_prod (fun i _ => openInd_mono t i (h i))
lemma termTrue_mono (t : Term n) {φ ψ : Assign n} (h : Extends ψ φ) :
    termTrue t φ = true → termTrue t ψ = true := by
  intro ht
  unfold termTrue at ht ⊢
  rw [List.all_eq_true] at ht ⊢
  intro l hl
  have hh := ht l hl
  simp only [Bool.and_eq_true] at hh
  obtain ⟨h1, h2⟩ := hh
  rw [h l.var h1]
  simp only [Bool.and_eq_true]
  exact ⟨h1, h2⟩
/-- **加信息不新增未定项**。 -/
lemma undetInd_mono (t : Term n) {φ ψ : Assign n} (h : Extends ψ φ) :
    undetInd t ψ ≤ undetInd t φ := by
  by_cases hψ : (∀ i, openInd t i (ψ i) = 1) ∧ termTrue t ψ = false
  · have hφ : (∀ i, openInd t i (φ i) = 1) ∧ termTrue t φ = false := by
      refine ⟨fun i => ?_, ?_⟩
      · have hle := openInd_mono t i (h i)
        have h1 := hψ.1 i
        have hub := openInd_le_one t i (φ i)
        omega
      · have hnot : termTrue t ψ ≠ true := by rw [hψ.2]; simp
        exact bool_false_of_ne_true (fun ht => hnot (termTrue_mono t h ht))
    rw [undetInd, if_pos hψ, undetInd, if_pos hφ]
  · rw [undetInd, if_neg hψ]; exact Nat.zero_le _

/-! ## §2 未定数 ≤ 1 ⇒ 再限制一轮即全定 -/
lemma undetInd_le_one (t : Term n) (φ : Assign n) : undetInd t φ ≤ 1 := by
  unfold undetInd; split_ifs <;> simp
lemma litOpen_flip (l : Lit n) : litOpen (true, !(Lit.val l)) l = false := by
  unfold litOpen
  cases h : Lit.val l <;> simp [h]
lemma litOpen_of_openInd_eq_one (t : Term n) (i : Fin n) (a : Bool × Bool)
    (h : openInd t i a = 1) : ∀ l ∈ t, Lit.var l = i → litOpen a l = true := by
  intro l hl hv
  have hmem : l ∈ t.filter (fun l => Lit.var l = i) :=
    List.mem_filter_of_mem hl (by simpa using hv)
  have hle := prod_map_le_of_mem _ (fun l => if litOpen a l then 1 else 0)
    (fun x => by split_ifs <;> simp) hmem
  have hle' : openInd t i a ≤ (if litOpen a l then 1 else 0) := hle
  rw [h] at hle'
  cases hl2 : litOpen a l with
  | false => rw [hl2] at hle'; simp at hle'
  | true => rfl
lemma exists_unassigned_lit (t : Term n) (φ : Assign n) (h : undetInd t φ = 1) :
    ∃ l ∈ t, (φ (Lit.var l)).1 = false := by
  by_contra hc
  have hc' : ∀ l ∈ t, (φ (Lit.var l)).1 = true := by
    intro l hl
    by_contra hf
    exact hc ⟨l, hl, bool_false_of_ne_true hf⟩
  have h1 : (∀ i, openInd t i (φ i) = 1) ∧ termTrue t φ = false := by
    by_contra hcon
    rw [undetInd, if_neg hcon] at h; exact absurd h (by simp)
  have htru : termTrue t φ = true := by
    unfold termTrue
    rw [List.all_eq_true]
    intro l hl
    have hass : (φ (Lit.var l)).1 = true := hc' l hl
    have hopen := litOpen_of_openInd_eq_one t (Lit.var l) (φ (Lit.var l))
      (h1.1 (Lit.var l)) l hl rfl
    simp only [Bool.and_eq_true]
    refine ⟨hass, ?_⟩
    unfold litOpen at hopen
    rw [hass] at hopen
    simpa using hopen
  exact absurd h1.2 (by rw [htru]; simp)
def flipAt (φ : Assign n) (v : Fin n) (b : Bool) : Assign n := Function.update φ v (true, b)
lemma flipAt_extends {φ : Assign n} {v : Fin n} (hv : (φ v).1 = false) (b : Bool) :
    Extends (flipAt φ v b) φ := by
  intro i hi
  by_cases hiv : i = v
  · subst hiv; rw [hv] at hi; exact absurd hi (by simp)
  · simp [flipAt, Function.update_of_ne hiv]
/-- **`saturates`**：未定项 ≤ 1 ⇒ 存在补充限制把未定数压到 0。 -/
theorem saturates (d : Fin m → Term n) (φ : Assign n)
    (h : (∑ i : Fin m, undetInd (d i) φ) ≤ 1) :
    ∃ ψ : Assign n, Extends ψ φ ∧ (∑ i : Fin m, undetInd (d i) ψ) = 0 := by
  classical
  by_cases hex : ∃ i, undetInd (d i) φ = 1
  · obtain ⟨i₀, hi₀⟩ := hex
    obtain ⟨l₀, hl₀, hv₀⟩ := exists_unassigned_lit (d i₀) φ hi₀
    refine ⟨flipAt φ l₀.var (!(Lit.val l₀)), flipAt_extends hv₀ _, ?_⟩
    apply Finset.sum_eq_zero
    intro i _
    by_cases hii : i = i₀
    · subst hii
      have h0 : openAll (d i) (flipAt φ l₀.var (!(Lit.val l₀))) = 0 := by
        unfold openAll
        apply Finset.prod_eq_zero (Finset.mem_univ l₀.var)
        unfold openInd flipAt
        rw [Function.update_self]
        have hmem : l₀ ∈ (d i).filter (fun l => Lit.var l = l₀.var) :=
          List.mem_filter_of_mem hl₀ (by simp)
        have hle := prod_map_le_of_mem _
          (fun l => if litOpen (true, !(Lit.val l₀)) l then 1 else 0)
          (fun x => by split_ifs <;> simp) hmem
        have hle' : openInd (d i) l₀.var (true, !(Lit.val l₀))
            ≤ (if litOpen (true, !(Lit.val l₀)) l₀ then 1 else 0) := hle
        have hzf : (if litOpen (true, !(Lit.val l₀)) l₀ then 1 else 0) = 0 := by
          rw [litOpen_flip]; rfl
        omega
      have hub := undetInd_le_openAll (d i) (flipAt φ l₀.var (!(Lit.val l₀)))
      omega
    · have hz : undetInd (d i) φ = 0 := by
        by_contra hne
        have h1 : undetInd (d i) φ = 1 := by
          have := undetInd_le_one (d i) φ; omega
        have hsingle : undetInd (d i₀) φ ≤ ∑ j ∈ univ.erase i, undetInd (d j) φ :=
          Finset.single_le_sum (f := fun j => undetInd (d j) φ)
            (fun j _ => Nat.zero_le _) (by simp [Finset.mem_erase, Ne.symm hii])
        have hsplit := Finset.add_sum_erase (s := (univ : Finset (Fin m)))
          (f := fun j => undetInd (d j) φ) (Finset.mem_univ i)
        omega
      have hext : Extends (flipAt φ l₀.var (!(Lit.val l₀))) φ := flipAt_extends hv₀ _
      have := undetInd_mono (d i) hext
      omega
  · have hz : ∀ i, undetInd (d i) φ = 0 := by
      intro i
      by_contra hne
      have := undetInd_le_one (d i) φ
      exact hex ⟨i, by omega⟩
    exact ⟨φ, fun _ _ => rfl, Finset.sum_eq_zero (fun i _ => hz i)⟩

/-- 任意多轮：未定数单调不增（信息只增）。 -/
theorem two_round_mono (d : Fin m → Term n) {φ ψ : Assign n} (h : Extends ψ φ) :
    (∑ i : Fin m, undetInd (d i) ψ) ≤ ∑ i : Fin m, undetInd (d i) φ :=
  Finset.sum_le_sum fun i _ => undetInd_mono (d i) h

/-- 一旦某一项被定掉（1 → 0），未定数**严格**变小。 -/
theorem two_round_strict (d : Fin m → Term n) {φ ψ : Assign n} (h : Extends ψ φ)
    (i₀ : Fin m) (h1 : undetInd (d i₀) φ = 1) (h2 : undetInd (d i₀) ψ = 0) :
    (∑ i : Fin m, undetInd (d i) ψ) < ∑ i : Fin m, undetInd (d i) φ :=
  Finset.sum_lt_sum (fun i _ => undetInd_mono (d i) h)
    ⟨i₀, Finset.mem_univ _, by rw [h2, h1]; simp⟩

/-! ## §3 第二轮：只动第一轮未赋值的坐标 -/
def residVars (φ : Assign n) (t : Term n) : Finset (Fin n) :=
  (termVars t).filter (fun i => (φ i).1 = false)
def residW (d : Fin m → Term n) (φ : Assign n) : ℕ :=
  ∑ i : Fin m, 3 ^ (residVars φ (d i)).card *
    4 ^ ((n - assignedCount φ) - (residVars φ (d i)).card)
def allowed (φ : Assign n) (i : Fin n) : Finset (Bool × Bool) :=
  if (φ i).1 then univ.filter (fun a => a.1 = false) else univ
def cand (φ : Assign n) : Finset (Assign n) := Fintype.piFinset (allowed φ)
lemma mem_cand {φ ψ : Assign n} :
    ψ ∈ cand φ ↔ ∀ i, (φ i).1 = true → (ψ i).1 = false := by
  rw [cand, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  unfold allowed
  by_cases h : (φ i).1 = true <;> simp [h]
/-- 三档乘积恒等式：`2^{|C|} · 3^{|S|} · 4^{n-|C|-|S|}`（C、S 不相交）。 -/
lemma prod_two_three_four (C S : Finset (Fin n)) (hSsub : S ⊆ univ \ C) :
    (∏ i : Fin n, (if i ∈ C then (2:ℕ) else if i ∈ S then 3 else 4))
      = 2 ^ C.card * 3 ^ S.card * 4 ^ (n - C.card - S.card) := by
  classical
  rw [← Finset.prod_sdiff (s₁ := C) (s₂ := (univ : Finset (Fin n)))
    (f := fun i => if i ∈ C then (2:ℕ) else if i ∈ S then 3 else 4) (Finset.subset_univ C)]
  have h1 : (∏ x ∈ C, (if x ∈ C then (2:ℕ) else if x ∈ S then 3 else 4)) = 2 ^ C.card := by
    rw [Finset.prod_congr rfl (fun x hx => by rw [if_pos hx]), Finset.prod_const]
  have h2 : (∏ x ∈ univ \ C, (if x ∈ C then (2:ℕ) else if x ∈ S then 3 else 4))
      = 3 ^ S.card * 4 ^ (n - C.card - S.card) := by
    rw [Finset.prod_congr rfl (fun x hx => by rw [if_neg (Finset.mem_sdiff.1 hx).2])]
    rw [← Finset.prod_sdiff hSsub]
    have h3 : (∏ x ∈ S, (if x ∈ S then (3:ℕ) else 4)) = 3 ^ S.card := by
      rw [Finset.prod_congr rfl (fun x hx => by rw [if_pos hx]), Finset.prod_const]
    have h4 : (∏ x ∈ ((univ : Finset (Fin n)) \ C) \ S, (if x ∈ S then (3:ℕ) else 4))
        = 4 ^ (n - C.card - S.card) := by
      rw [Finset.prod_congr rfl (fun x hx => by rw [if_neg (Finset.mem_sdiff.1 hx).2]),
        Finset.prod_const]
      congr 1
      rw [Finset.card_sdiff_of_subset hSsub, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin]
    rw [h3, h4, mul_comm]
  rw [h1, h2]
  ring
lemma cand_card (φ : Assign n) :
    (cand φ).card = 2 ^ assignedCount φ * 4 ^ (n - assignedCount φ) := by
  have h := Finset.prod_univ_sum (t := allowed φ)
    (f := fun (_ : Fin n) (_ : Bool × Bool) => (1:ℕ))
  have hc : ∀ i : Fin n, (allowed φ i).card = if (φ i).1 then 2 else 4 := by
    intro i; unfold allowed
    by_cases hi : (φ i).1 = true
    · rw [if_pos hi, if_pos hi]; decide
    · rw [if_neg hi, if_neg hi]; simp [Fintype.card_prod, Fintype.card_bool]
  rw [cand, Finset.card_eq_sum_ones]
  rw [Finset.sum_congr rfl (fun x (_ : x ∈ Fintype.piFinset (allowed φ)) =>
    (by simp : (1:ℕ) = ∏ i, (fun (_ : Fin n) (_ : Bool × Bool) => (1:ℕ)) i (x i)))]
  rw [← h]
  simp only [Finset.sum_const, smul_eq_mul, mul_one, hc]
  have hpq : (∏ i : Fin n, (if (φ i).1 then (2:ℕ) else 4))
      = ∏ i : Fin n, (if i ∈ univ.filter (fun i => (φ i).1) then (2:ℕ)
          else if i ∈ (∅ : Finset (Fin n)) then 3 else 4) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : (φ i).1 = true <;> simp [hi]
  rw [hpq, prod_two_three_four _ _ (by simp)]
  simp [assignedCount, Nat.sub_sub]
lemma sum_allowed (t : Term n) (φ : Assign n) (i : Fin n) :
    (∑ a ∈ allowed φ i, openInd t i (if (φ i).1 then φ i else a))
      ≤ (if (φ i).1 then 2 else if i ∈ termVars t then 3 else 4) := by
  by_cases hi : (φ i).1 = true
  · rw [if_pos hi]
    have ha : allowed φ i = univ.filter (fun a : Bool × Bool => a.1 = false) := by simp [allowed, hi]
    rw [ha, Finset.sum_congr rfl (fun a _ => by rw [if_pos hi]), Finset.sum_const, smul_eq_mul]
    have hc : (univ.filter (fun a : Bool × Bool => a.1 = false)).card = 2 := by decide
    rw [hc]
    have := openInd_le_one t i (φ i)
    omega
  · rw [if_neg hi]
    have ha : allowed φ i = univ := by simp [allowed, hi]
    rw [ha, Finset.sum_congr rfl (fun a (_ : a ∈ (univ : Finset (Bool × Bool))) => by rw [if_neg hi])]
    simpa using sum_openInd_le t i
lemma sum_cand_openAll_le (t : Term n) (φ : Assign n) :
    (∑ ψ ∈ cand φ, openAll t (combine φ ψ))
      ≤ 2 ^ assignedCount φ * (3 ^ (residVars φ t).card *
          4 ^ ((n - assignedCount φ) - (residVars φ t).card)) := by
  have h := Finset.prod_univ_sum (t := allowed φ)
    (f := fun i (a : Bool × Bool) => openInd t i (if (φ i).1 then φ i else a))
  simp only [openAll, combine]
  rw [cand, ← h]
  have hSsub : residVars φ t ⊆ univ \ univ.filter (fun i => (φ i).1) := by
    intro x hx
    simp only [residVars, Finset.mem_filter] at hx
    exact Finset.mem_sdiff.2 ⟨Finset.mem_univ x, by simp [hx.2]⟩
  calc (∏ i : Fin n, ∑ a ∈ allowed φ i, openInd t i (if (φ i).1 then φ i else a))
      ≤ ∏ i : Fin n, (if (φ i).1 then (2:ℕ) else if i ∈ termVars t then 3 else 4) :=
        Finset.prod_le_prod (fun i _ => sum_allowed t φ i)
    _ = 2 ^ assignedCount φ * 3 ^ (residVars φ t).card *
          4 ^ (n - assignedCount φ - (residVars φ t).card) := by
        have hpq : (∏ i : Fin n, (if (φ i).1 then (2:ℕ) else if i ∈ termVars t then 3 else 4))
            = ∏ i : Fin n, (if i ∈ univ.filter (fun i => (φ i).1) then (2:ℕ)
                else if i ∈ residVars φ t then 3 else 4) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hi : (φ i).1 = true
          · simp [hi, residVars]
          · simp [hi, residVars]
        rw [hpq, prod_two_three_four _ _ hSsub]
        simp [assignedCount, Nat.sub_sub]
    _ = 2 ^ assignedCount φ * (3 ^ (residVars φ t).card *
          4 ^ ((n - assignedCount φ) - (residVars φ t).card)) := by ring
/-- 只在 φ 未赋值坐标上翻转赋值位（φ 已赋值处不动）。 -/
def flipU (φ ψ : Assign n) : Assign n :=
  fun i => if (φ i).1 then ψ i else (!(ψ i).1, (ψ i).2)
lemma flipU_mem {φ ψ : Assign n} (h : ψ ∈ cand φ) : flipU φ ψ ∈ cand φ := by
  rw [mem_cand] at h ⊢
  intro i hi
  simp only [flipU, hi]
  exact h i hi
lemma flipU_invol (φ ψ : Assign n) : flipU φ (flipU φ ψ) = ψ := by
  funext i
  by_cases hi : (φ i).1 = true
  · simp [flipU, hi]
  · simp only [flipU, hi]
    cases hh : ψ i with
    | mk b1 b2 => cases b1 <;> rfl
/-- 候选集上的赋值计数：`c(flipU ψ) = n' - c(ψ)`，且 `c(ψ) ≤ n'`。 -/
lemma cand_counts {φ ψ : Assign n} (h : ψ ∈ cand φ) :
    assignedCount ψ ≤ n - assignedCount φ ∧
    assignedCount (flipU φ ψ) = (n - assignedCount φ) - assignedCount ψ := by
  have hc := mem_cand.1 h
  set C := univ.filter (fun i => (φ i).1) with hC
  set U := univ \ C with hU
  have hUc : U.card = n - assignedCount φ := by
    rw [hU, hC, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rfl
  have h1 : (univ.filter fun i => (ψ i).1 = true) = U.filter (fun i => (ψ i).1 = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hU, hC, Finset.mem_sdiff]
    constructor
    · intro hp
      refine ⟨fun hf => ?_, hp⟩
      rw [hc i hf] at hp; exact absurd hp (by simp)
    · intro hp; exact hp.2
  have h2 : (univ.filter fun i => (flipU φ ψ i).1 = true) =
      U.filter (fun i => ¬ ((ψ i).1 = true)) := by
    ext i
    by_cases hf : (φ i).1 = true
    · have hv : (flipU φ ψ i).1 = (ψ i).1 := by simp [flipU, hf]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hU, hC, Finset.mem_sdiff, hv]
      simp [hf, hc i hf]
    · have hv : (flipU φ ψ i).1 = !((ψ i).1) := by simp [flipU, hf]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hU, hC, Finset.mem_sdiff, hv]
      cases h : (ψ i).1 <;> simp [hf, h]
  have hsum := Finset.card_filter_add_card_filter_not (s := U) (p := fun i => (ψ i).1 = true)
  simp only [assignedCount] at hUc ⊢
  rw [h2, h1]
  have hle : (U.filter (fun i => (ψ i).1 = true)).card ≤ U.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  omega
lemma bad2_cand (φ : Assign n) :
    2 * ((cand φ).filter (fun ψ => 4 * assignedCount ψ < n - assignedCount φ)).card
      ≤ (cand φ).card := by
  classical
  set Bad := (cand φ).filter (fun ψ => 4 * assignedCount ψ < n - assignedCount φ) with hBad
  set Good := (cand φ).filter (fun ψ => ¬ (4 * assignedCount ψ < n - assignedCount φ)) with hGood
  have hpart : Bad.card + Good.card = (cand φ).card := by
    rw [hBad, hGood, Finset.card_filter_add_card_filter_not]
  have hle : Bad.card ≤ Good.card := by
    have hinj : Set.InjOn (flipU φ) (Bad : Set (Assign n)) := by
      intro a _ b _ hab
      rw [← flipU_invol φ a, hab, flipU_invol φ b]
    have himage : Bad.image (flipU φ) ⊆ Good := by
      intro ψ hψ
      obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.1 hψ
      obtain ⟨hχc, hχ2⟩ := Finset.mem_filter.1 hχ
      refine Finset.mem_filter.2 ⟨flipU_mem hχc, ?_⟩
      obtain ⟨hcle, hcnt⟩ := cand_counts hχc
      rw [hcnt]
      omega
    calc Bad.card = (Bad.image (flipU φ)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Good.card := Finset.card_le_card himage
  omega
lemma assignedCount_combine {φ ψ : Assign n} (h : ψ ∈ cand φ) :
    assignedCount (combine φ ψ) = assignedCount φ + assignedCount ψ := by
  have hc := mem_cand.1 h
  unfold assignedCount
  have hun : (univ.filter fun i => (combine φ ψ i).1)
      = (univ.filter fun i => (φ i).1) ∪ (univ.filter fun i => (ψ i).1) := by
    have hstep : (univ.filter fun i => (combine φ ψ i).1)
        = univ.filter fun i => ((φ i).1 = true ∨ (ψ i).1 = true) := by
      refine Finset.filter_congr fun i _ => ?_
      by_cases hf : (φ i).1 = true
      · simp [combine, hf]
      · simp [combine, hf]
    rw [hstep, Finset.filter_or]
  have hd : Disjoint (univ.filter fun i => (φ i).1) (univ.filter fun i => (ψ i).1) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    rw [hc i hi1] at hi2; exact absurd hi2 (by simp)
  rw [hun, Finset.card_union_of_disjoint hd]
/-- **R7 主定理**：R4 的第二轮迭代（残余 profile 条件为显式假设）。 -/
theorem two_round_exists (d : Fin m → Term n) (A₁ A₂ : ℕ)
    (hA₁ : 2 * (∑ i : Fin m, 3 ^ (termVars (d i)).card * 4 ^ (n - (termVars (d i)).card))
      < A₁ * 4 ^ n) :
    ∃ φ : Assign n, n ≤ 4 * assignedCount φ ∧ (∑ i : Fin m, undetInd (d i) φ) < A₁ ∧
      (2 * residW d φ < A₂ * 4 ^ (n - assignedCount φ) →
        ∃ ψ : Assign n, ψ ∈ cand φ ∧
          n - assignedCount φ ≤ 4 * (assignedCount (combine φ ψ) - assignedCount φ) ∧
          (∑ i : Fin m, undetInd (d i) (combine φ ψ)) < A₂) := by
  classical
  obtain ⟨φ, hφ1, hφ2⟩ := exists_good_restriction d A₁ hA₁
  refine ⟨φ, hφ1, hφ2, fun hres => ?_⟩
  have hSle : (∑ ψ ∈ cand φ, ∑ i : Fin m, undetInd (d i) (combine φ ψ))
      ≤ 2 ^ assignedCount φ * residW d φ := by
    calc (∑ ψ ∈ cand φ, ∑ i : Fin m, undetInd (d i) (combine φ ψ))
        = ∑ i : Fin m, ∑ ψ ∈ cand φ, undetInd (d i) (combine φ ψ) := Finset.sum_comm
      _ ≤ ∑ i : Fin m, ∑ ψ ∈ cand φ, openAll (d i) (combine φ ψ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ψ _ => undetInd_le_openAll _ _
      _ ≤ ∑ i : Fin m, 2 ^ assignedCount φ * (3 ^ (residVars φ (d i)).card *
            4 ^ ((n - assignedCount φ) - (residVars φ (d i)).card)) :=
          Finset.sum_le_sum fun i _ => sum_cand_openAll_le (d i) φ
      _ = 2 ^ assignedCount φ * residW d φ := by rw [residW, Finset.mul_sum]
  set B1 := (cand φ).filter (fun ψ => A₂ ≤ ∑ i : Fin m, undetInd (d i) (combine φ ψ)) with hB1
  set B2 := (cand φ).filter (fun ψ => 4 * assignedCount ψ < n - assignedCount φ) with hB2
  have hB1le : B1.card * A₂ ≤ 2 ^ assignedCount φ * residW d φ := by
    have h1 : (∑ ψ ∈ B1, A₂) = B1.card * A₂ := by
      rw [Finset.sum_const, smul_eq_mul]
    rw [← h1]
    calc (∑ ψ ∈ B1, A₂) ≤ ∑ ψ ∈ B1, ∑ i : Fin m, undetInd (d i) (combine φ ψ) :=
          Finset.sum_le_sum fun ψ hψ => (Finset.mem_filter.1 hψ).2
      _ ≤ ∑ ψ ∈ cand φ, ∑ i : Fin m, undetInd (d i) (combine φ ψ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := hSle
  have hB2le : 2 * B2.card ≤ (cand φ).card := by rw [hB2]; exact bad2_cand φ
  have hcardA : A₂ * (cand φ).card = 2 ^ assignedCount φ * (A₂ * 4 ^ (n - assignedCount φ)) := by
    rw [cand_card]; ring
  have hmass : 2 * (2 ^ assignedCount φ * residW d φ) < A₂ * (cand φ).card := by
    rw [hcardA]
    calc 2 * (2 ^ assignedCount φ * residW d φ)
        = 2 ^ assignedCount φ * (2 * residW d φ) := by ring
      _ < 2 ^ assignedCount φ * (A₂ * 4 ^ (n - assignedCount φ)) :=
          Nat.mul_lt_mul_of_pos_left hres (pow_pos (by norm_num) _)
  have htot : A₂ * (B1 ∪ B2).card < A₂ * (cand φ).card := by
    have hle : A₂ * (B1 ∪ B2).card ≤ A₂ * (B1.card + B2.card) :=
      Nat.mul_le_mul_left A₂ (Finset.card_union_le B1 B2)
    have h2 : 2 * (A₂ * (B1.card + B2.card)) < 2 * (A₂ * (cand φ).card) := by
      have hb : 2 * A₂ * B1.card ≤ 2 * (2 ^ assignedCount φ * residW d φ) := by
        calc 2 * A₂ * B1.card = 2 * (B1.card * A₂) := by ring
          _ ≤ 2 * (2 ^ assignedCount φ * residW d φ) := Nat.mul_le_mul_left 2 hB1le
      have hb2 : A₂ * B2.card * 2 ≤ A₂ * (cand φ).card := by
        calc A₂ * B2.card * 2 = A₂ * (2 * B2.card) := by ring
          _ ≤ A₂ * (cand φ).card := Nat.mul_le_mul_left A₂ hB2le
      have e1 : 2 * (A₂ * (B1.card + B2.card)) = 2 * A₂ * B1.card + A₂ * B2.card * 2 := by ring
      have e2 : 2 * (A₂ * (cand φ).card) = A₂ * (cand φ).card + A₂ * (cand φ).card := by ring
      rw [e1, e2]
      omega
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle) h2)
  have hlt : (B1 ∪ B2).card < (cand φ).card := Nat.lt_of_mul_lt_mul_left htot
  obtain ⟨ψ, hψcand, hψnot⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (s := B1 ∪ B2) (t := cand φ) (by simpa using hlt)
  refine ⟨ψ, hψcand, ?_, ?_⟩
  · have h2 : ¬ (4 * assignedCount ψ < n - assignedCount φ) := fun hh =>
      hψnot (Finset.mem_union_right B1 (Finset.mem_filter.2 ⟨hψcand, hh⟩))
    rw [assignedCount_combine hψcand]
    omega
  · have h1 : ¬ (A₂ ≤ ∑ i : Fin m, undetInd (d i) (combine φ ψ)) := fun hh =>
      hψnot (Finset.mem_union_left B2 (Finset.mem_filter.2 ⟨hψcand, hh⟩))
    omega

/-! ## §4 `#eval` 与诚实条款（k ≥ 3 才有乘性收缩） -/
theorem k2_no_contract : ¬ (2 * 3 ^ 2 < 4 ^ 2) := by decide
theorem k3_contract : 2 * 3 ^ 3 < 4 ^ 3 := by decide
/-- 第二轮在 R4 预算（残余中再赋值 ≥ n'/4）下能达到的最小未定数。 -/
def budgetU (φ : Assign 4) : ℕ :=
  ((List.range 256).filterMap fun j =>
    if decode4 j ∈ cand φ ∧ 4 - assignedCount φ ≤ 4 * assignedCount (decode4 j) then
      some (∑ i : Fin 4, undetInd (exDNF i) (combine φ (decode4 j))) else none).foldl min 4
-- 第一轮未定数之和 / 两轮后最小值之和（n=4, m=4, k=2，256 个 φ）。
#eval (((List.range 256).map fun k => ∑ i : Fin 4, undetInd (exDNF i) (decode4 k)).sum,
       ((List.range 256).map fun k => budgetU (decode4 k)).sum)
-- 第二轮在预算下**严格缩小**未定数的 φ 个数（真数字）。
#eval ((List.range 256).filter fun k =>
  budgetU (decode4 k) < ∑ i : Fin 4, undetInd (exDNF i) (decode4 k)).length
-- 两轮后未定数分布。
#eval (List.range 5).map fun u =>
  ((List.range 256).filter fun k => budgetU (decode4 k) = u).length
-- 乘性收缩因子：k=2 反向 (18 vs 16)，k=3 收缩 (54 vs 64)。
#eval ((2 * 3 ^ 2, 4 ^ 2), (2 * 3 ^ 3, 4 ^ 3))
end PvsNP.TwoRound
