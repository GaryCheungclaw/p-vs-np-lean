import Mathlib.Tactic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
/-!
  PvsNP/ShrinkDepth2.lean —— 「随机限制下深度 2 的整体收缩」(AC⁰ 发动机 · R4)
  **存在性版**：一个有 `m` 个项、每项含 `k` 个（不同）变量的 DNF，在「每变量以 1/2 概率
  不被赋值、赋值时等概率取 0/1」的随机限制下，**存在**一个限制 `φ`，使
  ① `n ≤ 4 * #(被赋值变量)`（至少赋值 `n/4` 个，不是全定死作弊）；
  ② 化简后未定项数 `< A`，`A` 满足 `2 · Σ_t 3^{d_t} 4^{n-d_t} < A · 4^n`
  （`d_t` = 第 `t` 项的不同变量数）。所有项 `d_t = k` 时等价于 `2 m 3^k < A 4^k`。
  **计数口径（无概率）**：限制 = `(μ, σ) : (Fin n → Bool)²`，`μ i = true` 表示变量 `i`
  被赋值 `σ i`。共 `4^n` 个，均匀计数精确复现该分布（不赋值 = 2 个状态、取 0 / 取 1
  各 1 个状态）。
  **诚实边界**：上界用每项自己的 `d_t`，**不是** `m(3/4)^k`：若只知「宽度 ≤ k」，窄项
  反而更糟（`d_t < k` ⇒ `(3/4)^{d_t} > (3/4)^k`）。机检反例见文末
  `unit_clause_undet_card`（n=4 的单位子句 128 > (3/4)^4·4^4 = 81）。只做**一层**收缩，
  不迭代、不谈 AC⁰ 下界。零 sorry/admit/新 axiom。
-/
namespace PvsNP.ShrinkDepth2
open Finset

/-! ## §1 语法 -/
/-- 文字：变量 `i` 的正/负文字。变量下标用 `Fin n` 编码，天然良形。 -/
inductive Lit (n : ℕ) where
  | pos (i : Fin n)
  | neg (i : Fin n)
  deriving DecidableEq, Repr
namespace Lit
variable {n : ℕ}
def var : Lit n → Fin n | .pos i => i | .neg i => i
/-- 文字要求的取值（正文字 true，负文字 false）。 -/
def val : Lit n → Bool | .pos _ => true | .neg _ => false
end Lit
/-- 合取项 = 文字的列表。 -/
abbrev Term (n : ℕ) := List (Lit n)
/-- 项求值：全部文字为真才为真。 -/
def termEval {n : ℕ} (x : Fin n → Bool) (t : Term n) : Bool :=
  t.all fun l => if l.val then x l.var else !(x l.var)
/-- DNF = 以 `Fin m` 编号的 `m` 个项；任一为真则真。 -/
def dnfEval {n m : ℕ} (x : Fin n → Bool) (d : Fin m → Term n) : Bool :=
  ∃ i, termEval x (d i) = true
/-- 一个项里出现的不同变量的集合。 -/
def termVars {n : ℕ} (t : Term n) : Finset (Fin n) := (t.map Lit.var).toFinset

/-! ## §2 限制与「未定」 -/
/-- 限制：`μ i = true` ⇒ 变量 `i` 被赋值 `σ i`；否则不赋值。 -/
abbrev Assign (n : ℕ) := Fin n → Bool × Bool
/-- 被赋值的变量个数。 -/
def assignedCount {n : ℕ} (φ : Assign n) : ℕ := (univ.filter fun i => (φ i).1).card
/-- 限制 `a` 下文字 `l` 是否「还没被决定」：不赋值，或赋值与文字要求一致。 -/
def litOpen {n : ℕ} (a : Bool × Bool) (l : Lit n) : Bool :=
  if a.1 then a.2 == Lit.val l else true
/-- 坐标 `i` 上所有文字的「开放」指示（0/1 乘积；无线索时为空积 1）。 -/
def openInd {n : ℕ} (t : Term n) (i : Fin n) (a : Bool × Bool) : ℕ :=
  ((t.filter fun l => Lit.var l = i).map fun l => if litOpen a l then 1 else 0).prod
/-- 项 `t` 在 `φ` 下所有坐标都开放（无任何文字被赋值违反）。 -/
def openAll {n : ℕ} (t : Term n) (φ : Assign n) : ℕ := ∏ i, openInd t i (φ i)
/-- 项 `t` 在 `φ` 下已被满足（所有文字都被赋值且一致）。 -/
def termTrue {n : ℕ} (t : Term n) (φ : Assign n) : Bool :=
  t.all fun l => (φ (Lit.var l)).1 && ((φ (Lit.var l)).2 == Lit.val l)
/-- **未定指示**：项还未被满足、也未被违反。 -/
def undetInd {n : ℕ} (t : Term n) (φ : Assign n) : ℕ :=
  if (∀ i, openInd t i (φ i) = 1) ∧ (termTrue t φ = false) then 1 else 0

/-! ## §3 单坐标 / 单项计数 -/
lemma list_prod_le_one (l : List ℕ) (h : ∀ x ∈ l, x ≤ 1) : l.prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons]
    have ha : a ≤ 1 := h a (List.mem_cons_self ..)
    have ht : t.prod ≤ 1 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    calc a * t.prod ≤ 1 * 1 := Nat.mul_le_mul ha ht
      _ = 1 := by norm_num
/-- 0/1 加权列表的乘积 ≤ 其中任一元素（处理「两文字同变量」的退化情形）。 -/
lemma prod_map_le_of_mem {α : Type*} (l : List α) (f : α → ℕ) (hf : ∀ x, f x ≤ 1)
    {a : α} (ha : a ∈ l) : (l.map f).prod ≤ f a := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.1 ha with rfl | ha'
    · have h1 : (t.map f).prod ≤ 1 :=
        list_prod_le_one _ (fun x hx => by
          obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
          exact hf y)
      calc f a * (t.map f).prod ≤ f a * 1 := Nat.mul_le_mul_left _ h1
        _ = f a := Nat.mul_one _
    · calc f b * (t.map f).prod ≤ 1 * (t.map f).prod := Nat.mul_le_mul_right _ (hf b)
        _ = (t.map f).prod := Nat.one_mul _
        _ ≤ f a := ih ha'
/-- 未定指示 ≤ 开放指示（逐点）。 -/
lemma undetInd_le_openAll {n : ℕ} (t : Term n) (φ : Assign n) :
    undetInd t φ ≤ openAll t φ := by
  unfold undetInd
  split_ifs with h
  · have hone : openAll t φ = 1 := Finset.prod_eq_one (fun i _ => h.1 i)
    omega
  · exact Nat.zero_le _
/-- `Bool × Bool` 上四个状态的和的显式展开。 -/
lemma sum_bool_bool (f : Bool × Bool → ℕ) :
    (∑ a : Bool × Bool, f a) =
      f (false, false) + f (false, true) + f (true, false) + f (true, true) := by
  rw [Fintype.sum_prod_type]; simp [Fintype.univ_bool]; ring
/-- 单个文字在四个状态里恰有 3 个「开放」。 -/
lemma sum_litOpen_ind {n : ℕ} (l : Lit n) :
    (∑ a : Bool × Bool, if litOpen a l then 1 else 0) = 3 := by
  rw [sum_bool_bool]
  cases l with | pos i => simp [litOpen, Lit.val] | neg i => simp [litOpen, Lit.val]
/-- 单坐标计数：出现在项里的坐标 ≤ 3，否则 = 4。 -/
lemma sum_openInd_le {n : ℕ} (t : Term n) (i : Fin n) :
    (∑ a : Bool × Bool, openInd t i a) ≤ if i ∈ termVars t then 3 else 4 := by
  by_cases h : i ∈ termVars t
  · rw [if_pos h]
    have hmem : i ∈ t.map Lit.var := by simpa [termVars] using h
    obtain ⟨l₀, hl₀, hv₀⟩ := List.mem_map.1 hmem
    have hmem' : l₀ ∈ t.filter (fun l => Lit.var l = i) :=
      List.mem_filter_of_mem hl₀ (by simp [hv₀])
    calc (∑ a : Bool × Bool, openInd t i a)
        ≤ ∑ a : Bool × Bool, (if litOpen a l₀ then 1 else 0) := by
          refine Finset.sum_le_sum (fun a _ => ?_)
          exact prod_map_le_of_mem _ _ (fun l => by split_ifs <;> norm_num) hmem'
      _ = 3 := sum_litOpen_ind l₀
  · rw [if_neg h]
    have hempty : t.filter (fun l => Lit.var l = i) = [] := by
      refine List.filter_eq_nil_iff.2 (fun l hl hvar => ?_)
      exact h (by simpa [termVars] using List.mem_map.2 ⟨l, hl, of_decide_eq_true hvar⟩)
    have h4 : (∑ a : Bool × Bool, openInd t i a) = 4 := by
      rw [Finset.sum_congr rfl (fun a _ => (by simp [openInd, hempty] : openInd t i a = (1:ℕ)))]
      simp [Fintype.card_prod, Fintype.card_bool]
    omega
/-- 乘积恒等式：`∏ i, (if i ∈ S then 3 else 4) = 3^{#S} · 4^{n - #S}`。 -/
lemma prod_ite_bound {n : ℕ} (S : Finset (Fin n)) :
    (∏ i : Fin n, (if i ∈ S then (3:ℕ) else 4)) = 3 ^ S.card * 4 ^ (n - S.card) := by
  classical
  rw [← Finset.prod_sdiff (s₁ := S) (s₂ := (univ : Finset (Fin n)))
    (f := fun i => if i ∈ S then (3:ℕ) else 4) (Finset.subset_univ S)]
  have hS : (∏ x ∈ S, (if x ∈ S then (3:ℕ) else 4)) = 3 ^ S.card := by
    rw [Finset.prod_congr rfl (fun x hx => by rw [if_pos hx]), Finset.prod_const]
  have hT : (∏ x ∈ univ \ S, (if x ∈ S then (3:ℕ) else 4)) = 4 ^ (n - S.card) := by
    rw [Finset.prod_congr rfl (fun x hx => by rw [if_neg (Finset.mem_sdiff.1 hx).2]),
      Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin]
  rw [hS, hT, mul_comm]
/-- 乘积分解：`∑_φ ∏_i f i (φ i) = ∏_i ∑_a f i a`（`Finset.sum_prod_piFinset`）。 -/
lemma sum_openAll_eq {n : ℕ} (t : Term n) :
    (∑ φ : Assign n, openAll t φ) = ∏ i : Fin n, ∑ a : Bool × Bool, openInd t i a := by
  have h := Finset.sum_prod_piFinset (s := (Finset.univ : Finset (Bool × Bool)))
    (g := fun (i : Fin n) (a : Bool × Bool) => openInd t i a)
  simpa [openAll, Fintype.piFinset_univ] using h
/-- 单项计数上界：`∑_φ openAll ≤ 3^{d} 4^{n-d}`，`d` = 不同变量数。 -/
lemma sum_openAll_le {n : ℕ} (t : Term n) :
    (∑ φ : Assign n, openAll t φ)
      ≤ 3 ^ (termVars t).card * 4 ^ (n - (termVars t).card) := by
  rw [sum_openAll_eq]
  calc (∏ i : Fin n, ∑ a : Bool × Bool, openInd t i a)
      ≤ ∏ i : Fin n, (if i ∈ termVars t then (3:ℕ) else 4) :=
        Finset.prod_le_prod (fun i _ => sum_openInd_le t i)
    _ = 3 ^ (termVars t).card * 4 ^ (n - (termVars t).card) := prod_ite_bound _

/-! ## §4 整层界与「赋值量不足」的配对界 -/
/-- 整层并集界：`∑_φ (#未定项) ≤ Σ_t 3^{d_t} 4^{n-d_t}`。 -/
lemma sum_undet_le {n m : ℕ} (d : Fin m → Term n) :
    (∑ φ : Assign n, ∑ i : Fin m, undetInd (d i) φ)
      ≤ ∑ i : Fin m, 3 ^ (termVars (d i)).card * 4 ^ (n - (termVars (d i)).card) := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun i _ => ?_)
  calc (∑ φ : Assign n, undetInd (d i) φ)
      ≤ ∑ φ : Assign n, openAll (d i) φ :=
        Finset.sum_le_sum (fun φ _ => undetInd_le_openAll _ _)
    _ ≤ _ := sum_openAll_le (d i)
/-- 把每个坐标的「赋值位」取反（不改变赋值本身）。 -/
def complAssign {n : ℕ} (φ : Assign n) : Assign n := fun i => (!(φ i).1, (φ i).2)
lemma complAssign_invol {n : ℕ} (φ : Assign n) : complAssign (complAssign φ) = φ := by
  funext i; simp [complAssign]
/-- 取反后赋值个数 = `n - 原赋值个数`。 -/
lemma assignedCount_compl {n : ℕ} (φ : Assign n) :
    assignedCount (complAssign φ) = n - assignedCount φ := by
  unfold assignedCount complAssign
  have h : (univ.filter (fun i : Fin n => (!(φ i).1, (φ i).2).1))
      = univ \ univ.filter (fun i : Fin n => (φ i).1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    cases (φ i).1 <;> simp
  rw [h, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
/-- **赋值量不足的集合至多占一半**：`2 · #(赋值 < n/4) ≤ 4^n`（用 `A ↦ Aᶜ` 配对）。 -/
lemma bad2_card {n : ℕ} :
    2 * (univ.filter (fun φ : Assign n => 4 * assignedCount φ < n)).card ≤ 4 ^ n := by
  classical
  have hcard : Fintype.card (Assign n) = 4 ^ n := by
    rw [Fintype.card_fun]; simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  set Bad := univ.filter (fun φ : Assign n => 4 * assignedCount φ < n) with hBad
  set Good := univ.filter (fun φ : Assign n => ¬ (4 * assignedCount φ < n)) with hGood
  have hpart : Bad.card + Good.card = 4 ^ n := by
    rw [hBad, hGood, Finset.card_filter_add_card_filter_not, Finset.card_univ, hcard]
  have hle : Bad.card ≤ Good.card := by
    have hinj : Set.InjOn complAssign (Bad : Set (Assign n)) := by
      intro a _ b _ hab
      rw [← complAssign_invol a, hab, complAssign_invol b]
    have himage : Bad.image complAssign ⊆ Good := by
      intro ψ hψ
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hψ
      rw [hBad, Finset.mem_filter] at hφ
      rw [hGood, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [assignedCount_compl]
      have := hφ.2
      omega
    calc Bad.card = (Bad.image complAssign).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Good.card := Finset.card_le_card himage
  omega

/-! ## §5 主定理：存在一个好限制 -/
/-- **主定理**：`2 · Σ_t 3^{d_t} 4^{n-d_t} < A · 4^n` ⇒ 存在限制至少赋值 `n/4` 个变量，
且化简后未定项数 `< A`。 -/
theorem exists_good_restriction {n m : ℕ} (d : Fin m → Term n) (A : ℕ)
    (hA : 2 * (∑ i : Fin m, 3 ^ (termVars (d i)).card * 4 ^ (n - (termVars (d i)).card))
      < A * 4 ^ n) :
    ∃ φ : Assign n, n ≤ 4 * assignedCount φ ∧ (∑ i : Fin m, undetInd (d i) φ) < A := by
  classical
  have hcard : Fintype.card (Assign n) = 4 ^ n := by
    rw [Fintype.card_fun]; simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  set G : Assign n → ℕ := fun φ => ∑ i : Fin m, undetInd (d i) φ with hG
  set W : ℕ := ∑ i : Fin m, 3 ^ (termVars (d i)).card * 4 ^ (n - (termVars (d i)).card)
    with hW
  set B1 : Finset (Assign n) := univ.filter (fun φ => A ≤ G φ) with hB1
  set B2 : Finset (Assign n) := univ.filter (fun φ => 4 * assignedCount φ < n) with hB2
  have hWsum : (∑ φ : Assign n, G φ) ≤ W := by rw [hG, hW]; exact sum_undet_le d
  have hBad1 : B1.card * A ≤ W := by
    have h1 : (∑ φ ∈ B1, A) = B1.card * A := by rw [Finset.sum_const, smul_eq_mul]
    rw [← h1]
    calc (∑ φ ∈ B1, A) ≤ ∑ φ ∈ B1, G φ := by
          refine Finset.sum_le_sum (fun φ hφ => ?_)
          rw [hB1, Finset.mem_filter] at hφ
          exact hφ.2
      _ ≤ ∑ φ : Assign n, G φ := by
          have hsdiff := Finset.sum_sdiff (s₁ := B1) (s₂ := (univ : Finset (Assign n)))
            (f := G) (Finset.subset_univ B1)
          omega
      _ ≤ W := hWsum
  have hBad2 : 2 * B2.card ≤ 4 ^ n := by rw [hB2]; exact bad2_card
  have hW2 : 2 * W < A * 4 ^ n := hA
  have hlt : 2 * (A * (B1.card + B2.card)) < 2 * (A * 4 ^ n) := by
    rw [show 2 * (A * (B1.card + B2.card)) = 2 * A * B1.card + A * B2.card * 2 by ring]
    have hb : 2 * A * B1.card ≤ 2 * W := by
      calc 2 * A * B1.card = 2 * (B1.card * A) := by ring
        _ ≤ 2 * W := Nat.mul_le_mul_left 2 hBad1
    have hb2 : A * B2.card * 2 ≤ A * 4 ^ n := by
      calc A * B2.card * 2 = A * (2 * B2.card) := by ring
        _ ≤ A * 4 ^ n := Nat.mul_le_mul_left A hBad2
    omega
  have hlt2 : A * (B1.card + B2.card) < A * 4 ^ n := Nat.lt_of_mul_lt_mul_left hlt
  have hlt3 : A * (B1 ∪ B2).card < A * 4 ^ n :=
    calc A * (B1 ∪ B2).card ≤ A * (B1.card + B2.card) :=
          Nat.mul_le_mul_left A (Finset.card_union_le B1 B2)
      _ < A * 4 ^ n := hlt2
  have hlt4 : (B1 ∪ B2).card < 4 ^ n := by
    simpa [hcard] using Nat.lt_of_mul_lt_mul_left hlt3
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B1 ∪ B2)
    (t := (univ : Finset (Assign n))) (by simpa [Finset.card_univ, hcard] using hlt4)
  refine ⟨φ, ?_, ?_⟩
  · have h2 : ¬ (4 * assignedCount φ < n) := fun hlt =>
      hφ (Finset.mem_union_right B1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩))
    omega
  · have h1 : ¬ (A ≤ G φ) := fun hge =>
      hφ (Finset.mem_union_left B2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩))
    have h2 : G φ < A := not_le.1 h1
    rw [hG] at h2
    simpa using h2
/-- **推论（每项恰 `k` 个不同变量）**：`2 m 3^k < A 4^k` ⇒ 存在限制赋值 ≥ `n/4` 个变量
且未定项数 `< A`。取 `A ≈ 2 m (3/4)^k` 即可。 -/
theorem exists_good_restriction_uniform {n m k A : ℕ} (d : Fin m → Term n)
    (hk : ∀ i, (termVars (d i)).card = k) (hkn : k ≤ n) (hA : 2 * m * 3 ^ k < A * 4 ^ k) :
    ∃ φ : Assign n, n ≤ 4 * assignedCount φ ∧ (∑ i : Fin m, undetInd (d i) φ) < A := by
  apply exists_good_restriction
  have hW : (∑ i : Fin m, 3 ^ (termVars (d i)).card * 4 ^ (n - (termVars (d i)).card))
      = m * (3 ^ k * 4 ^ (n - k)) := by
    have h1 : ∀ i : Fin m, 3 ^ (termVars (d i)).card * 4 ^ (n - (termVars (d i)).card)
        = 3 ^ k * 4 ^ (n - k) := fun i => by rw [hk i]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [hW]
  have hp : 0 < 4 ^ (n - k) := pow_pos (by norm_num) _
  have hmul := Nat.mul_lt_mul_of_pos_right hA hp
  have hpow : A * 4 ^ k * 4 ^ (n - k) = A * 4 ^ n := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hkn]
  have e1 : 2 * m * 3 ^ k * 4 ^ (n - k) = 2 * (m * (3 ^ k * 4 ^ (n - k))) := by ring
  rw [e1, hpow] at hmul
  exact hmul

/-! ## §6 `#eval`：n = 4, m = 4, k = 2 的具体计数表 -/
/-- 把 `0..255` 解码成 4 个坐标上的限制（最低位 = 赋值位，次低位 = 取值）。 -/
def decode4 (k : ℕ) : Assign 4 := fun i =>
  let v := (k / 4 ^ (i : ℕ)) % 4
  (decide (v % 2 = 1), decide (v / 2 = 1))
/-- 具体例子：4 个宽度 2 的项。 -/
def exDNF : Fin 4 → Term 4 := fun i =>
  if i = 0 then [.pos 0, .pos 1]
  else if i = 1 then [.pos 1, .neg 2]
  else if i = 2 then [.neg 0, .pos 3]
  else [.pos 2, .pos 3]
-- 限制总数（= 256）。
#eval 4 ^ 4
-- 未定项数的分布（实测 [36, 48, 88, 48, 36]，总和 256）。
#eval (List.range 5).map fun u =>
  ((List.range 256).filter fun k =>
    (∑ i : Fin 4, undetInd (exDNF i) (decode4 k)) = u).length
-- 未定项数总和（实测 512 = 4 · (3²−1) · 4^{n−k}）。
#eval ((List.range 256).map fun k => ∑ i : Fin 4, undetInd (exDNF i) (decode4 k)).sum
-- 同时满足 ①（赋值 ≥ 1 个变量）与 ②（未定项 ≤ 4，即 A = 5）的限制个数（实测 240）。
#eval ((List.range 256).filter fun k =>
  (∑ i : Fin 4, undetInd (exDNF i) (decode4 k)) ≤ 4 ∧ 1 ≤ assignedCount (decode4 k)).length
#eval (4 * (3 ^ 2 * 4 ^ 2), 2 * (4 * (3 ^ 2 * 4 ^ 2)), 5 * 4 ^ 4) -- W=576, 2W=1152 < A·4^n=1280
-- **反例（机检）**：n = 4 时宽度 1 的单文字项「未定」的限制数 = 128，
-- 而 (3/4)^4 · 4^4 = 81 < 128。故「宽度 ≤ k ⇒ 未定项 ≤ m(3/4)^k」对 k = 4 为假。
#eval (∑ φ : Assign 4, undetInd [Lit.pos 0] φ, 81)
-- 上一条的机检证明（256 个限制穷举）。
set_option maxRecDepth 40000 in
theorem unit_clause_undet_card : (∑ φ : Assign 4, undetInd [Lit.pos 0] φ) = 128 := by
  decide
end PvsNP.ShrinkDepth2