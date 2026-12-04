import PvsNP.ShrinkDepth2
/-!
  PvsNP/TwoRoundCount.lean —— AC⁰ 发动机 R7 的**计数块**（2026-12-04 从 TwoRound.lean 拆出，
  `git mv` + 手工切分，未复制两份）。只含：

  * `combine`（信息合并；`Extends` 留在 TwoRound.lean）；
  * §3 计数：`residVars / residW / allowed / cand`、三档乘积恒等式 `prod_two_three_four`、
    `cand_card`、mass 界 `sum_cand_openAll_le`、配对翻转 `flipU` 与 `bad2_cand`、
    赋值计数恒等式 `assignedCount_combine`。

  主定理（`saturates / two_round_mono / two_round_strict / two_round_exists`）在
  `PvsNP/TwoRound.lean`。零 sorry / admit / 新 axiom。
-/
namespace PvsNP.TwoRound
open Finset
open PvsNP.ShrinkDepth2
variable {n m : ℕ}

/-- 信息合并：φ 已赋值处取 φ，否则取 ψ（`combine_extends` 在 TwoRound.lean）。 -/
def combine (φ ψ : Assign n) : Assign n := fun i => if (φ i).1 then φ i else ψ i

/-- 单坐标 openInd ≤ 1（计数块用；`undetInd_mono` 与 `sum_allowed` 都依赖它）。 -/
lemma openInd_le_one (t : Term n) (i : Fin n) (a : Bool × Bool) : openInd t i a ≤ 1 := by
  unfold openInd
  exact list_prod_le_one _ (fun x hx => by
    obtain ⟨l, _, rfl⟩ := List.mem_map.1 hx
    split_ifs <;> simp)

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

end PvsNP.TwoRound
