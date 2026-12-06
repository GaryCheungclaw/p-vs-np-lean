/-
  PvsNP/HakenBiasedWeightGen.lean — 三元偏置权重 `(a, b, c)` 的推广

  `HakenBiasedWeight` 只做了 `(m, 1, 1)`（未定算 `m`，真 / 假各算 `1`）。
  这里把三种极性拆成**任意**三元权重：未定 `a`、真 `b`、假 `c`。

    §1  `wt3 a b c ρ = a^#{未定} · b^#{真} · c^#{假} = ∏ i, pol a b c (ρ i)`。
    §2  `Σ_{ρ ∈ piFinset t} wt3 = ∏ i, Σ_{o ∈ t i} pol a b c o`；总权重 `(a+b+c)^v`。
    §3  统一计数：`S` 上恰有 `j` 个未定 ⇒ `C(w,j) · a^j · (b+c)^(w-j) · (a+b+c)^(v-w)`。
    §4  `j = 0` / `j = w` 特例：全赋值 ⇒ `(b+c)^w (a+b+c)^(v-w)`；全未定 ⇒ `a^w (a+b+c)^(v-w)`。
    §5  特化 `a = m, b = 1, c = 1` 回到旧 `totalWeight`；`n = 2` 读数与机检。

  纯 `Nat`；零 `sorry` / `admit` / 新 `axiom`；只读 import `HakenBiasedWeight`。
-/
import PvsNP.HakenBiasedWeight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace PvsNP.HakenBiasedWeightGen

open Finset
open PvsNP.HakenBiasedWeight (Restr unsetCount wt totalWeight totalWeight_eq)

/-! ## §1 三元计数与三元权重 -/

/-- 「真」的个数。 -/
def trueCount {v : ℕ} (ρ : Restr v) : ℕ := (univ.filter (fun i => ρ i = some true)).card

/-- 「假」的个数。 -/
def falseCount {v : ℕ} (ρ : Restr v) : ℕ := (univ.filter (fun i => ρ i = some false)).card

/-- **三元偏置权重**：未定算 `a`，真算 `b`，假算 `c`。 -/
def wt3 {v : ℕ} (a b c : ℕ) (ρ : Restr v) : ℕ :=
  a ^ unsetCount ρ * b ^ trueCount ρ * c ^ falseCount ρ

/-- 逐坐标因子：`none ↦ a`、`some true ↦ b`、`some false ↦ c`。 -/
def pol (a b c : ℕ) (o : Option Bool) : ℕ :=
  if o = none then a else if o = some true then b else c

/-- `insert x (s.filter p)` 的基数（`x ∉ s`）。 -/
lemma card_insert_filter {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι) (hx : x ∉ s)
    (p : ι → Prop) [DecidablePred p] :
    (insert x (s.filter p)).card = (s.filter p).card + 1 :=
  Finset.card_insert_of_notMem (by simp [Finset.mem_filter, hx])

/-- 三路乘积恒等式：三种极性的指数 = 三个 `filter` 的基数。 -/
lemma prod_three_coord {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → Option Bool)
    (a b c : ℕ) :
    (∏ i ∈ s, pol a b c (u i)) = a ^ (s.filter (fun i => u i = none)).card
      * b ^ (s.filter (fun i => u i = some true)).card
      * c ^ (s.filter (fun i => u i = some false)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pol]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, ih]
    rcases h : u x with _ | (_ | _) <;>
      (simp [pol, h, Finset.filter_insert, card_insert_filter s x hx, pow_succ]; ring)

/-- 权重 = 逐坐标因子的乘积。 -/
lemma wt3_eq_prod {v : ℕ} (a b c : ℕ) (ρ : Restr v) :
    wt3 a b c ρ = ∏ i, pol a b c (ρ i) := by
  unfold wt3 unsetCount trueCount falseCount pol
  exact (prod_three_coord univ ρ a b c).symm
/-! ## §2 逐坐标允许集与总权重 -/

/-- **主乘积恒等式（三元版）**：`Σ_{ρ ∈ piFinset t} wt3 = ∏ i, Σ_{o ∈ t i} pol o`。 -/
theorem sum_wt3_piFinset {v : ℕ} (a b c : ℕ) (t : Fin v → Finset (Option Bool)) :
    (∑ ρ ∈ Fintype.piFinset t, wt3 a b c ρ) = ∏ i, ∑ o ∈ t i, pol a b c o := by
  rw [Finset.prod_univ_sum (t := t) (f := fun (_ : Fin v) (o : Option Bool) => pol a b c o)]
  exact Finset.sum_congr rfl fun ρ _ => wt3_eq_prod a b c ρ

/-- 单坐标、允许集为全体：`a + b + c`。 -/
lemma sum_univ3_option (a b c : ℕ) :
    (∑ o ∈ (univ : Finset (Option Bool)), pol a b c o) = a + b + c := by
  have h : (univ : Finset (Option Bool)) = ({none, some true, some false} :
      Finset (Option Bool)) := by
    ext o; rcases o with _ | (_ | _) <;> simp
  rw [h]; simp [pol, add_assoc]

/-- 所有限制的三元权重和：偏置测度的分母。 -/
def totalWeight3 (a b c v : ℕ) : ℕ := ∑ ρ : Restr v, wt3 a b c ρ

/-- **总权重恒等式**：`Σ_ρ a^#{未定} b^#{真} c^#{假} = (a + b + c)^v`。 -/
theorem totalWeight3_eq (a b c v : ℕ) : totalWeight3 a b c v = (a + b + c) ^ v := by
  unfold totalWeight3
  rw [← Fintype.piFinset_univ, sum_wt3_piFinset]
  simp only [sum_univ3_option]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
/-! ## §3 统一计数：`S` 上恰有 `j` 个未定 -/

/-- `T ⊆ S` 时：`T` 上取「未定」、`S ∖ T` 上取「已赋值」、其余不设限。 -/
def specT {v : ℕ} (S T : Finset (Fin v)) : Fin v → Finset (Option Bool) :=
  fun i => if i ∈ T then {none} else if i ∈ S then {some true, some false} else univ

/-- `specT` 的逐坐标权重和。 -/
lemma sum_specT_coord {v : ℕ} (S T : Finset (Fin v)) (a b c : ℕ) (i : Fin v) :
    (∑ o ∈ specT S T i, pol a b c o)
      = if i ∈ T then a else if i ∈ S then b + c else a + b + c := by
  unfold specT
  split_ifs with h1 h2
  · simp [pol]
  · simp [pol]
  · exact sum_univ3_option a b c

/-- `specT` 的权重和：`a^#T · (b+c)^(#S-#T) · (a+b+c)^(v-#S)`（`T ⊆ S`）。 -/
theorem sum_weight_specT {v : ℕ} (a b c : ℕ) (S T : Finset (Fin v)) (hT : T ⊆ S) :
    (∑ ρ ∈ Fintype.piFinset (specT S T), wt3 a b c ρ)
      = a ^ T.card * (b + c) ^ (S.card - T.card) * (a + b + c) ^ (v - S.card) := by
  rw [sum_wt3_piFinset]
  -- 把 `specT` 的三档折成 `pol a (b+c) (a+b+c)` 作用在一个分类映射上
  have hfun : ∀ i : Fin v, (∑ o ∈ specT S T i, pol a b c o)
      = pol a (b + c) (a + b + c)
          (if i ∈ T then none else if i ∈ S then some true else some false) := by
    intro i
    rw [sum_specT_coord]; unfold pol
    by_cases hiT : i ∈ T <;> by_cases hiS : i ∈ S <;> simp [hiT, hiS]
  simp only [hfun, prod_three_coord]
  have e1 : (univ.filter fun i : Fin v => (if i ∈ T then (none : Option Bool)
      else if i ∈ S then some true else some false) = none) = T := by
    ext i; by_cases hiT : i ∈ T <;> by_cases hiS : i ∈ S <;> simp [hiT, hiS]
  have e2 : (univ.filter fun i : Fin v => (if i ∈ T then (none : Option Bool)
      else if i ∈ S then some true else some false) = some true) = S \ T := by
    ext i
    by_cases hiT : i ∈ T
    · simp [hiT, hT hiT, Finset.mem_sdiff]
    · by_cases hiS : i ∈ S <;> simp [hiT, hiS, Finset.mem_sdiff]
  have e3 : (univ.filter fun i : Fin v => (if i ∈ T then (none : Option Bool)
      else if i ∈ S then some true else some false) = some false) = univ \ S := by
    ext i
    by_cases hiT : i ∈ T
    · simp [hiT, hT hiT, Finset.mem_sdiff]
    · by_cases hiS : i ∈ S <;> simp [hiT, hiS, Finset.mem_sdiff]
  rw [e1, e2, e3, Finset.card_sdiff, Finset.inter_eq_left.mpr hT,
    Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ,
    Fintype.card_fin]

/-- `T` 恰是「`S` 中未定的那些坐标」时，`specT` 恰好允许这个 `ρ`。 -/
lemma mem_specT_iff {v : ℕ} (S T : Finset (Fin v)) (hT : T ⊆ S) (ρ : Restr v) :
    (∀ i, ρ i ∈ specT S T i) ↔ T = S.filter (fun i => ρ i = none) := by
  rw [Finset.ext_iff]
  constructor
  · intro h i
    have hi := h i
    by_cases hiT : i ∈ T
    · simp only [specT, hiT, ite_true, Finset.mem_singleton] at hi
      simp [hiT, Finset.mem_filter, hT hiT, hi]
    · by_cases hiS : i ∈ S
      · simp only [specT, hiT, ite_false, hiS, ite_true, Finset.mem_insert,
          Finset.mem_singleton] at hi
        have hne : ρ i ≠ none := by rcases hi with h1 | h1 <;> simp [h1]
        simp [hiT, hiS, Finset.mem_filter, hne]
      · simp [hiT, hiS, Finset.mem_filter]
  · intro h i
    by_cases hiT : i ∈ T
    · have hρ : ρ i = none := (Finset.mem_filter.mp ((h i).mp hiT)).2
      simp [specT, hiT, hρ]
    · by_cases hiS : i ∈ S
      · have hne : ρ i ≠ none := by
          intro hN
          exact hiT ((h i).mpr (Finset.mem_filter.mpr ⟨hiS, hN⟩))
        cases hρ : ρ i with
        | none => exact absurd hρ hne
        | some b => cases b <;> simp [specT, hiT, hiS]
      · simp [specT, hiT, hiS]

/-- 按 `T` 分块后每块至多一个 `T`：`(S.powersetCard j).filter (specT 允许 ρ)` 的基数。 -/
lemma filter_powersetCard_specT {v : ℕ} (S : Finset (Fin v)) (j : ℕ) (ρ : Restr v) :
    ((S.powersetCard j).filter (fun T => ∀ i, ρ i ∈ specT S T i)).card
      = if (S.filter (fun i => ρ i = none)).card = j then 1 else 0 := by
  classical
  set T0 := S.filter (fun i => ρ i = none) with hT0
  have hsub : T0 ⊆ S := Finset.filter_subset _ _
  have hmem : ∀ T ∈ S.powersetCard j, ((∀ i, ρ i ∈ specT S T i) ↔ T = T0) := by
    intro T hT
    exact mem_specT_iff S T (Finset.mem_powersetCard.mp hT).1 ρ
  by_cases h : T0.card = j
  · have hset : (S.powersetCard j).filter (fun T => ∀ i, ρ i ∈ specT S T i) = {T0} := by
      ext T
      rw [Finset.mem_singleton, Finset.mem_filter]
      constructor
      · rintro ⟨hm, hp⟩; exact (hmem T hm).mp hp
      · rintro rfl
        exact ⟨Finset.mem_powersetCard.mpr ⟨hsub, h⟩,
          (hmem T0 (Finset.mem_powersetCard.mpr ⟨hsub, h⟩)).mpr rfl⟩
    rw [hset, Finset.card_singleton]; simp [h]
  · have hset : (S.powersetCard j).filter (fun T => ∀ i, ρ i ∈ specT S T i) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro T hmem'
      have hT := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hmem').1
      exact h ((hmem T (Finset.mem_filter.mp hmem').1).mp
        (Finset.mem_filter.mp hmem').2 ▸ hT.2)
    rw [hset, Finset.card_empty]; simp [h]

/-- **恰有 `j` 个未定的计数**：`S` 中恰有 `j` 个未定、其余已赋值、`S` 外任意，
    则权重和 = `C(w,j) · a^j · (b+c)^(w-j) · (a+b+c)^(v-w)`。 -/
theorem sum_weight_exactly {v : ℕ} (a b c : ℕ) (S : Finset (Fin v)) (j : ℕ) :
    (∑ ρ : Restr v, if (S.filter (fun i => ρ i = none)).card = j then wt3 a b c ρ else 0)
      = S.card.choose j * a ^ j * (b + c) ^ (S.card - j) * (a + b + c) ^ (v - S.card) := by
  classical
  -- 每个 `ρ` 唯一确定 `T = S.filter (ρ = none)`，按 `T ∈ powersetCard j` 分块
  have key : (∑ T ∈ S.powersetCard j, ∑ ρ ∈ Fintype.piFinset (specT S T), wt3 a b c ρ)
      = ∑ ρ : Restr v, if (S.filter (fun i => ρ i = none)).card = j then wt3 a b c ρ else 0 := by
    have h1 : ∀ T ∈ S.powersetCard j,
        (∑ ρ ∈ Fintype.piFinset (specT S T), wt3 a b c ρ)
          = ∑ ρ : Restr v, if (∀ i, ρ i ∈ specT S T i) then wt3 a b c ρ else 0 := by
      intro T _
      rw [← Finset.sum_filter]
      congr 1
      ext ρ
      simp [Fintype.mem_piFinset]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, filter_powersetCard_specT]
    by_cases h : (S.filter (fun i => ρ i = none)).card = j <;> simp [h]
  rw [← key]
  have h2 : ∀ T ∈ S.powersetCard j,
      (∑ ρ ∈ Fintype.piFinset (specT S T), wt3 a b c ρ)
        = a ^ j * (b + c) ^ (S.card - j) * (a + b + c) ^ (v - S.card) := by
    intro T hT
    rw [sum_weight_specT a b c S T (Finset.mem_powersetCard.mp hT).1,
      (Finset.mem_powersetCard.mp hT).2]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  ring
/-! ## §4 两条子集权重：`j = 0` 与 `j = w` -/

/-- **子集权重（全赋值版）**：`S` 上 `w` 个变元全部已赋值 ⇒ `(b+c)^w · (a+b+c)^(v-w)`。 -/
theorem sum_weight_assignedOn3 {v : ℕ} (a b c : ℕ) (S : Finset (Fin v)) :
    (∑ ρ : Restr v, if (∀ i ∈ S, ρ i ≠ none) then wt3 a b c ρ else 0)
      = (b + c) ^ S.card * (a + b + c) ^ (v - S.card) := by
  rw [show (∑ ρ : Restr v, if (∀ i ∈ S, ρ i ≠ none) then wt3 a b c ρ else 0)
      = ∑ ρ : Restr v,
          if (S.filter (fun i => ρ i = none)).card = 0 then wt3 a b c ρ else 0
    from Finset.sum_congr rfl fun ρ _ => by
      by_cases h : (∀ i ∈ S, ρ i ≠ none)
      · rw [ite_eq_left h, ite_eq_left (Finset.card_filter_eq_zero_iff.mpr h)]
      · rw [ite_eq_right h, ite_eq_right fun hc => h (Finset.card_filter_eq_zero_iff.mp hc)]]
  rw [sum_weight_exactly]
  simp

/-- **子集权重（全未定版）**：`S` 上 `w` 个变元全部未定 ⇒ `a^w · (a+b+c)^(v-w)`。 -/
theorem sum_weight_unsetOn3 {v : ℕ} (a b c : ℕ) (S : Finset (Fin v)) :
    (∑ ρ : Restr v, if (∀ i ∈ S, ρ i = none) then wt3 a b c ρ else 0)
      = a ^ S.card * (a + b + c) ^ (v - S.card) := by
  rw [show (∑ ρ : Restr v, if (∀ i ∈ S, ρ i = none) then wt3 a b c ρ else 0)
      = ∑ ρ : Restr v,
          if (S.filter (fun i => ρ i = none)).card = S.card then wt3 a b c ρ else 0
    from Finset.sum_congr rfl fun ρ _ => by
      by_cases h : (∀ i ∈ S, ρ i = none)
      · rw [ite_eq_left h, ite_eq_left (Finset.card_filter_eq_iff.mpr h)]
      · rw [ite_eq_right h, ite_eq_right fun hc => h (Finset.card_filter_eq_iff.mp hc)]]
  rw [sum_weight_exactly]
  simp
/-! ## §5 特化回旧结果与 `n = 2` 读数 -/

/-- `a = m, b = 1, c = 1` 时三元权重退回旧 `wt`。 -/
lemma wt3_one_one {v : ℕ} (m : ℕ) (ρ : Restr v) :
    wt3 m 1 1 ρ = PvsNP.HakenBiasedWeight.wt m ρ := by
  unfold wt3 PvsNP.HakenBiasedWeight.wt unsetCount trueCount falseCount
  simp

/-- **特化**：`totalWeight3 m 1 1 = totalWeight m`。 -/
theorem haken_weight_special (m v : ℕ) :
    totalWeight3 m 1 1 v = PvsNP.HakenBiasedWeight.totalWeight m v := by
  unfold totalWeight3 PvsNP.HakenBiasedWeight.totalWeight
  exact Finset.sum_congr rfl fun ρ _ => wt3_one_one m ρ

/-- 特化的读数：`= (m + 2)^v`（即 `HakenBiasedWeight.totalWeight_eq`）。 -/
theorem haken_weight_special_eq (m v : ℕ) : totalWeight3 m 1 1 v = (m + 2) ^ v := by
  rw [haken_weight_special, PvsNP.HakenBiasedWeight.totalWeight_eq]

-- `n = 2`：`v = 9`、权重 `(9,1,1)`，应等于旧 `totalWeight 9 9`；`(2,3,5)`、`v = 4` 应为 `10^4`。
#eval totalWeight3 9 1 1 9
#eval PvsNP.HakenBiasedWeight.totalWeight 9 9
#eval totalWeight3 2 3 5 4
#eval ((2 + 3 + 5 : ℕ) ^ 4)

/-- 固定前两个变元（`w = 2`）。 -/
def F4 : Finset (Fin 4) := {0, 1}

/-- 机检：总权重 `(2+3+5)^4 = 10000`。 -/
example : totalWeight3 2 3 5 4 = 10000 := by
  rw [totalWeight3_eq]; norm_num

/-- 机检：全赋值 `= 8^2 · 10^2 = 6400`。 -/
example : (∑ ρ : Restr 4, if (∀ i ∈ F4, ρ i ≠ none) then wt3 2 3 5 ρ else 0) = 6400 := by
  rw [sum_weight_assignedOn3]; norm_num [F4]

/-- 机检：全未定 `= 2^2 · 10^2 = 400`。 -/
example : (∑ ρ : Restr 4, if (∀ i ∈ F4, ρ i = none) then wt3 2 3 5 ρ else 0) = 400 := by
  rw [sum_weight_unsetOn3]; norm_num [F4]

/-- 机检：恰有 `1` 个未定 `= C(2,1) · 2 · 8 · 100 = 3200`。 -/
example : (∑ ρ : Restr 4,
    if (F4.filter (fun i => ρ i = none)).card = 1 then wt3 2 3 5 ρ else 0) = 3200 := by
  rw [sum_weight_exactly]; norm_num [F4]

end PvsNP.HakenBiasedWeightGen
