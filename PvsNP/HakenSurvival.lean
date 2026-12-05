/-
  PvsNP/HakenSurvival.lean — Haken 路线的计数件：随机 restriction 下宽子句的生存估计

  ## 0. 做什么

  Haken 1985 用「关键赋值 + 测度下降 + restriction 树归纳」证 PHP 反驳的 size 下界
  `2^Ω(n)`。第一层是纯计数：随机三值限制下，宽 `w` 子句**存活**（无文字被满足）的
  概率 ≤ `(2/3)^w`；于是存活子句数的期望 ≤ `|φ|·(2/3)^w`，再由 union bound 得到
  「存在一个限制把所有宽子句都打死」。本文件只做这一层，全部落在显式 Finset /
  `Nat.card` 计数上，不引入测度论。

  ## 1. 分布选择（诚实条款）

  任务书原话「1/2 未定、1/4 真、1/4 假」下，`w` 文字子句不被满足的概率是 `(3/4)^w`：
  `w = 2` 时 `9/16 > 4/9 = (2/3)^2`，**拿不到** `2^w/3^w`。真正给出 `(2/3)^w` 的是
  三值等概率（每变量 1/3-1/3-1/3，共 `3^v` 个限制）：每个变量只许落在「未定 或
  证伪」两态，存活限制数 `= 2^w·3^(v-w)`，总数 `3^v`，比值恰为 `(2/3)^w`。
  任务书允许「或等价的三值分布」，故主线用均匀三值空间；§7 把原分布的权也定义出来，
  算出单变量「不被满足」= `3/4`（与 `2/3` 是个实打实的 `≠`）。

  ## 2. 主结果

  * `card_surv_gen`（计数定理，精确等式）：存活限制数 `= 2^w * 3^(v-w)`（`vs` 单射）。
  * `pow_mul_le_pow`：机检的计数不等式 `2^w * 3^(v-w) ≤ 3^v`。
  * `probOf_survives`：`probOf v (survives c) = (2/3)^c.w`。
  * `expectedSurviving_le`：`E[存活子句数] ≤ |φ| * (2/3)^w`。
  * `probOf_exists_le`：整张 CNF 的有限 union bound。
  * `exists_restriction_kills`：`|φ|·(2/3)^w < 1` ⇒ 存在 `ρ` 使所有宽 ≥ w 子句不存活。

  ## 3. 没做的

  没有把 restriction 作用到**反驳**上（resolution 树 / 测度下降 / size 下界本身）；
  只用 `probOf_compl` 与 `exists_of_probOf_pos` 两条有限计数事实代替概率论公理。
  零 `sorry` / 零 `admit` / 零新 `axiom`。
-/

import Mathlib

set_option linter.style.haveILetI false

namespace PvsNP.HakenSurvival

open Classical

/-! ## §1 限制空间：三值赋值 `Option Bool`（`none` = 未定） -/

/-- 单变量的三值状态：`none` = 未定，`some true` = 真，`some false` = 假。 -/
abbrev RV := Option Bool

/-- 三值字母表大小：`3`。 -/
lemma card_RV : Nat.card RV = 3 := by rw [Nat.card_eq_fintype_card]; rfl

/-- 整个限制空间 `Fin v → RV` 的大小：`3^v`。 -/
lemma card_space (v : ℕ) : Nat.card (Fin v → RV) = 3 ^ v := by rw [Nat.card_pi]; simp

/-- `Fin n` 的大小。 -/
lemma card_fin (n : ℕ) : Nat.card (Fin n) = n := by rw [Nat.card_eq_fintype_card]; simp

/-- 固定一个变量后，「避开某个指定值」还剩 `2` 种选择。 -/
lemma card_ne (x : RV) : Nat.card {o : RV // o ≠ x} = 2 := by
  rw [Nat.card_eq_fintype_card]; rcases x with _ | (_ | _) <;> decide

/-- 三值空间里的「补集」计数：`v - (p 的个数)`。 -/
lemma natCard_compl {v : ℕ} (p : Fin v → Prop) :
    Nat.card {j : Fin v // ¬ p j} = v - Nat.card {j : Fin v // p j} := by
  rw [Nat.subtype_card (Finset.univ.filter (fun j : Fin v => ¬ p j)) (by simp),
    Nat.subtype_card (Finset.univ.filter p) (by simp)]
  have h : Finset.univ.filter (fun j : Fin v => ¬ p j) = Finset.univ \ Finset.univ.filter p := by
    ext j; simp
  rw [h, ← Finset.compl_eq_univ_sdiff, Finset.card_compl]
  simp

/-! ## §2 子句编码与「存活」谓词 -/

/-- 一条子句：`w` 个**互异**变量（`vars` + 单射证明）+ 每个文字的极性。 -/
structure Clause (v : ℕ) where
  w : ℕ
  vars : Fin w → Fin v
  inj : Function.Injective vars
  pol : Fin w → Bool

/-- 子句被 `ρ` 满足：某个文字取到满足值（正文字取真、负文字取假）。 -/
def satisfied {v : ℕ} (ρ : Fin v → RV) (c : Clause v) : Prop :=
  ∃ i, ρ (c.vars i) = some (c.pol i)

/-- 子句**存活**：没有任何文字被满足。 -/
def survives {v : ℕ} (ρ : Fin v → RV) (c : Clause v) : Prop :=
  ∀ i, ρ (c.vars i) ≠ some (c.pol i)

lemma survives_iff_not_satisfied {v : ℕ} (ρ : Fin v → RV) (c : Clause v) :
    survives ρ c ↔ ¬ satisfied ρ c :=
  ⟨fun h ⟨i, hi⟩ => h i hi, fun h i hi => h ⟨i, hi⟩⟩

/-- 子句宽度不超过变量总数（`Fin w ↪ Fin v`）。 -/
lemma card_le_of_clause {v : ℕ} (c : Clause v) : c.w ≤ v := by
  have h := Nat.card_le_card_of_injective c.vars c.inj
  simpa [card_fin] using h

/-! ## §3 计数：局部（w 个变量）与全局（v 个变量） -/

/-- 局部计数：`w` 个变量上逐坐标避开指定值，共 `2^w` 个解。 -/
lemma card_surv_local (w : ℕ) (pol : Fin w → Bool) :
    Nat.card {g : Fin w → RV // ∀ i, g i ≠ some (pol i)} = 2 ^ w := by
  have e : {g : Fin w → RV // ∀ i, g i ≠ some (pol i)} ≃
      ((i : Fin w) → {o : RV // o ≠ some (pol i)}) :=
    { toFun := fun g i => ⟨g.1 i, g.2 i⟩
      invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  calc Nat.card {g : Fin w → RV // ∀ i, g i ≠ some (pol i)}
      = Nat.card ((i : Fin w) → {o : RV // o ≠ some (pol i)}) := Nat.card_congr e
    _ = ∏ i, Nat.card {o : RV // o ≠ some (pol i)} := Nat.card_pi
    _ = 2 ^ w := by simp

/-- **计数定理（第一层主结果，精确等式）**：在 `v` 个变量的三值空间里，
    一条变量为 `vs`、极性为 `pol` 的宽 `w` 子句的存活限制数 = `2^w · 3^(v-w)`。 -/
theorem card_surv_gen {v w : ℕ} (vs : Fin w → Fin v) (hvs : Function.Injective vs)
    (pol : Fin w → Bool) :
    Nat.card {ρ : Fin v → RV // ∀ i, ρ (vs i) ≠ some (pol i)} = 2 ^ w * 3 ^ (v - w) := by
  let p : Fin v → Prop := fun j => ∃ i, vs i = j
  have hcardT : Nat.card {j : Fin v // p j} = w := by
    have e : Fin w ≃ {j : Fin v // p j} := Equiv.ofInjective vs hvs
    rw [← Nat.card_congr e, card_fin]
  have hcardC : Nat.card {j : Fin v // ¬ p j} = v - w := by
    rw [natCard_compl p, hcardT]
  let T := {j : Fin v // p j}
  let C := {j : Fin v // ¬ p j}
  -- 把 `Fin v` 的坐标拆成「子句变量 T」+「其余 C」，并把 T 按 `vs` 重标成 `Fin w`
  let e2 : (Fin w → RV) ≃ (T → RV) :=
    Equiv.arrowCongr (Equiv.ofInjective vs hvs) (Equiv.refl RV)
  have he2 : ∀ (f : Fin w → RV) (i : Fin w), e2 f ⟨vs i, ⟨i, rfl⟩⟩ = f i := by
    intro f i
    exact congrArg f (Equiv.ofInjective_symm_apply hvs i)
  let P (ρ : Fin v → RV) : Prop := ∀ i, ρ (vs i) ≠ some (pol i)
  let Q (g : T → RV) : Prop := ∀ i, g ⟨vs i, ⟨i, rfl⟩⟩ ≠ some (pol i)
  have hsplit : Nat.card {ρ : Fin v → RV // P ρ}
      = Nat.card ({g : T → RV // Q g} × (C → RV)) := by
    let e1 : (Fin v → RV) ≃ (T → RV) × (C → RV) :=
      Equiv.piEquivPiSubtypeProd p (fun _ => RV)
    refine Nat.card_congr ((e1.subtypeEquiv ?_).trans Equiv.prodSubtypeFstEquivSubtypeProd)
    intro ρ
    exact Iff.rfl
  rw [hsplit, Nat.card_prod]
  have hT : Nat.card {g : T → RV // Q g} = 2 ^ w := by
    have key : ∀ g : T → RV, ∀ i : Fin w, (e2.symm g) i = g ⟨vs i, ⟨i, rfl⟩⟩ := by
      intro g i
      have h := he2 (e2.symm g) i
      simpa using h.symm
    have e3 : {g : T → RV // Q g} ≃ {f : Fin w → RV // ∀ i, f i ≠ some (pol i)} := by
      refine e2.symm.subtypeEquiv (fun g => ?_)
      have key' := key g
      simp only [key']
      exact Iff.rfl
    rw [Nat.card_congr e3, card_surv_local]
  have hC : Nat.card (C → RV) = 3 ^ (v - w) := by
    have hc : Nat.card C = v - w := hcardC
    have hc' : Fintype.card C = v - w := by
      rw [← Nat.card_eq_fintype_card]
      exact hc
    rw [Nat.card_pi]
    simp [hc']
  rw [hT, hC]

/-- 机检的计数不等式（任务书要求的那条）：`2^w · 3^(v-w) ≤ 3^v`。 -/
theorem pow_mul_le_pow {v w : ℕ} (h : w ≤ v) : 2 ^ w * 3 ^ (v - w) ≤ 3 ^ v := by
  have h1 : 2 ^ w ≤ 3 ^ w := Nat.pow_le_pow_left (by norm_num) w
  calc 2 ^ w * 3 ^ (v - w) ≤ 3 ^ w * 3 ^ (v - w) := Nat.mul_le_mul_right _ h1
    _ = 3 ^ v := by rw [← pow_add, Nat.add_sub_cancel' h]

/-! ## §4 概率：`probOf`（显式计数 / `3^v`） -/

/-- 均匀三值空间上的概率：存活限制数 / `3^v`。用 `Nat.card` 取值，
    再用 `probOf_eq_filter` 落回显式 Finset 计数。 -/
noncomputable def probOf (v : ℕ) (P : (Fin v → RV) → Prop) : ℚ :=
  (Nat.card {ρ : Fin v → RV // P ρ} : ℚ) / 3 ^ v

/-- `Nat.card` 与显式 Finset 计数一致。 -/
lemma natCard_eq_filter (v : ℕ) (P : (Fin v → RV) → Prop) :
    Nat.card {ρ : Fin v → RV // P ρ} = (Finset.univ.filter P).card :=
  Nat.subtype_card (Finset.univ.filter P) (fun ρ => by simp)

/-- `probOf` 就是「显式 Finset 的计数比」。 -/
lemma probOf_eq_filter (v : ℕ) (P : (Fin v → RV) → Prop) :
    probOf v P = ((Finset.univ.filter P).card : ℚ) / 3 ^ v := by
  rw [probOf, natCard_eq_filter]

/-- **单条子句的生存概率**：`(2/3)^w`。 -/
theorem probOf_survives {v : ℕ} (c : Clause v) :
    probOf v (fun ρ => survives ρ c) = (2 / 3) ^ c.w := by
  have hw : c.w ≤ v := card_le_of_clause c
  have hcard : Nat.card {ρ : Fin v → RV // survives ρ c} = 2 ^ c.w * 3 ^ (v - c.w) := by
    have h := card_surv_gen c.vars c.inj c.pol
    simpa [survives] using h
  simp only [probOf, hcard]
  -- 剩下纯算术：`(2^w · 3^(v-w)) / 3^v = (2/3)^w`
  have h3 : (3 : ℚ) ^ v = (3 : ℚ) ^ c.w * (3 : ℚ) ^ (v - c.w) := by
    rw [← pow_add, Nat.add_sub_cancel' hw]
  rw [h3]
  push_cast
  rw [mul_div_mul_right _ _ (by positivity : (3 : ℚ) ^ (v - c.w) ≠ 0)]
  rw [← div_pow]

/-- 一步：`(2/3)^(n+1) ≤ (2/3)^n`。 -/
lemma pow_two_thirds_succ (n : ℕ) : (2 / 3 : ℚ) ^ (n + 1) ≤ (2 / 3) ^ n := by
  rw [pow_succ]
  calc (2 / 3 : ℚ) ^ n * (2 / 3) ≤ (2 / 3) ^ n * 1 :=
        mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ = (2 / 3) ^ n := by ring

/-- `(2/3)^n` 随 `n` 单调不增（宽子句的生存概率更小）。 -/
lemma pow_two_thirds_anti {w W : ℕ} (h : w ≤ W) : (2 / 3 : ℚ) ^ W ≤ (2 / 3) ^ w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
      calc (2 / 3 : ℚ) ^ (w + (k + 1)) = (2 / 3) ^ ((w + k) + 1) := by ring_nf
        _ ≤ (2 / 3) ^ (w + k) := pow_two_thirds_succ _
        _ ≤ (2 / 3) ^ w := ih

/-! ## §5 期望界 -/

/-- 存活子句数的期望。 -/
noncomputable def expectedSurviving (v : ℕ) (φ : Finset (Clause v)) : ℚ :=
  ∑ c ∈ φ, probOf v (fun ρ => survives ρ c)

/-- **期望界**：若 `φ` 里每条子句的宽都 ≥ `w`，则 `E[存活子句数] ≤ |φ| · (2/3)^w`。 -/
theorem expectedSurviving_le {v w : ℕ} (φ : Finset (Clause v))
    (hφ : ∀ c ∈ φ, w ≤ c.w) :
    expectedSurviving v φ ≤ φ.card * (2 / 3) ^ w := by
  have hterm : ∀ c ∈ φ, probOf v (fun ρ => survives ρ c) ≤ (2 / 3) ^ w := by
    intro c hc
    rw [probOf_survives]
    exact pow_two_thirds_anti (hφ c hc)
  calc expectedSurviving v φ
      = ∑ c ∈ φ, probOf v (fun ρ => survives ρ c) := rfl
    _ ≤ ∑ _c ∈ φ, (2 / 3) ^ w := Finset.sum_le_sum hterm
    _ = φ.card * (2 / 3) ^ w := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ## §6 并集界与存在性 -/

/-- 事件包含 ⇒ 概率单调（单射进 `Nat.card` 单调）。 -/
lemma probOf_mono {v : ℕ} {P Q : (Fin v → RV) → Prop} (h : ∀ ρ, P ρ → Q ρ) :
    probOf v P ≤ probOf v Q := by
  have hcard : Nat.card {ρ : Fin v → RV // P ρ} ≤ Nat.card {ρ : Fin v → RV // Q ρ} :=
    Nat.card_le_card_of_injective (fun x : {ρ : Fin v → RV // P ρ} =>
      (⟨x.1, h x.1 x.2⟩ : {ρ : Fin v → RV // Q ρ})) (by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
        exact Subtype.ext (congrArg (fun z : {ρ : Fin v → RV // Q ρ} => z.1) hab))
  rw [probOf, probOf, div_le_div_iff_of_pos_right (by positivity : (0 : ℚ) < 3 ^ v)]
  exact_mod_cast hcard

/-- 两事件的次可加性（有限 union bound 的两项版）。 -/
lemma probOf_union_le (v : ℕ) (P Q : (Fin v → RV) → Prop) :
    probOf v (fun ρ => P ρ ∨ Q ρ) ≤ probOf v P + probOf v Q := by
  letI dPQ : DecidablePred (fun ρ : Fin v → RV => P ρ ∨ Q ρ) :=
    fun ρ => Classical.propDecidable _
  letI dP : DecidablePred P := fun ρ => Classical.propDecidable _
  letI dQ : DecidablePred Q := fun ρ => Classical.propDecidable _
  have hPQ : Nat.card {ρ : Fin v → RV // P ρ ∨ Q ρ}
      = (Finset.univ.filter (fun ρ => P ρ ∨ Q ρ)).card :=
    Nat.subtype_card (Finset.univ.filter (fun ρ => P ρ ∨ Q ρ)) (fun ρ => by simp)
  have hP : Nat.card {ρ : Fin v → RV // P ρ} = (Finset.univ.filter P).card :=
    Nat.subtype_card (Finset.univ.filter P) (fun ρ => by simp)
  have hQ : Nat.card {ρ : Fin v → RV // Q ρ} = (Finset.univ.filter Q).card :=
    Nat.subtype_card (Finset.univ.filter Q) (fun ρ => by simp)
  have hsub : (Finset.univ.filter (fun ρ => P ρ ∨ Q ρ)) ⊆
      Finset.univ.filter P ∪ Finset.univ.filter Q := by
    intro x hx
    simpa using hx
  have h3 : Nat.card {ρ : Fin v → RV // P ρ ∨ Q ρ}
      ≤ Nat.card {ρ : Fin v → RV // P ρ} + Nat.card {ρ : Fin v → RV // Q ρ} := by
    rw [hPQ, hP, hQ]
    calc (Finset.univ.filter (fun ρ => P ρ ∨ Q ρ)).card
        ≤ (Finset.univ.filter P ∪ Finset.univ.filter Q).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter P).card + (Finset.univ.filter Q).card := Finset.card_union_le _ _
  rw [probOf, probOf, probOf, ← add_div,
    div_le_div_iff_of_pos_right (by positivity : (0 : ℚ) < 3 ^ v)]
  exact_mod_cast h3

/-- 整张 CNF 的有限 union bound：某条子句存活的概率 ≤ 各条存活概率之和。 -/
theorem probOf_exists_le (v : ℕ) (φ : Finset (Clause v)) :
    probOf v (fun ρ => ∃ c ∈ φ, survives ρ c)
      ≤ ∑ c ∈ φ, probOf v (fun ρ => survives ρ c) := by
  induction φ using Finset.induction_on with
  | empty => simp [probOf]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hstep : probOf v (fun ρ => ∃ c ∈ insert a s, survives ρ c)
          ≤ probOf v (fun ρ => survives ρ a ∨ ∃ c ∈ s, survives ρ c) := by
        refine probOf_mono (fun ρ h => ?_)
        obtain ⟨c, hc, hs⟩ := h
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact Or.inl hs
        · exact Or.inr ⟨c, hc, hs⟩
      calc probOf v (fun ρ => ∃ c ∈ insert a s, survives ρ c)
          ≤ probOf v (fun ρ => survives ρ a ∨ ∃ c ∈ s, survives ρ c) := hstep
        _ ≤ probOf v (fun ρ => survives ρ a)
              + probOf v (fun ρ => ∃ c ∈ s, survives ρ c) := probOf_union_le _ _ _
        _ ≤ probOf v (fun ρ => survives ρ a) + ∑ c ∈ s, probOf v (fun ρ => survives ρ c) := by
            linarith [ih]

/-- 补事件：`P` 与 `¬P` 的概率和为 1（`{P} ⊕ {¬P} ≃` 全空间）。 -/
lemma probOf_add_compl (v : ℕ) (P : (Fin v → RV) → Prop) :
    probOf v P + probOf v (fun ρ => ¬ P ρ) = 1 := by
  have e : {ρ : Fin v → RV // P ρ} ⊕ {ρ : Fin v → RV // ¬ P ρ} ≃ (Fin v → RV) :=
  { toFun := fun s => match s with
      | Sum.inl x => x.1
      | Sum.inr x => x.1
    invFun := fun ρ =>
      if h : P ρ then Sum.inl (⟨ρ, h⟩ : {ρ : Fin v → RV // P ρ})
      else Sum.inr (⟨ρ, h⟩ : {ρ : Fin v → RV // ¬ P ρ})
    left_inv := by rintro (⟨ρ, h⟩ | ⟨ρ, h⟩) <;> simp [h]
    right_inv := fun ρ => by by_cases h : P ρ <;> simp [h] }
  have hcard : Nat.card {ρ : Fin v → RV // P ρ} + Nat.card {ρ : Fin v → RV // ¬ P ρ} = 3 ^ v := by
    rw [← Nat.card_sum, Nat.card_congr e, Nat.card_pi]
    simp
  have hcast : ((Nat.card {ρ : Fin v → RV // P ρ} : ℚ)
      + (Nat.card {ρ : Fin v → RV // ¬ P ρ} : ℚ)) = 3 ^ v := by
    rw [← Nat.cast_add, hcard, Nat.cast_pow, Nat.cast_ofNat]
  rw [probOf, probOf, ← add_div, hcast]
  exact div_self (by positivity)

lemma probOf_compl (v : ℕ) (P : (Fin v → RV) → Prop) :
    probOf v (fun ρ => ¬ P ρ) = 1 - probOf v P := by
  linarith [probOf_add_compl v P]

/-- 概率为正 ⇒ 事件非空（有限空间上的计数事实）。 -/
lemma exists_of_probOf_pos {v : ℕ} {P : (Fin v → RV) → Prop} (h : 0 < probOf v P) :
    ∃ ρ, P ρ := by
  have hd : (0 : ℚ) < 3 ^ v := by positivity
  have hpos : (0 : ℚ) < (Nat.card {ρ : Fin v → RV // P ρ} : ℚ) := by
    rw [probOf] at h
    exact (div_pos_iff_of_pos_right hd).1 h
  have hnat : 0 < Nat.card {ρ : Fin v → RV // P ρ} := Nat.cast_pos.1 hpos
  have hne : Nat.card {ρ : Fin v → RV // P ρ} ≠ 0 := by omega
  obtain ⟨⟨ρ, hρ⟩⟩ := (Nat.card_ne_zero.1 hne).1
  exact ⟨ρ, hρ⟩

/-- **Haken 第一层的收口**：若 `|φ| · (2/3)^w < 1`，则存在限制 `ρ`，
    使 `φ` 中每条宽 ≥ `w` 的子句都**不存活**。 -/
theorem exists_restriction_kills {v w : ℕ} (φ : Finset (Clause v))
    (hφ : ∀ c ∈ φ, w ≤ c.w) (hsmall : (φ.card : ℚ) * (2 / 3) ^ w < 1) :
    ∃ ρ : Fin v → RV, ∀ c ∈ φ, ¬ survives ρ c := by
  have hupper : probOf v (fun ρ => ∃ c ∈ φ, survives ρ c) < 1 :=
    lt_of_le_of_lt (le_trans (probOf_exists_le v φ) (expectedSurviving_le φ hφ)) hsmall
  have hpos : 0 < probOf v (fun ρ => ¬ ∃ c ∈ φ, survives ρ c) := by
    rw [probOf_compl]
    linarith
  obtain ⟨ρ, hρ⟩ := exists_of_probOf_pos hpos
  exact ⟨ρ, fun c hc hs => hρ ⟨c, hc, hs⟩⟩

/-! ## §7 对照：`(1/2, 1/4, 1/4)` 分布给出 `3/4`，不是 `2/3` -/

/-- 任务书原分布的权：未定 `1/2`（两「份」），真/假各 `1/4`。 -/
def wt (o : RV) : ℚ :=
  match o with
  | none => 1 / 2
  | some _ => 1 / 4

/-- 三个状态的权加起来 = 1。 -/
lemma wt_sum : (∑ o : RV, wt o) = 1 := by
  rw [show (Finset.univ : Finset RV) = {none, some true, some false} from by decide]
  simp [wt]
  norm_num

/-- 单变量「不被某文字满足」（未定 或 证伪）的权 = `3/4`。 -/
lemma wt_survive_one (b : Bool) : (∑ o ∈ Finset.univ.erase (some b), wt o) = 3 / 4 := by
  have h1 : Finset.univ.erase (some b) = ({none, some (!b)} : Finset RV) := by
    cases b <;> decide
  rw [h1]
  simp [wt]
  norm_num

/-- 具体数值对照：`w = 2` 时 `(2/3)^2 = 4/9` 而 `(3/4)^2 = 9/16`，严格更大。 -/
lemma wt_vs_uniform : (2 / 3 : ℚ) ^ 2 = 4 / 9 ∧ (3 / 4 : ℚ) ^ 2 = 9 / 16 ∧
    (4 / 9 : ℚ) < 9 / 16 := by
  norm_num

/-! ## §8 非平凡实例检查（防空真） -/

/-- `v = 2`、单条宽 2 子句（两个正文字）：`|φ|·(2/3)^2 = 4/9 < 1`，收口给出
    一个真实的限制 `ρ` 使该子句不存活。 -/
example : ∃ ρ : Fin 2 → RV, ¬ survives ρ (⟨2, id, fun _ _ h => h, fun _ => true⟩ : Clause 2) := by
  have h := exists_restriction_kills (v := 2) (w := 2)
    (φ := {⟨2, id, fun _ _ h => h, fun _ => true⟩})
    (by intro c hc; simp only [Finset.mem_singleton] at hc; subst hc; norm_num)
    (by norm_num)
  obtain ⟨ρ, hρ⟩ := h
  exact ⟨ρ, hρ _ (by simp)⟩

end PvsNP.HakenSurvival
