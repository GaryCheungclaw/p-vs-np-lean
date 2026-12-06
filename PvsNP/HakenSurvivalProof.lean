/-
  PvsNP/HakenSurvivalProof.lean

  ## 0. 结论先说：`ResolutionWidth.HakenSurvivalEstimate` 字面上是**假**的

  `ResolutionWidth.HakenSurvivalEstimate` 的陈述是

    `∀ v w c, w ≤ v → (∀ l∈c, l.1<v) → clauseWidth c ≤ w →
        |{ρ : 三值 | c 里没有被满足的文字}| ≤ 2^w · 3^(v-w)`。

  问题出在假设写成了 `clauseWidth c ≤ w`（宽度**上界**）。真正被计数的量
  「存活限制数」只依赖 `clauseWidth c =: cw`，且随 `cw` **增大而减小**：

    * 一条宽 `cw` 的子句，存活限制数 = `2^cw · 3^(v-cw)`（本文件 `card_surv_gen` 机检）；
    * 当 `w > cw` 时 `2^w · 3^(v-w) < 2^cw · 3^(v-cw)`，于是所需不等式反向。

  最小反例：`v = 3, w = 2, c = [(0, true)]`（`clauseWidth c = 1`）。存活限制数
  `= 2·3^(3-1) = 18`，而界 `2^2·3^(3-2) = 12`，`18 > 12`。本文件把
  `¬ HakenSurvivalEstimate` 机检成定理（`hakenSurvivalEstimate_false`）。

  ## 1. 修好的陈述（同样机检）

  把假设方向反过来 `w ≤ clauseWidth c`（「子句至少 `w` 宽」）后，命题成立，且正是
  Haken 计数真正需要的形状——「宽子句更容易被打死，存活限制数 ≤ `2^w·3^(v-w)`」。
  本文件落地：

    * `card_surv_gen`：精确等式 `|{ρ | ∀i, ρ(vs i) ≠ some(pol i)}| = 2^w·3^(v-w)`
      （`vs : Fin w ↪ Fin v`、`pol : Fin w → Bool`），纤维分解、无概率；
    * `survCount_canonical`：把它翻译成 `survCount`（`ResolutionWidth` 的 `restrictionsOn`/
      `satisfiedOn` 口径）上的精确值；
    * `survCount_le_cw`：一般子句 `survCount v c ≤ 2^cw·3^(v-cw)`（`cw = clauseWidth c`）；
    * `HakenSurvivalEstimateCorrected`：修正方向后的接口，并给出证明项。

  ## 2. 口径

  只 `import PvsNP.ResolutionWidth`，复用其 `restrictionsOn` / `satisfiedOn` /
  `clauseWidth`。`Clause = List Lit`、`Lit = ℕ × Bool`、三值状态 `Option Bool`
  （`none` = 未定，`some true/false` = 真/假）。零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/

import PvsNP.ResolutionWidth

namespace PvsNP.ResolutionWidth

open Classical
open PvsNP.ProofAnalysis

/-! ## §1 三值空间的基本计数 -/

/-- 三值字母表里「避开某个指定值」还剩 `2` 种选择。 -/
lemma card_ne (x : Option Bool) : Nat.card {o : Option Bool // o ≠ x} = 2 := by
  rw [Nat.card_eq_fintype_card]
  rcases x with _ | (_ | _) <;> decide

/-- `Fin n` 的基数（`Nat.card` 口径）。 -/
lemma card_fin' (n : ℕ) : Nat.card (Fin n) = n := by
  rw [Nat.card_eq_fintype_card]; simp

/-- 三值空间里「补集」的基数：`v - (p 成立的个数)`。 -/
lemma natCard_compl {v : ℕ} (p : Fin v → Prop) :
    Nat.card {j : Fin v // ¬ p j} = v - Nat.card {j : Fin v // p j} := by
  rw [Nat.subtype_card (Finset.univ.filter (fun j : Fin v => ¬ p j)) (by simp),
    Nat.subtype_card (Finset.univ.filter p) (by simp)]
  have h : Finset.univ.filter (fun j : Fin v => ¬ p j) = Finset.univ \ Finset.univ.filter p := by
    ext j; simp
  rw [h, ← Finset.compl_eq_univ_sdiff, Finset.card_compl]
  simp

/-- **局部计数**：`w` 个坐标各自「避开某个指定值」，共 `2^w` 个解。 -/
lemma card_surv_local (w : ℕ) (pol : Fin w → Bool) :
    Nat.card {g : Fin w → Option Bool // ∀ i, g i ≠ some (pol i)} = 2 ^ w := by
  have e : {g : Fin w → Option Bool // ∀ i, g i ≠ some (pol i)} ≃
      ((i : Fin w) → {o : Option Bool // o ≠ some (pol i)}) :=
    { toFun := fun g i => ⟨g.1 i, g.2 i⟩
      invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  calc Nat.card {g : Fin w → Option Bool // ∀ i, g i ≠ some (pol i)}
      = Nat.card ((i : Fin w) → {o : Option Bool // o ≠ some (pol i)}) := Nat.card_congr e
    _ = ∏ i, Nat.card {o : Option Bool // o ≠ some (pol i)} := Nat.card_pi
    _ = 2 ^ w := by simp

/-! ## §2 精确等式：宽 `w` 子句的存活限制数 `= 2^w · 3^(v-w)`

这是任务书第 1 条要求的「精确值」。用纤维分解：把 `Fin v` 的坐标拆成
「子句占用的 `w` 个变量 `T`」+「其余 `v-w` 个变量 `C`」；`T` 上逐坐标只剩 `2` 选，
`C` 上完全自由 `3^(v-w)`。全程是显式 `Equiv` + `Nat.card`，**不出现概率**。 -/

/-- **精确计数（第一层主结果）**：对 `vs : Fin w ↪ Fin v`、极性 `pol`，
    `{ρ | ∀i, ρ(vs i) ≠ some(pol i)}` 的基数 `= 2^w · 3^(v-w)`。 -/
theorem card_surv_gen {v w : ℕ} (vs : Fin w → Fin v) (hvs : Function.Injective vs)
    (pol : Fin w → Bool) :
    Nat.card {ρ : Fin v → Option Bool // ∀ i, ρ (vs i) ≠ some (pol i)} = 2 ^ w * 3 ^ (v - w) := by
  let p : Fin v → Prop := fun j => ∃ i, vs i = j
  have hcardT : Nat.card {j : Fin v // p j} = w := by
    have e : Fin w ≃ {j : Fin v // p j} := Equiv.ofInjective vs hvs
    rw [← Nat.card_congr e, card_fin']
  have hcardC : Nat.card {j : Fin v // ¬ p j} = v - w := by
    rw [natCard_compl p, hcardT]
  let T := {j : Fin v // p j}
  let C := {j : Fin v // ¬ p j}
  let e2 : (Fin w → Option Bool) ≃ (T → Option Bool) :=
    Equiv.arrowCongr (Equiv.ofInjective vs hvs) (Equiv.refl (Option Bool))
  have he2 : ∀ (f : Fin w → Option Bool) (i : Fin w), e2 f ⟨vs i, ⟨i, rfl⟩⟩ = f i := by
    intro f i
    exact congrArg f (Equiv.ofInjective_symm_apply hvs i)
  let P (ρ : Fin v → Option Bool) : Prop := ∀ i, ρ (vs i) ≠ some (pol i)
  let Q (g : T → Option Bool) : Prop := ∀ i, g ⟨vs i, ⟨i, rfl⟩⟩ ≠ some (pol i)
  have hsplit : Nat.card {ρ : Fin v → Option Bool // P ρ}
      = Nat.card ({g : T → Option Bool // Q g} × (C → Option Bool)) := by
    let e1 : (Fin v → Option Bool) ≃ (T → Option Bool) × (C → Option Bool) :=
      Equiv.piEquivPiSubtypeProd p (fun _ => Option Bool)
    refine Nat.card_congr ((e1.subtypeEquiv ?_).trans Equiv.prodSubtypeFstEquivSubtypeProd)
    intro ρ
    exact Iff.rfl
  rw [hsplit, Nat.card_prod]
  have hT : Nat.card {g : T → Option Bool // Q g} = 2 ^ w := by
    have key : ∀ g : T → Option Bool, ∀ i : Fin w, (e2.symm g) i = g ⟨vs i, ⟨i, rfl⟩⟩ := by
      intro g i
      have h := he2 (e2.symm g) i
      simpa using h.symm
    have e3 : {g : T → Option Bool // Q g} ≃ {f : Fin w → Option Bool // ∀ i, f i ≠ some (pol i)} := by
      refine e2.symm.subtypeEquiv (fun g => ?_)
      have key' := key g
      simp only [key']
      exact Iff.rfl
    rw [Nat.card_congr e3, card_surv_local]
  have hC : Nat.card (C → Option Bool) = 3 ^ (v - w) := by
    have hc : Nat.card C = v - w := hcardC
    have hc' : Fintype.card C = v - w := by
      rw [← Nat.card_eq_fintype_card]; exact hc
    rw [Nat.card_pi]
    simp [hc']
  rw [hT, hC]

/-! ## §3 `survCount`：把 §2 接到 `ResolutionWidth` 的 `restrictionsOn`/`satisfiedOn` 口径 -/

/-- 存活限制数：`3^v` 个三值限制里，让 `c` 里没有任何文字被满足的个数。 -/
def survCount (v : ℕ) (c : Clause) : ℕ :=
  ((restrictionsOn v).filter (fun ρ => c.any (satisfiedOn (v := v) ρ) = false)).card

/-- `survCount` 用 `Nat.card` 的等价写法（两者定义上一致）。 -/
lemma survCount_eq_card (v : ℕ) (c : Clause) :
    survCount v c = Nat.card {ρ : Fin v → Option Bool // c.any (satisfiedOn (v := v) ρ) = false} := by
  unfold survCount restrictionsOn
  rw [Nat.subtype_card (Finset.univ.filter (fun ρ => c.any (satisfiedOn (v := v) ρ) = false))]
  intro x; simp

/-- 由 `vs, pol` 生成的「每个变量一个文字」的标准子句（变量编号取 `vs i`）。 -/
def canonClause {v w : ℕ} (vs : Fin w → Fin v) (pol : Fin w → Bool) : Clause :=
  (List.finRange w).map (fun i => ((vs i).val, pol i))

/-- 标准子句上的「存活」谓词恰是逐变量避开指定值。 -/
lemma canon_any_eq_false {v w : ℕ} (vs : Fin w → Fin v) (pol : Fin w → Bool)
    (ρ : Fin v → Option Bool) :
    (canonClause vs pol).any (satisfiedOn (v := v) ρ) = false
      ↔ ∀ i, ρ (vs i) ≠ some (pol i) := by
  unfold canonClause
  rw [List.any_eq_false]
  constructor
  · intro h i
    have hl : ((vs i).val, pol i) ∈ (List.finRange w).map (fun i => ((vs i).val, pol i)) := by
      rw [List.mem_map]; exact ⟨i, List.mem_finRange i, rfl⟩
    have hh := h _ hl
    unfold satisfiedOn at hh
    simp only [dif_pos (vs i).isLt, decide_eq_true_eq] at hh
    simpa using hh
  · intro h l hl
    rw [List.mem_map] at hl
    obtain ⟨i, _, rfl⟩ := hl
    unfold satisfiedOn
    simp only [dif_pos (vs i).isLt, decide_eq_true_eq]
    simpa using h i

/-- **精确值（`survCount` 口径）**：标准子句的存活限制数 `= 2^w · 3^(v-w)`。 -/
theorem survCount_canonical {v w : ℕ} (vs : Fin w → Fin v) (hvs : Function.Injective vs)
    (pol : Fin w → Bool) :
    survCount v (canonClause vs pol) = 2 ^ w * 3 ^ (v - w) := by
  rw [survCount_eq_card]
  have hiff : ∀ ρ : Fin v → Option Bool,
      (canonClause vs pol).any (satisfiedOn (v := v) ρ) = false ↔ ∀ i, ρ (vs i) ≠ some (pol i) :=
    fun ρ => canon_any_eq_false vs pol ρ
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
  exact card_surv_gen vs hvs pol

/-! ## §4 一般子句的存活上界：`survCount v c ≤ 2^cw · 3^(v-cw)`

思路：存活条件逐文字要求「`ρ` 在该变元上避开该极性」。对 `c` 的每个变量任取一个
出现过的极性 `pol x`，「存活」蕴含「逐变量避开 `pol x`」，后者由 §2 精确计数为
`2^cw · 3^(v-cw)`。于是存活集是它的子集，取基数即得上界。 -/

/-- 子句所有文字变量都 `< v` 时，其宽度 `≤ v`。 -/
lemma clauseWidth_le_of_lt {v : ℕ} (c : Clause) (hv : ∀ l ∈ c, l.1 < v) :
    clauseWidth c ≤ v := by
  unfold clauseWidth clauseVars
  calc (c.map (fun l => l.1)).toFinset.card ≤ (Finset.range v).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [List.mem_toFinset, List.mem_map] at hx
        obtain ⟨l, hl, rfl⟩ := hx
        exact Finset.mem_range.mpr (hv l hl)
    _ = v := Finset.card_range v

/-- **一般上界**：所有文字变量 `< v` 的子句 `c`，存活限制数 `≤ 2^cw · 3^(v-cw)`，
    `cw = clauseWidth c`。 -/
theorem survCount_le_cw {v : ℕ} (c : Clause) (hv : ∀ l ∈ c, l.1 < v) :
    survCount v c ≤ 2 ^ (clauseWidth c) * 3 ^ (v - clauseWidth c) := by
  -- 变量集合 S 与其基数 cw
  let S := clauseVars c
  have hScard : S.card = clauseWidth c := rfl
  have hSv : ∀ x ∈ S, x < v := by
    intro x hx
    simp only [S, clauseVars, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    exact hv l hl
  -- 每个变量在 c 里至少有一个文字（否则不该在 S 里）
  have hmem : ∀ x ∈ S, ∃ b : Bool, (x, b) ∈ c := by
    intro x hx
    simp only [S, clauseVars, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨l, hl, hlx⟩ := hx
    refine ⟨l.2, ?_⟩
    have hl' : ((x, l.2) : ℕ × Bool) = l := by
      rw [Prod.ext_iff]; exact ⟨hlx.symm, rfl⟩
    rw [hl']; exact hl
  -- 枚举 S 为 `vs : Fin S.card → Fin v`
  let vs : Fin S.card → Fin v :=
    fun i => ⟨(S.equivFin.symm i).val, hSv _ (S.equivFin.symm i).2⟩
  have hvs : Function.Injective vs := by
    intro i j hij
    have hval : (S.equivFin.symm i).val = (S.equivFin.symm j).val := congrArg Fin.val hij
    have hs : S.equivFin.symm i = S.equivFin.symm j := Subtype.ext hval
    exact S.equivFin.symm.injective hs
  -- 逐变量取一个出现过的极性
  let pol' : Fin S.card → Bool :=
    fun i => Classical.choose (hmem _ (S.equivFin.symm i).2)
  have hLit : ∀ i, ((vs i).val, pol' i) ∈ c := by
    intro i
    exact Classical.choose_spec (hmem _ (S.equivFin.symm i).2)
  -- 存活 ⇒ 逐变量避开 `pol'`
  have hsub : ∀ ρ : Fin v → Option Bool,
      c.any (satisfiedOn (v := v) ρ) = false → (∀ i, ρ (vs i) ≠ some (pol' i)) := by
    intro ρ hρ i
    have hforall : ∀ l ∈ c, ¬ satisfiedOn (v := v) ρ l = true := (List.any_eq_false.mp hρ)
    have hl := hforall _ (hLit i)
    unfold satisfiedOn at hl
    simp only [dif_pos (vs i).isLt, decide_eq_true_eq] at hl
    simpa using hl
  -- 基数比较
  have hcard : Nat.card {ρ : Fin v → Option Bool // c.any (satisfiedOn (v := v) ρ) = false}
      ≤ Nat.card {ρ : Fin v → Option Bool // ∀ i, ρ (vs i) ≠ some (pol' i)} := by
    refine Nat.card_le_card_of_injective
      (fun x : {ρ : Fin v → Option Bool // c.any (satisfiedOn (v := v) ρ) = false} =>
        (⟨x.1, hsub x.1 x.2⟩ : {ρ : Fin v → Option Bool // ∀ i, ρ (vs i) ≠ some (pol' i)})) ?_
    intro a b hab
    exact Subtype.ext (congrArg (fun z => z.1) hab)
  have hexact : Nat.card {ρ : Fin v → Option Bool // ∀ i, ρ (vs i) ≠ some (pol' i)}
      = 2 ^ S.card * 3 ^ (v - S.card) :=
    card_surv_gen vs hvs pol'
  calc survCount v c
      = Nat.card {ρ : Fin v → Option Bool // c.any (satisfiedOn (v := v) ρ) = false} :=
        survCount_eq_card v c
    _ ≤ Nat.card {ρ : Fin v → Option Bool // ∀ i, ρ (vs i) ≠ some (pol' i)} := hcard
    _ = 2 ^ S.card * 3 ^ (v - S.card) := hexact
    _ = 2 ^ (clauseWidth c) * 3 ^ (v - clauseWidth c) := by rw [hScard]

/-- 纯算术：`2^cw·3^(v-cw)` 随 `cw` 不增，故 `w ≤ cw` 时 `2^cw·3^(v-cw) ≤ 2^w·3^(v-w)`。 -/
lemma haken_survival_antitone {v w cw : ℕ} (h : w ≤ cw) (hcw : cw ≤ v) :
    2 ^ cw * 3 ^ (v - cw) ≤ 2 ^ w * 3 ^ (v - w) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hk : w + k ≤ v := hcw
  have hstep : 2 ^ k * 3 ^ (v - (w + k)) ≤ 3 ^ k * 3 ^ (v - (w + k)) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) k)
  calc 2 ^ (w + k) * 3 ^ (v - (w + k))
      = 2 ^ w * (2 ^ k * 3 ^ (v - (w + k))) := by rw [pow_add]; ring
    _ ≤ 2 ^ w * (3 ^ k * 3 ^ (v - (w + k))) := Nat.mul_le_mul_left _ hstep
    _ = 2 ^ w * 3 ^ (v - w) := by
        rw [← pow_add]
        congr 2
        omega

/-! ## §5 修正后的接口（正方向） -/

/-- **修正版 Haken 生存估计**：假设方向改成 `w ≤ clauseWidth c`（子句至少 `w` 宽）。 -/
def HakenSurvivalEstimateCorrected : Prop :=
  ∀ (v w : ℕ) (c : Clause), (∀ l ∈ c, l.1 < v) → w ≤ clauseWidth c →
    ((restrictionsOn v).filter (fun ρ => c.any (satisfiedOn (v := v) ρ) = false)).card
      ≤ 2 ^ w * 3 ^ (v - w)

/-- **修正版成立**（机检）：由 §4 的一般上界 + 算术单调性。 -/
theorem hakenSurvivalEstimateCorrected_holds : HakenSurvivalEstimateCorrected := by
  intro v w c hv hw
  have hb := survCount_le_cw c hv
  have hcv : clauseWidth c ≤ v := clauseWidth_le_of_lt c hv
  exact le_trans hb (haken_survival_antitone hw hcv)

/-! ## §6 字面接口的反例：`HakenSurvivalEstimate` 是假的 -/

/-- 反例子句：单文字 `(x₀ = true)`，宽度 `1`。 -/
def cex : Clause := [(0, true)]

/-- 反例计数：`v = 3` 时存活限制数 `= 2·3² = 18`。 -/
theorem cex_count : survCount 3 cex = 18 := by native_decide

/-- 字面接口给的界：`v = 3, w = 2` 时 `2²·3¹ = 12`。 -/
theorem cex_rhs : 2 ^ 2 * 3 ^ (3 - 2) = 12 := by norm_num

/-- **主结论（诚实版）**：`ResolutionWidth.HakenSurvivalEstimate` 字面上**不成立**。
    `v=3, w=2, c=[(0,true)]`：假设全满足（`clauseWidth c = 1 ≤ 2`），但结论要求
    `18 ≤ 12`。 -/
theorem hakenSurvivalEstimate_false : ¬ HakenSurvivalEstimate := by
  intro h
  have hbounds : survCount 3 cex ≤ 2 ^ 2 * 3 ^ (3 - 2) := by
    have hinst := h 3 2 cex (by decide)
      (by intro l hl; simp [cex] at hl; subst hl; simp) (by decide)
    simpa [survCount] using hinst
  rw [cex_count, cex_rhs] at hbounds
  omega

/-! ## §7 `#eval` 读数 -/

-- 精确值：v=3, w=2 的标准子句 [(0,true),(1,true)] → 2^2·3^1 = 12
#eval (survCount 3 [(0, true), (1, true)], 2 ^ 2 * 3 ^ (3 - 2))
-- 精确值：v=4, w=1 的标准子句 [(0,true)] → 2^1·3^3 = 54
#eval (survCount 4 [(0, true)], 2 ^ 1 * 3 ^ (4 - 1))
-- 反例：v=3, w=2，但 c 宽 1 → 实际 18，字面界 12（不等号反向）
#eval (survCount 3 [(0, true)], 2 ^ 2 * 3 ^ (3 - 2))

end PvsNP.ResolutionWidth
