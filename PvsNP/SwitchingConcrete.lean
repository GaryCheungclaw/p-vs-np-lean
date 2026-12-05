/-
  PvsNP/SwitchingConcrete.lean — switching lemma 概率核：把 `badWeight_le_sum` 的
  「项数 × 指数衰减」两步接成**初等数值界**

  `SurvivalUnionBound.survival_prob_le` 给的是 `坏权重 ≤ |d| · (1-p/2)^t`，
  这里补上两件事（都只用初等有理数，不碰 `Real.exp/log`）：

  1. **项数控制**（`dnf_count_le`）：宽 ≤ `s` 的 DNF 在 `k` 个变量上互不等价的项
     最多 `Σ_{j≤s} C(k,j)·2^j`（选 `j` 个坐标 + 选正负号）。注意 `Term` 的 `pol`
     是全函数，直接数 `Term` 是无穷的；所以按「规范化」代表元（支撑集外取值恒 `false`）
     计数 —— 这才是「互不等价的项」的精确计数。
  2. **指数衰减的初等界**（`one_sub_pow_le`）：`(1-q)^t ≤ 1/(1+t·q)`（`0 ≤ q ≤ 1`），
     用 `(1-q)^t(1+tq) ≤ 1` 的初等归纳（Bernoulli 的乘法形式）证。
  3. **合成**（`bad_weight_concrete` / `bad_weight_len_le`）。
  4. **具体数值**（§4，`norm_num` 收尾）。

  ⚠️ 老实说：`Σ_{j≤s} C(n,j)2^j` 这个全局并集界很粗 —— 对完整 DNF（`s ≈ n`）它
  总是 ≫ 1（要 `t ≳ 项数` 才可能 < 1，而 `t < n`），所以真 switching lemma 必须用
  「逐项条件概率」而不是这一条全局界。本文件只把题面要求的初等控制接上，不假装它
  已经能给出非平凡的概率界（§4 两个例子分别说明「粗界真空」与「短表非真空」）。

  零 `sorry` / `admit` / 新 `axiom`；不用 `native_decide`。
-/

import PvsNP.SurvivalUnionBound

namespace PvsNP.SwitchingConcrete

open Finset
open scoped BigOperators

set_option linter.unusedVariables false

/-! ## §1 项数的组合上界 -/

/-- 规范化项：支撑集 + 全坐标取值。（`Finset (Fin k) × (Fin k → Bool)` 自带 Fintype。） -/
abbrev CTerm (k : ℕ) := Finset (Fin k) × (Fin k → Bool)

/-- 规范化：支撑集外的坐标取值一律 `false`（每个等价类选唯一代表元）。 -/
def CNorm {k : ℕ} (T : CTerm k) : Prop := ∀ i, i ∉ T.1 → T.2 i = false

/-- `CNorm` 的可判定性（有限全称；`Fintype.decidableForallFintype` 不是默认实例）。 -/
instance decCNorm {k : ℕ} (T : CTerm k) : Decidable (CNorm T) :=
  Fintype.decidableForallFintype

/-- 宽度 = 支撑集大小。 -/
def CWidth {k : ℕ} (T : CTerm k) : ℕ := T.1.card

/-- 规范化项由「支撑集 + 支撑集上的取值」唯一决定。 -/
theorem cterm_eq_of_supp_eq_of_agree {k : ℕ} {T T' : CTerm k} (h : T.1 = T'.1)
    (hN : CNorm T) (hN' : CNorm T') (hfun : ∀ i, i ∈ T.1 → T.2 i = T'.2 i) : T = T' := by
  refine Prod.ext h ?_
  funext i
  by_cases hi : i ∈ T.1
  · exact hfun i hi
  · have hi' : i ∉ T'.1 := by rw [← h]; exact hi
    rw [hN i hi, hN' i hi']

/-- **单个支撑集的纤维上界**：固定支撑集 `u` 的规范化项至多 `2^u.card` 个。 -/
theorem card_fiber_le {k : ℕ} (u : Finset (Fin k)) :
    ((Finset.univ : Finset (CTerm k)).filter
      (fun (T : CTerm k) => T.1 = u ∧ CNorm T)).card ≤ 2 ^ u.card := by
  classical
  set F : Finset (CTerm k) :=
    (Finset.univ.filter (fun (T : CTerm k) => T.1 = u ∧ CNorm T)) with hF
  have hmem : ∀ T ∈ F, T.1 = u ∧ CNorm T := by
    intro T hT
    simpa only [hF, Finset.mem_filter, Finset.mem_univ, true_and] using hT
  have hinj : (F : Set (CTerm k)).InjOn (fun T => fun i : u => T.2 i.1) := by
    intro T hT T' hT' heq
    obtain ⟨h1, hN⟩ := hmem T hT
    obtain ⟨h1', hN'⟩ := hmem T' hT'
    refine cterm_eq_of_supp_eq_of_agree (h1.trans h1'.symm) hN hN' (fun i hi => ?_)
    have := congrFun heq ⟨i, h1 ▸ hi⟩
    simpa using this
  have hcard : F.card ≤ (Finset.univ : Finset (u → Bool)).card :=
    Finset.card_le_card_of_injOn _ (fun T _ => Finset.mem_univ _) hinj
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hcard
  exact hcard

/-- **定理 1（项数控制）**：宽 ≤ `s` 的规范化项在 `k` 个变量上至多
    `Σ_{j≤s} C(k,j)·2^j` 个（= 选 `j` 个坐标 × 选正负号，再对 `j` 求和）。 -/
theorem dnf_count_le (k s : ℕ) :
    ((Finset.univ : Finset (CTerm k)).filter
      (fun (T : CTerm k) => T.1.card ≤ s ∧ CNorm T)).card
      ≤ ∑ j ∈ Finset.range (s + 1), k.choose j * 2 ^ j := by
  classical
  set F : Finset (CTerm k) :=
    Finset.univ.filter (fun (T : CTerm k) => T.1.card ≤ s ∧ CNorm T) with hF
  set U : Finset (Finset (Fin k)) :=
    Finset.univ.filter (fun u : Finset (Fin k) => u.card ≤ s) with hU
  -- 按支撑集分纤维
  have hmaps : (F : Set (CTerm k)).MapsTo (fun T => T.1) U := by
    intro T hT
    rw [hF] at hT
    have h1 : T.1.card ≤ s := (Finset.mem_filter.mp hT).2.1
    rw [hU]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
  have hstep1 : F.card = ∑ u ∈ U, (F.filter (fun (T : CTerm k) => T.1 = u)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  -- 每个纤维 ≤ 2^(u.card)
  have hstep2 : ∑ u ∈ U, (F.filter (fun (T : CTerm k) => T.1 = u)).card ≤ ∑ u ∈ U, 2 ^ u.card := by
    refine Finset.sum_le_sum (fun u _ => ?_)
    refine le_trans (Finset.card_le_card ?_) (card_fiber_le u)
    intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    obtain ⟨hTF, hTu⟩ := hT
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hTF
    exact ⟨hTu, hTF.2⟩
  -- 按 card 再分纤维，换成 `Σ_j (#{card = j}) · 2^j`
  have hstep3 : ∑ u ∈ U, 2 ^ u.card
      = ∑ j ∈ Finset.range (s + 1),
          (Finset.univ.filter (fun u : Finset (Fin k) => u.card = j)).card * 2 ^ j := by
    rw [← Finset.sum_fiberwise_of_maps_to'
      (g := fun u : Finset (Fin k) => u.card) (s := U) (t := Finset.range (s + 1))
      (fun u hu => by
        simp only [hU, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [Finset.mem_range]
        omega)]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjle : j ≤ s := by
      simp only [Finset.mem_range] at hj
      omega
    have hsub : U.filter (fun u => u.card = j)
        = Finset.univ.filter (fun u : Finset (Fin k) => u.card = j) := by
      ext u
      simp only [hU, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨-, hc⟩; exact hc
      · intro hc
        exact ⟨by omega, hc⟩
    rw [hsub, Finset.sum_const, smul_eq_mul]
  -- 纤维大小 = C(k,j)
  have hchoose : ∀ j, (Finset.univ.filter (fun u : Finset (Fin k) => u.card = j)).card
      = k.choose j := by
    intro j
    have h1 : (Finset.univ.filter (fun u : Finset (Fin k) => u.card = j))
        = (Finset.univ : Finset (Fin k)).powersetCard j := by
      ext u
      simp [Finset.mem_powersetCard]
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc F.card = ∑ u ∈ U, (F.filter (fun (T : CTerm k) => T.1 = u)).card := hstep1
    _ ≤ ∑ u ∈ U, 2 ^ u.card := hstep2
    _ = ∑ j ∈ Finset.range (s + 1),
          (Finset.univ.filter (fun u : Finset (Fin k) => u.card = j)).card * 2 ^ j := hstep3
    _ = ∑ j ∈ Finset.range (s + 1), k.choose j * 2 ^ j := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hchoose j]

/-- 列表版（`Nodup` + 逐项宽 ≤ `s` + 规范化）⇒ 长度 ≤ `Σ_{j≤s} C(k,j)·2^j`。 -/
theorem list_count_le {k s : ℕ} (d : List (CTerm k)) (hnd : d.Nodup)
    (h : ∀ T ∈ d, T.1.card ≤ s ∧ CNorm T) :
    d.length ≤ ∑ j ∈ Finset.range (s + 1), k.choose j * 2 ^ j := by
  classical
  have h1 : d.length = d.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  have h2 : d.toFinset ⊆ (Finset.univ.filter (fun T : CTerm k =>
      T.1.card ≤ s ∧ CNorm T)) := by
    intro T hT
    rw [List.mem_toFinset] at hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h T hT
  calc d.length = d.toFinset.card := h1
    _ ≤ _ := Finset.card_le_card h2
    _ ≤ _ := dnf_count_le k s

/-- **定理 1'（接到 `SurvivalUnionBound.Term`）**：规范化、互不重复、宽 ≤ `s` 的项表
    长度 ≤ `Σ_{j≤s} C(k,j)·2^j`。（`pol` 是全函数，故必须限制在规范化代表元上。） -/
theorem term_list_length_le {k s : ℕ} (d : List (SurvivalUnionBound.Term k))
    (hnd : d.Nodup)
    (hcard : ∀ T ∈ d, T.supp.card ≤ s)
    (hnorm : ∀ T ∈ d, ∀ i, i ∉ T.supp → T.pol i = false) :
    d.length ≤ ∑ j ∈ Finset.range (s + 1), k.choose j * 2 ^ j := by
  classical
  have hinj : ∀ a ∈ d, ∀ b ∈ d,
      ((a.supp, a.pol) : CTerm k) = ((b.supp, b.pol) : CTerm k) → a = b := by
    intro a _ b _ hab
    have h1 : a.supp = b.supp := congrArg Prod.fst hab
    have h2 : a.pol = b.pol := congrArg Prod.snd hab
    cases a; cases b
    simp_all
  have hnd' : (d.map (fun T => ((T.supp, T.pol) : CTerm k))).Nodup :=
    List.Nodup.map_on hinj hnd
  have hprop : ∀ T ∈ d.map (fun T => ((T.supp, T.pol) : CTerm k)),
      T.1.card ≤ s ∧ CNorm T := by
    intro T hT
    obtain ⟨T0, hT0, rfl⟩ := List.mem_map.mp hT
    exact ⟨hcard T0 hT0, hnorm T0 hT0⟩
  have hle := list_count_le (d.map (fun T => ((T.supp, T.pol) : CTerm k))) hnd' hprop
  rwa [List.length_map] at hle

/-! ## §2 指数衰减的初等界：`(1-q)^t ≤ 1/(1+tq)` -/

/-- **Bernoulli（乘法形式）**：`(1-q)^t · (1 + t·q) ≤ 1`，`0 ≤ q ≤ 1`。
    归纳步只用 `(1-q)(1+(t+1)q) = 1 + tq - (t+1)q² ≤ 1 + tq`。 -/
theorem one_sub_pow_mul_le {q : ℚ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (t : ℕ) :
    (1 - q) ^ t * (1 + (t : ℚ) * q) ≤ 1 := by
  induction t with
  | zero => norm_num
  | succ n ih =>
      have hq : (0 : ℚ) ≤ 1 - q := by linarith
      have hn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
      have key : (1 - q) * (1 + ((n : ℚ) + 1) * q) ≤ 1 + (n : ℚ) * q := by
        nlinarith [sq_nonneg q, hn]
      calc (1 - q) ^ (n + 1) * (1 + ((n + 1 : ℕ) : ℚ) * q)
          = (1 - q) ^ n * ((1 - q) * (1 + ((n : ℚ) + 1) * q)) := by
              rw [pow_succ]; push_cast; ring
        _ ≤ (1 - q) ^ n * (1 + (n : ℚ) * q) :=
              mul_le_mul_of_nonneg_left key (pow_nonneg hq n)
        _ ≤ 1 := ih

/-- **定理 2（指数衰减的初等界）**：`0 ≤ p ≤ 2` 时 `(1 - p/2)^t ≤ 1/(1 + t·p/2)`。 -/
theorem one_sub_pow_le {p : ℚ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2) (t : ℕ) :
    (1 - p / 2) ^ t ≤ 1 / (1 + (t : ℚ) * p / 2) := by
  have hq0 : 0 ≤ p / 2 := by linarith
  have hq1 : p / 2 ≤ 1 := by linarith
  have hkey := one_sub_pow_mul_le hq0 hq1 t
  have hden : (1 : ℚ) + (t : ℚ) * p / 2 = 1 + (t : ℚ) * (p / 2) := by ring
  have hpos : (0 : ℚ) < 1 + (t : ℚ) * (p / 2) := by
    have : 0 ≤ (t : ℚ) * (p / 2) := mul_nonneg (Nat.cast_nonneg t) hq0
    linarith
  rw [hden, le_div_iff₀ hpos]
  exact hkey

/-! ## §3 合成：坏权重 ≤ (项数) / (1 + t·p/2) -/

/-- **定理 3（合成）**：并集界 + 项数上界 + 指数衰减界。 -/
theorem bad_weight_concrete {k : ℕ} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (d : List (SurvivalUnionBound.Term k)) (t s : ℕ)
    (hcount : (d.length : ℚ) ≤ ∑ j ∈ Finset.range (s + 1),
      ((k.choose j : ℕ) : ℚ) * 2 ^ j) :
    SurvivalUnionBound.badWeight p d t ≤
      (∑ j ∈ Finset.range (s + 1), ((k.choose j : ℕ) : ℚ) * 2 ^ j)
        / (1 + (t : ℚ) * p / 2) := by
  have hp2 : p ≤ 2 := by linarith
  have h1 := SurvivalUnionBound.survival_prob_le hp0 hp1 d t
  have h2 := one_sub_pow_le hp0 hp2 t
  have hbase : (0 : ℚ) ≤ 1 - p / 2 := by linarith
  have hN : (0 : ℚ) ≤ ∑ j ∈ Finset.range (s + 1), ((k.choose j : ℕ) : ℚ) * 2 ^ j :=
    Finset.sum_nonneg (fun j _ => by positivity)
  calc SurvivalUnionBound.badWeight p d t
      ≤ (d.length : ℚ) * (1 - p / 2) ^ t := h1
    _ ≤ (∑ j ∈ Finset.range (s + 1), ((k.choose j : ℕ) : ℚ) * 2 ^ j)
          * (1 / (1 + (t : ℚ) * p / 2)) :=
        mul_le_mul hcount h2 (pow_nonneg hbase t) hN
    _ = (∑ j ∈ Finset.range (s + 1), ((k.choose j : ℕ) : ℚ) * 2 ^ j)
          / (1 + (t : ℚ) * p / 2) := by
        ring

/-- **定理 3'（直接用项表长度）**：`坏权重 ≤ |d| / (1 + t·p/2)`。 -/
theorem bad_weight_len_le {k : ℕ} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (d : List (SurvivalUnionBound.Term k)) (t : ℕ) :
    SurvivalUnionBound.badWeight p d t ≤ (d.length : ℚ) / (1 + (t : ℚ) * p / 2) := by
  have hp2 : p ≤ 2 := by linarith
  have h1 := SurvivalUnionBound.survival_prob_le hp0 hp1 d t
  have h2 := one_sub_pow_le hp0 hp2 t
  have hbase : (0 : ℚ) ≤ 1 - p / 2 := by linarith
  calc SurvivalUnionBound.badWeight p d t
      ≤ (d.length : ℚ) * (1 - p / 2) ^ t := h1
    _ ≤ (d.length : ℚ) * (1 / (1 + (t : ℚ) * p / 2)) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d.length)
    _ = (d.length : ℚ) / (1 + (t : ℚ) * p / 2) := by
        ring

/-! ## §4 具体数值（`norm_num` 收尾） -/

/-- `k = 8`、`s = 2` 的项数上界：`1 + 8·2 + 28·4 = 129`。 -/
theorem count_8_2 :
    (∑ j ∈ Finset.range 3, ((Nat.choose 8 j : ℕ) : ℚ) * (2 : ℚ) ^ j) = 129 := by
  norm_num [Finset.sum_range_succ, Nat.choose_succ_succ]

/-- 代入 `n = 8, s = 2, t = 3, p = 1/4`：`129 / (1 + 3·(1/4)/2) = 1032/11 ≈ 93.8`。 -/
theorem value_8_2_3 : (129 : ℚ) / (1 + (3 : ℚ) * (1 / 4) / 2) = 1032 / 11 := by
  norm_num

def exT1 : SurvivalUnionBound.Term 8 := { supp := {0}, pol := fun _ => true }
def exT2 : SurvivalUnionBound.Term 8 := { supp := {0, 1}, pol := fun _ => true }
def exD : List (SurvivalUnionBound.Term 8) := [exT1, exT2]

/-- 具体实例：`badWeight ≤ 1032/11`（该数 > 1 ⇒ 此参数下并集界真空，见文件头注）。 -/
theorem badWeight_ex_le : SurvivalUnionBound.badWeight (1 / 4) exD 3 ≤ 1032 / 11 := by
  have hcount : (exD.length : ℚ) ≤
      ∑ j ∈ Finset.range 3, ((Nat.choose 8 j : ℕ) : ℚ) * (2 : ℚ) ^ j := by
    rw [show (∑ j ∈ Finset.range 3, ((Nat.choose 8 j : ℕ) : ℚ) * (2 : ℚ) ^ j) = 129
      from count_8_2]
    simp only [exD, List.length_cons, List.length_nil, Nat.cast_ofNat]
    norm_num
  have h := bad_weight_concrete (p := 1 / 4) (by norm_num) (by norm_num) exD 3 2 hcount
  rw [show (∑ j ∈ Finset.range 3, ((Nat.choose 8 j : ℕ) : ℚ) * (2 : ℚ) ^ j) = 129
      from count_8_2] at h
  exact le_trans h (by norm_num)

/-- 两条宽 8 的项（`supp = univ`）。 -/
def wideT1 : SurvivalUnionBound.Term 8 := { supp := Finset.univ, pol := fun _ => true }
def wideT2 : SurvivalUnionBound.Term 8 :=
  { supp := Finset.univ, pol := fun i => decide (i = 0) }
def wideD : List (SurvivalUnionBound.Term 8) := [wideT1, wideT2]

/-- 非真空实例：`k = 8`、两条宽 8 项、`t = 7`、`p = 1/2`
    ⇒ `坏权重 ≤ 2/(1 + 7·(1/2)/2) = 8/11 < 1`（事件非空、界真且不真空）。 -/
theorem badWeight_wide_le : SurvivalUnionBound.badWeight (1 / 2) wideD 7 ≤ 8 / 11 := by
  have h := bad_weight_len_le (p := 1 / 2) (by norm_num) (by norm_num) wideD 7
  norm_num [wideD] at h
  exact h

/-- 上一条的界确实 < 1。 -/
theorem eight_elevenths_lt_one : (8 / 11 : ℚ) < 1 := by norm_num

end PvsNP.SwitchingConcrete
