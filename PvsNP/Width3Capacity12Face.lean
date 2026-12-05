/-
  PvsNP/Width3Capacity12Face.lean — §AC2 n=12 面拆分：512 → 512（机检负结果）

  背景：n=7 按 bit 0 分半把 27 挤到 26；n=8 压不动（48）；n=9 压得动（85→84）；
        n=10 压得动（153→152）；n=11 压得动（279→278）。本文件对 n=12 走同一招，
        机检结论：**挤不动**，512 → 512（= 鸽笼界，整除无取整损失）。

  记号（复用 PigeonholeN / EvenCovered 的一般 n 定义）：
    `EvenSetN 12` / `OddSetN 12` = 12 位偶 / 奇重量点（各 2048 个）；
    `flipN u j` = 翻第 j 位；`nbN 12 A u` = u 的 A-邻居数（距离 1）；
    `Definable3N 12 A` = 宽 ≤3 可定义；`nbN_le_three` = 每个 u ∉ A 有 nb ≤ 3。

  分半：EH 0 c = 偶点中 bit 0 = c 的一半（各 2^11 / 2 = 1024 个），
        a = |A.filter (bit · 0 = 0)|，b = |A.filter (bit · 0 = 1)|，a + b = |A|。

  两个半区的矩恒等式（本文件机检）：
      Σ_{u ∈ EH 0 0} nbN 12 A u = 11 a + b,
      Σ_{u ∈ EH 0 1} nbN 12 A u = 11 b + a.
  配 nb ≤ 3、|EH 0 c| = 1024：
      11a + b ≤ 3072,   a + 11b ≤ 3072.
  相减 ⇒ 10(a−b) ≤ 0 且 10(b−a) ≤ 0 ⇒ a = b；
  代入 ⇒ 12a ≤ 3072 ⇒ a ≤ 256；|A| ≤ 512。

  对比鸽笼（12·|A| ≤ 3·2^11 = 6144 ⇒ |A| ≤ 512）：
  **512 → 512，无改进**。(a,b) = (256,256) 让两式同时取等
  （11·256+256 = 3072），故单靠「面拆分 + 每点 nb ≤ 3」无法推出 < 512
  （`face_split_no_strict`）。

  ⚠️ 真值：n=12 的 cap3(12) 目前没有机检精确值；本文件只断言上界 512 且该路上限 512。
-/
import Mathlib.Tactic
import PvsNP.PigeonholeN

namespace PvsNP.Width3Capacity12Face

open PvsNP.PigeonholeN

set_option linter.unusedVariables false
set_option maxRecDepth 10000

/-! ## 1 半区定义 -/

/-- 偶重量点中 bit i = c 的那一半（n = 12）。 -/
def EH (i c : Nat) : Finset Nat :=
  (EvenSetN 12).filter (fun u => PvsNP.EvenCovered.bitN u i = c)

/-- 奇重量点中 bit i = c 的那一半（n = 12）。 -/
def OH (i c : Nat) : Finset Nat :=
  (PvsNP.EvenCovered.OddSetN 12).filter (fun a => PvsNP.EvenCovered.bitN a i = c)

theorem mem_EH {i c u : Nat} :
    u ∈ EH i c ↔ u ∈ EvenSetN 12 ∧ PvsNP.EvenCovered.bitN u i = c := by
  simp [EH]

theorem mem_OH {i c a : Nat} :
    a ∈ OH i c ↔ a ∈ PvsNP.EvenCovered.OddSetN 12 ∧ PvsNP.EvenCovered.bitN a i = c := by
  simp [OH]

/-! ## 2 有限事实与翻位像（结构化证明，不用大 `decide`） -/

theorem EH00_card : (EH 0 0).card = 1024 := by decide
theorem EH01_card : (EH 0 1).card = 1024 := by decide

/-- 偶半区 `EH 0 c` 翻第 j 位落进奇半区，bit 0 相应变化。 -/
theorem flip_mem_EH {c j u : Nat} (hc : c ≤ 1) (hj : j < 12) (hu : u ∈ EH 0 c) :
    flipN u j ∈ OH 0 (if j = 0 then 1 - c else c) := by
  obtain ⟨huE, huBit⟩ := mem_EH.mp hu
  obtain ⟨hult, huPar⟩ := mem_EvenSetN.mp huE
  have hpar : PvsNP.EvenCovered.weightN 12 (flipN u j) % 2 = 1 := by
    rw [weightN_flip_parity hj, huPar]
  refine mem_OH.mpr ⟨PvsNP.EvenCovered.mem_OddSetN.mpr ⟨flipN_lt_pow hult hj, hpar⟩, ?_⟩
  by_cases hj0 : j = 0
  · subst hj0; rw [if_pos rfl, bitN_flip_same, huBit]
  · rw [if_neg hj0, bitN_flip_ne (Ne.symm hj0), huBit]

/-- 奇半区 `OH 0 d` 翻第 j 位落进偶半区（逆方向）。 -/
theorem flip_mem_OH {d j a : Nat} (hd : d ≤ 1) (hj : j < 12) (ha : a ∈ OH 0 d) :
    flipN a j ∈ EH 0 (if j = 0 then 1 - d else d) := by
  obtain ⟨haO, haBit⟩ := mem_OH.mp ha
  obtain ⟨halt, haPar⟩ := PvsNP.EvenCovered.mem_OddSetN.mp haO
  have hpar : PvsNP.EvenCovered.weightN 12 (flipN a j) % 2 = 0 := by
    rw [weightN_flip_parity hj, haPar]
  refine mem_EH.mpr ⟨mem_EvenSetN.mpr ⟨flipN_lt_pow halt hj, hpar⟩, ?_⟩
  by_cases hj0 : j = 0
  · subst hj0; rw [if_pos rfl, bitN_flip_same, haBit]
  · rw [if_neg hj0, bitN_flip_ne (Ne.symm hj0), haBit]

/-- 翻位是 `EH 0 c` 到对应奇半区的双射（两边互逆）。 -/
theorem image_EH (c j : Nat) (hc : c ≤ 1) (hj : j < 12) :
    (EH 0 c).image (fun u => flipN u j) = OH 0 (if j = 0 then 1 - c else c) := by
  have hd : (if j = 0 then 1 - c else c) ≤ 1 := by
    by_cases h : j = 0
    · rw [if_pos h]; omega
    · rw [if_neg h]; exact hc
  apply Finset.Subset.antisymm
  · intro a ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    exact flip_mem_EH hc hj hu
  · intro a ha
    have hidx : (if j = 0 then 1 - (if j = 0 then 1 - c else c)
        else (if j = 0 then 1 - c else c)) = c := by
      by_cases h : j = 0
      · simp [h]; omega
      · simp [h]
    exact Finset.mem_image.mpr
      ⟨flipN a j, hidx ▸ flip_mem_OH hd hj ha, flipN_flipN a j⟩

/-! ## 3 奇半区上的指示和 -/

/-- `Σ_{a ∈ OH 0 c} [a ∈ A] = |A.filter (bit · 0 = c)|`。 -/
theorem oh_sum (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 12) (c : Nat) :
    (∑ a ∈ OH 0 c, (if a ∈ A then (1 : ℤ) else 0))
      = ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = c)).card : ℤ) := by
  have hfilter : (OH 0 c).filter (fun a => a ∈ A)
      = A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = c) := by
    ext a
    simp only [Finset.mem_filter, mem_OH]
    constructor
    · rintro ⟨⟨-, hc⟩, hA'⟩; exact ⟨hA', hc⟩
    · rintro ⟨hA', hc⟩; exact ⟨⟨hA hA', hc⟩, hA'⟩
  rw [← Finset.sum_filter, hfilter, Finset.card_eq_sum_ones]
  simp

/-! ## 4 每个 j 的内层求和 -/

theorem flipN_inj_on (s : Finset Nat) (j : Nat) :
    ∀ x ∈ s, ∀ y ∈ s, flipN x j = flipN y j → x = y := by
  intro x _ y _ h
  calc x = flipN (flipN x j) j := (flipN_flipN x j).symm
    _ = flipN (flipN y j) j := by rw [h]
    _ = y := flipN_flipN y j

/-- 内层和（EH 0 0 那一半）。 -/
theorem inner_sum0 (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 12)
    {j : Nat} (hj : j ∈ Finset.range 12) :
    (∑ u ∈ EH 0 0, (if flipN u j ∈ A then (1 : ℤ) else 0))
      = (if j = 0 then ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card : ℤ)
          else ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card : ℤ)) := by
  have hinj := flipN_inj_on (EH 0 0) j
  have key : (∑ a ∈ (EH 0 0).image (fun u => flipN u j), (if a ∈ A then (1 : ℤ) else 0))
      = ∑ u ∈ EH 0 0, (if flipN u j ∈ A then (1 : ℤ) else 0) := Finset.sum_image hinj
  by_cases hj0 : j = 0
  · subst hj0
    rw [if_pos rfl, ← oh_sum A hA 1, ← key, image_EH 0 0 (by norm_num) (by norm_num)]
    simp
  · rw [if_neg hj0, ← oh_sum A hA 0, ← key,
        image_EH 0 j (by norm_num) (Finset.mem_range.mp hj)]
    simp [hj0]

/-- 内层和（EH 0 1 那一半）。 -/
theorem inner_sum1 (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 12)
    {j : Nat} (hj : j ∈ Finset.range 12) :
    (∑ u ∈ EH 0 1, (if flipN u j ∈ A then (1 : ℤ) else 0))
      = (if j = 0 then ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card : ℤ)
          else ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card : ℤ)) := by
  have hinj := flipN_inj_on (EH 0 1) j
  have key : (∑ a ∈ (EH 0 1).image (fun u => flipN u j), (if a ∈ A then (1 : ℤ) else 0))
      = ∑ u ∈ EH 0 1, (if flipN u j ∈ A then (1 : ℤ) else 0) := Finset.sum_image hinj
  by_cases hj0 : j = 0
  · subst hj0
    rw [if_pos rfl, ← oh_sum A hA 0, ← key, image_EH 1 0 (by norm_num) (by norm_num)]
    simp
  · rw [if_neg hj0, ← oh_sum A hA 1, ← key,
        image_EH 1 j (by norm_num) (Finset.mem_range.mp hj)]
    simp [hj0]

/-! ## 5 半区上的矩恒等式 -/

/-- `nbN` 的指示函数表示。 -/
theorem nbN_eq_sum_ite (A : Finset Nat) (u : Nat) :
    nbN 12 A u = ∑ j ∈ Finset.range 12, (if flipN u j ∈ A then 1 else 0) := by
  unfold nbN
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- `Σ_{u ∈ EH 0 0} nbN 12 A u = 11a + b`。 -/
theorem sum_half0 (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 12) :
    (∑ u ∈ EH 0 0, (nbN 12 A u : ℤ))
      = 11 * ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card : ℤ)
        + ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card : ℤ) := by
  have hpt : ∀ u, (nbN 12 A u : ℤ) =
      ∑ j ∈ Finset.range 12, (if flipN u j ∈ A then (1 : ℤ) else 0) := by
    intro u; rw [nbN_eq_sum_ite]; push_cast; rfl
  rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_comm]
  rw [Finset.sum_range_succ']
  have hrest : (∑ j ∈ Finset.range 11,
      ∑ u ∈ EH 0 0, (if flipN u (j + 1) ∈ A then (1 : ℤ) else 0))
      = 11 * ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card : ℤ) := by
    have hstep : ∀ j ∈ Finset.range 11,
        (∑ u ∈ EH 0 0, (if flipN u (j + 1) ∈ A then (1 : ℤ) else 0))
          = ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card : ℤ) := by
      intro j hj
      have hj12 : j + 1 ∈ Finset.range 12 :=
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      have hj0 : (j + 1) ≠ 0 := by omega
      rw [inner_sum0 A hA hj12, if_neg hj0]
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range]
    norm_num
  rw [inner_sum0 A hA (Finset.mem_range.mpr (by decide)), if_pos rfl, hrest]

/-- `Σ_{u ∈ EH 0 1} nbN 12 A u = 11b + a`。 -/
theorem sum_half1 (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 12) :
    (∑ u ∈ EH 0 1, (nbN 12 A u : ℤ))
      = 11 * ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card : ℤ)
        + ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card : ℤ) := by
  have hpt : ∀ u, (nbN 12 A u : ℤ) =
      ∑ j ∈ Finset.range 12, (if flipN u j ∈ A then (1 : ℤ) else 0) := by
    intro u; rw [nbN_eq_sum_ite]; push_cast; rfl
  rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_comm]
  rw [Finset.sum_range_succ']
  have hrest : (∑ j ∈ Finset.range 11,
      ∑ u ∈ EH 0 1, (if flipN u (j + 1) ∈ A then (1 : ℤ) else 0))
      = 11 * ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card : ℤ) := by
    have hstep : ∀ j ∈ Finset.range 11,
        (∑ u ∈ EH 0 1, (if flipN u (j + 1) ∈ A then (1 : ℤ) else 0))
          = ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card : ℤ) := by
      intro j hj
      have hj12 : j + 1 ∈ Finset.range 12 :=
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      have hj0 : (j + 1) ≠ 0 := by omega
      rw [inner_sum1 A hA hj12, if_neg hj0]
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range]
    norm_num
  rw [inner_sum1 A hA (Finset.mem_range.mpr (by decide)), if_pos rfl, hrest]

/-! ## 6 上界：512（与鸽笼同界，无改进） -/

theorem cap12_le_512 (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 12)
    (hdef : PvsNP.EvenCovered.Definable3N 12 A) : A.card ≤ 512 := by
  have h0 := sum_half0 A hA
  have h1 := sum_half1 A hA
  have hb0 : (∑ u ∈ EH 0 0, (nbN 12 A u : ℤ)) ≤ 3072 := by
    have hsum : (∑ u ∈ EH 0 0, (nbN 12 A u : ℤ)) ≤ ∑ _u ∈ EH 0 0, (3 : ℤ) :=
      Finset.sum_le_sum (fun u hu => by
        have huE : u ∈ EvenSetN 12 := (mem_EH.mp hu).1
        obtain ⟨hu4096, huPar⟩ := mem_EvenSetN.mp huE
        have huA : u ∉ A := by
          intro h
          have hodd := (PvsNP.EvenCovered.mem_OddSetN.mp (hA h)).2
          omega
        exact_mod_cast nbN_le_three 12 A hA hdef u hu4096 huA)
    have h3072 : (∑ _u ∈ EH 0 0, (3 : ℤ)) = 3072 := by
      rw [Finset.sum_const, EH00_card]; norm_num
    exact le_trans hsum (le_of_eq h3072)
  have hb1 : (∑ u ∈ EH 0 1, (nbN 12 A u : ℤ)) ≤ 3072 := by
    have hsum : (∑ u ∈ EH 0 1, (nbN 12 A u : ℤ)) ≤ ∑ _u ∈ EH 0 1, (3 : ℤ) :=
      Finset.sum_le_sum (fun u hu => by
        have huE : u ∈ EvenSetN 12 := (mem_EH.mp hu).1
        obtain ⟨hu4096, huPar⟩ := mem_EvenSetN.mp huE
        have huA : u ∉ A := by
          intro h
          have hodd := (PvsNP.EvenCovered.mem_OddSetN.mp (hA h)).2
          omega
        exact_mod_cast nbN_le_three 12 A hA hdef u hu4096 huA)
    have h3072 : (∑ _u ∈ EH 0 1, (3 : ℤ)) = 3072 := by
      rw [Finset.sum_const, EH01_card]; norm_num
    exact le_trans hsum (le_of_eq h3072)
  have hA0 : 11 * ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card : ℤ)
      + ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card : ℤ) ≤ 3072 := by
    rw [← h0]; exact hb0
  have hA1 : 11 * ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card : ℤ)
      + ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card : ℤ) ≤ 3072 := by
    rw [← h1]; exact hb1
  have hpart : (A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card
      + (A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card = A.card := by
    have h := Finset.card_filter_add_card_filter_not (s := A)
      (p := fun x => PvsNP.EvenCovered.bitN x 0 = 0)
    have hcongr : A.filter (fun x => ¬ (PvsNP.EvenCovered.bitN x 0 = 0))
        = A.filter (fun x => PvsNP.EvenCovered.bitN x 0 = 1) := by
      apply Finset.filter_congr
      intro x _
      have h2 := PvsNP.PigeonholeN.bitN_le_one x 0
      omega
    rw [← hcongr]; exact h
  omega

/-! ## 7 与鸽笼对比：512 = 512（负结果） -/

/-- 鸽笼界（调用 PigeonholeN）在 n=12：`12·|A| ≤ 6144`，即 `|A| ≤ 512`。 -/
theorem pigeonhole12 (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 12)
    (hdef : PvsNP.EvenCovered.Definable3N 12 A) : 12 * A.card ≤ 6144 := by
  have h := card_le_of_definableN (by norm_num : 1 ≤ 12) A hA hdef
  simpa using h

/-- 面拆分系统的最大值：`11a+b ≤ 3072`、`a+11b ≤ 3072` ⇒ `a+b ≤ 512`。 -/
theorem face_system_max (a b : Nat) (h0 : 11 * a + b ≤ 3072) (h1 : a + 11 * b ≤ 3072) :
    a + b ≤ 512 := by omega

/-- `(a,b) = (256,256)` 让两条不等式同时取等：512 处无整性松弛。 -/
theorem face_system_sharp : ∃ a b : Nat, a + b = 512 ∧ 11 * a + b ≤ 3072 ∧ a + 11 * b ≤ 3072 :=
  ⟨256, 256, by norm_num, by norm_num, by norm_num⟩

/-- **负结果**：不存在只用这两条不等式就能推出 `≤ 511` 的论证。 -/
theorem face_split_no_strict :
    ¬ (∀ a b : Nat, 11 * a + b ≤ 3072 → a + 11 * b ≤ 3072 → a + b ≤ 511) := by
  intro h
  have hh := h 256 256 (by norm_num) (by norm_num)
  omega

/-! ## 8 数值复核（`#eval`，与定理独立） -/

#eval (EH 0 0).card
#eval (EH 0 1).card
#eval 3 * 2 ^ (12 - 1) / 12
#eval 2 * (3 * 2 ^ (12 - 2) / 12)

end PvsNP.Width3Capacity12Face
