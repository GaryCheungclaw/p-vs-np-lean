/-
  PvsNP/Width3Capacity8Face.lean — §DDDD1 n=8 面拆分：48 → 48（机检负结果）

  背景：n=7 时按坐标 0 把偶点分半能得到 6a+b ≤ 96、6b+a ≤ 96，
  靠整性把 27 挤到 26（见 Width3Capacity7Face.lean）。
  本文件把同一招搬到 n=8，机检结论是：**挤不动**。

  记号（全部复用 PigeonholeN / EvenCovered 的一般 n 定义）：
    `EvenSetN 8` / `OddSetN 8` = 8 位点的偶 / 奇重量点（各 128 个）；
    `flipN u j` = 翻第 j 位；`nbN 8 A u` = u 的 A-邻居数（距离 1）；
    `Definable3N 8 A` = 宽 ≤3 可定义；`nbN_le_three` = 每个 u ∉ A 有 nb ≤ 3（已有机检）。

  分半：EH 0 c = 偶点中 bit 0 = c 的一半（各 64 个），
        a = |A ∩ {bit 0 = 0}|，b = |A ∩ {bit 0 = 1}|，a + b = |A|。

  两个半区的矩恒等式（本文件机检）：
      Σ_{u ∈ EH 0 0} nbN 8 A u = 7 a + b,
      Σ_{u ∈ EH 0 1} nbN 8 A u = 7 b + a.
  理由同 n=7：翻第 0 位把 EH 0 0 双射到「奇 ∧ bit 0 = 1」（贡献 b），
  翻第 j 位（j = 1..7）把 EH 0 0 双射到「奇 ∧ bit 0 = 0」（贡献 a，共 7 项）。

  配 nb ≤ 3、|EH 0 c| = 64：
      7a + b ≤ 192,   a + 7b ≤ 192.
  相加 ⇒ 8(a+b) ≤ 384 ⇒ |A| ≤ 48 —— 恰是鸽笼界 3·2^7/8 = 48（n=8 时整除，无取整损失）。
  且 (a,b) = (24,24) 让两式同时取等 ⇒ 两条半区不等式在 48 处是**紧的**，
  单靠「面拆分 + 每点 nb ≤ 3」不可能推出 < 48（见 `face_split_no_strict`）。

  故本文件交付的是一条**负结果**：面拆分的 48 上界 = 鸽笼上界，无改进。
  （手算还核了按重量分层的细化，同样恰给出 48、(3,21,21,3) 取等；未形式化，
    见 /tmp/pnp3/RESULT_AC.md §DDDD1。）

  ⚠️ 真值：n=8 的 cap3(8) 目前没有机检精确值；本文件只断言上界 48 且该路线上限 48。
-/
import Mathlib.Tactic
import PvsNP.PigeonholeN

namespace PvsNP.Width3Capacity8Face

open PvsNP.PigeonholeN

set_option linter.unusedVariables false
set_option maxRecDepth 10000

/-! ## 1 半区定义 -/

/-- 偶重量点中 bit i = c 的那一半（n = 8）。 -/
def EH (i c : Nat) : Finset Nat :=
  (EvenSetN 8).filter (fun u => PvsNP.EvenCovered.bitN u i = c)

/-- 奇重量点中 bit i = c 的那一半（n = 8）。 -/
def OH (i c : Nat) : Finset Nat :=
  (PvsNP.EvenCovered.OddSetN 8).filter (fun a => PvsNP.EvenCovered.bitN a i = c)

theorem mem_EH {i c u : Nat} : u ∈ EH i c ↔ u ∈ EvenSetN 8 ∧ PvsNP.EvenCovered.bitN u i = c := by
  simp [EH]

theorem mem_OH {i c a : Nat} :
    a ∈ OH i c ↔ a ∈ PvsNP.EvenCovered.OddSetN 8 ∧ PvsNP.EvenCovered.bitN a i = c := by
  simp [OH]

/-! ## 2 有限事实（小 `decide`，点集 256 个） -/

theorem EH00_card : (EH 0 0).card = 64 := by decide
theorem EH01_card : (EH 0 1).card = 64 := by decide

/-- 翻第 0 位：EH 0 0 → 奇 ∧ bit 0 = 1。 -/
theorem img_EH00_flip_self : (EH 0 0).image (fun u => flipN u 0) = OH 0 1 := by decide

/-- 翻第 j 位（j ≠ 0）：EH 0 0 → 奇 ∧ bit 0 = 0。 -/
theorem img_EH00_flip_other :
    ∀ j ∈ Finset.range 8, j ≠ 0 → (EH 0 0).image (fun u => flipN u j) = OH 0 0 := by
  decide

/-- 翻第 0 位：EH 0 1 → 奇 ∧ bit 0 = 0。 -/
theorem img_EH01_flip_self : (EH 0 1).image (fun u => flipN u 0) = OH 0 0 := by decide

/-- 翻第 j 位（j ≠ 0）：EH 0 1 → 奇 ∧ bit 0 = 1。 -/
theorem img_EH01_flip_other :
    ∀ j ∈ Finset.range 8, j ≠ 0 → (EH 0 1).image (fun u => flipN u j) = OH 0 1 := by
  decide

/-! ## 3 奇半区上的指示和 -/

/-- `Σ_{a ∈ OH 0 c} [a ∈ A] = |A.filter (bit · 0 = c)|`。 -/
theorem oh_sum (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 8) (c : Nat) :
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
theorem inner_sum0 (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 8)
    {j : Nat} (hj : j ∈ Finset.range 8) :
    (∑ u ∈ EH 0 0, (if flipN u j ∈ A then (1 : ℤ) else 0))
      = (if j = 0 then ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card : ℤ)
          else ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card : ℤ)) := by
  have hinj := flipN_inj_on (EH 0 0) j
  have key : (∑ a ∈ (EH 0 0).image (fun u => flipN u j), (if a ∈ A then (1 : ℤ) else 0))
      = ∑ u ∈ EH 0 0, (if flipN u j ∈ A then (1 : ℤ) else 0) := Finset.sum_image hinj
  by_cases hj0 : j = 0
  · subst hj0
    rw [if_pos rfl, ← oh_sum A hA 1, ← key, img_EH00_flip_self]
  · rw [if_neg hj0, ← oh_sum A hA 0, ← key, img_EH00_flip_other j hj hj0]

/-- 内层和（EH 0 1 那一半）。 -/
theorem inner_sum1 (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 8)
    {j : Nat} (hj : j ∈ Finset.range 8) :
    (∑ u ∈ EH 0 1, (if flipN u j ∈ A then (1 : ℤ) else 0))
      = (if j = 0 then ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card : ℤ)
          else ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card : ℤ)) := by
  have hinj := flipN_inj_on (EH 0 1) j
  have key : (∑ a ∈ (EH 0 1).image (fun u => flipN u j), (if a ∈ A then (1 : ℤ) else 0))
      = ∑ u ∈ EH 0 1, (if flipN u j ∈ A then (1 : ℤ) else 0) := Finset.sum_image hinj
  by_cases hj0 : j = 0
  · subst hj0
    rw [if_pos rfl, ← oh_sum A hA 0, ← key, img_EH01_flip_self]
  · rw [if_neg hj0, ← oh_sum A hA 1, ← key, img_EH01_flip_other j hj hj0]

/-! ## 5 半区上的矩恒等式 -/

/-- `nbN` 的指示函数表示。 -/
theorem nbN_eq_sum_ite (A : Finset Nat) (u : Nat) :
    nbN 8 A u = ∑ j ∈ Finset.range 8, (if flipN u j ∈ A then 1 else 0) := by
  unfold nbN
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- `Σ_{u ∈ EH 0 0} nbN 8 A u = 7a + b`。 -/
theorem sum_half0 (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 8) :
    (∑ u ∈ EH 0 0, (nbN 8 A u : ℤ))
      = 7 * ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card : ℤ)
        + ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card : ℤ) := by
  have hpt : ∀ u, (nbN 8 A u : ℤ) =
      ∑ j ∈ Finset.range 8, (if flipN u j ∈ A then (1 : ℤ) else 0) := by
    intro u; rw [nbN_eq_sum_ite]; push_cast; rfl
  rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_comm]
  rw [Finset.sum_range_succ']
  have hrest : (∑ j ∈ Finset.range 7,
      ∑ u ∈ EH 0 0, (if flipN u (j + 1) ∈ A then (1 : ℤ) else 0))
      = 7 * ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card : ℤ) := by
    have hstep : ∀ j ∈ Finset.range 7,
        (∑ u ∈ EH 0 0, (if flipN u (j + 1) ∈ A then (1 : ℤ) else 0))
          = ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card : ℤ) := by
      intro j hj
      have hj8 : j + 1 ∈ Finset.range 8 :=
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      have hj0 : (j + 1) ≠ 0 := by omega
      rw [inner_sum0 A hA hj8, if_neg hj0]
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range]
    norm_num
  rw [inner_sum0 A hA (Finset.mem_range.mpr (by decide)), if_pos rfl, hrest]

/-- `Σ_{u ∈ EH 0 1} nbN 8 A u = 7b + a`。 -/
theorem sum_half1 (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 8) :
    (∑ u ∈ EH 0 1, (nbN 8 A u : ℤ))
      = 7 * ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card : ℤ)
        + ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card : ℤ) := by
  have hpt : ∀ u, (nbN 8 A u : ℤ) =
      ∑ j ∈ Finset.range 8, (if flipN u j ∈ A then (1 : ℤ) else 0) := by
    intro u; rw [nbN_eq_sum_ite]; push_cast; rfl
  rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_comm]
  rw [Finset.sum_range_succ']
  have hrest : (∑ j ∈ Finset.range 7,
      ∑ u ∈ EH 0 1, (if flipN u (j + 1) ∈ A then (1 : ℤ) else 0))
      = 7 * ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card : ℤ) := by
    have hstep : ∀ j ∈ Finset.range 7,
        (∑ u ∈ EH 0 1, (if flipN u (j + 1) ∈ A then (1 : ℤ) else 0))
          = ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card : ℤ) := by
      intro j hj
      have hj8 : j + 1 ∈ Finset.range 8 :=
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      have hj0 : (j + 1) ≠ 0 := by omega
      rw [inner_sum1 A hA hj8, if_neg hj0]
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range]
    norm_num
  rw [inner_sum1 A hA (Finset.mem_range.mpr (by decide)), if_pos rfl, hrest]

/-! ## 6 上界：48（与鸽笼同界，无改进） -/

theorem cap8_le_48 (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 8)
    (hdef : PvsNP.EvenCovered.Definable3N 8 A) : A.card ≤ 48 := by
  have h0 := sum_half0 A hA
  have h1 := sum_half1 A hA
  have hb0 : (∑ u ∈ EH 0 0, (nbN 8 A u : ℤ)) ≤ 192 := by
    have hsum : (∑ u ∈ EH 0 0, (nbN 8 A u : ℤ)) ≤ ∑ _u ∈ EH 0 0, (3 : ℤ) :=
      Finset.sum_le_sum (fun u hu => by
        have huE : u ∈ EvenSetN 8 := (mem_EH.mp hu).1
        obtain ⟨hu256, huPar⟩ := mem_EvenSetN.mp huE
        have huA : u ∉ A := by
          intro h
          have hodd := (PvsNP.EvenCovered.mem_OddSetN.mp (hA h)).2
          omega
        exact_mod_cast nbN_le_three 8 A hA hdef u hu256 huA)
    have h192 : (∑ _u ∈ EH 0 0, (3 : ℤ)) = 192 := by
      rw [Finset.sum_const, EH00_card]; norm_num
    exact le_trans hsum (le_of_eq h192)
  have hb1 : (∑ u ∈ EH 0 1, (nbN 8 A u : ℤ)) ≤ 192 := by
    have hsum : (∑ u ∈ EH 0 1, (nbN 8 A u : ℤ)) ≤ ∑ _u ∈ EH 0 1, (3 : ℤ) :=
      Finset.sum_le_sum (fun u hu => by
        have huE : u ∈ EvenSetN 8 := (mem_EH.mp hu).1
        obtain ⟨hu256, huPar⟩ := mem_EvenSetN.mp huE
        have huA : u ∉ A := by
          intro h
          have hodd := (PvsNP.EvenCovered.mem_OddSetN.mp (hA h)).2
          omega
        exact_mod_cast nbN_le_three 8 A hA hdef u hu256 huA)
    have h192 : (∑ _u ∈ EH 0 1, (3 : ℤ)) = 192 := by
      rw [Finset.sum_const, EH01_card]; norm_num
    exact le_trans hsum (le_of_eq h192)
  have hA0 : 7 * ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card : ℤ)
      + ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card : ℤ) ≤ 192 := by
    rw [← h0]; exact hb0
  have hA1 : 7 * ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card : ℤ)
      + ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card : ℤ) ≤ 192 := by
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

/-! ## 7 这条路线的紧性（负结果的核心） -/

/-- 两条半区不等式单独能推出的最好上界就是 48。 -/
theorem face_system_max (a b : ℕ) (h0 : 7 * a + b ≤ 192) (h1 : a + 7 * b ≤ 192) :
    a + b ≤ 48 := by omega

/-- `(a,b) = (24,24)` 让两条半区不等式同时取等：48 处无整性松弛。 -/
theorem face_system_sharp : ∃ a b : ℕ, a + b = 48 ∧ 7 * a + b ≤ 192 ∧ a + 7 * b ≤ 192 :=
  ⟨24, 24, by norm_num, by norm_num, by norm_num⟩

/-- **负结果**：不存在只用这两条不等式就能推出 `≤ 47` 的论证。 -/
theorem face_split_no_strict :
    ¬ (∀ a b : ℕ, 7 * a + b ≤ 192 → a + 7 * b ≤ 192 → a + b ≤ 47) := by
  intro h
  have hh := h 24 24 (by norm_num) (by norm_num)
  omega

/-! ## 8 数值复核（`#eval`，与定理独立） -/

#eval (EH 0 0).card
#eval (EH 0 1).card
#eval ((EH 0 0).image (fun u => flipN u 0)) == (OH 0 1 : Finset Nat)
#eval ((EH 0 0).image (fun u => flipN u 5)) == (OH 0 0 : Finset Nat)
#eval 3 * 2 ^ (8 - 1) / 8

end PvsNP.Width3Capacity8Face
