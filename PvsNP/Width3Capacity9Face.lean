/-
  PvsNP/Width3Capacity9Face.lean — §LLLL1 n=9 宽 3 容量上界改进：85 → 84（机检）

  背景：n=7 用「按 bit 0 分半」把 27 挤到 26（见 Width3Capacity7Face.lean）；
        n=8 同一招压不动（48 → 48，见 Width3Capacity8Face.lean）。
        本文件对 n=9 走同一招，机检结论：**压得动**，85 → 84。

  记号（复用 PigeonholeN / EvenCovered 的一般 n 定义）：
    `EvenSetN 9` / `OddSetN 9` = 9 位偶 / 奇重量点（各 256 个）；
    `flipN u j` = 翻第 j 位；`nbN 9 A u` = u 的 A-邻居数（距离 1）；
    `Definable3N 9 A` = 宽 ≤3 可定义；`nbN_le_three` = 每个 u ∉ A 有 nb ≤ 3。

  分半：EH 0 c = 偶点中 bit 0 = c 的一半（各 2^8 / 2 = 128 个），
        a = |A.filter (bit · 0 = 0)|，b = |A.filter (bit · 0 = 1)|，a + b = |A|。

  两个半区的矩恒等式（本文件机检）：
      Σ_{u ∈ EH 0 0} nbN 9 A u = 8 a + b,
      Σ_{u ∈ EH 0 1} nbN 9 A u = 8 b + a.
  理由同 n=7/8：翻第 0 位把 EH 0 0 双射到「奇 ∧ bit 0 = 1」（贡献 b）；
  翻第 j 位（j = 1..8）把 EH 0 0 双射到「奇 ∧ bit 0 = 0」（贡献 a，共 8 项）。

  配 nb ≤ 3、|EH 0 c| = 128：
      8a + b ≤ 384,   a + 8b ≤ 384.
  相减 ⇒ 7(a−b) ≤ 0 且 7(b−a) ≤ 0 ⇒ a = b；
  代入 ⇒ 9a ≤ 384 ⇒ a ≤ 42（⌊384/9⌋ = 42）；又 |A| = 2a ⇒ |A| ≤ 84。

  对比鸽笼（PigeonholeN：9·|A| ≤ 3·2^8 = 768 ⇒ |A| ≤ 85）：
  **85 → 84，真改进 1**。整性关键：85 不可达，因为 a+b=85 迫使 a≠b，
  则较大者 ≥ 43，8·43+42 = 386 > 384 违约束；而 a=b 时 9a ≤ 384 给 a ≤ 42。

  （另核：按重量分层的双计数 LP 上限恰为 85，见 /tmp/pnp3/RESULT_AC.md §LLLL1，
    故分层细化对 n=9 反而不如面拆分；本文件只形式化面拆分的 84。）
-/
import Mathlib.Tactic
import PvsNP.PigeonholeN

namespace PvsNP.Width3Capacity9Face

open PvsNP.PigeonholeN

set_option linter.unusedVariables false
set_option maxRecDepth 10000

/-! ## 1 半区定义 -/

/-- 偶重量点中 bit i = c 的那一半（n = 9）。 -/
def EH (i c : Nat) : Finset Nat :=
  (EvenSetN 9).filter (fun u => PvsNP.EvenCovered.bitN u i = c)

/-- 奇重量点中 bit i = c 的那一半（n = 9）。 -/
def OH (i c : Nat) : Finset Nat :=
  (PvsNP.EvenCovered.OddSetN 9).filter (fun a => PvsNP.EvenCovered.bitN a i = c)

theorem mem_EH {i c u : Nat} :
    u ∈ EH i c ↔ u ∈ EvenSetN 9 ∧ PvsNP.EvenCovered.bitN u i = c := by
  simp [EH]

theorem mem_OH {i c a : Nat} :
    a ∈ OH i c ↔ a ∈ PvsNP.EvenCovered.OddSetN 9 ∧ PvsNP.EvenCovered.bitN a i = c := by
  simp [OH]

/-! ## 2 有限事实（小 `decide`，点集 512 个） -/

theorem EH00_card : (EH 0 0).card = 128 := by decide
theorem EH01_card : (EH 0 1).card = 128 := by decide

/-- 翻第 0 位：EH 0 0 → 奇 ∧ bit 0 = 1。 -/
theorem img_EH00_flip_self : (EH 0 0).image (fun u => flipN u 0) = OH 0 1 := by decide

/-- 翻第 j 位（j ≠ 0）：EH 0 0 → 奇 ∧ bit 0 = 0。 -/
theorem img_EH00_flip_other :
    ∀ j ∈ Finset.range 9, j ≠ 0 → (EH 0 0).image (fun u => flipN u j) = OH 0 0 := by
  decide

/-- 翻第 0 位：EH 0 1 → 奇 ∧ bit 0 = 0。 -/
theorem img_EH01_flip_self : (EH 0 1).image (fun u => flipN u 0) = OH 0 0 := by decide

/-- 翻第 j 位（j ≠ 0）：EH 0 1 → 奇 ∧ bit 0 = 1。 -/
theorem img_EH01_flip_other :
    ∀ j ∈ Finset.range 9, j ≠ 0 → (EH 0 1).image (fun u => flipN u j) = OH 0 1 := by
  decide

/-! ## 3 奇半区上的指示和 -/

/-- `Σ_{a ∈ OH 0 c} [a ∈ A] = |A.filter (bit · 0 = c)|`。 -/
theorem oh_sum (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 9) (c : Nat) :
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
theorem inner_sum0 (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 9)
    {j : Nat} (hj : j ∈ Finset.range 9) :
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
theorem inner_sum1 (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 9)
    {j : Nat} (hj : j ∈ Finset.range 9) :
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
    nbN 9 A u = ∑ j ∈ Finset.range 9, (if flipN u j ∈ A then 1 else 0) := by
  unfold nbN
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- `Σ_{u ∈ EH 0 0} nbN 9 A u = 8a + b`。 -/
theorem sum_half0 (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 9) :
    (∑ u ∈ EH 0 0, (nbN 9 A u : ℤ))
      = 8 * ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card : ℤ)
        + ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card : ℤ) := by
  have hpt : ∀ u, (nbN 9 A u : ℤ) =
      ∑ j ∈ Finset.range 9, (if flipN u j ∈ A then (1 : ℤ) else 0) := by
    intro u; rw [nbN_eq_sum_ite]; push_cast; rfl
  rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_comm]
  rw [Finset.sum_range_succ']
  have hrest : (∑ j ∈ Finset.range 8,
      ∑ u ∈ EH 0 0, (if flipN u (j + 1) ∈ A then (1 : ℤ) else 0))
      = 8 * ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card : ℤ) := by
    have hstep : ∀ j ∈ Finset.range 8,
        (∑ u ∈ EH 0 0, (if flipN u (j + 1) ∈ A then (1 : ℤ) else 0))
          = ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card : ℤ) := by
      intro j hj
      have hj9 : j + 1 ∈ Finset.range 9 :=
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      have hj0 : (j + 1) ≠ 0 := by omega
      rw [inner_sum0 A hA hj9, if_neg hj0]
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range]
    norm_num
  rw [inner_sum0 A hA (Finset.mem_range.mpr (by decide)), if_pos rfl, hrest]

/-- `Σ_{u ∈ EH 0 1} nbN 9 A u = 8b + a`。 -/
theorem sum_half1 (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 9) :
    (∑ u ∈ EH 0 1, (nbN 9 A u : ℤ))
      = 8 * ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card : ℤ)
        + ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card : ℤ) := by
  have hpt : ∀ u, (nbN 9 A u : ℤ) =
      ∑ j ∈ Finset.range 9, (if flipN u j ∈ A then (1 : ℤ) else 0) := by
    intro u; rw [nbN_eq_sum_ite]; push_cast; rfl
  rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_comm]
  rw [Finset.sum_range_succ']
  have hrest : (∑ j ∈ Finset.range 8,
      ∑ u ∈ EH 0 1, (if flipN u (j + 1) ∈ A then (1 : ℤ) else 0))
      = 8 * ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card : ℤ) := by
    have hstep : ∀ j ∈ Finset.range 8,
        (∑ u ∈ EH 0 1, (if flipN u (j + 1) ∈ A then (1 : ℤ) else 0))
          = ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card : ℤ) := by
      intro j hj
      have hj9 : j + 1 ∈ Finset.range 9 :=
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      have hj0 : (j + 1) ≠ 0 := by omega
      rw [inner_sum1 A hA hj9, if_neg hj0]
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range]
    norm_num
  rw [inner_sum1 A hA (Finset.mem_range.mpr (by decide)), if_pos rfl, hrest]

/-! ## 6 上界 84 -/

theorem cap9_le_84 (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 9)
    (hdef : PvsNP.EvenCovered.Definable3N 9 A) : A.card ≤ 84 := by
  have h0 := sum_half0 A hA
  have h1 := sum_half1 A hA
  have hb0 : (∑ u ∈ EH 0 0, (nbN 9 A u : ℤ)) ≤ 384 := by
    have hsum : (∑ u ∈ EH 0 0, (nbN 9 A u : ℤ)) ≤ ∑ _u ∈ EH 0 0, (3 : ℤ) :=
      Finset.sum_le_sum (fun u hu => by
        have huE : u ∈ EvenSetN 9 := (mem_EH.mp hu).1
        obtain ⟨hu512, huPar⟩ := mem_EvenSetN.mp huE
        have huA : u ∉ A := by
          intro h
          have hodd := (PvsNP.EvenCovered.mem_OddSetN.mp (hA h)).2
          omega
        exact_mod_cast nbN_le_three 9 A hA hdef u hu512 huA)
    have h384 : (∑ _u ∈ EH 0 0, (3 : ℤ)) = 384 := by
      rw [Finset.sum_const, EH00_card]; norm_num
    exact le_trans hsum (le_of_eq h384)
  have hb1 : (∑ u ∈ EH 0 1, (nbN 9 A u : ℤ)) ≤ 384 := by
    have hsum : (∑ u ∈ EH 0 1, (nbN 9 A u : ℤ)) ≤ ∑ _u ∈ EH 0 1, (3 : ℤ) :=
      Finset.sum_le_sum (fun u hu => by
        have huE : u ∈ EvenSetN 9 := (mem_EH.mp hu).1
        obtain ⟨hu512, huPar⟩ := mem_EvenSetN.mp huE
        have huA : u ∉ A := by
          intro h
          have hodd := (PvsNP.EvenCovered.mem_OddSetN.mp (hA h)).2
          omega
        exact_mod_cast nbN_le_three 9 A hA hdef u hu512 huA)
    have h384 : (∑ _u ∈ EH 0 1, (3 : ℤ)) = 384 := by
      rw [Finset.sum_const, EH01_card]; norm_num
    exact le_trans hsum (le_of_eq h384)
  have hA0 : 8 * ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card : ℤ)
      + ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card : ℤ) ≤ 384 := by
    rw [← h0]; exact hb0
  have hA1 : 8 * ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 1)).card : ℤ)
      + ((A.filter (fun a => PvsNP.EvenCovered.bitN a 0 = 0)).card : ℤ) ≤ 384 := by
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

/-! ## 7 与鸽笼对比：84 < 85（真改进） -/

/-- 鸽笼界（调用 PigeonholeN）在 n=9：`9·|A| ≤ 768`，即 `|A| ≤ 85`。 -/
theorem pigeonhole9 (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN 9)
    (hdef : PvsNP.EvenCovered.Definable3N 9 A) : 9 * A.card ≤ 768 := by
  have h := card_le_of_definableN (by norm_num : 1 ≤ 9) A hA hdef
  simpa using h

/-- 面拆分严格优于鸽笼：`84 < 85`。 -/
theorem face_beats_pigeonhole : (84 : ℕ) < 85 := by norm_num

/-- 面拆分系统的最大值：`8a+b ≤ 384`、`a+8b ≤ 384` ⇒ `a+b ≤ 84`。 -/
theorem face_system_max (a b : ℕ) (h0 : 8 * a + b ≤ 384) (h1 : a + 8 * b ≤ 384) :
    a + b ≤ 84 := by omega

/-- `(a,b) = (42,42)` 可达 `a+b = 84`：84 是这两条不等式的最好结果。 -/
theorem face_system_sharp : ∃ a b : ℕ, a + b = 84 ∧ 8 * a + b ≤ 384 ∧ a + 8 * b ≤ 384 :=
  ⟨42, 42, by norm_num, by norm_num, by norm_num⟩

/-- **真改进**：不存在只用这两条不等式就只能给到 `≤ 83` 的论证；
    85 也不可达（`a+b=85` 时 a≠b，较大者 ≥43，8·43+42 = 386 > 384）。 -/
theorem face_split_no_83 :
    ¬ (∀ a b : ℕ, 8 * a + b ≤ 384 → a + 8 * b ≤ 384 → a + b ≤ 83) := by
  intro h
  have hh := h 42 42 (by norm_num) (by norm_num)
  omega

/-- 反证 85 不可达：若 `a+b = 85` 则必违其一。 -/
theorem face_system_excludes_85 (a b : ℕ) (h0 : 8 * a + b ≤ 384) (h1 : a + 8 * b ≤ 384) :
    a + b ≠ 85 := by omega

/-! ## 8 数值复核（`#eval`，与定理独立） -/

#eval (EH 0 0).card
#eval (EH 0 1).card
#eval ((EH 0 0).image (fun u => flipN u 0)) == (OH 0 1 : Finset Nat)
#eval ((EH 0 0).image (fun u => flipN u 5)) == (OH 0 0 : Finset Nat)
#eval 3 * 2 ^ (9 - 1) / 9
#eval 2 * (3 * 2 ^ (9 - 2) / 9)

end PvsNP.Width3Capacity9Face
