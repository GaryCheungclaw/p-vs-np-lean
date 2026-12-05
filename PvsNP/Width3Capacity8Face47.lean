/-
  PvsNP/Width3Capacity8Face47.lean — §AD1 n=8：「48 不可达」，上界收紧到 47（机检）

  `Width3Capacity8Face.lean` 用「按 bit 0 分半」只能得到 `cap8_le_48`，且在 48 处是紧的
  （单靠每点 `nb ≤ 3` 挤不动）。本文件换一条路，把上界推到 **47**。

  论证（反证，设 `|A| = 48`）：
  1. 双计数 `Σ_{偶点 u} nb(u) = 8·|A| = 384 = 3·128`，而每个偶点 `nb ≤ 3`
     ⇒ **每个偶点恰有 3 个 A-邻居**（`nb_eq_three`）。
  2. 取偶点 `0`。令 `T = {i < 8 : flipN 0 i ∈ A}`，则 `|T| = nb(0) = 3`。
     `hdef` 给出过 `0` 的 A-free 子立方 `T'`（`|T'| ≤ 3`）。
     任一 `i ∈ T`（即 `2^i ∈ A`）必须落在 `T'` 里（否则 `2^i` 与 `0` 在 `T'` 上一致，
     违背 A-free），故 `T ⊆ T'`，`|T| = |T'| = 3`，`T = T'`：**`T` 上的强制面是 A-free 的**。
  3. 于是：偶点 `u` 在 `T` 上全 `0` ⇒ `u ∉ A` 且它 3 个 A-邻居的翻位坐标全在 `T` 里
     ⇒ `∀ i ∈ T, flipN u i ∈ A`（`forced`）。
  4. 取 `t₁ ∈ T`、`j ∉ T`（`|T| = 3 < 8`），令 `p = flipN (flipN 0 t₁) j`（`2^{t₁} ⊕ 2^j`，
     偶重量 2、故 `p ∉ A`）。对每个 `i ∉ T`，取 `u = flipN (flipN 0 j) i`
     （偶重量、在 `T` 上全 0），由第 3 步 `flipN u t₁ = flipN p i ∈ A`。
     共有 `8 - 3 = 5` 个 `i ∉ T` ⇒ `nb(p) ≥ 5`，与第 1 步的 `nb(p) = 3` 矛盾。
  ⇒ `|A| ≠ 48`，配合 `cap8_le_48` 得 `|A| ≤ 47`。

  ⚠️ 本文件的 `T` 是**从 A 里取出来的**（不是预设某个坐标三元组），所以论证对任意 `A` 成立。
-/
import PvsNP.Width3Capacity8Face

namespace PvsNP.Width3Capacity8Face47

open PvsNP.PigeonholeN
open PvsNP.EvenCovered (bitN weightN OddSetN mem_OddSetN agreeN SubcubesN CoveredN
  Definable3N)

set_option linter.unusedVariables false
set_option maxRecDepth 10000

/-! ## 1 位操作小引理 -/

theorem bitN_zero (i : Nat) : bitN 0 i = 0 := by
  unfold bitN; simp

theorem flipN_zero (i : Nat) : flipN 0 i = 2 ^ i := by
  unfold flipN; rw [Nat.zero_xor]

theorem bitN_two_pow (i j : Nat) : bitN (2 ^ i) j = if i = j then 1 else 0 := by
  unfold bitN
  rw [show 2 ^ i / 2 ^ j % 2 = ((Nat.testBit (2 ^ i) j)).toNat from
    (Nat.toNat_testBit _ _).symm]
  rw [Nat.testBit_two_pow]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- 翻两位与顺序无关。 -/
theorem flipN_comm (u i j : Nat) : flipN (flipN u i) j = flipN (flipN u j) i := by
  unfold flipN
  rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_comm (2 ^ i) (2 ^ j)]

theorem subcubesN_mem {n : Nat} {S : Finset Nat} :
    S ∈ SubcubesN n ↔ S ⊆ Finset.range n ∧ S.card ≤ 3 := by
  unfold SubcubesN
  rw [Finset.mem_filter, Finset.mem_powerset]

/-- `u` 在 `T` 上全取 0。 -/
def zeroOn (T : Finset Nat) (u : Nat) : Prop := ∀ j ∈ T, bitN u j = 0

instance decZeroOn (T : Finset Nat) (u : Nat) : Decidable (zeroOn T u) :=
  inferInstanceAs (Decidable (∀ j ∈ T, bitN u j = 0))

theorem zeroOn_zero (T : Finset Nat) : zeroOn T 0 := fun _ _ => bitN_zero _

/-! ## 2 计数：`|A| = 48` ⇒ 每个偶点恰 3 个 A-邻居 -/

theorem nb_eq_three (A : Finset Nat) (hA : A ⊆ OddSetN 8)
    (hdef : Definable3N 8 A) (hcard : A.card = 48) :
    ∀ u ∈ EvenSetN 8, nbN 8 A u = 3 := by
  have hle : ∀ u ∈ EvenSetN 8, nbN 8 A u ≤ 3 := by
    intro u hu
    obtain ⟨hu256, _⟩ := mem_EvenSetN.mp hu
    have huA : u ∉ A := by
      intro h
      have hodd := (mem_OddSetN.mp (hA h)).2
      have hev := (mem_EvenSetN.mp hu).2
      omega
    exact nbN_le_three 8 A hA hdef u hu256 huA
  have hsum : ∑ u ∈ EvenSetN 8, nbN 8 A u = 8 * 48 := by
    rw [n_mul_card_eq_sum (by norm_num : 1 ≤ 8) A hA, hcard]
  have hEcard : (EvenSetN 8).card = 128 := by
    rw [evenSetN_card (by norm_num : 1 ≤ 8)]; norm_num
  have hdeficit : ∑ u ∈ EvenSetN 8, (3 - nbN 8 A u) = 0 := by
    rw [Finset.sum_tsub_distrib (EvenSetN 8) (fun u hu => hle u hu),
      Finset.sum_const, hEcard, smul_eq_mul, hsum]
  intro u hu
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := EvenSetN 8)
    (f := fun u => 3 - nbN 8 A u) (fun i _ => Nat.zero_le _)).mp hdeficit u hu
  have := hle u hu
  omega

/-! ## 3 强制面：偶点 0 的邻居坐标集 `T` 上的面是 A-free 的 -/

theorem face_forced (A : Finset Nat) (hA : A ⊆ OddSetN 8)
    (hdef : Definable3N 8 A) (hcard : A.card = 48) :
    ∃ T ⊆ Finset.range 8, T.card = 3 ∧
      (∀ a ∈ A, ¬ agreeN a 0 T) ∧
      (∀ u, u ∈ EvenSetN 8 → zeroOn T u → ∀ i ∈ T, flipN u i ∈ A) := by
  have hB := nb_eq_three A hA hdef hcard
  have h0even : (0 : Nat) ∈ EvenSetN 8 := by
    rw [mem_EvenSetN]
    exact ⟨by norm_num, by decide⟩
  have h0notA : (0 : Nat) ∉ A := by
    intro h
    have hodd := (mem_OddSetN.mp (hA h)).2
    have hw : weightN 8 0 % 2 = 0 := by decide
    omega
  have hnb0 : nbN 8 A 0 = 3 := hB 0 h0even
  obtain ⟨T', hT'mem, hT'⟩ := hdef 0 (Finset.mem_range.mpr (by norm_num)) h0notA
  obtain ⟨hT'sub, hT'card⟩ := subcubesN_mem.mp hT'mem
  -- `T = {i < 8 : flipN 0 i ∈ A}`
  set T : Finset Nat := (Finset.range 8).filter (fun i => flipN 0 i ∈ A) with hTdef
  have hTsub8 : T ⊆ Finset.range 8 := fun x hx => Finset.mem_of_mem_filter x hx
  have hTcard : T.card = 3 := by
    have : nbN 8 A 0 = T.card := rfl
    omega
  -- 每个 `i ∈ T` 必在 `T'` 里
  have hTsubT' : T ⊆ T' := by
    intro i hi
    have hflip : flipN 0 i ∈ A := (Finset.mem_filter.mp hi).2
    by_contra hiT'
    exact hT' (flipN 0 i) hflip (fun j hjT' => by
      have hji : j ≠ i := fun h => hiT' (h ▸ hjT')
      rw [bitN_flip_ne hji, bitN_zero])
  have hTeq : T' = T :=
    (Finset.eq_of_subset_of_card_le hTsubT' (by omega)).symm
  have hface : ∀ a ∈ A, ¬ agreeN a 0 T := hTeq ▸ hT'
  refine ⟨T, hTsub8, hTcard, hface, ?_⟩
  -- 强制：偶点 `u` 在 `T` 上全 0 ⇒ 翻 `T` 内任一坐标都落在 `A`
  intro u huE hu0 i hiT
  have huA : u ∉ A := fun h =>
    hface u h (fun j hjT => by rw [hu0 j hjT, bitN_zero])
  have hnb : nbN 8 A u = 3 := hB u huE
  have hsub : (Finset.range 8).filter (fun k => flipN u k ∈ A) ⊆ T := by
    intro k hk
    obtain ⟨hk8, hkA⟩ := Finset.mem_filter.mp hk
    by_contra hkT
    exact hface (flipN u k) hkA (fun j hjT => by
      have hjk : j ≠ k := by
        intro hjk
        exact hkT (hjk ▸ hjT)
      rw [bitN_flip_ne hjk, hu0 j hjT, bitN_zero])
  have hfil : ((Finset.range 8).filter (fun k => flipN u k ∈ A)).card = 3 := by
    simpa [nbN] using hnb
  have heq : (Finset.range 8).filter (fun k => flipN u k ∈ A) = T :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem : i ∈ (Finset.range 8).filter (fun k => flipN u k ∈ A) := heq.symm ▸ hiT
  exact (Finset.mem_filter.mp hmem).2

/-! ## 4 主定理：`cap8_le_47` -/

theorem cap8_le_47 (A : Finset Nat) (hA : A ⊆ OddSetN 8)
    (hdef : Definable3N 8 A) : A.card ≤ 47 := by
  have h48 := PvsNP.Width3Capacity8Face.cap8_le_48 A hA hdef
  by_contra hcon
  have hcard : A.card = 48 := by omega
  obtain ⟨T, hTsub8, hTcard, hface, hforced⟩ := face_forced A hA hdef hcard
  -- `T` 非空、补集非空
  have hTpos : 0 < T.card := by omega
  obtain ⟨t1, ht1T⟩ := Finset.card_pos.mp hTpos
  have ht1_8 : t1 < 8 := Finset.mem_range.mp (hTsub8 ht1T)
  have hcomp_card : (Finset.range 8 \ T).card = 5 := by
    rw [Finset.card_sdiff]
    have hinter : T ∩ Finset.range 8 = T := Finset.inter_eq_left.mpr hTsub8
    rw [hinter, hTcard]
    norm_num
  have hcomp : (Finset.range 8 \ T).Nonempty := by
    rw [← Finset.card_pos, hcomp_card]; norm_num
  obtain ⟨j, hjmem⟩ := hcomp
  have hj8 : j < 8 := Finset.mem_range.mp (Finset.mem_sdiff.mp hjmem).1
  have hjT : j ∉ T := (Finset.mem_sdiff.mp hjmem).2
  -- 关键点 `p = 2^{t1} + 2^j`（偶重量）
  set p : Nat := flipN (flipN 0 t1) j with hpdef
  have hpE : p ∈ EvenSetN 8 := by
    rw [mem_EvenSetN]
    refine ⟨?_, ?_⟩
    · rw [hpdef]
      exact flipN_lt_pow (flipN_lt_pow (by norm_num : 0 < 2 ^ 8) ht1_8) hj8
    · rw [hpdef]
      have h1 := weightN_flip_parity (n := 8) (i := t1) (x := 0) ht1_8
      have h2 := weightN_flip_parity (n := 8) (i := j) (x := flipN 0 t1) hj8
      have hw0 : weightN 8 0 % 2 = 0 := by decide
      rw [h2, h1, hw0]
  have hpA : p ∉ A := by
    intro h
    have hodd := (mem_OddSetN.mp (hA h)).2
    have hev := (mem_EvenSetN.mp hpE).2
    omega
  have hB := nb_eq_three A hA hdef hcard
  -- 补集上每个 `i` 都给出 `p` 的一个 A-邻居
  have hge : 5 ≤ nbN 8 A p := by
    have hsub : (Finset.range 8 \ T) ⊆ (Finset.range 8).filter (fun i => flipN p i ∈ A) := by
      intro i hi
      obtain ⟨hi8, hiT⟩ := Finset.mem_sdiff.mp hi
      have hilt : i < 8 := Finset.mem_range.mp hi8
      refine Finset.mem_filter.mpr ⟨hi8, ?_⟩
      have huE : flipN (flipN 0 j) i ∈ EvenSetN 8 := by
        rw [mem_EvenSetN]
        refine ⟨flipN_lt_pow (flipN_lt_pow (by norm_num : 0 < 2 ^ 8) hj8) hilt, ?_⟩
        have h1 := weightN_flip_parity (n := 8) (i := j) (x := 0) hj8
        have h2 := weightN_flip_parity (n := 8) (i := i) (x := flipN 0 j) hilt
        have hw0 : weightN 8 0 % 2 = 0 := by decide
        rw [h2, h1, hw0]
      have hu0 : zeroOn T (flipN (flipN 0 j) i) := by
        intro k hkT
        have hki : k ≠ i := fun h => hiT (h ▸ hkT)
        have hkj : k ≠ j := fun h => hjT (h ▸ hkT)
        rw [bitN_flip_ne hki, bitN_flip_ne hkj, bitN_zero]
      have hflip : flipN (flipN (flipN 0 j) i) t1 = flipN p i := by
        rw [hpdef, flipN_comm (flipN 0 j) i t1, flipN_comm 0 j t1]
      exact hflip ▸ hforced (flipN (flipN 0 j) i) huE hu0 t1 ht1T
    calc 5 = (Finset.range 8 \ T).card := hcomp_card.symm
      _ ≤ _ := Finset.card_le_card hsub
      _ = nbN 8 A p := rfl
  have hp3 : nbN 8 A p = 3 := hB p hpE
  omega

end PvsNP.Width3Capacity8Face47
