/-
  PvsNP/PigeonholeHalf.lean — §AE2 劈半恒等式（一般 n）

  记 `A ⊆ OddSetN n`，`a = #{x ∈ A : bitN x 0 = 0}`，`b = #{x ∈ A : bitN x 0 = 1}`，
  `EH n c` 为偶重量点中最低位为 `c` 的那一半。则

      Σ_{u ∈ EH n 0} nbN n A u = (n-1) * a + b
      Σ_{u ∈ EH n 1} nbN n A u = (n-1) * b + a

  组合证明：数对 `(u,i)`，`u ∈ EH n c`、`i < n`、`flipN u i ∈ A`。
  对固定 `i ≠ 0`，`u ↦ flipN u i` 是 `EH n c` 与 `A ∩ {bit0 = c}` 之间的双射，
  贡献 `a`（`c=0`）或 `b`（`c=1`）；对 `i = 0`，翻位把 `bit0 = c` 变成 `bit0 = 1-c`，
  贡献 `b`（`c=0`）或 `a`（`c=1`）。故总和 `(n-1)*c计数 + (1-c)计数`。

  零 `sorry` / 零 `admit` / 零新增 `axiom`，不用 `native_decide`。
-/
import PvsNP.PigeonholeN

namespace PvsNP.PigeonholeHalf

open Finset
open PvsNP.EvenCovered (bitN OddSetN mem_OddSetN)
open PvsNP.PigeonholeN

set_option linter.unusedVariables false

/-! ## 1 半区与计数定义 -/

/-- 偶重量点中最低位为 `c` 的半区。 -/
def EH (n c : Nat) : Finset Nat :=
  (EvenSetN n).filter (fun u => bitN u 0 = c)

theorem mem_EH {n c u : Nat} :
    u ∈ EH n c ↔ u ∈ EvenSetN n ∧ bitN u 0 = c := by
  simp [EH]

/-- `A` 中最低位为 `c` 的点数。 -/
def Cnt (A : Finset Nat) (c : Nat) : Nat :=
  (A.filter (fun x => bitN x 0 = c)).card

/-- `A` 中最低位为 0 的点数 `a`。 -/
def aCount (A : Finset Nat) : Nat := Cnt A 0

/-- `A` 中最低位为 1 的点数 `b`。 -/
def bCount (A : Finset Nat) : Nat := Cnt A 1

/-- 最低位只取 0 或 1。 -/
theorem bitN_zero_le_one (x : Nat) : bitN x 0 ≤ 1 := by
  unfold bitN
  have h : (x / 2 ^ 0) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  omega

/-! ## 2 `nbN` 写成指示函数之和 -/

theorem nbN_eq_sum (n : Nat) (A : Finset Nat) (u : Nat) :
    nbN n A u = ∑ i ∈ Finset.range n, (if flipN u i ∈ A then 1 else 0) := by
  unfold PvsNP.PigeonholeN.nbN
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- 指示函数求和即过滤集基数。 -/
theorem sum_ite_mem_card (s : Finset Nat) (p : Nat → Prop) [DecidablePred p] :
    ∑ u ∈ s, (if p u then 1 else 0) = (s.filter p).card := by
  rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]

/-! ## 3 每条「翻位记录」的计数 -/

/-- 记录集：`u ∈ EH n c` 且 `flipN u i ∈ A`。 -/
def T (n c i : Nat) (A : Finset Nat) : Finset Nat :=
  (EH n c).filter (fun u => flipN u i ∈ A)

/-- `i = 0`：翻最低位把 `bit0 = c` 变成 `bit0 = 1 - c`，双射到 `A` 的 `1-c` 半边。 -/
theorem card_T_zero {n c : Nat} (hn : 1 ≤ n) (hc : c ≤ 1) (A : Finset Nat)
    (hA : A ⊆ OddSetN n) :
    (T n c 0 A).card = Cnt A (1 - c) := by
  unfold T Cnt
  apply Finset.card_bij (fun u _ => flipN u 0)
  · intro u hu
    simp only [Finset.mem_filter] at hu ⊢
    obtain ⟨huEH, huA⟩ := hu
    obtain ⟨-, huBit⟩ := mem_EH.mp huEH
    refine ⟨huA, ?_⟩
    rw [bitN_flip_same, huBit]
  · intro u _ v _ hv
    calc u = flipN (flipN u 0) 0 := (flipN_flipN u 0).symm
      _ = flipN (flipN v 0) 0 := by rw [hv]
      _ = v := flipN_flipN v 0
  · intro x hx
    obtain ⟨hxA, hxBit⟩ := Finset.mem_filter.mp hx
    refine ⟨flipN x 0, ?_, flipN_flipN x 0⟩
    simp only [Finset.mem_filter]
    obtain ⟨hxlt, hxpar⟩ := mem_OddSetN.mp (hA hxA)
    refine ⟨mem_EH.mpr ⟨?_, ?_⟩, ?_⟩
    · exact PvsNP.PigeonholeN.mem_EvenSetN.mpr
        ⟨flipN_lt_pow hxlt (by omega),
          by rw [weightN_flip_parity (by omega : 0 < n), hxpar]⟩
    · rw [bitN_flip_same, hxBit]
      omega
    · rw [flipN_flipN]
      exact hxA

/-- `i ≠ 0`：翻第 `i` 位不动最低位，双射到 `A` 的 `c` 半边。 -/
theorem card_T_ne {n i c : Nat} (hi : i ≠ 0) (hin : i < n) (A : Finset Nat)
    (hA : A ⊆ OddSetN n) :
    (T n c i A).card = Cnt A c := by
  unfold T Cnt
  apply Finset.card_bij (fun u _ => flipN u i)
  · intro u hu
    simp only [Finset.mem_filter] at hu ⊢
    obtain ⟨huEH, huA⟩ := hu
    obtain ⟨-, huBit⟩ := mem_EH.mp huEH
    refine ⟨huA, ?_⟩
    rw [bitN_flip_ne (u := u) (i := i) (j := 0) (Ne.symm hi)]
    exact huBit
  · intro u _ v _ hv
    calc u = flipN (flipN u i) i := (flipN_flipN u i).symm
      _ = flipN (flipN v i) i := by rw [hv]
      _ = v := flipN_flipN v i
  · intro x hx
    obtain ⟨hxA, hxBit⟩ := Finset.mem_filter.mp hx
    refine ⟨flipN x i, ?_, flipN_flipN x i⟩
    simp only [Finset.mem_filter]
    obtain ⟨hxlt, hxpar⟩ := mem_OddSetN.mp (hA hxA)
    refine ⟨mem_EH.mpr ⟨?_, ?_⟩, ?_⟩
    · exact PvsNP.PigeonholeN.mem_EvenSetN.mpr
        ⟨flipN_lt_pow hxlt hin, by rw [weightN_flip_parity hin, hxpar]⟩
    · rw [bitN_flip_ne (u := x) (i := i) (j := 0) (Ne.symm hi)]
      exact hxBit
    · rw [flipN_flipN]
      exact hxA

/-! ## 4 两条内层和 -/

theorem inner_zero {n c : Nat} (hn : 1 ≤ n) (hc : c ≤ 1) (A : Finset Nat)
    (hA : A ⊆ OddSetN n) :
    (∑ u ∈ EH n c, (if flipN u 0 ∈ A then 1 else 0)) = Cnt A (1 - c) := by
  rw [sum_ite_mem_card]
  exact card_T_zero hn hc A hA

theorem inner_ne {n i c : Nat} (hi : i ≠ 0) (hin : i < n) (A : Finset Nat)
    (hA : A ⊆ OddSetN n) :
    (∑ u ∈ EH n c, (if flipN u i ∈ A then 1 else 0)) = Cnt A c := by
  rw [sum_ite_mem_card]
  exact card_T_ne hi hin A hA

/-! ## 5 主定理：一般 n 的劈半恒等式 -/

theorem sum_half_general {n c : Nat} (hn : 1 ≤ n) (hc : c ≤ 1) (A : Finset Nat)
    (hA : A ⊆ OddSetN n) :
    (∑ u ∈ EH n c, nbN n A u) = (n - 1) * Cnt A c + Cnt A (1 - c) := by
  have hn0 : 0 < n := by omega
  have hzero : (∑ u ∈ EH n c, (if flipN u 0 ∈ A then 1 else 0)) = Cnt A (1 - c) :=
    inner_zero hn hc A hA
  have hne : ∀ i ∈ (Finset.range n).erase 0,
      (∑ u ∈ EH n c, (if flipN u i ∈ A then 1 else 0)) = Cnt A c := by
    intro i hi
    exact inner_ne (Finset.mem_erase.mp hi).1
      (Finset.mem_range.mp (Finset.mem_erase.mp hi).2) A hA
  calc
    (∑ u ∈ EH n c, nbN n A u)
        = ∑ u ∈ EH n c, ∑ i ∈ Finset.range n,
            (if flipN u i ∈ A then 1 else 0) := by
          refine Finset.sum_congr rfl (fun u _ => nbN_eq_sum n A u)
      _ = ∑ i ∈ Finset.range n, ∑ u ∈ EH n c,
            (if flipN u i ∈ A then 1 else 0) := Finset.sum_comm
      _ = Cnt A (1 - c) + (n - 1) * Cnt A c := by
          rw [← Finset.add_sum_erase (Finset.range n) (fun i =>
            ∑ u ∈ EH n c, (if flipN u i ∈ A then 1 else 0))
            (Finset.mem_range.mpr hn0)]
          rw [hzero]
          have hrest : (∑ i ∈ (Finset.range n).erase 0,
              ∑ u ∈ EH n c, (if flipN u i ∈ A then 1 else 0))
              = (n - 1) * Cnt A c := by
            have hcard : ((Finset.range n).erase 0).card = n - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hn0),
                Finset.card_range]
            rw [Finset.sum_congr rfl hne, Finset.sum_const, smul_eq_mul, hcard]
          rw [hrest]
      _ = (n - 1) * Cnt A c + Cnt A (1 - c) := Nat.add_comm _ _

/-- **`c = 0` 半边**：`Σ_{u ∈ EH 0} nbN = (n-1)·a + b`。 -/
theorem sum_half0 {n : Nat} (hn : 1 ≤ n) (A : Finset Nat) (hA : A ⊆ OddSetN n) :
    (∑ u ∈ EH n 0, nbN n A u) = (n - 1) * aCount A + bCount A := by
  have h := sum_half_general (c := 0) hn (by norm_num) A hA
  simpa [aCount, bCount, Cnt] using h

/-- **`c = 1` 半边**：`Σ_{u ∈ EH 1} nbN = (n-1)·b + a`。 -/
theorem sum_half1 {n : Nat} (hn : 1 ≤ n) (A : Finset Nat) (hA : A ⊆ OddSetN n) :
    (∑ u ∈ EH n 1, nbN n A u) = (n - 1) * bCount A + aCount A := by
  have h := sum_half_general (c := 1) hn (by norm_num) A hA
  simpa [aCount, bCount, Cnt] using h

/-! ## 6 数值版（n = 5,6,7,8，取 `A = OddSetN n`，逐个 `decide`） -/

theorem num5 :
    (∑ u ∈ EH 5 0, nbN 5 (OddSetN 5) u)
      = (5 - 1) * aCount (OddSetN 5) + bCount (OddSetN 5) := by decide

theorem num6 :
    (∑ u ∈ EH 6 0, nbN 6 (OddSetN 6) u)
      = (6 - 1) * aCount (OddSetN 6) + bCount (OddSetN 6) := by decide

theorem num7 :
    (∑ u ∈ EH 7 0, nbN 7 (OddSetN 7) u)
      = (7 - 1) * aCount (OddSetN 7) + bCount (OddSetN 7) := by decide

theorem num8 :
    (∑ u ∈ EH 8 0, nbN 8 (OddSetN 8) u)
      = (8 - 1) * aCount (OddSetN 8) + bCount (OddSetN 8) := by decide

end PvsNP.PigeonholeHalf
