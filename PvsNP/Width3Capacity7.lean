/-
  PvsNP/Width3Capacity7.lean — §III1 宽 3 容量（n = 7）上界 = 27（机检）

  一般鸽笼（把 n=6 的式子推广）：
  设 A ⊆ 奇点（偶重量点）、且 A 宽 ≤3 可定义。则
    (i) 每个偶点 u 的 A-邻居数 nb(A,u) ≤ 3（codim ≤3 子立方覆盖，对任意 n 成立）；
    (ii) 一阶矩 Σ_{u 偶} nb(A,u) = n·|A|（翻位双射）；
    (iii) 偶点数 = 2^(n−1)。
  于是 n·|A| = Σ nb ≤ 3·2^(n−1)，即 |A| ≤ ⌊3·2^(n−1)/n⌋。

  代入：n=4 ⇒ 24/4 = 6（对）；n=5 ⇒ 48/5 ⇒ 9（真值 8，鸽笼松 1，需矩/柯西-施瓦茨，见
  Width3Capacity5）；n=6 ⇒ 96/6 = 16（对）；n=7 ⇒ 192/7 ⇒ 27。

  本文件交付 n=7 的上界 `maxCapacity3_7_le : models ≤ 27`
  （192/7 = 27.43，整数上界 27；24 ≤ 真值 ≤ 27，区间未闭合）。
  编码同 n=6：点 = Nat < 128（第 i 位 = bit i）；clause = Finset (Nat × Bool)。
-/
import Mathlib.Tactic

namespace PvsNP.Width3Capacity7

set_option linter.unusedVariables false
set_option maxRecDepth 10000

/-! ## 0 编码 -/

def bit (k i : Nat) : Nat := (k / 2 ^ i) % 2
def w7 (k : Nat) : Nat :=
  bit k 0 + bit k 1 + bit k 2 + bit k 3 + bit k 4 + bit k 5 + bit k 6
def Odd7 (k : Nat) : Prop := w7 k % 2 = 1
instance decOdd7 (k : Nat) : Decidable (Odd7 k) := inferInstanceAs (Decidable (w7 k % 2 = 1))

def OddSet7 : Finset Nat := (Finset.range 128).filter (fun x => w7 x % 2 = 1)
def EvenSet7 : Finset Nat := (Finset.range 128).filter (fun x => w7 x % 2 = 0)

theorem mem_OddSet7 {x : Nat} : x ∈ OddSet7 ↔ x < 128 ∧ Odd7 x := by
  simp [OddSet7, Odd7, Finset.mem_range]
theorem mem_EvenSet7 {x : Nat} : x ∈ EvenSet7 ↔ x < 128 ∧ w7 x % 2 = 0 := by
  simp [EvenSet7, Finset.mem_range]
theorem OddSet7_card : OddSet7.card = 64 := by decide
theorem EvenSet7_card : EvenSet7.card = 64 := by decide

def flip (u i : Nat) : Nat := u ^^^ 2 ^ i

def nb (A : Finset Nat) (u : Nat) : Nat :=
  ((Finset.range 7).filter (fun i => flip u i ∈ A)).card

theorem xor_cancel (u i : Nat) : (u ^^^ 2 ^ i) ^^^ 2 ^ i = u := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem bit_flip_ne {u i j : Nat} (hij : j ≠ i) : bit (flip u i) j = bit u j := by
  unfold flip bit
  have h1 : (u ^^^ 2 ^ i) / 2 ^ j % 2 = (Nat.testBit (u ^^^ 2 ^ i) j).toNat :=
    (Nat.toNat_testBit _ _).symm
  have h2 : u / 2 ^ j % 2 = (Nat.testBit u j).toNat := (Nat.toNat_testBit _ _).symm
  rw [h1, h2]
  have hb : Nat.testBit (u ^^^ 2 ^ i) j = Nat.testBit u j := by
    rw [Nat.testBit_xor]
    have hz : Nat.testBit (2 ^ i) j = false := by
      rw [Nat.testBit_two_pow]; simp [Ne.symm hij]
    rw [hz]; simp
  rw [hb]

/-! ## 1 子立方 / 可定义性 / 邻居界 -/

def agree (a x : Nat) (S : Finset Nat) : Prop := ∀ i ∈ S, bit a i = bit x i
instance decAgree (a x : Nat) (S : Finset Nat) : Decidable (agree a x S) :=
  inferInstanceAs (Decidable (∀ i ∈ S, bit a i = bit x i))

def Subcubes7 : Finset (Finset Nat) := (Finset.range 7).powerset.filter (fun S => S.card ≤ 3)
theorem mem_Subcubes7 {S : Finset Nat} : S ∈ Subcubes7 ↔ S ⊆ Finset.range 7 ∧ S.card ≤ 3 := by
  simp [Subcubes7]

def Covered (A : Finset Nat) (x : Nat) : Prop := ∃ T ∈ Subcubes7, ∀ a ∈ A, ¬ agree a x T
instance decCovered (A : Finset Nat) (x : Nat) : Decidable (Covered A x) :=
  inferInstanceAs (Decidable (∃ T ∈ Subcubes7, ∀ a ∈ A, ¬ agree a x T))

def Definable3_7 (A : Finset Nat) : Prop := ∀ x ∈ Finset.range 128, x ∉ A → Covered A x
instance decDefinable3_7 (A : Finset Nat) : Decidable (Definable3_7 A) :=
  inferInstanceAs (Decidable (∀ x ∈ Finset.range 128, x ∉ A → Covered A x))

/-- 可定义的偶点，其 A-邻居数 ≤ 3。 -/
theorem nb_le_of_definable (A : Finset Nat) (hA : A ⊆ OddSet7) (hdef : Definable3_7 A) :
    ∀ u ∈ EvenSet7, nb A u ≤ 3 := by
  intro u hu
  obtain ⟨hu128, huEven⟩ := mem_EvenSet7.mp hu
  have huA : u ∉ A := by
    intro h
    have hodd : Odd7 u := (mem_OddSet7.mp (hA h)).2
    simp only [Odd7] at hodd; omega
  obtain ⟨T, hT, hTA⟩ := hdef u (Finset.mem_range.mpr hu128) huA
  obtain ⟨hTsub, hTcard⟩ := mem_Subcubes7.mp hT
  have hsub : (Finset.range 7).filter (fun i => flip u i ∈ A) ⊆ T := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hi7, hiA⟩ := hi
    by_contra hiT
    apply hTA (flip u i) hiA
    intro j hjT
    have hj7 : j < 7 := Finset.mem_range.mp (hTsub hjT)
    have hji : j ≠ i := fun h => hiT (h ▸ hjT)
    exact bit_flip_ne hji
  calc nb A u = ((Finset.range 7).filter (fun i => flip u i ∈ A)).card := rfl
    _ ≤ T.card := Finset.card_le_card hsub
    _ ≤ 3 := hTcard

/-! ## 2 一阶矩：Σ_{偶点} nb = 7|A| -/

theorem image_flip_Even : ∀ i ∈ Finset.range 7, (EvenSet7.image (fun u => flip u i)) = OddSet7 := by
  decide

theorem nb_eq_sum_ite (A : Finset Nat) (u : Nat) :
    nb A u = ∑ i ∈ Finset.range 7, (if flip u i ∈ A then 1 else 0) := by
  unfold nb
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- 每个 i < 7：翻位双射使指示和 = |A|。 -/
theorem sum_indicator (A : Finset Nat) (hA : A ⊆ OddSet7) (i : Nat) (hi : i ∈ Finset.range 7) :
    (∑ u ∈ EvenSet7, (if flip u i ∈ A then (1 : ℤ) else 0)) = (A.card : ℤ) := by
  have himg := image_flip_Even i hi
  have hinj : ∀ x ∈ EvenSet7, ∀ y ∈ EvenSet7, flip x i = flip y i → x = y := by
    intro x _ y _ h
    unfold flip at h
    have := congrArg (fun t => t ^^^ 2 ^ i) h
    rwa [xor_cancel x i, xor_cancel y i] at this
  have key : (∑ a ∈ EvenSet7.image (fun u => flip u i), (if a ∈ A then (1 : ℤ) else 0))
      = ∑ u ∈ EvenSet7, (if flip u i ∈ A then (1 : ℤ) else 0) :=
    Finset.sum_image hinj
  calc (∑ u ∈ EvenSet7, (if flip u i ∈ A then (1 : ℤ) else 0))
      = ∑ a ∈ EvenSet7.image (fun u => flip u i), (if a ∈ A then (1 : ℤ) else 0) := key.symm
    _ = ∑ a ∈ OddSet7, (if a ∈ A then (1 : ℤ) else 0) := by rw [himg]
    _ = A.card := by
        have hfilter : OddSet7.filter (fun a => a ∈ A) = A := by
          ext a
          exact ⟨fun h => (Finset.mem_filter.mp h).2,
            fun h => Finset.mem_filter.mpr ⟨hA h, h⟩⟩
        rw [← Finset.sum_filter, hfilter]; simp

/-- 一阶矩（ℤ 版）：Σ_{偶点} nb = 7|A|。 -/
theorem sum_nb7 (A : Finset Nat) (hA : A ⊆ OddSet7) :
    (∑ u ∈ EvenSet7, (nb A u : ℤ)) = 7 * (A.card : ℤ) := by
  have hpt : ∀ u, (nb A u : ℤ) =
      ∑ i ∈ Finset.range 7, (if flip u i ∈ A then (1 : ℤ) else 0) := by
    intro u; rw [nb_eq_sum_ite]; push_cast; rfl
  calc (∑ u ∈ EvenSet7, (nb A u : ℤ))
      = ∑ u ∈ EvenSet7, ∑ i ∈ Finset.range 7, (if flip u i ∈ A then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl (fun u _ => hpt u)
    _ = ∑ i ∈ Finset.range 7, ∑ u ∈ EvenSet7, (if flip u i ∈ A then (1 : ℤ) else 0) :=
        Finset.sum_comm
    _ = ∑ i ∈ Finset.range 7, (A.card : ℤ) :=
        Finset.sum_congr rfl (fun i hi => sum_indicator A hA i hi)
    _ = 7 * (A.card : ℤ) := by rw [Finset.sum_const, Finset.card_range]; norm_num

/-! ## 3 容量上界 = 27 -/

theorem cap7_le (A : Finset Nat) (hA : A ⊆ OddSet7) (hdef : Definable3_7 A) :
    A.card ≤ 27 := by
  have hsum := sum_nb7 A hA
  have hbound : (∑ u ∈ EvenSet7, (nb A u : ℤ)) ≤ ∑ _u ∈ EvenSet7, (3 : ℤ) :=
    Finset.sum_le_sum (fun u hu => by exact_mod_cast nb_le_of_definable A hA hdef u hu)
  have h192 : (∑ _u ∈ EvenSet7, (3 : ℤ)) = 192 := by
    rw [Finset.sum_const, EvenSet7_card]; norm_num
  have hcardZ : (A.card : ℤ) ≤ 27 := by
    have h7 : 7 * (A.card : ℤ) ≤ 192 := by
      rw [← hsum]
      calc (∑ u ∈ EvenSet7, (nb A u : ℤ)) ≤ (∑ _u ∈ EvenSet7, (3 : ℤ)) := hbound
        _ = 192 := h192
    omega
  exact_mod_cast hcardZ

/-! ## 4 CNF 层：宽 ≤3 term 的模型集 -/

def LitSat (l : Nat × Bool) (x : Nat) : Prop := bit x l.1 = (if l.2 then 1 else 0)
def SatLit (C : Finset (Nat × Bool)) (x : Nat) : Prop := ∃ l ∈ C, LitSat l x
def Sat (F : Finset (Finset (Nat × Bool))) (x : Nat) : Prop := ∀ C ∈ F, SatLit C x
def Falsifies (C : Finset (Nat × Bool)) (x : Nat) : Prop := ∀ l ∈ C, ¬ LitSat l x
instance decLitSat (l : Nat × Bool) (x : Nat) : Decidable (LitSat l x) :=
  inferInstanceAs (Decidable (bit x l.1 = (if l.2 then 1 else 0)))
instance decSatLit (C : Finset (Nat × Bool)) (x : Nat) : Decidable (SatLit C x) :=
  inferInstanceAs (Decidable (∃ l ∈ C, LitSat l x))
instance decSat (F : Finset (Finset (Nat × Bool))) (x : Nat) : Decidable (Sat F x) :=
  inferInstanceAs (Decidable (∀ C ∈ F, SatLit C x))
instance decSatPred (F : Finset (Finset (Nat × Bool))) : DecidablePred (fun x => Sat F x) :=
  fun x => decSat F x

def models (F : Finset (Finset (Nat × Bool))) : Finset Nat :=
  (Finset.range 128).filter (fun x => Sat F x)

theorem definable_of_term (F : Finset (Finset (Nat × Bool)))
    (hwidth : ∀ C ∈ F, C.card ≤ 3) (hvar : ∀ C ∈ F, ∀ l ∈ C, l.1 < 7) :
    Definable3_7 (models F) := by
  intro x hx128 hxM
  have hnot : ¬ Sat F x := fun hs => hxM (Finset.mem_filter.mpr ⟨hx128, hs⟩)
  obtain ⟨C, hCF, hC⟩ : ∃ C ∈ F, Falsifies C x := by
    by_contra h
    apply hnot
    intro C hCF
    by_contra hc
    exact h ⟨C, hCF, fun l hl hlx => hc ⟨l, hl, hlx⟩⟩
  refine ⟨C.image Prod.fst, mem_Subcubes7.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (hvar C hCF l hl)
  · calc (C.image Prod.fst).card ≤ C.card := Finset.card_image_le
      _ ≤ 3 := hwidth C hCF
  · intro a ha hagree
    obtain ⟨l, hl, hla⟩ := (Finset.mem_filter.mp ha).2 C hCF
    exact hC l hl (by
      show bit x l.1 = (if l.2 then 1 else 0)
      rw [← hagree l.1 (Finset.mem_image.mpr ⟨l, hl, rfl⟩)]
      exact hla)

/-- **§III1 上界**：n=7、宽 ≤3 term，模型全为奇重量 ⇒ 至多 27 个模型。
    192/7 = 27.43；上界 27，下界 24（Python），区间 [24,27] 未闭合。 -/
theorem maxCapacity3_7_le (F : Finset (Finset (Nat × Bool)))
    (hwidth : ∀ C ∈ F, C.card ≤ 3) (hvar : ∀ C ∈ F, ∀ l ∈ C, l.1 < 7)
    (hodd : ∀ x < 128, Sat F x → Odd7 x) : (models F).card ≤ 27 := by
  refine cap7_le _ ?_ (definable_of_term F hwidth hvar)
  intro x hx
  obtain ⟨hx128, hsat⟩ := Finset.mem_filter.mp hx
  exact mem_OddSet7.mpr ⟨Finset.mem_range.mp hx128, hodd x (Finset.mem_range.mp hx128) hsat⟩

/-! ## 5 退化计数 -/

theorem degenerate_n7 : OddSet7.card = 64 ∧ (192 : Nat) / 7 = 27 :=
  ⟨OddSet7_card, by decide⟩

end PvsNP.Width3Capacity7
