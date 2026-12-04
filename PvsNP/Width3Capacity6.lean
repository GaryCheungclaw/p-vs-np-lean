/-
  PvsNP/Width3Capacity6.lean — §GGG1 宽 3 容量（n = 6）上界 = 16（机检）

  n=6：64 个点、32 个奇点、32 个偶点。核心观察（比 n=5 简单得多）：
  可定义集 A ⊆ 奇点 ⇒ 每个偶点 u 的 A-邻居数 nb(A,u) ≤ 3（codim ≤3 子立方）。
  一阶矩 Σ_{u 偶} nb(A,u) = 6|A|（翻位双射）。于是 6|A| = Σ nb ≤ 3·32 = 96 ⇒ |A| ≤ 16。
  无需 n=5 的矩/柯西-施瓦茨，纯鸽笼即可。

  本文件交付编码、桥、上界 `maxCapacity3_6_le`；witness 与等号见 Width3Capacity6Witness.lean。
  编码同 P1：点 = Nat < 64（第 i 位 = bit i）；clause = Finset (Nat × Bool)。
-/
import Mathlib.Tactic

namespace PvsNP.Width3Capacity6

set_option linter.unusedVariables false

/-! ## 0 编码 -/

def bit (k i : Nat) : Nat := (k / 2 ^ i) % 2
def w6 (k : Nat) : Nat := bit k 0 + bit k 1 + bit k 2 + bit k 3 + bit k 4 + bit k 5
def Odd6 (k : Nat) : Prop := w6 k % 2 = 1
instance decOdd6 (k : Nat) : Decidable (Odd6 k) := inferInstanceAs (Decidable (w6 k % 2 = 1))

def OddSet6 : Finset Nat := (Finset.range 64).filter (fun x => w6 x % 2 = 1)
def EvenSet6 : Finset Nat := (Finset.range 64).filter (fun x => w6 x % 2 = 0)

theorem mem_OddSet6 {x : Nat} : x ∈ OddSet6 ↔ x < 64 ∧ Odd6 x := by
  simp [OddSet6, Odd6, Finset.mem_range]
theorem mem_EvenSet6 {x : Nat} : x ∈ EvenSet6 ↔ x < 64 ∧ w6 x % 2 = 0 := by
  simp [EvenSet6, Finset.mem_range]
theorem OddSet6_card : OddSet6.card = 32 := by decide
theorem EvenSet6_card : EvenSet6.card = 32 := by decide

def flip (u i : Nat) : Nat := u ^^^ 2 ^ i

def nb (A : Finset Nat) (u : Nat) : Nat :=
  ((Finset.range 6).filter (fun i => flip u i ∈ A)).card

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

def Subcubes6 : Finset (Finset Nat) := (Finset.range 6).powerset.filter (fun S => S.card ≤ 3)
theorem mem_Subcubes6 {S : Finset Nat} : S ∈ Subcubes6 ↔ S ⊆ Finset.range 6 ∧ S.card ≤ 3 := by
  simp [Subcubes6]

def Covered (A : Finset Nat) (x : Nat) : Prop := ∃ T ∈ Subcubes6, ∀ a ∈ A, ¬ agree a x T
instance decCovered (A : Finset Nat) (x : Nat) : Decidable (Covered A x) :=
  inferInstanceAs (Decidable (∃ T ∈ Subcubes6, ∀ a ∈ A, ¬ agree a x T))

def Definable3_6 (A : Finset Nat) : Prop := ∀ x ∈ Finset.range 64, x ∉ A → Covered A x
instance decDefinable3_6 (A : Finset Nat) : Decidable (Definable3_6 A) :=
  inferInstanceAs (Decidable (∀ x ∈ Finset.range 64, x ∉ A → Covered A x))

/-- 可定义的偶点，其 A-邻居数 ≤ 3。 -/
theorem nb_le_of_definable (A : Finset Nat) (hA : A ⊆ OddSet6) (hdef : Definable3_6 A) :
    ∀ u ∈ EvenSet6, nb A u ≤ 3 := by
  intro u hu
  obtain ⟨hu64, huEven⟩ := mem_EvenSet6.mp hu
  have huA : u ∉ A := by
    intro h
    have hodd : Odd6 u := (mem_OddSet6.mp (hA h)).2
    simp only [Odd6] at hodd; omega
  obtain ⟨T, hT, hTA⟩ := hdef u (Finset.mem_range.mpr hu64) huA
  obtain ⟨hTsub, hTcard⟩ := mem_Subcubes6.mp hT
  have hsub : (Finset.range 6).filter (fun i => flip u i ∈ A) ⊆ T := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hi6, hiA⟩ := hi
    by_contra hiT
    apply hTA (flip u i) hiA
    intro j hjT
    have hj6 : j < 6 := Finset.mem_range.mp (hTsub hjT)
    have hji : j ≠ i := fun h => hiT (h ▸ hjT)
    exact bit_flip_ne hji
  calc nb A u = ((Finset.range 6).filter (fun i => flip u i ∈ A)).card := rfl
    _ ≤ T.card := Finset.card_le_card hsub
    _ ≤ 3 := hTcard

/-! ## 2 一阶矩：Σ_{偶点} nb = 6|A| -/

theorem image_flip_Even : ∀ i ∈ Finset.range 6, (EvenSet6.image (fun u => flip u i)) = OddSet6 := by
  decide

theorem nb_eq_sum_ite (A : Finset Nat) (u : Nat) :
    nb A u = ∑ i ∈ Finset.range 6, (if flip u i ∈ A then 1 else 0) := by
  unfold nb
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- 每个 i < 6：翻位双射使指示和 = |A|。 -/
theorem sum_indicator (A : Finset Nat) (hA : A ⊆ OddSet6) (i : Nat) (hi : i ∈ Finset.range 6) :
    (∑ u ∈ EvenSet6, (if flip u i ∈ A then (1 : ℤ) else 0)) = (A.card : ℤ) := by
  have himg := image_flip_Even i hi
  have hinj : ∀ x ∈ EvenSet6, ∀ y ∈ EvenSet6, flip x i = flip y i → x = y := by
    intro x _ y _ h
    unfold flip at h
    have := congrArg (fun t => t ^^^ 2 ^ i) h
    rwa [xor_cancel x i, xor_cancel y i] at this
  have key : (∑ a ∈ EvenSet6.image (fun u => flip u i), (if a ∈ A then (1 : ℤ) else 0))
      = ∑ u ∈ EvenSet6, (if flip u i ∈ A then (1 : ℤ) else 0) :=
    Finset.sum_image hinj
  calc (∑ u ∈ EvenSet6, (if flip u i ∈ A then (1 : ℤ) else 0))
      = ∑ a ∈ EvenSet6.image (fun u => flip u i), (if a ∈ A then (1 : ℤ) else 0) := key.symm
    _ = ∑ a ∈ OddSet6, (if a ∈ A then (1 : ℤ) else 0) := by rw [himg]
    _ = A.card := by
        have hfilter : OddSet6.filter (fun a => a ∈ A) = A := by
          ext a
          exact ⟨fun h => (Finset.mem_filter.mp h).2,
            fun h => Finset.mem_filter.mpr ⟨hA h, h⟩⟩
        rw [← Finset.sum_filter, hfilter]; simp

/-- 一阶矩（ℤ 版）：Σ_{偶点} nb = 6|A|。 -/
theorem sum_nb6 (A : Finset Nat) (hA : A ⊆ OddSet6) :
    (∑ u ∈ EvenSet6, (nb A u : ℤ)) = 6 * (A.card : ℤ) := by
  have hpt : ∀ u, (nb A u : ℤ) =
      ∑ i ∈ Finset.range 6, (if flip u i ∈ A then (1 : ℤ) else 0) := by
    intro u; rw [nb_eq_sum_ite]; push_cast; rfl
  calc (∑ u ∈ EvenSet6, (nb A u : ℤ))
      = ∑ u ∈ EvenSet6, ∑ i ∈ Finset.range 6, (if flip u i ∈ A then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl (fun u _ => hpt u)
    _ = ∑ i ∈ Finset.range 6, ∑ u ∈ EvenSet6, (if flip u i ∈ A then (1 : ℤ) else 0) :=
        Finset.sum_comm
    _ = ∑ i ∈ Finset.range 6, (A.card : ℤ) :=
        Finset.sum_congr rfl (fun i hi => sum_indicator A hA i hi)
    _ = 6 * (A.card : ℤ) := by rw [Finset.sum_const, Finset.card_range]; norm_num

/-! ## 3 容量上界 = 16 -/

theorem cap6_le (A : Finset Nat) (hA : A ⊆ OddSet6) (hdef : Definable3_6 A) :
    A.card ≤ 16 := by
  have hsum := sum_nb6 A hA
  have hbound : (∑ u ∈ EvenSet6, (nb A u : ℤ)) ≤ ∑ _u ∈ EvenSet6, (3 : ℤ) :=
    Finset.sum_le_sum (fun u hu => by exact_mod_cast nb_le_of_definable A hA hdef u hu)
  have h96 : (∑ _u ∈ EvenSet6, (3 : ℤ)) = 96 := by
    rw [Finset.sum_const, EvenSet6_card]; norm_num
  have hcardZ : (A.card : ℤ) ≤ 16 := by
    have h6 : 6 * (A.card : ℤ) ≤ 96 := by
      rw [← hsum]
      calc (∑ u ∈ EvenSet6, (nb A u : ℤ)) ≤ (∑ _u ∈ EvenSet6, (3 : ℤ)) := hbound
        _ = 96 := h96
    linarith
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
  (Finset.range 64).filter (fun x => Sat F x)

theorem definable_of_term (F : Finset (Finset (Nat × Bool)))
    (hwidth : ∀ C ∈ F, C.card ≤ 3) (hvar : ∀ C ∈ F, ∀ l ∈ C, l.1 < 6) :
    Definable3_6 (models F) := by
  intro x hx64 hxM
  have hnot : ¬ Sat F x := fun hs => hxM (Finset.mem_filter.mpr ⟨hx64, hs⟩)
  obtain ⟨C, hCF, hC⟩ : ∃ C ∈ F, Falsifies C x := by
    by_contra h
    apply hnot
    intro C hCF
    by_contra hc
    exact h ⟨C, hCF, fun l hl hlx => hc ⟨l, hl, hlx⟩⟩
  refine ⟨C.image Prod.fst, mem_Subcubes6.mpr ⟨?_, ?_⟩, ?_⟩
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

/-- **§GGG1 上界**：n=6、宽 ≤3 term，模型全为奇重量 ⇒ 至多 16 个模型。 -/
theorem maxCapacity3_6_le (F : Finset (Finset (Nat × Bool)))
    (hwidth : ∀ C ∈ F, C.card ≤ 3) (hvar : ∀ C ∈ F, ∀ l ∈ C, l.1 < 6)
    (hodd : ∀ x < 64, Sat F x → Odd6 x) : (models F).card ≤ 16 := by
  refine cap6_le _ ?_ (definable_of_term F hwidth hvar)
  intro x hx
  obtain ⟨hx64, hsat⟩ := Finset.mem_filter.mp hx
  exact mem_OddSet6.mpr ⟨Finset.mem_range.mp hx64, hodd x (Finset.mem_range.mp hx64) hsat⟩

/-! ## 5 退化：32 奇点 / 容量 16 = 2 -/

theorem degenerate_n6 : OddSet6.card = 32 ∧ OddSet6.card / 16 = 2 :=
  ⟨OddSet6_card, by decide⟩

end PvsNP.Width3Capacity6
