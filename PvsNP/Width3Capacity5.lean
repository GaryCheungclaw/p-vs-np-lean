/-
  PvsNP/Width3Capacity5.lean — §V1 宽 3 容量（n = 5）

  I1 用 Python 穷举：n=5 时「clause 宽 ≤3 的合取、解集全是奇重量点」最多装 8 个奇点
  （n=4 是 6，见 Width3Capacity.lean）。本卡交付其中【可达】半边为定理：

  * `maxCapacity3_5_ge`：显式 13 条宽 3 clause 的 term，模型恰为 8 个奇点（`decide` 验）。
  * `witness_models5` / `witness_odd5`：该 witness 的模型集与奇重量性。
  * `degenerate_n5`：16 个奇点 / 容量 8 = 2，确认计数路线退化。

  【未完成 · 诚实的卡点】上界 `_le`（n=5、宽 ≤3、模型全奇 ⇒ 模型数 ≤ 8）本卡未形式化。
  已确认的精确归约（都验算过，但组合核心仍未在 200 行内落地）：
   记 f(u) = 偶点 u 的 A-邻居数（A = 模型集，A ⊆ 16 个奇点）。
   - |A| ≥ 10：Σ_u f(u) = 5|A| ≥ 50 > 3·16 ⇒ 某偶点 f ≥ 4 ⇒ 不被覆盖（初等鸽笼）。
   - |A| = 9：设 g = 3 − f。若到处 f ≤ 3，则 g ≥ 0、Σg = 3，
       由两次双计数得 Σf² = 45 + 4M（M = A 中 Hamming 距离 2 的无序对数），
       且 Σf² = 126 + Σg²，于是 4M = 81 + Σg² ∈ {84, 86, 90} ⇒ M = 21。
       但【每个 9-子集都有 M ≥ 22】（Python 穷举 11440 个 9-子集确认），矛盾。
   核心难点正是最后这一步「M ≥ 22」（= 距 2 图每个 7-子集至少 12 条边），
   它是一个真正的 10-正则图 16 点上小极值问题，写好需 ~200 行分情形，超出本卡预算。
   Python 独立确认：n=5 容量恰为 8，witness 见 `maxCapacity3_5_ge`。

  编码同 P1：点 = Nat < 32（第 i 位 = bit i）；clause = Finset (Nat × Bool)。
-/
import Mathlib.Tactic

namespace PvsNP.Width3Capacity5

set_option linter.unusedVariables false

/-! ## 0 编码 -/

/-- 第 `i` 位。 -/
def bit (k i : Nat) : Nat := (k / 2 ^ i) % 2

/-- 5 位重量。 -/
def w5 (k : Nat) : Nat := bit k 0 + bit k 1 + bit k 2 + bit k 3 + bit k 4

/-- 奇重量。 -/
def Odd5 (k : Nat) : Prop := w5 k % 2 = 1

instance decOdd5 (k : Nat) : Decidable (Odd5 k) := inferInstanceAs (Decidable (w5 k % 2 = 1))

/-- `{0,…,31}` 中的奇重量点（共 16 个）。 -/
def OddSet5 : Finset Nat := (Finset.range 32).filter (fun x => w5 x % 2 = 1)

/-- 偶重量点（共 16 个）。 -/
def EvenSet5 : Finset Nat := (Finset.range 32).filter (fun x => w5 x % 2 = 0)

theorem mem_OddSet5 {x : Nat} : x ∈ OddSet5 ↔ x < 32 ∧ Odd5 x := by
  simp [OddSet5, Odd5, Finset.mem_range]
theorem mem_EvenSet5 {x : Nat} : x ∈ EvenSet5 ↔ x < 32 ∧ w5 x % 2 = 0 := by
  simp [EvenSet5, Finset.mem_range]
theorem OddSet5_card : OddSet5.card = 16 := by decide
theorem EvenSet5_card : EvenSet5.card = 16 := by decide

/-- 翻转第 `i` 位（异或 `2^i`）。 -/
def flip (u i : Nat) : Nat := u ^^^ 2 ^ i

/-- 点 `u` 在 `A` 里的 Hamming 距离 1 邻居个数。 -/
def nb (A : Finset Nat) (u : Nat) : Nat :=
  ((Finset.range 5).filter (fun i => flip u i ∈ A)).card

theorem nb_mono {A B : Finset Nat} (h : A ⊆ B) (u : Nat) : nb A u ≤ nb B u := by
  unfold nb
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, h hi.2⟩

/-- 翻一位只改动该位：对 `j ≠ i`，第 `j` 位不变。 -/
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

/-! ## 1 子立方 / 可定义性 -/

def agree (a x : Nat) (S : Finset Nat) : Prop := ∀ i ∈ S, bit a i = bit x i

instance decAgree (a x : Nat) (S : Finset Nat) : Decidable (agree a x S) :=
  inferInstanceAs (Decidable (∀ i ∈ S, bit a i = bit x i))

/-- 全部 codim ≤3 子立方（`S ⊆ {0,…,4}` 且 `|S| ≤ 3`）。 -/
def Subcubes5 : Finset (Finset Nat) := (Finset.range 5).powerset.filter (fun S => S.card ≤ 3)

theorem mem_Subcubes5 {S : Finset Nat} :
    S ∈ Subcubes5 ↔ S ⊆ Finset.range 5 ∧ S.card ≤ 3 := by
  simp [Subcubes5]

def Covered (A : Finset Nat) (x : Nat) : Prop := ∃ T ∈ Subcubes5, ∀ a ∈ A, ¬ agree a x T

instance decCovered (A : Finset Nat) (x : Nat) : Decidable (Covered A x) :=
  inferInstanceAs (Decidable (∃ T ∈ Subcubes5, ∀ a ∈ A, ¬ agree a x T))

/-- `A` 是 3-CNF 可定义的（每个外部点被一条不碰 `A` 的 codim ≤3 子立方穿过）。 -/
def Definable3_5 (A : Finset Nat) : Prop := ∀ x ∈ Finset.range 32, x ∉ A → Covered A x

instance decDefinable3_5 (A : Finset Nat) : Decidable (Definable3_5 A) :=
  inferInstanceAs (Decidable (∀ x ∈ Finset.range 32, x ∉ A → Covered A x))

/-- **桥**：可定义 ⇒ 偶点的 A-邻居数 ≤ 3。（`_le` 会用到；本卡保留为可复用引理。） -/
theorem nb_le_of_definable (A : Finset Nat) (hA : A ⊆ OddSet5) (hdef : Definable3_5 A) :
    ∀ u ∈ EvenSet5, nb A u ≤ 3 := by
  intro u hu
  obtain ⟨hu32, huEven⟩ := mem_EvenSet5.mp hu
  have huA : u ∉ A := by
    intro h
    have hodd : Odd5 u := (mem_OddSet5.mp (hA h)).2
    simp only [Odd5] at hodd
    omega
  obtain ⟨T, hT, hTA⟩ := hdef u (Finset.mem_range.mpr hu32) huA
  obtain ⟨hTsub, hTcard⟩ := mem_Subcubes5.mp hT
  have hsub : (Finset.range 5).filter (fun i => flip u i ∈ A) ⊆ T := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hi5, hiA⟩ := hi
    by_contra hiT
    apply hTA (flip u i) hiA
    intro j hjT
    have hj5 : j < 5 := Finset.mem_range.mp (hTsub hjT)
    have hji : j ≠ i := fun h => hiT (h ▸ hjT)
    exact bit_flip_ne hji
  calc nb A u = ((Finset.range 5).filter (fun i => flip u i ∈ A)).card := rfl
    _ ≤ T.card := Finset.card_le_card hsub
    _ ≤ 3 := hTcard

/-! ## 2 CNF 层：宽 ≤3 term 的模型集 -/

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

/-- term 的模型集（限 `x < 32`）。 -/
def models (F : Finset (Finset (Nat × Bool))) : Finset Nat :=
  (Finset.range 32).filter (fun x => Sat F x)

theorem definable_of_term (F : Finset (Finset (Nat × Bool)))
    (hwidth : ∀ C ∈ F, C.card ≤ 3) (hvar : ∀ C ∈ F, ∀ l ∈ C, l.1 < 5) :
    Definable3_5 (models F) := by
  intro x hx32 hxM
  have hnot : ¬ Sat F x := fun hs => hxM (Finset.mem_filter.mpr ⟨hx32, hs⟩)
  obtain ⟨C, hCF, hC⟩ : ∃ C ∈ F, Falsifies C x := by
    by_contra h
    apply hnot
    intro C hCF
    by_contra hc
    exact h ⟨C, hCF, fun l hl hlx => hc ⟨l, hl, hlx⟩⟩
  refine ⟨C.image Prod.fst, mem_Subcubes5.mpr ⟨?_, ?_⟩, ?_⟩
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

/-! ## 3 可达方向：显式 term 恰有 8 个奇重量模型 -/

/-- 达到 8 的显式 term（13 条宽 3 clause）。 -/
def WitnessClauses5 : Finset (Finset (Nat × Bool)) :=
  { {(0, false), (1, true), (2, true)}, {(0, false), (1, true), (3, false)},
    {(0, false), (1, true), (4, true)}, {(0, false), (2, false), (3, false)},
    {(0, false), (3, false), (4, false)}, {(0, true), (1, false), (2, true)},
    {(0, true), (1, false), (3, true)}, {(0, true), (1, false), (4, false)},
    {(0, true), (2, false), (4, false)}, {(0, true), (3, false), (4, false)},
    {(1, false), (2, false), (4, false)}, {(1, true), (2, false), (3, false)},
    {(2, true), (3, true), (4, true)} }

theorem witness_models5 :
    models WitnessClauses5 = ({4, 7, 8, 11, 14, 16, 19, 21} : Finset Nat) := by decide
theorem witness_odd5 : ∀ x ∈ ({4, 7, 8, 11, 14, 16, 19, 21} : Finset Nat), Odd5 x := by decide

/-- **§V1 主定理（可达）**：存在宽 ≤3 term，恰 8 个模型且全奇重量。 -/
theorem maxCapacity3_5_ge : ∃ F : Finset (Finset (Nat × Bool)),
    (∀ C ∈ F, C.card ≤ 3) ∧ (∀ C ∈ F, ∀ l ∈ C, l.1 < 5) ∧
    (models F).card = 8 ∧ (∀ x < 32, Sat F x → Odd5 x) := by
  refine ⟨WitnessClauses5, by decide, by decide, ?_, ?_⟩
  · rw [witness_models5]; decide
  · intro x hx32 hs
    have hm : x ∈ models WitnessClauses5 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx32, hs⟩
    rw [witness_models5] at hm
    exact witness_odd5 x hm

/-! ## 4 退化确认：16 奇点 / 容量 8 = 2 -/

theorem degenerate_n5 : OddSet5.card = 16 ∧ OddSet5.card / 8 = 2 := by
  exact ⟨OddSet5_card, by decide⟩

/-! ## 5 数值复核（`#eval`，均廉价，与定理独立） -/

#eval OddSet5.card
#eval EvenSet5.card
#eval ({4, 7, 8, 11, 14, 16, 19, 21} : Finset Nat).card
#eval decide (Definable3_5 ({4, 7, 8, 11, 14, 16, 19, 21} : Finset Nat))
#eval (16 + 8 - 1) / 8

end PvsNP.Width3Capacity5
