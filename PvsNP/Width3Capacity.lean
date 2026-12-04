/-
  PvsNP/Width3Capacity.lean — §P1 宽 3 容量（n = 4 钉成定理）

  I1（`paper/WIDTH_ASSESSMENT.md`）用 Python 穷举：n=4 时「clause 宽 ≤3 的合取、
  解集全是奇重量点」最多装 6 个奇点（宽 ≤2 只有 4）。
  1. `maxCapacity3_4_le`：宽 ≤3 term，模型全为奇重量 ⇒ 模型数 ≤ 6。
     （组合论证：奇点 8 个，缺 1 个就必有一条 codim ≤3 子立方穿过某偶点而不碰
     模型集，与 3-CNF 可定义性矛盾。）
  2. `maxCapacity3_4_ge`：显式 8 个 clause 的 term 恰有 6 个模型（`decide` 验）。
  3. `maxCapacity3_4_eq`：合并 = 6。
  4. `majority_fails_width3`：`x0∨x1∨x2` 的三个满足点逐坐标多数 = 0000 不满足。
  5. `count_bound_degenerates`：8 个奇点 / 容量 6 ⇒ 项数下界只剩 ≥ 2，无信息。

  编码：点 = Nat < 16（第 i 位 = bit i）；clause = Finset (Nat × Bool)，
  (i, true) 是文字 x_i，(i, false) 是 ¬x_i。
-/
import Mathlib.Tactic

namespace PvsNP.Width3Capacity

set_option linter.unusedVariables false

/-! ## 0 编码、子立方、可定义性 -/

/-- 第 `i` 位（0/1）。 -/
def bit (k i : Nat) : Nat := (k / 2 ^ i) % 2

/-- 4 位重量。 -/
def w4 (k : Nat) : Nat := bit k 0 + bit k 1 + bit k 2 + bit k 3

/-- 奇重量。 -/
def Odd4 (k : Nat) : Prop := w4 k % 2 = 1

instance decOdd4 (k : Nat) : Decidable (Odd4 k) := inferInstanceAs (Decidable (w4 k % 2 = 1))

/-- `{0,…,15}` 中的奇重量点（共 8 个）。 -/
def OddSet : Finset Nat := (Finset.range 16).filter (fun x => w4 x % 2 = 1)

theorem OddSet_eq : OddSet = ({1, 2, 4, 7, 8, 11, 13, 14} : Finset Nat) := by decide
theorem OddSet_card : OddSet.card = 8 := by decide
theorem mem_OddSet {x : Nat} : x ∈ OddSet ↔ x < 16 ∧ Odd4 x := by simp [OddSet, Odd4]

theorem odd_of_mem_OddSet {x : Nat} (h : x ∈ OddSet) : Odd4 x := (mem_OddSet.mp h).2

/-- `a` 与 `x` 在所有 `i ∈ S` 上一致（逐位比较 0/1）。 -/
def agree (a x : Nat) (S : Finset Nat) : Prop := ∀ i ∈ S, bit a i = bit x i

instance decAgree (a x : Nat) (S : Finset Nat) : Decidable (agree a x S) :=
  inferInstanceAs (Decidable (∀ i ∈ S, bit a i = bit x i))

/-- 全部 codim ≤3 子立方（「固定哪些坐标」的集合 `S ⊆ {0,1,2,3}`）。 -/
def Subcubes : Finset (Finset Nat) := (Finset.range 4).powerset.filter (fun S => S.card ≤ 3)

theorem mem_Subcubes {S : Finset Nat} : S ∈ Subcubes ↔ S ⊆ Finset.range 4 ∧ S.card ≤ 3 := by
  simp [Subcubes]

/-- 点 `x` 被 `A` 用某个 codim ≤3 子立方「隔开」。 -/
def Covered (A : Finset Nat) (x : Nat) : Prop := ∃ T ∈ Subcubes, ∀ a ∈ A, ¬ agree a x T

/-- `A` 是 3-CNF 可定义的：每个不在 `A` 的点都被一条不碰 `A` 的 codim ≤3
    子立方穿过（子立方 = 某个宽 ≤3 clause 的伪解集）。 -/
def Definable3 (A : Finset Nat) : Prop := ∀ x ∈ Finset.range 16, x ∉ A → Covered A x

instance decCovered (A : Finset Nat) (x : Nat) : Decidable (Covered A x) :=
  inferInstanceAs (Decidable (∃ T ∈ Subcubes, ∀ a ∈ A, ¬ agree a x T))

instance decDefinable3 (A : Finset Nat) : Decidable (Definable3 A) :=
  inferInstanceAs (Decidable (∀ x ∈ Finset.range 16, x ∉ A → Covered A x))

/-! ## 1 逐位小引理（枚举 16 种） -/

theorem bit_zero (i : Nat) : bit 0 i = 0 := by simp [bit]
theorem bit_two_pow (i j : Nat) (hi : i < 4) (hj : j < 4) :
    bit (2 ^ j) i = if i = j then 1 else 0 := by interval_cases i <;> interval_cases j <;> decide
theorem bit_compl (i j : Nat) (hi : i < 4) (hj : j < 4) :
    bit (15 - 2 ^ j) i = if i = j then 0 else 1 := by interval_cases i <;> interval_cases j <;> decide

theorem bit_fifteen (i : Nat) (hi : i < 4) : bit 15 i = 1 := by interval_cases i <;> decide
theorem w4_two_pow (j : Nat) (hj : j < 4) : w4 (2 ^ j) = 1 := by interval_cases j <;> decide
theorem w4_compl (j : Nat) (hj : j < 4) : w4 (15 - 2 ^ j) = 3 := by interval_cases j <;> decide
theorem two_pow_mem (j : Nat) (hj : j < 4) : 2 ^ j ∈ OddSet := by
  rw [OddSet_eq]; interval_cases j <;> decide

theorem compl_mem (j : Nat) (hj : j < 4) : 15 - 2 ^ j ∈ OddSet := by
  rw [OddSet_eq]; interval_cases j <;> decide

theorem card_erase_two {s : Finset Nat} {a c : Nat} (ha : a ∈ s) (hc : c ∈ s) (hac : a ≠ c) :
    ((s.erase a).erase c).card = s.card - 2 := by
  have hca : c ≠ a := fun h => hac h.symm
  simp only [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hca, hc⟩),
    Finset.card_erase_of_mem ha]
  omega

/-- `S ⊆ {0,1,2,3}` 且 `|S| ≤ 3` ⇒ 有坐标不在 `S` 里。 -/
theorem exists_notMem_of_card_le (S : Finset Nat) (hsub : S ⊆ Finset.range 4)
    (hcard : S.card ≤ 3) : ∃ j, j < 4 ∧ j ∉ S := by
  by_contra h
  push Not at h
  have hsub' : Finset.range 4 ⊆ S := fun j hj => h j (Finset.mem_range.mp hj)
  have := Finset.card_le_card hsub'
  rw [Finset.card_range] at this
  omega

/-! ## 2 组合核心：奇点集缺一点 ⇒ 必有偶点不被隔开 -/

/-- 若 `A ⊆ Odd` 且 `|A| ≥ 7`，则存在偶重量点 `x < 16` 不被 `A` 的任何
    codim ≤3 子立方隔开。两种情形：全 1 位点都在（取 0000），或某 1 位点缺失
    （则 3 位点全在，取 1111）。 -/
theorem exists_even_uncovered (A : Finset Nat) (hA : A ⊆ OddSet) (hcard : 7 ≤ A.card) :
    ∃ x, x < 16 ∧ w4 x % 2 = 0 ∧ ¬ Covered A x := by
  by_cases h1 : (Finset.range 4).image (fun j => 2 ^ j) ⊆ A
  · -- 情形一：{1,2,4,8} ⊆ A，取 x = 0
    refine ⟨0, by decide, by decide, ?_⟩
    rintro ⟨T, hT, hTA⟩
    obtain ⟨hTsub, hTcard⟩ := mem_Subcubes.mp hT
    obtain ⟨j, hj4, hjT⟩ := exists_notMem_of_card_le T hTsub hTcard
    have hjA : 2 ^ j ∈ A := h1 (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj4, rfl⟩)
    apply hTA (2 ^ j) hjA
    intro i hiT
    have hi4 : i < 4 := Finset.mem_range.mp (hTsub hiT)
    have hne : i ≠ j := fun h => hjT (h ▸ hiT)
    rw [bit_two_pow i j hi4 hj4]
    simp [hne, bit_zero]
  · -- 情形二：某个 2^j ∉ A；因 |A| ≥ 7，{7,11,13,14} 全在，取 x = 15
    obtain ⟨q, hq_mem, hqA⟩ := Finset.not_subset.mp h1
    refine ⟨15, by decide, by decide, ?_⟩
    rintro ⟨T, hT, hTA⟩
    obtain ⟨hTsub, hTcard⟩ := mem_Subcubes.mp hT
    obtain ⟨j, hj4, hjT⟩ := exists_notMem_of_card_le T hTsub hTcard
    have hqOdd : q ∈ OddSet := by
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hq_mem
      exact two_pow_mem j' (Finset.mem_range.mp hj')
    have hpA : 15 - 2 ^ j ∈ A := by
      by_contra hp
      have hpOdd : 15 - 2 ^ j ∈ OddSet := compl_mem j hj4
      have hqp : q ≠ 15 - 2 ^ j := by
        intro h
        have hq1 : w4 q = 1 := by
          obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hq_mem
          exact w4_two_pow j' (Finset.mem_range.mp hj')
        have hp3 : w4 (15 - 2 ^ j) = 3 := w4_compl j hj4
        have : w4 q = w4 (15 - 2 ^ j) := by rw [h]
        omega
      have hsub : A ⊆ (OddSet.erase q).erase (15 - 2 ^ j) := by
        intro a ha
        exact Finset.mem_erase.mpr ⟨fun h => hp (h ▸ ha),
          Finset.mem_erase.mpr ⟨fun h => hqA (h ▸ ha), hA ha⟩⟩
      have hc6 : ((OddSet.erase q).erase (15 - 2 ^ j)).card = 6 := by
        have h := card_erase_two hqOdd hpOdd hqp
        have h8 : OddSet.card = 8 := OddSet_card
        omega
      have hle : A.card ≤ ((OddSet.erase q).erase (15 - 2 ^ j)).card :=
        Finset.card_le_card hsub
      omega
    apply hTA (15 - 2 ^ j) hpA
    intro i hiT
    have hi4 : i < 4 := Finset.mem_range.mp (hTsub hiT)
    have hne : i ≠ j := fun h => hjT (h ▸ hiT)
    rw [bit_compl i j hi4 hj4]
    simp [hne, bit_fifteen i hi4]

/-! ## 3 容量上界 = 6 -/

theorem cap3_le (A : Finset Nat) (hA : A ⊆ OddSet) (hdef : Definable3 A) : A.card ≤ 6 := by
  by_contra hle
  have h7 : 7 ≤ A.card := by omega
  obtain ⟨x, hx16, hxe, hnc⟩ := exists_even_uncovered A hA h7
  refine hnc (hdef x (Finset.mem_range.mpr hx16) ?_)
  intro hx
  have hodd : Odd4 x := odd_of_mem_OddSet (hA hx)
  simp only [Odd4] at hodd
  omega

/-! ## 4 CNF 层：宽 ≤3 term 的模型集 -/

/-- 文字 `(i, true) = x_i`，`(i, false) = ¬x_i` 在点 `x` 上为真。 -/
def LitSat (l : Nat × Bool) (x : Nat) : Prop := bit x l.1 = (if l.2 then 1 else 0)

/-- clause 在点上为真。 -/
def SatLit (C : Finset (Nat × Bool)) (x : Nat) : Prop := ∃ l ∈ C, LitSat l x

/-- term（clause 之合取）在点上为真。 -/
def Sat (F : Finset (Finset (Nat × Bool))) (x : Nat) : Prop := ∀ C ∈ F, SatLit C x

/-- `x` 使 clause `C` 全假。 -/
def Falsifies (C : Finset (Nat × Bool)) (x : Nat) : Prop := ∀ l ∈ C, ¬ LitSat l x

instance decLitSat (l : Nat × Bool) (x : Nat) : Decidable (LitSat l x) :=
  inferInstanceAs (Decidable (bit x l.1 = (if l.2 then 1 else 0)))
instance decSatLit (C : Finset (Nat × Bool)) (x : Nat) : Decidable (SatLit C x) :=
  inferInstanceAs (Decidable (∃ l ∈ C, LitSat l x))
instance decSat (F : Finset (Finset (Nat × Bool))) (x : Nat) : Decidable (Sat F x) :=
  inferInstanceAs (Decidable (∀ C ∈ F, SatLit C x))
instance decSatPred (F : Finset (Finset (Nat × Bool))) : DecidablePred (fun x => Sat F x) :=
  fun x => decSat F x

/-- term 的模型集（限 `x < 16`）。 -/
def models (F : Finset (Finset (Nat × Bool))) : Finset Nat :=
  (Finset.range 16).filter (fun x => Sat F x)

/-- 桥：宽 ≤3 term 的模型集是 3-CNF 可定义的（被否 clause 的伪解集当子立方）。 -/
theorem definable_of_term (F : Finset (Finset (Nat × Bool)))
    (hwidth : ∀ C ∈ F, C.card ≤ 3) (hvar : ∀ C ∈ F, ∀ l ∈ C, l.1 < 4) :
    Definable3 (models F) := by
  intro x hx16 hxM
  have hnot : ¬ Sat F x := fun hs => hxM (Finset.mem_filter.mpr ⟨hx16, hs⟩)
  obtain ⟨C, hCF, hC⟩ : ∃ C ∈ F, Falsifies C x := by
    by_contra h
    apply hnot
    intro C hCF
    by_contra hc
    exact h ⟨C, hCF, fun l hl hlx => hc ⟨l, hl, hlx⟩⟩
  refine ⟨C.image Prod.fst, mem_Subcubes.mpr ⟨?_, ?_⟩, ?_⟩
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

/-- **§P1 主定理（上界）**：n=4、宽 ≤3 term，模型全为奇重量 ⇒ 至多 6 个模型。 -/
theorem maxCapacity3_4_le (F : Finset (Finset (Nat × Bool)))
    (hwidth : ∀ C ∈ F, C.card ≤ 3) (hvar : ∀ C ∈ F, ∀ l ∈ C, l.1 < 4)
    (hodd : ∀ x < 16, Sat F x → Odd4 x) : (models F).card ≤ 6 := by
  refine cap3_le _ ?_ (definable_of_term F hwidth hvar)
  intro x hx
  obtain ⟨hx16, hsat⟩ := Finset.mem_filter.mp hx
  exact mem_OddSet.mpr ⟨Finset.mem_range.mp hx16,
    hodd x (Finset.mem_range.mp hx16) hsat⟩

/-- 达到 6 的显式 term（8 个宽 3 clause）。 -/
def WitnessClauses : Finset (Finset (Nat × Bool)) :=
  { {(0, false), (1, false), (2, false)}, {(0, false), (1, false), (3, true)},
    {(0, false), (2, false), (3, true)}, {(0, true), (1, true), (2, true)},
    {(0, true), (1, true), (3, false)}, {(0, true), (2, true), (3, false)},
    {(1, false), (2, false), (3, true)}, {(1, true), (2, true), (3, false)} }

theorem witness_models : models WitnessClauses = ({1, 2, 4, 11, 13, 14} : Finset Nat) := by decide
theorem witness_odd : ∀ x ∈ ({1, 2, 4, 11, 13, 14} : Finset Nat), Odd4 x := by decide

/-- **§P1 主定理（可达）**：存在宽 ≤3 term，恰 6 个模型且全为奇重量。 -/
theorem maxCapacity3_4_ge : ∃ F : Finset (Finset (Nat × Bool)),
    (∀ C ∈ F, C.card ≤ 3) ∧ (∀ C ∈ F, ∀ l ∈ C, l.1 < 4) ∧
    (models F).card = 6 ∧ (∀ x < 16, Sat F x → Odd4 x) := by
  refine ⟨WitnessClauses, by decide, by decide, ?_, ?_⟩
  · rw [witness_models]; decide
  · intro x hx16 hs
    have hm : x ∈ models WitnessClauses := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx16, hs⟩
    rw [witness_models] at hm
    exact witness_odd x hm

/-- **n=4 的宽 3 容量恰为 6**。 -/
theorem maxCapacity3_4_eq :
    (∀ F : Finset (Finset (Nat × Bool)), (∀ C ∈ F, C.card ≤ 3) →
        (∀ C ∈ F, ∀ l ∈ C, l.1 < 4) → (∀ x < 16, Sat F x → Odd4 x) →
        (models F).card ≤ 6) ∧
      ∃ F : Finset (Finset (Nat × Bool)), (∀ C ∈ F, C.card ≤ 3) ∧
        (∀ C ∈ F, ∀ l ∈ C, l.1 < 4) ∧ (models F).card = 6 ∧
        (∀ x < 16, Sat F x → Odd4 x) :=
  ⟨maxCapacity3_4_le, maxCapacity3_4_ge⟩

/-! ## 5 多数封闭在宽 3 失效；6 计数路线退化 -/

/-- clause `x0 ∨ x1 ∨ x2`。 -/
def C3 : Finset (Nat × Bool) := {(0, true), (1, true), (2, true)}

/-- 逐坐标多数。 -/
def maj3 (a c e : Nat) : Nat :=
  (Finset.range 4).sum (fun i => if 2 ≤ bit a i + bit c i + bit e i then 2 ^ i else 0)

/-- I1 的反例：1/2/4 都满足 `x0∨x1∨x2`，逐坐标多数 = 0，而 0 不满足。 -/
theorem majority_fails_width3 :
    SatLit C3 1 ∧ SatLit C3 2 ∧ SatLit C3 4 ∧ maj3 1 2 4 = 0 ∧ ¬ SatLit C3 0 := by
  decide

/-- **退化的精确表述**：`m` 个宽 ≤3 term 的模型集（各 ⊆ Odd、3-CNF 可定义）
    覆盖全部 8 个奇点，只能推出 `2 ≤ m`（单个最多 6 个，8/6 < 2）——
    这就是「计数路线在宽 3 无信息」。 -/
theorem count_bound_degenerates (m : Nat) (A : Fin m → Finset Nat)
    (hsub : ∀ i, A i ⊆ OddSet) (hdef : ∀ i, Definable3 (A i))
    (hcov : ∀ x ∈ OddSet, ∃ i, x ∈ A i) : 2 ≤ m := by
  by_contra h
  have hm : m ≤ 1 := by omega
  interval_cases m
  · obtain ⟨i, _⟩ := hcov 1 (by decide)
    exact i.elim0
  · have hsub1 : OddSet ⊆ A 0 := by
      intro x hx
      obtain ⟨i, hi⟩ := hcov x hx
      fin_cases i
      exact hi
    have hcard : OddSet.card ≤ (A 0).card := Finset.card_le_card hsub1
    have hcap := cap3_le (A 0) (hsub 0) (hdef 0)
    have h8 : OddSet.card = 8 := OddSet_card
    omega

/-! ## 6 数值复核（`#eval`，与上面的定理独立） -/

/-- 8 个奇点的顺序表。 -/
def oddL : List Nat := [1, 2, 4, 7, 8, 11, 13, 14]

/-- 掩码 `m` 选出的奇点集（A ⊆ Odd 的 256 种可能）。 -/
def maskSet (m : Nat) : Finset Nat :=
  ((Finset.range 8).filter (fun k => bit m k = 1)).image (fun k => oddL.getD k 0)

/-- 全部 3-CNF 可定义奇点集的容量最大值。 -/
def capMax : Nat :=
  ((Finset.range 256).filter (fun m => decide (Definable3 (maskSet m)))).sup
    (fun m => (maskSet m).card)

-- 容量 = 6；退化后的项数下界 = ⌈8/6⌉ = 2
#eval capMax
#eval (8 + 6 - 1) / 6

end PvsNP.Width3Capacity
