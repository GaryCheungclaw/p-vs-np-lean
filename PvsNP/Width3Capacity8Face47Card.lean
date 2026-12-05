/-
  PvsNP/Width3Capacity8Face47Card.lean — §AD1 副册：`S` 的基数（48）与 `S = A`

  配合 `Width3Capacity8Face47.lean`（主定理 `cap8_le_47`）。这里把论证里
  两个独立的真命题单独打包，供复核：

  * `Sset_card`  — 设 `T ⊆ {0..7}`、`|T| = 3`，则
       `S_T = {u ⊕ e_i : u ∈ EvenSetN 8, u 在 T 上全 0, i ∈ T}`
     的基数恰为 `48 = 16·3`。（16 = 「T 上全 0 的偶重量点」，用三次对半砍算：
     `128 → 64 → 32 → 16`，每次用「翻两位」的双射，见 `halve`。）
  * `exists_Sset_eq` — 若 `|A| = 48`、`A ⊆ OddSetN 8`、`Definable3N 8 A`，则存在这样的 `T`
     使 `S_T = A`（`S ⊆ A` 由 `face_forced` 的强制面给出，基数相等收尾）。

  ⚠️ 两个定理都是独立可用的；主定理 `cap8_le_47` 的证明本身不依赖本文件。
-/
import PvsNP.Width3Capacity8Face47

namespace PvsNP.Width3Capacity8Face47Card

open PvsNP.PigeonholeN
open PvsNP.EvenCovered (bitN weightN OddSetN mem_OddSetN Definable3N)
open PvsNP.Width3Capacity8Face47 (zeroOn bitN_zero flipN_zero bitN_two_pow flipN_comm
  face_forced)

set_option linter.unusedVariables false
set_option maxRecDepth 10000

/-! ## 1 小引理 -/

theorem zeroOn_insert {a u : Nat} {s : Finset Nat} :
    zeroOn (insert a s) u ↔ zeroOn s u ∧ bitN u a = 0 := by
  unfold zeroOn
  constructor
  · intro h
    exact ⟨fun j hj => h j (Finset.mem_insert_of_mem hj), h a (Finset.mem_insert_self a s)⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Finset.mem_insert.mp hj with hja | hjs
    · rw [hja]; exact h2
    · exact h1 j hjs

theorem flipN_inj {u v i : Nat} (h : flipN u i = flipN v i) : u = v := by
  calc u = flipN (flipN u i) i := (flipN_flipN u i).symm
    _ = flipN (flipN v i) i := by rw [h]
    _ = v := flipN_flipN v i

/-! ## 2 面上偶点的个数：对半砍 -/

/-- `T` 上全 0 的偶重量点。 -/
def faceEven (s : Finset Nat) : Finset Nat := (EvenSetN 8).filter (zeroOn s)

theorem faceEven_empty : faceEven ∅ = EvenSetN 8 := by
  unfold faceEven
  rw [Finset.filter_true_of_mem]
  intro u _
  exact fun j hj => absurd hj (Finset.notMem_empty j)

/-- **对半砍**：往 `s` 里加一个坐标 `a`，面缩小一半。
    双射：`{bit a = 1} → {bit a = 0}` 用「翻 `a` 再翻一个空闲坐标 `k`」，
    两个翻转同时把「T 位补 0」与「重量奇偶」都调好。 -/
theorem halve (s : Finset Nat) {a : Nat}
    (ha : a ∈ Finset.range 8) (has : a ∉ s)
    {k : Nat} (hk : k ∈ Finset.range 8) (hks : k ∉ s) (hka : k ≠ a) :
    (faceEven s).card = 2 * (faceEven (insert a s)).card := by
  have ha8 : a < 8 := Finset.mem_range.mp ha
  have hk8 : k < 8 := Finset.mem_range.mp hk
  set A0 : Finset Nat := (EvenSetN 8).filter (fun u => zeroOn s u ∧ bitN u a = 0) with hA0
  set A1 : Finset Nat := (EvenSetN 8).filter (fun u => zeroOn s u ∧ bitN u a = 1) with hA1
  have hface : faceEven (insert a s) = A0 := by
    rw [hA0]; unfold faceEven
    refine Finset.filter_congr (fun u _ => ?_)
    exact zeroOn_insert
  have hunion : faceEven s = A0 ∪ A1 := by
    rw [hA0, hA1]; unfold faceEven
    ext u
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      have hle := bitN_le_one u a
      rcases Nat.eq_zero_or_pos (bitN u a) with h | h
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr ⟨h1, h2, by omega⟩
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
  have hdisj : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    intro u hu0 hu1
    have h0 : bitN u a = 0 := (Finset.mem_filter.mp hu0).2.2
    have h1 : bitN u a = 1 := (Finset.mem_filter.mp hu1).2.2
    omega
  have hcard : (faceEven s).card = A0.card + A1.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hbij : A1.card = A0.card := by
    refine Finset.card_bij (fun u _ => flipN (flipN u a) k) ?_ ?_ ?_
    · intro u hu1
      obtain ⟨huE, hu0s, hua⟩ := Finset.mem_filter.mp hu1
      have hu256 : u < 2 ^ 8 := (mem_EvenSetN.mp huE).1
      have huEv : weightN 8 u % 2 = 0 := (mem_EvenSetN.mp huE).2
      refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
      · rw [mem_EvenSetN]
        exact ⟨flipN_lt_pow (flipN_lt_pow hu256 ha8) hk8, by
          rw [weightN_flip_parity (n := 8) hk8, weightN_flip_parity (n := 8) ha8, huEv]⟩
      · intro j hj
        have hja : j ≠ a := fun h => has (h ▸ hj)
        have hjk : j ≠ k := fun h => hks (h ▸ hj)
        rw [bitN_flip_ne hjk, bitN_flip_ne hja]
        exact hu0s j hj
      · rw [bitN_flip_ne (u := flipN u a) (i := k) (j := a) (Ne.symm hka), bitN_flip_same, hua]
    · intro u _ v _ huv
      exact flipN_inj (flipN_inj huv)
    · intro w hw0
      obtain ⟨hwE, hw0s, hwa⟩ := Finset.mem_filter.mp hw0
      have hw256 : w < 2 ^ 8 := (mem_EvenSetN.mp hwE).1
      have hwEv : weightN 8 w % 2 = 0 := (mem_EvenSetN.mp hwE).2
      refine ⟨flipN (flipN w a) k, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
        · rw [mem_EvenSetN]
          exact ⟨flipN_lt_pow (flipN_lt_pow hw256 ha8) hk8, by
            rw [weightN_flip_parity (n := 8) hk8, weightN_flip_parity (n := 8) ha8, hwEv]⟩
        · intro j hj
          have hja : j ≠ a := fun h => has (h ▸ hj)
          have hjk : j ≠ k := fun h => hks (h ▸ hj)
          rw [bitN_flip_ne hjk, bitN_flip_ne hja]
          exact hw0s j hj
        · rw [bitN_flip_ne (u := flipN w a) (i := k) (j := a) (Ne.symm hka), bitN_flip_same, hwa]
      · show flipN (flipN (flipN (flipN w a) k) a) k = w
        rw [flipN_comm (flipN w a) k a, flipN_flipN, flipN_flipN]
  rw [hcard, hbij, hface]
  omega

/-- **偶点 128 → … → 16**：`|T| = 3` 时 `T` 上全 0 的偶重量点恰 16 个。 -/
theorem faceEven_card_three (T : Finset Nat) (hT : T ⊆ Finset.range 8) (hT3 : T.card = 3) :
    (faceEven T).card = 16 := by
  obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ := Finset.card_eq_three.mp hT3
  have ha8 : a ∈ Finset.range 8 := hT (hTeq ▸ by simp)
  have hb8 : b ∈ Finset.range 8 := hT (hTeq ▸ by simp)
  have hc8 : c ∈ Finset.range 8 := hT (hTeq ▸ by simp)
  have hcard3 : ({a, b, c} : Finset Nat).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hcompl : (Finset.range 8 \ ({a, b, c} : Finset Nat)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff]
    have hinter : ({a, b, c} : Finset Nat) ∩ Finset.range 8 = {a, b, c} := by
      rw [Finset.inter_eq_left]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h
      · rw [h]; exact ha8
      · rw [h]; exact hb8
      · rw [h]; exact hc8
    rw [hinter, Finset.card_range, hcard3]
    norm_num
  obtain ⟨d, hdmem⟩ := hcompl
  have hd8 : d ∈ Finset.range 8 := (Finset.mem_sdiff.mp hdmem).1
  have hdabc : d ∉ ({a, b, c} : Finset Nat) := (Finset.mem_sdiff.mp hdmem).2
  have hda : d ≠ a := fun h => hdabc (by simp [h])
  have hdb : d ≠ b := fun h => hdabc (by simp [h])
  have hdc : d ≠ c := fun h => hdabc (by simp [h])
  -- 三次对半砍（插入顺序 c, b, a，与 `{a,b,c}` 的语法形式对齐）
  have h1 := halve ∅ hc8 (by simp) ha8 (by simp) hac
  have h2 := halve (insert c ∅) hb8 (by simp [hbc])
    ha8 (by simp [hac]) hab
  have h3 := halve (insert b (insert c ∅)) ha8
    (by simp [hab, hac]) hd8
    (by simp [hdb, hdc]) hda
  have h0 : (faceEven ∅).card = 128 := by
    rw [faceEven_empty, evenSetN_card (by norm_num : 1 ≤ 8)]; norm_num
  have hE1 : (faceEven (insert c ∅)).card = 64 := by
    rw [h1] at h0; omega
  have hE2 : (faceEven (insert b (insert c ∅))).card = 32 := by
    rw [h2] at hE1; omega
  have hE3 : (faceEven (insert a (insert b (insert c ∅)))).card = 16 := by
    rw [h3] at hE2; omega
  rw [hTeq]
  exact hE3

/-! ## 3 `S` 的基数 = 48 -/

/-- `S_T = {u ⊕ e_i : u ∈ faceEven T, i ∈ T}`。 -/
def Sset (T : Finset Nat) : Finset Nat := ((faceEven T) ×ˢ T).image (fun q => flipN q.1 q.2)

theorem Sset_card (T : Finset Nat) (hT : T ⊆ Finset.range 8) (hT3 : T.card = 3) :
    (Sset T).card = 48 := by
  have hinj : Set.InjOn (fun q : Nat × Nat => flipN q.1 q.2) ↑((faceEven T) ×ˢ T) := by
    rintro ⟨u, i⟩ hq ⟨v, i'⟩ hr heq
    obtain ⟨huF, hiT⟩ := Finset.mem_product.mp hq
    obtain ⟨hvF, hi'T⟩ := Finset.mem_product.mp hr
    have hu0 : zeroOn T u := (Finset.mem_filter.mp huF).2
    have hv0 : zeroOn T v := (Finset.mem_filter.mp hvF).2
    -- 像点在 `T` 上的「唯一 1」位置就是被翻的坐标
    have hii' : i = i' := by
      by_contra hne
      have h1 : bitN (flipN u i) i = 1 := by
        rw [bitN_flip_same, hu0 i hiT]
      have h2 : bitN (flipN v i') i = 0 := by
        rw [bitN_flip_ne (u := v) (i := i') (j := i) hne, hv0 i hiT]
      change flipN u i = flipN v i' at heq
      rw [heq] at h1
      omega
    have hfl : flipN u i = flipN v i' := heq
    have huv : u = v := flipN_inj (by rw [hii'] at hfl; exact hfl)
    rw [hii', huv]
  rw [Sset, Finset.card_image_of_injOn hinj, Finset.card_product,
    faceEven_card_three T hT hT3, hT3]

/-! ## 4 `S ⊆ A`，且 `|A| = 48` 时 `S = A` -/

theorem exists_Sset_eq (A : Finset Nat) (hA : A ⊆ OddSetN 8)
    (hdef : Definable3N 8 A) (hcard : A.card = 48) :
    ∃ T, T ⊆ Finset.range 8 ∧ T.card = 3 ∧ Sset T = A := by
  obtain ⟨T, hT8, hT3, -, hforced⟩ := face_forced A hA hdef hcard
  have hsub : Sset T ⊆ A := by
    intro x hx
    rw [Sset] at hx
    obtain ⟨q, hq, hqx⟩ := Finset.mem_image.mp hx
    obtain ⟨hqF, hqT⟩ := Finset.mem_product.mp hq
    rw [← hqx]
    exact hforced q.1 (Finset.mem_filter.mp hqF).1 (Finset.mem_filter.mp hqF).2 q.2 hqT
  have hcardS : (Sset T).card = 48 := Sset_card T hT8 hT3
  have heq : Sset T = A := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    omega
  exact ⟨T, hT8, hT3, heq⟩

/-! ## 5 数值复核（`#eval`，与定理独立） -/

#eval (faceEven ({0, 1, 2} : Finset Nat)).card
#eval (Sset ({0, 1, 2} : Finset Nat)).card
#eval ((Sset ({0, 1, 2} : Finset Nat)).filter (fun x => PvsNP.EvenCovered.weightN 8 x % 2 = 1)).card

end PvsNP.Width3Capacity8Face47Card
