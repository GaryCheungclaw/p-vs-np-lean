/-
  PvsNP/PigeonholeN.lean — §XXX1 把「鸽笼」写成一条一般 n 的定理

  口径澄清：`nb_le_of_definable` 的 `nb A u` 是「u 的距离 1 邻居中落在 A
  里的个数」，不是「覆盖子立方个数」（后者 = 1+n+C(n,2)+C(n,3)，无 ≤3 之界）。
  它 ≤3 是真的：偶点 u ∉ A，`hdef` 给过 u、不碰 A 的 codim ≤3 子立方 T；
  任何 `flip u i ∈ A` 必 i ∈ T（否则翻 i 不改 T 上坐标，矛盾），|T| ≤ 3。
  ⇒ 一般 n 成立，非 n=5/6/7 巧合 —— 这才是鸽笼的真正引擎。

  主定理（n ≥ 1）：`Definable3N n A`、`A ⊆ OddSetN n` ⇒
      n · #A ≤ 3 · 2^{n-1}     （即 #A ≤ ⌊3·2^{n-1} / n⌋）
  证明：双计数恒等式 Σ_{u 偶} nb(u) = n·#A（两向单射），再夹 nb ≤ 3
  与 #Even = 2^{n-1}。对照：n=4→6、n=6→16、n=7→27、n=5→9（比真实 8 松 1）。
-/
import PvsNP.EvenCovered

namespace PvsNP.PigeonholeN

open Finset

set_option linter.unusedVariables false

/-! ## 0 翻位与奇偶小引理 -/

/-- 翻转第 `i` 位（异或 `2^i`）。 -/
def flipN (u i : Nat) : Nat := u ^^^ 2 ^ i

/-- 翻两次位回到原值（不需要任何界）。 -/
theorem flipN_flipN (u i : Nat) : flipN (flipN u i) i = u := by
  unfold flipN
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- 翻一位只改动该位。 -/
theorem bitN_flip_ne {u i j : Nat} (hij : j ≠ i) :
    PvsNP.EvenCovered.bitN (flipN u i) j = PvsNP.EvenCovered.bitN u j := by
  unfold PvsNP.EvenCovered.bitN flipN
  have h1 : (u ^^^ 2 ^ i) / 2 ^ j % 2 = ((Nat.testBit (u ^^^ 2 ^ i) j)).toNat :=
    (Nat.toNat_testBit _ _).symm
  have h2 : u / 2 ^ j % 2 = ((Nat.testBit u j)).toNat := (Nat.toNat_testBit _ _).symm
  rw [h1, h2]
  have hb : Nat.testBit (u ^^^ 2 ^ i) j = Nat.testBit u j := by
    rw [Nat.testBit_xor]
    have hz : Nat.testBit (2 ^ i) j = false := by
      rw [Nat.testBit_two_pow]; simp [Ne.symm hij]
    rw [hz]; simp
  rw [hb]

/-- 被翻的那一位恰好取反。 -/
theorem bitN_flip_same (x i : Nat) :
    PvsNP.EvenCovered.bitN (flipN x i) i = 1 - PvsNP.EvenCovered.bitN x i := by
  unfold PvsNP.EvenCovered.bitN flipN
  rw [show (x ^^^ 2 ^ i) / 2 ^ i % 2 = ((Nat.testBit (x ^^^ 2 ^ i) i)).toNat from
    (Nat.toNat_testBit _ _).symm]
  rw [show x / 2 ^ i % 2 = ((Nat.testBit x i)).toNat from (Nat.toNat_testBit _ _).symm]
  rw [Nat.testBit_xor]
  have hz : Nat.testBit (2 ^ i) i = true := by
    rw [Nat.testBit_two_pow]; simp
  rw [hz]
  cases Nat.testBit x i <;> simp

theorem bitN_le_one (k i : Nat) : PvsNP.EvenCovered.bitN k i ≤ 1 := by
  unfold PvsNP.EvenCovered.bitN
  have := Nat.mod_lt (k / 2 ^ i) (by norm_num : 0 < 2)
  omega

/-- 翻一位后重量 +1 或 −1：`W(flip) + 2·bit = W + 1`。 -/
theorem weightN_flip_add {n i x : Nat} (hi : i < n) :
    PvsNP.EvenCovered.weightN n (flipN x i) + 2 * PvsNP.EvenCovered.bitN x i
      = PvsNP.EvenCovered.weightN n x + 1 := by
  unfold PvsNP.EvenCovered.weightN
  rw [← Finset.add_sum_erase _ (fun j => PvsNP.EvenCovered.bitN (flipN x i) j)
    (Finset.mem_range.mpr hi)]
  rw [← Finset.add_sum_erase _ (fun j => PvsNP.EvenCovered.bitN x j)
    (Finset.mem_range.mpr hi)]
  rw [bitN_flip_same]
  have hcongr : ∑ j ∈ (Finset.range n).erase i, PvsNP.EvenCovered.bitN (flipN x i) j
      = ∑ j ∈ (Finset.range n).erase i, PvsNP.EvenCovered.bitN x j := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    exact bitN_flip_ne (Finset.ne_of_mem_erase hj)
  rw [hcongr]
  have hb : PvsNP.EvenCovered.bitN x i ≤ 1 := bitN_le_one x i
  omega

/-- 翻一位恰好翻转重量奇偶性。 -/
theorem weightN_flip_parity {n i x : Nat} (hi : i < n) :
    PvsNP.EvenCovered.weightN n (flipN x i) % 2
      = 1 - PvsNP.EvenCovered.weightN n x % 2 := by
  have h := weightN_flip_add (x := x) hi
  have hb : PvsNP.EvenCovered.bitN x i ≤ 1 := bitN_le_one x i
  omega

/-- 翻位后仍在 `2^n` 以内。 -/
theorem flipN_lt_pow {u i n : Nat} (hu : u < 2 ^ n) (hi : i < n) :
    flipN u i < 2 ^ n := by
  unfold flipN
  exact Nat.bitwise_lt_two_pow hu (Nat.pow_lt_pow_right (by norm_num) hi)

/-! ## 1 偶重量点集与它的基数 -/

/-- `{0,…,2^n−1}` 中的偶重量点。 -/
def EvenSetN (n : Nat) : Finset Nat :=
  (Finset.range (2 ^ n)).filter (fun x => PvsNP.EvenCovered.weightN n x % 2 = 0)

theorem mem_EvenSetN {n x : Nat} :
    x ∈ EvenSetN n ↔ x < 2 ^ n ∧ PvsNP.EvenCovered.weightN n x % 2 = 0 := by
  simp [EvenSetN, Finset.mem_range]

/-- 偶点 + 奇点 = 全部点。 -/
theorem evenSetN_add_oddSetN (n : Nat) :
    (EvenSetN n).card + (PvsNP.EvenCovered.OddSetN n).card = 2 ^ n := by
  have hdisj : Disjoint (EvenSetN n) (PvsNP.EvenCovered.OddSetN n) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [EvenSetN, PvsNP.EvenCovered.OddSetN, Finset.mem_filter] at hx hy
    omega
  have hunion : EvenSetN n ∪ PvsNP.EvenCovered.OddSetN n = Finset.range (2 ^ n) := by
    apply Finset.Subset.antisymm
    · intro x hx
      simp only [Finset.mem_union, EvenSetN, PvsNP.EvenCovered.OddSetN,
        Finset.mem_filter] at hx
      exact hx.elim (fun h => h.1) (fun h => h.1)
    · intro x hx
      simp only [Finset.mem_union, EvenSetN, PvsNP.EvenCovered.OddSetN, Finset.mem_filter]
      have hx' : x < 2 ^ n := Finset.mem_range.mp hx
      rcases Nat.mod_two_eq_zero_or_one (PvsNP.EvenCovered.weightN n x) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]

/-- 翻第 0 位把偶点双射到奇点（`n ≥ 1`）。 -/
theorem evenSetN_card_eq_oddSetN {n : Nat} (hn : 1 ≤ n) :
    (EvenSetN n).card = (PvsNP.EvenCovered.OddSetN n).card := by
  apply Finset.card_bij (fun x _ => flipN x 0)
  · intro x hx
    obtain ⟨hxlt, hxpar⟩ := mem_EvenSetN.mp hx
    exact PvsNP.EvenCovered.mem_OddSetN.mpr ⟨flipN_lt_pow hxlt (by omega), by
      rw [weightN_flip_parity (by omega : 0 < n), hxpar]⟩
  · intro x _ y _ hxy
    calc x = flipN (flipN x 0) 0 := (flipN_flipN x 0).symm
      _ = flipN (flipN y 0) 0 := by rw [hxy]
      _ = y := flipN_flipN y 0
  · intro y hy
    obtain ⟨hylt, hypar⟩ := PvsNP.EvenCovered.mem_OddSetN.mp hy
    exact ⟨flipN y 0, mem_EvenSetN (n := n).mpr ⟨flipN_lt_pow hylt (by omega), by
      rw [weightN_flip_parity (by omega : 0 < n), hypar]⟩, flipN_flipN y 0⟩

/-- `#Even = 2^{n-1}`（`n ≥ 1`）。 -/
theorem evenSetN_card {n : Nat} (hn : 1 ≤ n) : (EvenSetN n).card = 2 ^ (n - 1) := by
  have hsum := evenSetN_add_oddSetN n
  have heq := evenSetN_card_eq_oddSetN hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [pow_succ'] at hsum
  omega

/-! ## 2 A-邻居数 ≤ 3（一般 n，不止偶点） -/

/-- 偶点 `u` 在 `A` 里的 Hamming 距离 1 邻居个数。 -/
def nbN (n : Nat) (A : Finset Nat) (u : Nat) : Nat :=
  ((Finset.range n).filter (fun i => flipN u i ∈ A)).card

/-- **引擎**：`u ∉ A`（不止偶点）⇒ `nbN A u ≤ 3`。
    证明：`hdef` 给一条过 `u`、不碰 `A` 的 codim ≤3 子立方 `T`；
    所有 `A`-邻居的翻转坐标必须落在 `T` 里，而 `|T| ≤ 3`。 -/
theorem nbN_le_three (n : Nat) (A : Finset Nat) (hA : A ⊆ PvsNP.EvenCovered.OddSetN n)
    (hdef : PvsNP.EvenCovered.Definable3N n A) :
    ∀ u, u < 2 ^ n → u ∉ A → nbN n A u ≤ 3 := by
  intro u hu32 huA
  obtain ⟨T, hTmem, hTA⟩ := hdef u (Finset.mem_range.mpr hu32) huA
  have hTsub : T ⊆ Finset.range n := by
    have := hTmem
    simp only [PvsNP.EvenCovered.SubcubesN, Finset.mem_filter, Finset.mem_powerset] at this
    exact this.1
  have hTcard : T.card ≤ 3 := by
    have := hTmem
    simp only [PvsNP.EvenCovered.SubcubesN, Finset.mem_filter] at this
    exact this.2
  have hsub : (Finset.range n).filter (fun i => flipN u i ∈ A) ⊆ T := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hin, hiA⟩ := hi
    by_contra hiT
    apply hTA (flipN u i) hiA
    intro j hjT
    exact bitN_flip_ne (fun h => hiT (h ▸ hjT))
  calc nbN n A u = ((Finset.range n).filter (fun i => flipN u i ∈ A)).card := rfl
    _ ≤ T.card := Finset.card_le_card hsub
    _ ≤ 3 := hTcard

/-! ## 3 双计数恒等式 `Σ_{u ∈ Even} nb(u) = n · #A` -/

/-- 计数写成「偶点 × 坐标」上的指示函数之和。 -/
theorem sum_nbN (n : Nat) (A : Finset Nat) :
    ∑ u ∈ EvenSetN n, nbN n A u
      = (((EvenSetN n) ×ˢ (Finset.range n)).filter (fun p => flipN p.1 p.2 ∈ A)).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  unfold nbN
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- `(u,i) ↦ (flip u i, i)` 是单射（两向都用翻位对合）。 -/
private theorem pair_inj {p q : Nat × Nat}
    (h : (flipN p.1 p.2, p.2) = (flipN q.1 q.2, q.2)) : p = q := by
  have h2 : p.2 = q.2 := (Prod.mk.injEq _ _ _ _ ▸ h).2
  have h1 : flipN p.1 p.2 = flipN q.1 q.2 := (Prod.mk.injEq _ _ _ _ ▸ h).1
  have hfirst : p.1 = q.1 := by
    calc p.1 = flipN (flipN p.1 p.2) p.2 := (flipN_flipN p.1 p.2).symm
      _ = flipN (flipN q.1 q.2) p.2 := by rw [h1]
      _ = flipN (flipN q.1 q.2) q.2 := by rw [h2]
      _ = q.1 := flipN_flipN q.1 q.2
  exact Prod.ext hfirst h2

/-- 下界：`n · #A ≤ Σ nb`。每个奇点 `a ∈ A` 的 `n` 个邻居给出 `n` 条不同记录。 -/
theorem n_mul_card_le_sum {n : Nat} (hn : 1 ≤ n) (A : Finset Nat)
    (hA : A ⊆ PvsNP.EvenCovered.OddSetN n) :
    n * A.card ≤ ∑ u ∈ EvenSetN n, nbN n A u := by
  rw [sum_nbN]
  have hinj : (A ×ˢ (Finset.range n)).card
      ≤ (((EvenSetN n) ×ˢ (Finset.range n)).filter
          (fun p => flipN p.1 p.2 ∈ A)).card := by
    apply Finset.card_le_card_of_injOn (fun p : Nat × Nat => (flipN p.1 p.2, p.2))
    · intro p hp
      obtain ⟨ha, hi⟩ := Finset.mem_product.mp hp
      have hi' : p.2 < n := Finset.mem_range.mp hi
      obtain ⟨halt, hpar⟩ := PvsNP.EvenCovered.mem_OddSetN.mp (hA ha)
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_EvenSetN (n := n).mpr
        ⟨flipN_lt_pow halt hi', by rw [weightN_flip_parity hi', hpar]⟩, hi⟩, ?_⟩
      rw [flipN_flipN]
      exact ha
    · intro p _ q _ heq
      exact pair_inj heq
  have hcard : (A ×ˢ (Finset.range n)).card = A.card * n := by
    rw [Finset.card_product, Finset.card_range]
  calc n * A.card = A.card * n := Nat.mul_comm _ _
    _ = (A ×ˢ (Finset.range n)).card := hcard.symm
    _ ≤ _ := hinj

/-- 上界：`Σ nb ≤ n · #A`。反向单射：每条记录映回 `(flip u i, i) ∈ A × range n`。 -/
theorem sum_le_n_mul_card {n : Nat} (hn : 1 ≤ n) (A : Finset Nat)
    (hA : A ⊆ PvsNP.EvenCovered.OddSetN n) :
    ∑ u ∈ EvenSetN n, nbN n A u ≤ n * A.card := by
  rw [sum_nbN]
  have hinj : (((EvenSetN n) ×ˢ (Finset.range n)).filter
          (fun p => flipN p.1 p.2 ∈ A)).card ≤ (A ×ˢ (Finset.range n)).card := by
    apply Finset.card_le_card_of_injOn (fun p : Nat × Nat => (flipN p.1 p.2, p.2))
    · intro p hp
      obtain ⟨hpE, hflipA⟩ := Finset.mem_filter.mp hp
      obtain ⟨_huE, hi⟩ := Finset.mem_product.mp hpE
      exact Finset.mem_product.mpr ⟨hflipA, hi⟩
    · intro p _ q _ heq
      exact pair_inj heq
  have hcard : (A ×ˢ (Finset.range n)).card = A.card * n := by
    rw [Finset.card_product, Finset.card_range]
  calc (((EvenSetN n) ×ˢ (Finset.range n)).filter
          (fun p => flipN p.1 p.2 ∈ A)).card ≤ (A ×ˢ (Finset.range n)).card := hinj
    _ = A.card * n := hcard
    _ = n * A.card := Nat.mul_comm _ _

/-- **双计数恒等式**：偶侧的 A-邻居总数恰为 `n · #A`。 -/
theorem n_mul_card_eq_sum {n : Nat} (hn : 1 ≤ n) (A : Finset Nat)
    (hA : A ⊆ PvsNP.EvenCovered.OddSetN n) :
    (∑ u ∈ EvenSetN n, nbN n A u) = n * A.card :=
  le_antisymm (sum_le_n_mul_card hn A hA) (n_mul_card_le_sum hn A hA)

/-! ## 4 主定理 -/

/-- **§XXX1 主定理（一般 n，乘法形式）**：
    `3-CNF 可定义` + `A ⊆ 奇点` ⇒ `n · #A ≤ 3 · 2^{n-1}`。 -/
theorem card_le_of_definableN {n : Nat} (hn : 1 ≤ n) (A : Finset Nat)
    (hA : A ⊆ PvsNP.EvenCovered.OddSetN n) (hdef : PvsNP.EvenCovered.Definable3N n A) :
    n * A.card ≤ 3 * 2 ^ (n - 1) := by
  have hlow := n_mul_card_le_sum hn A hA
  have hnb : ∀ u ∈ EvenSetN n, nbN n A u ≤ 3 := by
    intro u hu
    obtain ⟨hu32, huEv⟩ := mem_EvenSetN.mp hu
    have huA : u ∉ A := by
      intro h
      have hodd := (PvsNP.EvenCovered.mem_OddSetN.mp (hA h)).2
      omega
    exact nbN_le_three n A hA hdef u hu32 huA
  have hhigh : ∑ u ∈ EvenSetN n, nbN n A u ≤ 3 * (EvenSetN n).card := by
    have hle : ∑ u ∈ EvenSetN n, nbN n A u ≤ ∑ _u ∈ EvenSetN n, 3 :=
      Finset.sum_le_sum (fun u hu => hnb u hu)
    rw [Finset.sum_const, smul_eq_mul] at hle
    omega
  have hc := evenSetN_card hn
  rw [hc] at hhigh
  exact le_trans hlow hhigh

/-- **§XXX1 主定理（除法形式）**：`#A ≤ ⌊3·2^{n-1} / n⌋`。 -/
theorem card_le_div_of_definableN {n : Nat} (hn : 1 ≤ n) (A : Finset Nat)
    (hA : A ⊆ PvsNP.EvenCovered.OddSetN n) (hdef : PvsNP.EvenCovered.Definable3N n A) :
    A.card ≤ 3 * 2 ^ (n - 1) / n := by
  rw [Nat.le_div_iff_mul_le (by omega : 0 < n)]
  have h := card_le_of_definableN hn A hA hdef
  rw [Nat.mul_comm]
  exact h
/-! ## 5 数值对照（把一般界钉到已知的具体值上） -/

theorem bound_at_four : 3 * 2 ^ (4 - 1) / 4 = 6 := by norm_num
theorem bound_at_five : 3 * 2 ^ (5 - 1) / 5 = 9 := by norm_num
theorem bound_at_six : 3 * 2 ^ (6 - 1) / 6 = 16 := by norm_num
theorem bound_at_seven : 3 * 2 ^ (7 - 1) / 7 = 27 := by norm_num

/-! ## 6 非空实例：n=4 用现有 6 模型 witness 走一遍主定理 -/

theorem oddSetN_four : PvsNP.EvenCovered.OddSetN 4 = PvsNP.Width3Capacity.OddSet := by
  decide

/-- 主定理在 n=4 的已有 witness 上落地：6 ≤ ⌊3·8/4⌋ = 6（与真实容量相等）。 -/
theorem witness_n4_bound :
    (PvsNP.Width3Capacity.models PvsNP.Width3Capacity.WitnessClauses).card ≤
      3 * 2 ^ (4 - 1) / 4 := by
  apply card_le_div_of_definableN (by norm_num) _ _ _
  · rw [oddSetN_four, PvsNP.Width3Capacity.witness_models]
    decide
  · refine (PvsNP.EvenCovered.definable3N_four _).mpr ?_
    exact PvsNP.Width3Capacity.definable_of_term _ (by decide) (by decide)

end PvsNP.PigeonholeN
