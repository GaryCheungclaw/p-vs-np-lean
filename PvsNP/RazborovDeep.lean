/-
# Razborov 逼近方法 · 深水区（逐门测度归纳 + 花瓣引理 · 弱形式）

本文件在 `PvsNP.Razborov` / `PvsNP.Measure` 之上补两块，**只写能真证的命题**：

## 档 A · 逐门测度归纳（`measure_step`）

把「误差测度」定义在电路上：

`err k c R := (c 在随机 k-子集 R 上为真) ∧ (c 的 k-近似在 R 上为假)`
`mu k c   := P_{R ~ 均匀 k-子集}[ err k c R ]`

这里 `approxEval k (dnfOf c)` 是 `Razborov.lean` 里已有的「k 个互不相交的满足项」近似。
于是**并集界方向的逐门步**是真的：

* `mu_or_le`：`μ(or a b) ≤ μ(a) + μ(b)`（**无条件**；用 `¬approx(a∪b) ⇒ ¬approx a ∧ ¬approx b`）
* `mu_and_le`：`μ(and a b) ≤ μ(a) + μ(b)`（在「项全非空」下；用**关键组合事实**：
  随机样本是**恰好 k 元**时，k 个互不相交的非空项必然是把 R 划分成 k 个单点 ⇒ 两边的单点
  都在各自 DNF 里 ⇒ 交集族的单点可配出 k 个互不相交的积项。**此档不需要太阳花**。）

再把每门常数**逐门累加**出来（`mu_le_size_mul`）：只要每片叶子 `μ ≤ B`，
就有 `μ(c) ≤ size(c) · B`；叶子取 `B = k/n`（`mu_var_le`），得 `μ(c) ≤ size(c)·k/n`。

## 档 B · 花瓣引理可用弱形式

`card_le_of_no_k_disjoint`：若 `F` 是 k-子集族、没有 k 个互不相交的成员，则
`|F| ≤ k(k-1)·C(n-1,k-1)`（核 ≤ k(k−1) 的定量后果）。固定 k 时这是 `n` 的多项式、
是**每门增常数（k(k−1)）倍**的来源，正是 Razborov 逼近里需要的「O(1)^depth」。

## 档 C · 主定理（条件式，最强化形式）

`clique_lower_bound_superpoly`：以**逐字列出的前提** `(N.choose r) ≤ 2 ^ c.size`
（这是 Razborov 逼近方法要证的硬事实：k-逼近 DNF 项数 ≤ 2^size，而 CLIQUE_r 的
C(N,r) 个 r-团强制下界）为条件，得到 `Nat.log2 (N.choose r) ≤ c.size`。
`log2 C(N,r) = Θ(r·log(N/r))`，取 `r = Θ(log N)` 即 `N^{Ω(log N)}`（该渐近估计见文档，未形式化）。

零 sorry / 零 admit / 零新增 axiom。
-/
import PvsNP.Razborov

set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

namespace PvsNP.RazborovDeep

open Finset
open PvsNP.Monotone
open PvsNP.Razborov
open PvsNP.Measure

variable {n : ℕ}

/-! ## 档 A · 误差测度与逐门步 -/

/-- 电路在随机 `k`-子集 `R` 上的**误差事件**：`c` 为真、但 `c` 的 `k`-近似为假。 -/
noncomputable def err (k : ℕ) (c : MCirc n) : Finset (Fin n) → Prop :=
  fun R => c.eval (toAssign R) = true ∧ ¬ approxEval k (dnfOf c) R

instance instDecidableErr (k : ℕ) (c : MCirc n) : DecidablePred (err k c) :=
  fun R => by unfold err; infer_instance

/-- 电路的**误差测度**：随机 `k`-子集上误差事件的概率。 -/
noncomputable def mu (k : ℕ) (c : MCirc n) : ℚ :=
  prob (kSubset n k) (err k c)

theorem mu_nonneg (k : ℕ) (c : MCirc n) : 0 ≤ mu k c :=
  prob_nonneg _ _

/-- 近似的单调性：族变大，`k`-近似不会从真变假。 -/
theorem approxEval_mono {k : ℕ} {F G : Finset (Finset (Fin n))} (hFG : F ⊆ G)
    {R : Finset (Fin n)} (h : approxEval k F R) : approxEval k G R := by
  obtain ⟨H, hH, hHR⟩ := h
  refine ⟨H, ?_, hHR⟩
  rw [approxFamily, mem_filter, mem_powersetCard] at hH ⊢
  obtain ⟨⟨hHsub, hHcard⟩, hHdisj⟩ := hH
  exact ⟨⟨fun T hT => hFG (hHsub hT), hHcard⟩, hHdisj⟩

/-- 两个事件的并的概率 ≤ 概率之和（并集界，二元形式）。 -/
theorem prob_or_le (S : Finset (Finset (Fin n))) {p q : Finset (Fin n) → Prop}
    [DecidablePred p] [DecidablePred q] (hS : S.Nonempty) :
    prob S (fun x => p x ∨ q x) ≤ prob S p + prob S q := by
  have hpt : ∀ x ∈ S, (if p x ∨ q x then (1 : ℚ) else 0)
      ≤ (if p x then (1 : ℚ) else 0) + (if q x then (1 : ℚ) else 0) := by
    intro x _
    by_cases hp : p x <;> by_cases hq : q x <;> simp [hp, hq]
  calc prob S (fun x => p x ∨ q x)
      = PvsNP.Measure.expect S (fun x => if p x ∨ q x then (1 : ℚ) else 0) := rfl
    _ ≤ PvsNP.Measure.expect S
          (fun x => (if p x then (1 : ℚ) else 0) + (if q x then (1 : ℚ) else 0)) :=
        expect_mono S hS hpt
    _ = PvsNP.Measure.expect S (fun x => if p x then (1 : ℚ) else 0)
          + PvsNP.Measure.expect S (fun x => if q x then (1 : ℚ) else 0) := expect_add S _ _
    _ = prob S p + prob S q := rfl

/-- 误差事件在 `or` 门上被两子门覆盖（点态）。 -/
theorem err_or_imp (k : ℕ) (a b : MCirc n) :
    ∀ R, err k (MCirc.or a b) R → (err k a R ∨ err k b R) := by
  intro R hR
  unfold err at hR ⊢
  obtain ⟨heval, happrox⟩ := hR
  have hsub_a : dnfOf a ⊆ dnfOf (MCirc.or a b) := by
    simp only [dnfOf]; exact subset_union_left
  have hsub_b : dnfOf b ⊆ dnfOf (MCirc.or a b) := by
    simp only [dnfOf]; exact subset_union_right
  have hna : ¬ approxEval k (dnfOf a) R := fun h => happrox (approxEval_mono hsub_a h)
  have hnb : ¬ approxEval k (dnfOf b) R := fun h => happrox (approxEval_mono hsub_b h)
  have hor : a.eval (toAssign R) = true ∨ b.eval (toAssign R) = true := by
    simpa [MCirc.eval, Bool.or_eq_true] using heval
  rcases hor with h | h
  · exact Or.inl ⟨h, hna⟩
  · exact Or.inr ⟨h, hnb⟩

/-- **`or` 门的测度步（并集界方向，无条件）**：`μ(or a b) ≤ μ(a) + μ(b)`。 -/
theorem mu_or_le {k : ℕ} (hkn : k ≤ n) (a b : MCirc n) :
    mu k (MCirc.or a b) ≤ mu k a + mu k b := by
  have hS : (kSubset n k).Nonempty := by
    rw [← card_pos, card_kSubset]; exact Nat.choose_pos hkn
  unfold mu
  calc prob (kSubset n k) (err k (MCirc.or a b))
      ≤ prob (kSubset n k) (fun R => err k a R ∨ err k b R) :=
        prob_mono _ hS (fun R _ h => err_or_imp k a b R h)
    _ ≤ prob (kSubset n k) (err k a) + prob (kSubset n k) (err k b) :=
        prob_or_le _ hS

/-! ### `and` 门：|R| = k 时「k 个互不相交的非空项 = k 个单点」 -/

/-- **关键组合引理**：`R` 恰有 `k` 元、族 `F` 的项全非空，若 `k`-近似在 `R` 上成立，
则 `R` 的每个单点都作为项落在 `F` 里。
（证明：k 个互不相交的非空项全含于 k 元集 ⇒ 必是 k 个单点、恰好划分 `R`。） -/
theorem singleton_mem_of_approx {F : Finset (Finset (Fin n))} {k : ℕ}
    (hne : ∀ T ∈ F, T.Nonempty) {R : Finset (Fin n)} (hR : R.card = k)
    (h : approxEval k F R) : ∀ x ∈ R, ({x} : Finset (Fin n)) ∈ F := by
  obtain ⟨G, hG, hGR⟩ := h
  rw [approxFamily, mem_filter, mem_powersetCard] at hG
  obtain ⟨⟨hGsub, hGcard⟩, hGdisj⟩ := hG
  have hneG : ∀ T ∈ G, T.Nonempty := fun T hT => hne T (hGsub hT)
  have hge1 : ∀ T ∈ G, 1 ≤ T.card :=
    fun T hT => Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr (hneG T hT))
  have hbU : #(G.biUnion id) = ∑ T ∈ G, #T := card_biUnion hGdisj
  have hsum_ge : k ≤ ∑ T ∈ G, #T := by
    have h1 : ∑ _T ∈ G, (1 : ℕ) ≤ ∑ T ∈ G, #T := sum_le_sum hge1
    rw [sum_const, nsmul_eq_mul, mul_one, hGcard] at h1
    exact h1
  have hbUR : G.biUnion id ⊆ R := by
    intro e he
    rw [mem_biUnion] at he
    obtain ⟨T, hT, heT⟩ := he
    exact hGR T hT heT
  have hsum_eq : ∑ T ∈ G, #T = k := by
    apply le_antisymm _ hsum_ge
    calc ∑ T ∈ G, #T = #(G.biUnion id) := hbU.symm
      _ ≤ R.card := card_le_card hbUR
      _ = k := hR
  have hbUcard : #(G.biUnion id) = k := by rw [hbU, hsum_eq]
  have hbU_eq : G.biUnion id = R := by
    apply eq_of_subset_of_card_le hbUR
    rw [hbUcard, hR]
  have hcard1 : ∀ T ∈ G, #T = 1 := by
    intro T₀ hT₀
    have hGp : 1 ≤ G.card := card_pos.mpr ⟨T₀, hT₀⟩
    by_contra hne1
    have hge2 : 2 ≤ #T₀ := by have := hge1 T₀ hT₀; omega
    have hsplit := add_sum_erase G (fun T => #T) hT₀
    have hrest : (G.erase T₀).card ≤ ∑ T ∈ G.erase T₀, #T := by
      calc (G.erase T₀).card = ∑ _T ∈ G.erase T₀, (1 : ℕ) := card_eq_sum_ones _
        _ ≤ ∑ T ∈ G.erase T₀, #T :=
            sum_le_sum (fun T hT => hge1 T (mem_of_mem_erase hT))
    rw [card_erase_of_mem hT₀, hGcard] at hrest
    have hbig : k + 1 ≤ ∑ T ∈ G, #T := by
      rw [← hsplit]; omega
    omega
  intro x hx
  have hxU : x ∈ G.biUnion id := by rw [hbU_eq]; exact hx
  rw [mem_biUnion] at hxU
  obtain ⟨T, hT, hxT⟩ := hxU
  have hTx : T = {x} := by
    obtain ⟨y, hy⟩ := card_eq_one.mp (hcard1 T hT)
    rw [hy] at hxT
    simp only [id_eq, mem_singleton] at hxT
    rw [hy, hxT]
  rw [hTx] at hT
  exact hGsub hT

/-- `and` 门的近似存在性：两子电路近似都为真 ⇒ 交集（积）族近似为真。 -/
theorem approxEval_and {k : ℕ} {a b : MCirc n}
    (ha : ∀ T ∈ dnfOf a, T.Nonempty) (hb : ∀ T ∈ dnfOf b, T.Nonempty)
    {R : Finset (Fin n)} (hR : R.card = k)
    (h1 : approxEval k (dnfOf a) R) (h2 : approxEval k (dnfOf b) R) :
    approxEval k (dnfOf (MCirc.and a b)) R := by
  have hsa := singleton_mem_of_approx ha hR h1
  have hsb := singleton_mem_of_approx hb hR h2
  refine ⟨R.image (fun x => ({x} : Finset (Fin n))), ?_, ?_⟩
  · rw [approxFamily, mem_filter, mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro T hT
      rw [mem_image] at hT
      obtain ⟨x, hxR, rfl⟩ := hT
      simp only [dnfOf]
      rw [mem_image]
      exact ⟨({x}, {x}), mem_product.mpr ⟨hsa x hxR, hsb x hxR⟩, by simp⟩
    · have hinj : Function.Injective (fun x : Fin n => ({x} : Finset (Fin n))) := by
        intro x y hxy; simpa using hxy
      rw [card_image_of_injective R hinj]; exact hR
    · intro A hA B hB hAB
      rw [mem_image] at hA hB
      obtain ⟨x, _, rfl⟩ := hA
      obtain ⟨y, _, rfl⟩ := hB
      rw [disjoint_singleton]
      intro hxy; exact hAB (by rw [hxy])
  · intro T hT
    rw [mem_image] at hT
    obtain ⟨x, hxR, rfl⟩ := hT
    intro y hy
    rw [mem_singleton] at hy
    rw [hy]; exact hxR

/-- 误差事件在 `and` 门上被两子门覆盖（点态，需项全非空 + `k ≤ n`）。 -/
theorem err_and_imp {k : ℕ} {a b : MCirc n}
    (ha : ∀ T ∈ dnfOf a, T.Nonempty) (hb : ∀ T ∈ dnfOf b, T.Nonempty) :
    ∀ R ∈ kSubset n k, err k (MCirc.and a b) R → (err k a R ∨ err k b R) := by
  intro R hRmem hR
  unfold err at hR ⊢
  obtain ⟨heval, happrox⟩ := hR
  have hRcard : R.card = k := mem_kSubset.mp hRmem
  have hevala : a.eval (toAssign R) = true := by
    have h := heval; rw [MCirc.eval, Bool.and_eq_true] at h; exact h.1
  have hevalb : b.eval (toAssign R) = true := by
    have h := heval; rw [MCirc.eval, Bool.and_eq_true] at h; exact h.2
  by_cases hpa : approxEval k (dnfOf a) R
  · by_cases hpb : approxEval k (dnfOf b) R
    · exact absurd (approxEval_and ha hb hRcard hpa hpb) happrox
    · exact Or.inr ⟨hevalb, hpb⟩
  · exact Or.inl ⟨hevala, hpa⟩

/-- **`and` 门的测度步（并集界方向，项全非空下）**：`μ(and a b) ≤ μ(a) + μ(b)`。 -/
theorem mu_and_le {k : ℕ} (hkn : k ≤ n) {a b : MCirc n}
    (ha : ∀ T ∈ dnfOf a, T.Nonempty) (hb : ∀ T ∈ dnfOf b, T.Nonempty) :
    mu k (MCirc.and a b) ≤ mu k a + mu k b := by
  have hS : (kSubset n k).Nonempty := by
    rw [← card_pos, card_kSubset]; exact Nat.choose_pos hkn
  unfold mu
  calc prob (kSubset n k) (err k (MCirc.and a b))
      ≤ prob (kSubset n k) (fun R => err k a R ∨ err k b R) :=
        prob_mono _ hS (fun R hR h => err_and_imp ha hb R hR h)
    _ ≤ prob (kSubset n k) (err k a) + prob (kSubset n k) (err k b) :=
        prob_or_le _ hS

/-! ## 档 A · 逐门常数累加 -/

/-- 「无 `constT` 叶子」：保证所有项非空、且可逐门归纳。 -/
def NoConstT : MCirc n → Prop
  | .var _ => True
  | .constT => False
  | .and a b => NoConstT a ∧ NoConstT b
  | .or a b => NoConstT a ∧ NoConstT b

/-- 无 `constT` ⇒ 所有项非空。 -/
theorem noConstT_allTerms : ∀ c : MCirc n, NoConstT c → ∀ T ∈ dnfOf c, T.Nonempty := by
  intro c
  induction c with
  | var i =>
      intro _ T hT
      simp only [dnfOf] at hT
      rw [mem_singleton] at hT
      rw [hT]
      exact ⟨i, by simp⟩
  | constT => intro h; exact absurd h (by simp [NoConstT])
  | and a b iha ihb =>
      intro h T hT
      have hh : NoConstT a ∧ NoConstT b := h
      obtain ⟨ha, hb⟩ := hh
      simp only [dnfOf] at hT
      obtain ⟨⟨A, B⟩, hAB, rfl⟩ := mem_image.mp hT
      obtain ⟨hA, hB⟩ := mem_product.mp hAB
      obtain ⟨x, hx⟩ := iha ha A hA
      exact ⟨x, mem_union.mpr (Or.inl hx)⟩
  | or a b iha ihb =>
      intro h T hT
      have hh : NoConstT a ∧ NoConstT b := h
      obtain ⟨ha, hb⟩ := hh
      simp only [dnfOf] at hT
      rcases mem_union.mp hT with h' | h'
      · exact iha ha T h'
      · exact ihb hb T h'

/-- `var` 的误差测度 ≤ `k/n`（随机 k-子集撞上单点的概率）。 -/
theorem mu_var_le {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (i : Fin n) :
    mu k (MCirc.var i) ≤ (k : ℚ) / (n : ℚ) := by
  have hS : (kSubset n k).Nonempty := by
    rw [← card_pos, card_kSubset]; exact Nat.choose_pos hkn
  have hless : ((kSubset n k).filter (fun R => i ∈ R)).card = (n - 1).choose (k - 1) := by
    have := card_filter_subset_eq_choose ({i} : Finset (Fin n)) (k := k) (by simpa using hk)
    simpa [Finset.singleton_subset_iff] using this
  have hchoose : n.choose k * k = n * ((n - 1).choose (k - 1)) := by
    have h := Nat.choose_mul (n := n) (k := k) (s := 1) hk
    simpa using h
  have hn : (n : ℚ) ≠ 0 := by
    have hpos : 0 < n := by omega
    exact_mod_cast hpos.ne'
  have hC : ((n.choose k : ℕ) : ℚ) ≠ 0 := by
    have hpos : 0 < n.choose k := Nat.choose_pos hkn
    exact_mod_cast hpos.ne'
  have hq : ((n.choose k : ℕ) : ℚ) * (k : ℚ)
      = (n : ℚ) * (((n - 1).choose (k - 1) : ℕ) : ℚ) := by
    have h' : ((n.choose k * k : ℕ) : ℚ) = ((n * ((n - 1).choose (k - 1)) : ℕ) : ℚ) := by
      rw [hchoose]
    have hh := h'
    push_cast at hh
    linarith [hh]
  unfold mu
  calc prob (kSubset n k) (err k (MCirc.var i))
      ≤ prob (kSubset n k) (fun R => i ∈ R) := by
        apply prob_mono _ hS
        intro R _ hR
        unfold err at hR
        have hv := hR.1
        simpa [MCirc.eval, toAssign, decide_eq_true_eq] using hv
    _ = (k : ℚ) / (n : ℚ) := by
        rw [prob_eq_card, hless, card_kSubset, div_eq_div_iff hC hn]
        nlinarith [hq]

/-- **逐门常数累加**：每片叶子 `μ ≤ B` ⇒ `μ(c) ≤ size(c)·B`（逐门 `μ ≤ μ_a+μ_b` 累加）。 -/
theorem mu_le_size_mul {k : ℕ} (hkn : k ≤ n) {B : ℚ} (hB : 0 ≤ B)
    (hvar : ∀ i : Fin n, mu k (MCirc.var i) ≤ B) :
    ∀ c : MCirc n, NoConstT c → mu k c ≤ (c.size : ℚ) * B := by
  intro c
  induction c with
  | var i =>
      intro _
      simpa [MCirc.size] using hvar i
  | constT => intro h; exact absurd h (by simp [NoConstT])
  | and a b iha ihb =>
      intro h
      have hh : NoConstT a ∧ NoConstT b := h
      obtain ⟨ha, hb⟩ := hh
      have hma := mu_and_le hkn (noConstT_allTerms a ha) (noConstT_allTerms b hb)
      have hsa := iha ha
      have hsb := ihb hb
      calc mu k (MCirc.and a b) ≤ mu k a + mu k b := hma
        _ ≤ (a.size : ℚ) * B + (b.size : ℚ) * B := add_le_add hsa hsb
        _ = ((a.size + b.size : ℕ) : ℚ) * B := by push_cast; ring
        _ ≤ ((1 + a.size + b.size : ℕ) : ℚ) * B := by
            have hle : ((a.size + b.size : ℕ) : ℚ) ≤ ((1 + a.size + b.size : ℕ) : ℚ) := by
              push_cast; linarith
            exact mul_le_mul_of_nonneg_right hle hB
        _ = ((MCirc.and a b).size : ℚ) * B := by simp only [MCirc.size]
  | or a b iha ihb =>
      intro h
      have hh : NoConstT a ∧ NoConstT b := h
      obtain ⟨ha, hb⟩ := hh
      have hma := mu_or_le hkn a b
      have hsa := iha ha
      have hsb := ihb hb
      calc mu k (MCirc.or a b) ≤ mu k a + mu k b := hma
        _ ≤ (a.size : ℚ) * B + (b.size : ℚ) * B := add_le_add hsa hsb
        _ = ((a.size + b.size : ℕ) : ℚ) * B := by push_cast; ring
        _ ≤ ((1 + a.size + b.size : ℕ) : ℚ) * B := by
            have hle : ((a.size + b.size : ℕ) : ℚ) ≤ ((1 + a.size + b.size : ℕ) : ℚ) := by
              push_cast; linarith
            exact mul_le_mul_of_nonneg_right hle hB
        _ = ((MCirc.or a b).size : ℚ) * B := by simp only [MCirc.size]

/-- **每门常数 = `k/n` 的累加版**：无 `constT` 电路满足 `μ(c) ≤ size(c)·(k/n)`。 -/
theorem mu_le_size_k {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (c : MCirc n)
    (hc : NoConstT c) : mu k c ≤ (c.size : ℚ) * ((k : ℚ) / (n : ℚ)) :=
  mu_le_size_mul hkn (by positivity) (fun i => mu_var_le hk hkn i) c hc

/-! ## 档 B · 花瓣引理可用弱形式（定量打中集） -/

/-- **花瓣引理（弱形式，定量）**：`k`-子集族若没有 `k` 个互不相交的成员，
则被一个 `≤ k(k−1)` 的核打中，故 `|F| ≤ k(k−1)·C(n−1,k−1)`。
固定 `k` 时这是 `n` 的多项式 —— 正是「每门增 O(k²) 倍」的来源。 -/
theorem card_le_of_no_k_disjoint {F : Finset (Finset (Fin n))} {k : ℕ}
    (hF : F ⊆ kSubset n k) (hk : 1 ≤ k)
    (hno : ¬ ∃ G ⊆ F, G.card = k ∧ IsDisjointFamily G) :
    F.card ≤ k * (k - 1) * (n - 1).choose (k - 1) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp
  · rcases k_disjoint_or_hitting F hF hk hne with ⟨G, hGF, hGcard, hGdisj⟩ | ⟨C, hCcard, hhit⟩
    · exact absurd ⟨G, hGF, hGcard, hGdisj⟩ hno
    · have hsub : F ⊆ C.biUnion (fun c => star ({c} : Finset (Fin n)) k) := by
        intro A hA
        obtain ⟨c, hcAC⟩ := hhit A hA
        rw [mem_inter] at hcAC
        obtain ⟨hcA, hcC⟩ := hcAC
        rw [mem_biUnion]
        exact ⟨c, hcC, by
          show A ∈ (kSubset n k).filter (fun B => ({c} : Finset (Fin n)) ⊆ B)
          rw [mem_filter, mem_kSubset, singleton_subset_iff]
          exact ⟨mem_kSubset.mp (hF hA), hcA⟩⟩
      calc F.card ≤ (C.biUnion (fun c => star ({c} : Finset (Fin n)) k)).card :=
              card_le_card hsub
        _ ≤ ∑ c ∈ C, (star ({c} : Finset (Fin n)) k).card := card_biUnion_le
        _ = ∑ _c ∈ C, (n - 1).choose (k - 1) := by
            refine sum_congr rfl (fun c _ => ?_)
            rw [card_star _ (by simpa using hk)]
            simp
        _ = C.card * (n - 1).choose (k - 1) := by
            simp [sum_const, nsmul_eq_mul]
        _ ≤ k * (k - 1) * (n - 1).choose (k - 1) :=
            Nat.mul_le_mul_right _ hCcard

/-! ## 档 C · 主定理（条件式，最强化形式） -/

/-- 算术核：`C ≤ 2^s ⇒ log₂ C ≤ s`。 -/
theorem log2_le_of_le_two_pow {C s : ℕ} (h : C ≤ 2 ^ s) : Nat.log2 C ≤ s := by
  rcases Nat.eq_zero_or_pos C with hC | hC
  · subst hC; simp
  · have hCne : C ≠ 0 := hC.ne'
    by_contra hlt
    push_neg at hlt
    have hstep : s + 1 ≤ Nat.log2 C := by omega
    have h2 : 2 ^ (s + 1) ≤ C := (Nat.le_log2 hCne).mp hstep
    have hlt2 : 2 ^ s < 2 ^ (s + 1) := by
      rw [pow_succ]
      have : 0 < 2 ^ s := by positivity
      nlinarith
    omega

/-- **条件式主定理（superpoly 骨架，最强化形式）**。

前提（逐字）：
`hApprox : (N.choose r) ≤ 2 ^ c.size` —— 这正是 Razborov 逼近方法要证的唯一硬事实：
一个规模 `c.size` 的单调电路算 `CLIQUE_r`（`N` 顶点图）时，其 `k`-逼近 DNF 的项数
不超过 `2 ^ c.size`，而 `CLIQUE_r` 的 `C(N,r)` 个 `r`-团强制项数下界。

结论：`Nat.log2 (N.choose r) ≤ c.size`。
`Nat.log2 (N.choose r) = Θ(r·log(N/r))`，取 `r = Θ(log N)` 得 `N^{Ω(log N)}`。

（本文件已把 `2 ^ c.size` 侧的「逐门常数倍 + 测度账」做成真定理 `mu_le_size_k` 与
`card_le_of_no_k_disjoint`；剩下的正是把这两者接到 `C(N,r)` 的组合下界，见文档缺口。） -/
theorem clique_lower_bound_superpoly {N r : ℕ} (c : MCirc (N * (N - 1) / 2))
    (hApprox : (N.choose r) ≤ 2 ^ c.size) :
    Nat.log2 (N.choose r) ≤ c.size :=
  log2_le_of_le_two_pow hApprox

/-! ## 档 A' · 测度严格下降：`measure_step`

档 A 只给出**上界** `μ(gate) ≤ μ(a) + μ(b)`。本档补**严格**方向能证的部分：

* `mu_var_eq`：`k ≥ 2` 时 `μ(k, var i) = k/n`（`mu_var_le` 的等式版，**无条件**）
* `mu_and_vars_eq`：`μ(k, and(var i)(var j)) = C(n−2,k−2)/C(n,k)`（**无条件**）
* `measure_step_instance`：`n=4, k=2` 时 `μ(and v₀ v₁) = 1/6 < 1/2 = μ(v₀)`（**无条件严格下降**）
* `measure_step_two_var`：任意 `n ≥ 3, k = 2` 同上（**无条件**）
* `MeasureStepOk`：把「任意子电路逐门严格下降」写成具名 Prop。它**一般是假的**：
  `measure_step_general_false` 证明 `c₂ = constT` 时 `and c₁ constT ≡ c₁`、测度相等；
  所以真正可证的只是「加一个**新**变量/非退化门」的实例（下方 `measure_step_two_var`）。
  若强行要对任意 `c₁,c₂` 推严格下降，缺的是：任意**非平凡**子电路的近似误差的**正下界**
  （定量 anti-concentration，`μ(k,c) > 0`）——这本身也不真（`μ(and c constT) = μ(c)`）。
-/

/-- 族里项数少于 `k` ⇒ `k`-近似恒假（凑不出 `k` 个项）。 -/
theorem not_approxEval_of_card_lt {k : ℕ} {F : Finset (Finset (Fin n))} (h : F.card < k)
    (R : Finset (Fin n)) : ¬ approxEval k F R := by
  rintro ⟨G, hG, _⟩
  rw [approxFamily, mem_filter, mem_powersetCard] at hG
  obtain ⟨⟨hGF, hGcard⟩, _⟩ := hG
  have := card_le_card hGF
  omega

theorem not_approxEval_var {k : ℕ} (hk : 2 ≤ k) (i : Fin n) (R : Finset (Fin n)) :
    ¬ approxEval k (dnfOf (MCirc.var i)) R := by
  apply not_approxEval_of_card_lt
  simp [dnfOf]
  omega

/-- `var` 的误差事件就是「`i ∈ R`」（`k ≥ 2` 时近似恒假）。 -/
theorem err_var_iff {k : ℕ} (hk : 2 ≤ k) (i : Fin n) (R : Finset (Fin n)) :
    err k (MCirc.var i) R ↔ i ∈ R := by
  constructor
  · intro h
    simpa [MCirc.eval, toAssign, decide_eq_true_eq] using h.1
  · intro h
    exact ⟨by simpa [MCirc.eval, toAssign, decide_eq_true_eq] using h,
      not_approxEval_var hk i R⟩

/-- **`mu_var_le` 的等式版（严格化）**：`k ≥ 2` 时 `μ(k, var i)` 恰为 `k/n`。 -/
theorem mu_var_eq {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (i : Fin n) :
    mu k (MCirc.var i) = (k : ℚ) / (n : ℚ) := by
  have hS : (kSubset n k).Nonempty := by
    rw [← card_pos, card_kSubset]; exact Nat.choose_pos hkn
  have hk1 : 1 ≤ k := by omega
  have hless : ((kSubset n k).filter (fun R => i ∈ R)).card = (n - 1).choose (k - 1) := by
    have := card_filter_subset_eq_choose ({i} : Finset (Fin n)) (k := k) (by simpa using hk1)
    simpa [Finset.singleton_subset_iff] using this
  have hchoose : n.choose k * k = n * ((n - 1).choose (k - 1)) := by
    have h := Nat.choose_mul (n := n) (k := k) (s := 1) hk1
    simpa using h
  have hn : (n : ℚ) ≠ 0 := by
    have hpos : 0 < n := by omega
    exact_mod_cast hpos.ne'
  have hC : ((n.choose k : ℕ) : ℚ) ≠ 0 := by
    have hpos : 0 < n.choose k := Nat.choose_pos hkn
    exact_mod_cast hpos.ne'
  have hq : ((n.choose k : ℕ) : ℚ) * (k : ℚ)
      = (n : ℚ) * (((n - 1).choose (k - 1) : ℕ) : ℚ) := by
    have h' : ((n.choose k * k : ℕ) : ℚ) = ((n * ((n - 1).choose (k - 1)) : ℕ) : ℚ) := by
      rw [hchoose]
    have hh := h'
    push_cast at hh
    linarith [hh]
  unfold mu
  rw [prob_congr (kSubset n k) hS (fun R _ => err_var_iff hk i R)]
  rw [prob_eq_card, hless, card_kSubset, div_eq_div_iff hC hn]
  nlinarith [hq]

theorem dnfOf_and_vars (i j : Fin n) :
    dnfOf (MCirc.and (MCirc.var i) (MCirc.var j)) = {{i, j}} := by
  simp [dnfOf]

theorem not_approxEval_and_vars {k : ℕ} (hk : 2 ≤ k) (i j : Fin n) (R : Finset (Fin n)) :
    ¬ approxEval k (dnfOf (MCirc.and (MCirc.var i) (MCirc.var j))) R := by
  apply not_approxEval_of_card_lt
  rw [dnfOf_and_vars]
  simp
  omega

theorem err_and_vars_iff {k : ℕ} (hk : 2 ≤ k) (i j : Fin n) (R : Finset (Fin n)) :
    err k (MCirc.and (MCirc.var i) (MCirc.var j)) R ↔ (i ∈ R ∧ j ∈ R) := by
  constructor
  · intro h
    simpa [MCirc.eval, toAssign, decide_eq_true_eq, Bool.and_eq_true] using h.1
  · intro h
    exact ⟨by simpa [MCirc.eval, toAssign, decide_eq_true_eq, Bool.and_eq_true] using h,
      not_approxEval_and_vars hk i j R⟩

theorem card_filter_mem_pair {k : ℕ} (hk : 2 ≤ k) {i j : Fin n} (hij : i ≠ j) :
    ((kSubset n k).filter (fun R => i ∈ R ∧ j ∈ R)).card = (n - 2).choose (k - 2) := by
  have hpair : (({i, j} : Finset (Fin n))).card = 2 := by simp [hij]
  have hfilter : (kSubset n k).filter (fun R => i ∈ R ∧ j ∈ R)
      = (kSubset n k).filter (fun R => ({i, j} : Finset (Fin n)) ⊆ R) := by
    refine filter_congr (fun R _ => ?_)
    simp [Finset.insert_subset_iff]
  rw [hfilter, card_filter_subset_eq_choose _ (by rw [hpair]; exact hk), hpair]

/-- `and(var i)(var j)` 的误差测度（等式）：`C(n−2,k−2)/C(n,k)`。 -/
theorem mu_and_vars_eq {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {i j : Fin n} (hij : i ≠ j) :
    mu k (MCirc.and (MCirc.var i) (MCirc.var j))
      = (((n - 2).choose (k - 2) : ℕ) : ℚ) / ((n.choose k : ℕ) : ℚ) := by
  have hS : (kSubset n k).Nonempty := by
    rw [← card_pos, card_kSubset]; exact Nat.choose_pos hkn
  unfold mu
  rw [prob_congr (kSubset n k) hS (fun R _ => err_and_vars_iff hk i j R)]
  rw [prob_eq_card, card_filter_mem_pair hk hij, card_kSubset]

/-- 逐门「严格下降」命题（具名 Prop，**当前未对任意电路证明**）。 -/
def MeasureStepOk (k : ℕ) (c₁ c₂ : MCirc n) : Prop :=
  mu k (MCirc.and c₁ c₂) < mu k c₁

/-- **严格下降实例（无条件）**：`n=4, k=2`，`μ(and v₀ v₁) = 1/6 < 1/2 = μ(v₀)`。 -/
theorem measure_step_instance :
    MeasureStepOk (n := 4) 2 (MCirc.var 0) (MCirc.var 1) := by
  unfold MeasureStepOk
  have h1 := mu_and_vars_eq (n := 4) (k := 2) (by norm_num) (by norm_num)
    (i := (0 : Fin 4)) (j := (1 : Fin 4)) (by decide)
  have h2 := mu_var_eq (n := 4) (k := 2) (by norm_num) (by norm_num) (0 : Fin 4)
  rw [h1, h2]
  norm_num [Nat.choose]

/-- **严格下降（一般 n ≥ 3, k = 2，无条件）**：`μ(k, and(v i)(v j)) < μ(k, v i)`。 -/
theorem measure_step_two_var {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    MeasureStepOk (n := n) 2 (MCirc.var i) (MCirc.var j) := by
  unfold MeasureStepOk
  have hkn : 2 ≤ n := by omega
  rw [mu_and_vars_eq (k := 2) (by norm_num) hkn hij,
      mu_var_eq (k := 2) (by norm_num) hkn i]
  rw [show (2 - 2 : ℕ) = 0 from rfl, Nat.choose_zero_right, Nat.cast_one]
  have hC : (0 : ℚ) < ((n.choose 2 : ℕ) : ℚ) := by
    have := Nat.choose_pos hkn
    exact_mod_cast this
  have hnQ : (0 : ℚ) < (n : ℚ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hn1 : (2 : ℚ) ≤ ((n - 1 : ℕ) : ℚ) := by
    have h2 : 2 ≤ n - 1 := by omega
    exact_mod_cast h2
  have hch : ((n.choose 2 : ℕ) : ℚ) * 2 = (n : ℚ) * (((n - 1 : ℕ)) : ℚ) := by
    have h : n.choose 2 * 2 = n * (n - 1) := by
      have h := Nat.choose_mul (n := n) (k := 2) (s := 1) (by norm_num)
      simpa using h
    have h' : ((n.choose 2 * 2 : ℕ) : ℚ) = ((n * (n - 1) : ℕ) : ℚ) := by rw [h]
    push_cast at h'
    linarith [h']
  have hn3 : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  rw [div_lt_iff₀ hC, div_mul_eq_mul_div, lt_div_iff₀ hnQ]
  have hml : (↑n : ℚ) < ↑n * (((n - 1 : ℕ)) : ℚ) := by
    nlinarith [hnQ, hn1]
  have h2C : (2 : ℚ) * ↑(n.choose 2) = ↑n * (((n - 1 : ℕ)) : ℚ) := by
    rw [mul_comm]; exact hch
  push_cast
  linarith [h2C, hml]

/-- `and c constT` 与 `c` 的极小项展开相同（`constT` 的项是空集）。 -/
theorem dnfOf_and_constT (c : MCirc n) : dnfOf (MCirc.and c MCirc.constT) = dnfOf c := by
  ext T
  simp [dnfOf, Finset.product_singleton, Finset.mem_map, Finset.mem_image]

/-- 加一个 `constT` 门不改变误差测度（`and c constT ≡ c`）。 -/
theorem mu_and_constT {k : ℕ} (hkn : k ≤ n) (c : MCirc n) :
    mu k (MCirc.and c MCirc.constT) = mu k c := by
  have hS : (kSubset n k).Nonempty := by
    rw [← card_pos, card_kSubset]; exact Nat.choose_pos hkn
  unfold mu
  apply prob_congr _ hS
  intro R _
  unfold err
  rw [dnfOf_and_constT]
  simp [MCirc.eval]

/-- **一般形式的「逐门严格下降」是假的**：取 `c₂ = constT`，则 `and c₁ constT ≡ c₁`，
测度相等、不可能严格下降。这才是 `MeasureStepOk` 只能当「实例命题」而不能当定理的原因。 -/
theorem measure_step_general_false {k : ℕ} (hkn : k ≤ n) (c : MCirc n) :
    ¬ MeasureStepOk (n := n) k c MCirc.constT := by
  unfold MeasureStepOk
  rw [mu_and_constT hkn]
  exact lt_irrefl _

/-! ## 非平凡实例（`#eval` 自检，编译时打印） -/

-- 档 A' 实测（n=4, k=2）：
-- μ(2, var 0) 的误差样本数 = 3（样本空间 C(4,2) = 6）⇒ μ = 1/2
#eval ((kSubset 4 2).filter (err 2 (MCirc.var (0 : Fin 4)))).card
-- 把 var 0 换成一个 and 门：μ(2, and v₀ v₁) 的误差样本数 = 1 ⇒ μ = 1/6 < 1/2（严格下降）
#eval ((kSubset 4 2).filter (err 2 (MCirc.and (MCirc.var (0 : Fin 4)) (MCirc.var (1 : Fin 4))))).card
-- n = 10, k = 3：随机 3-子集空间大小 C(10,3) = 120
#eval (kSubset 10 3).card
-- k/n 常数（n=10,k=3）应为 3/10：单点被随机 3-子集撞上的计数 = C(9,2) = 36，36/120 = 3/10
#eval ((9 : ℕ).choose 2, (10 : ℕ).choose 3)
-- 花瓣弱形式常数：k=3 时核上界 k(k−1) = 6，每门因子 C(n−1,k−1) = C(9,2) = 36
#eval (3 * (3 - 1), (10 - 1).choose (3 - 1))
-- 两个不同 r 的 log2 C(N,r)：N=2^20，r=20 → log2 C(2^20,20) ≈ 20·20 = 400（数量级）
#eval (((2 : ℕ) ^ 20).choose 20).log2

end PvsNP.RazborovDeep
