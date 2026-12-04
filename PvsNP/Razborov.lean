/-
# Razborov 逼近方法：单调电路下界（机器化四档）

参照仓库已有的 `PvsNP/Monotone.lean`（`MCirc`、`dep_card_le`、`eval_congr`、`or_lower_bound`）
与新建的 `PvsNP/Measure.lean`（有限样本空间上的均匀期望 / 概率 / 并集界）。

本文件按四档推进，**每一档只写能真证的命题**：

* **档 1（组合层）**
  - `kSubset`、`star`、`IsSunflower`、`IsDisjointFamily`
  - `card_filter_subset_eq_choose`：含固定 `T` 的 `k`-子集数 = `C(n-|T|, k-|T|)`
  - `card_le_of_disjointFamily`：互不相交非空族 ≤ 宇宙大小
  - `two_disjoint_or_hitting`：**太阳花弱形式**——要么有两片互不相交的花瓣，
    要么全族都撞在 `≤ k` 的核上
  - `card_le_of_no_two_disjoint`：定量版 `|F| ≤ k·C(n-1,k-1)`

* **档 2（k-近似）**
  - `dnfEval`：单调 DNF 语义（存在项 ⊆ 输入的 1-集）
  - `approxFamily k F`：把 `or` 换成「有 `k` 个互不相交的满足项」
  - `approxEval_sound`：近似 ⇒ 原函数（单边误差：只漏报，不虚报）
  - `approxEval_one`：`k = 1` 时近似与原函数等价（非平凡实例）
  - `approx_size_le`：近似族规模 ≤ `C(|F|, k)`

* **档 3（误差估计，随机 k-子集上）**
  - `prob_term`：单个项被随机 `k`-子集包含的概率 = `C(n-|T|,k-|T|) / C(n,k)`
  - `prob_error_le`：误差事件概率 ≤ 逐项组合数之比之和（并集界）
  - `prob_error_le_uniform`：所有项大小都是 `k` 时，误差 ≤ `|F| / C(n,k)`

* **档 4（主定理：CLIQUE 的单调电路下界，本档能做的诚实版本）**
  - `size_lower_of_sensitive`：每个坐标都"敏感"的单调电路规模 ≥ n
  - `hasTriangle`：K₄ 上的三角形判定 = CLIQUE₃（6 条边变量）
  - `clique_lower_bound`：算 CLIQUE₃（K₄）的单调电路规模 ≥ 6 = C(4,2)

**缺口（明确写死，不塞进定义）**：Razborov 的指数下界
`n^{Ω(log n)}` 需要 (i) 逐门做 k-近似时规模只增多项式倍（本文件只有 DNF 层的 `C(m,k)` 计数，
没有电路门的扇入/太阳花规模引理），(ii) k 阶测度在每层门上的期望下降估计（本文件只有单层
并集界）。这两条不齐，`clique_lower_bound` 只到线性档（= 边数），不是指数档。

零 sorry / 零 admit / 零新增 axiom。
-/
import PvsNP.Monotone
import PvsNP.Measure

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace PvsNP.Razborov

open Finset
open PvsNP.Monotone
open PvsNP.Measure

variable {n : ℕ}

/-! ## 档 1 · 组合层 -/

/-- 全体 `k`-子集（`Fin n` 的 `k` 元子集族）。 -/
def kSubset (n k : ℕ) : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard k

theorem mem_kSubset {A : Finset (Fin n)} {k : ℕ} : A ∈ kSubset n k ↔ A.card = k := by
  simp [kSubset]

theorem card_kSubset (n k : ℕ) : (kSubset n k).card = n.choose k := by
  simp [kSubset]

/-- 「星」：所有包含固定核 `c` 的 `k`-子集（太阳花里花瓣共有的核）。 -/
def star (c : Finset (Fin n)) (k : ℕ) : Finset (Finset (Fin n)) :=
  (kSubset n k).filter (fun A => c ⊆ A)

/-- **计数引理**：含固定 `T` 的 `k`-子集有 `C(n-|T|, k-|T|)` 个。
证明用双射 `R ↦ R \ T`，把「含 `T` 的 `k`-子集」对到「`univ \ T` 的 `(k-|T|)`-子集」。 -/
theorem card_filter_subset_eq_choose (T : Finset (Fin n)) {k : ℕ} (hk : T.card ≤ k) :
    ((kSubset n k).filter (fun R => T ⊆ R)).card = (n - T.card).choose (k - T.card) := by
  classical
  have hbij : ((kSubset n k).filter (fun R => T ⊆ R)).card
      = ((univ \ T).powersetCard (k - T.card)).card := by
    refine card_bij (fun R _ => R \ T) ?_ ?_ ?_
    · intro R hR
      rw [mem_filter, mem_kSubset] at hR
      obtain ⟨hRcard, hTR⟩ := hR
      rw [mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [mem_sdiff] at hx ⊢
        exact ⟨mem_univ x, hx.2⟩
      · rw [card_sdiff, inter_eq_left.mpr hTR, hRcard]
    · intro R₁ h₁ R₂ h₂ heq
      rw [mem_filter] at h₁ h₂
      ext x
      by_cases hx : x ∈ T
      · exact ⟨fun _ => h₂.2 hx, fun _ => h₁.2 hx⟩
      · have hmem : x ∈ R₁ \ T ↔ x ∈ R₂ \ T := by rw [heq]
        simpa [mem_sdiff, hx] using hmem
    · intro D hD
      rw [mem_powersetCard] at hD
      obtain ⟨hDsub, hDcard⟩ := hD
      have hDT : Disjoint D T := by
        rw [disjoint_left]
        intro x hxD hxT
        have hx := hDsub hxD
        rw [mem_sdiff] at hx
        exact hx.2 hxT
      refine ⟨D ∪ T, ?_, ?_⟩
      · rw [mem_filter, mem_kSubset]
        exact ⟨by rw [card_union_of_disjoint hDT, hDcard, Nat.sub_add_cancel hk],
          subset_union_right⟩
      · exact union_sdiff_cancel_right hDT
  have hU : #(univ \ T : Finset (Fin n)) = n - #T := by
    rw [card_sdiff, inter_eq_left.mpr (subset_univ T)]
    simp
  rw [hbij, card_powersetCard, hU]

/-- 星的大小。 -/
theorem card_star (c : Finset (Fin n)) {k : ℕ} (hk : c.card ≤ k) :
    (star c k).card = (n - c.card).choose (k - c.card) :=
  card_filter_subset_eq_choose c hk

/-- **核的定量后果**：所有成员都含核 `c` 的 `k`-子集族，规模 ≤ `C(n-|c|,k-|c|)`。 -/
theorem card_le_star_of_core (F : Finset (Finset (Fin n))) (c : Finset (Fin n)) {k : ℕ}
    (hF : F ⊆ kSubset n k) (hk : c.card ≤ k) (hcore : ∀ A ∈ F, c ⊆ A) :
    F.card ≤ (n - c.card).choose (k - c.card) := by
  have hsub : F ⊆ star c k := by
    intro A hA
    rw [star, mem_filter]
    exact ⟨hF hA, hcore A hA⟩
  calc F.card ≤ (star c k).card := card_le_card hsub
    _ = (n - c.card).choose (k - c.card) := card_star c hk

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- 族内任意两个不同成员互不相交（"花瓣两两不交"）。 -/
def IsDisjointFamily (G : Finset (Finset α)) : Prop :=
  ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B

instance decidableIsDisjointFamily (G : Finset (Finset α)) : Decidable (IsDisjointFamily G) := by
  unfold IsDisjointFamily
  infer_instance

/-- 太阳花：核 `core` 在全部成员里，花瓣 `A \ core` 两两不相交。 -/
def IsSunflower (G : Finset (Finset α)) (core : Finset α) : Prop :=
  (∀ A ∈ G, core ⊆ A) ∧
    ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint (A \ core) (B \ core)

/-- **互不相交的非空族最多 `n` 个**（每个成员占一个不同的点）。 -/
theorem card_le_of_disjointFamily (G : Finset (Finset α))
    (hne : ∀ A ∈ G, A.Nonempty) (hdisj : IsDisjointFamily G) :
    G.card ≤ (univ : Finset α).card := by
  have hb : #(G.biUnion id) = ∑ A ∈ G, #A := card_biUnion hdisj
  have h1 : G.card ≤ #(G.biUnion id) := by
    rw [hb, card_eq_sum_ones]
    exact sum_le_sum (fun A hA => Nat.succ_le_of_lt (card_pos.mpr (hne A hA)))
  calc G.card ≤ #(G.biUnion id) := h1
    _ ≤ #(univ : Finset α) := card_le_card (by
        intro x hx
        rw [mem_biUnion] at hx
        obtain ⟨A, _, _⟩ := hx
        exact mem_univ x)

/-- **太阳花弱形式（两瓣版）**：`F` 是 `k`-子集族、`k ≥ 1`、非空。则要么有两片互不相交的
花瓣，要么存在一个 `≤ k` 的核 `C`，全族每个成员都和 `C` 相交。 -/
theorem two_disjoint_or_hitting (F : Finset (Finset (Fin n))) {k : ℕ}
    (hF : F ⊆ kSubset n k) (hk : 1 ≤ k) (hne : F.Nonempty) :
    (∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ Disjoint A B) ∨
      ∃ C : Finset (Fin n), C.card ≤ k ∧ ∀ A ∈ F, (A ∩ C).Nonempty := by
  by_cases hex : ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ Disjoint A B
  · exact Or.inl hex
  · right
    obtain ⟨A₀, hA₀⟩ := hne
    have hA₀card : A₀.card = k := by
      have := hF hA₀
      rwa [mem_kSubset] at this
    refine ⟨A₀, by omega, ?_⟩
    intro A hA
    by_contra hemp
    have hempty : A ∩ A₀ = ∅ := not_nonempty_iff_eq_empty.mp hemp
    have hdisj : Disjoint A A₀ := disjoint_iff_inter_eq_empty.mpr hempty
    by_cases hAA : A = A₀
    · have hnon : (A ∩ A₀).Nonempty := by
        rw [hAA, inter_self]
        exact card_pos.mp (by omega)
      rw [hempty] at hnon
      exact not_nonempty_empty hnon
    · exact hex ⟨A, hA, A₀, hA₀, hAA, hdisj⟩

/-- **定量版太阳花弱形式**：若族里没有两片互不相交的成员，则全族都被某个成员的 `k` 个点打中，
因此 `|F| ≤ k · C(n-1, k-1)`。 -/
theorem card_le_of_no_two_disjoint (F : Finset (Finset (Fin n))) {k : ℕ}
    (hF : F ⊆ kSubset n k) (hk : 1 ≤ k) (hne : F.Nonempty)
    (hno : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ Disjoint A B) :
    F.card ≤ k * (n - 1).choose (k - 1) := by
  obtain ⟨A₀, hA₀⟩ := hne
  have hA₀card : A₀.card = k := by
    have := hF hA₀
    rwa [mem_kSubset] at this
  have hA₀ne : A₀.Nonempty := card_pos.mp (by omega)
  have hsub : F ⊆ A₀.biUnion (fun a => star ({a} : Finset (Fin n)) k) := by
    intro B hB
    rw [mem_biUnion]
    have hBk : B.card = k := by
      have := hF hB
      rwa [mem_kSubset] at this
    by_cases hBA : B = A₀
    · subst hBA
      obtain ⟨a, ha⟩ := hA₀ne
      exact ⟨a, ha, by
        rw [star, mem_filter, mem_kSubset, singleton_subset_iff]
        exact ⟨hA₀card, ha⟩⟩
    · have hnd : ¬ Disjoint B A₀ := hno B hB A₀ hA₀ hBA
      rw [not_disjoint_iff] at hnd
      obtain ⟨a, haB, haA⟩ := hnd
      exact ⟨a, haA, by
        rw [star, mem_filter, mem_kSubset, singleton_subset_iff]
        exact ⟨hBk, haB⟩⟩
  calc F.card ≤ (A₀.biUnion (fun a => star ({a} : Finset (Fin n)) k)).card :=
        card_le_card hsub
    _ ≤ ∑ a ∈ A₀, (star ({a} : Finset (Fin n)) k).card := card_biUnion_le
    _ = ∑ _a ∈ A₀, (n - 1).choose (k - 1) := by
        refine sum_congr rfl (fun a _ => ?_)
        have h1 : ({a} : Finset (Fin n)).card ≤ k := by
          rw [card_singleton]; exact hk
        rw [card_star _ h1]
        simp
    _ = A₀.card * (n - 1).choose (k - 1) := by rw [sum_const, nsmul_eq_mul]; simp
    _ = k * (n - 1).choose (k - 1) := by simp [hA₀card]


/-- 子族继承"两两不相交"。 -/
theorem IsDisjointFamily.subset {G G' : Finset (Finset α)} (h : IsDisjointFamily G)
    (hsub : G' ⊆ G) : IsDisjointFamily G' :=
  fun A hA B hB hAB => h A (hsub hA) B (hsub hB) hAB

/-- **太阳花弱形式（一般 `k`）**：要么族里已有 `k` 个互不相交的成员，
要么存在一个核 `C`，`|C| ≤ k·(k-1)`，使全族每个成员都撞上 `C`。
（注意：想让核降到 `k-1` 是**假的**——例如 5 个点上所有二元子集，`k = 3` 时
最大互不相交族只有 2 个成员，而打中全部二元子集至少要 4 个点。） -/
theorem k_disjoint_or_hitting (F : Finset (Finset (Fin n))) {k : ℕ}
    (hF : F ⊆ kSubset n k) (hk : 1 ≤ k) (_hne : F.Nonempty) :
    (∃ G ⊆ F, G.card = k ∧ IsDisjointFamily G) ∨
      ∃ C : Finset (Fin n), C.card ≤ k * (k - 1) ∧ ∀ A ∈ F, (A ∩ C).Nonempty := by
  classical
  obtain ⟨G, hGD, hGmax⟩ := exists_max_image
    (F.powerset.filter (fun G => IsDisjointFamily G)) (fun G => G.card)
    ⟨∅, by
      rw [mem_filter, mem_powerset]
      exact ⟨empty_subset F, fun A hA => absurd hA (by simp)⟩⟩
  rw [mem_filter, mem_powerset] at hGD
  obtain ⟨hGF, hGdisj⟩ := hGD
  by_cases hkG : k ≤ G.card
  · obtain ⟨G', hG'G, hG'card⟩ := exists_subset_card_eq hkG
    exact Or.inl ⟨G', hG'G.trans hGF, hG'card, hGdisj.subset hG'G⟩
  · have hkG' : G.card < k := Nat.lt_of_not_le hkG
    have hGcard_le : G.card ≤ k - 1 := by omega
    refine Or.inr ⟨G.biUnion id, ?_, ?_⟩
    · calc #(G.biUnion id) ≤ ∑ A ∈ G, #A := card_biUnion_le
        _ = ∑ _A ∈ G, k := by
            refine sum_congr rfl (fun A hA => ?_)
            have hAk : A.card = k := by
              have := hF (hGF hA)
              rwa [mem_kSubset] at this
            exact hAk
        _ = G.card * k := by rw [sum_const, nsmul_eq_mul]; simp
        _ ≤ (k - 1) * k := Nat.mul_le_mul_right k hGcard_le
        _ = k * (k - 1) := Nat.mul_comm _ _
    · intro A hA
      by_contra hemp
      have hAne : A.Nonempty := by
        have hAk : A.card = k := by
          have := hF hA
          rwa [mem_kSubset] at this
        exact card_pos.mp (by omega)
      have hdisjA : Disjoint A (G.biUnion id) :=
        disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hemp)
      have hA_notin : A ∉ G := by
        intro hAG
        obtain ⟨x, hx⟩ := hAne
        exact hemp ⟨x, mem_inter.mpr ⟨hx, mem_biUnion.mpr ⟨A, hAG, hx⟩⟩⟩
      have hins_disj : IsDisjointFamily (insert A G) := by
        intro B hB C' hC' hBC
        rw [mem_insert] at hB hC'
        rcases hB with hBA | hB <;> rcases hC' with hC'A | hC'
        · exact absurd (hBA.trans hC'A.symm) hBC
        · rw [hBA]
          exact (disjoint_biUnion_right A G id).mp hdisjA C' hC'
        · rw [hC'A]
          exact ((disjoint_biUnion_right A G id).mp hdisjA B hB).symm
        · exact hGdisj B hB C' hC' hBC
      have hins_mem : insert A G ∈ F.powerset.filter (fun G => IsDisjointFamily G) := by
        rw [mem_filter, mem_powerset]
        refine ⟨?_, hins_disj⟩
        intro B hB
        rw [mem_insert] at hB
        rcases hB with rfl | hB
        · exact hA
        · exact hGF hB
      have hcard : G.card < (insert A G).card := by
        rw [card_insert_of_notMem hA_notin]; omega
      have hle := hGmax (insert A G) hins_mem
      omega

/-! ## 档 2 · `k`-近似 -/

/-- 单调 DNF 语义：输入的 1-集 `x` 包含某个项 `T`。 -/
def dnfEval (F : Finset (Finset (Fin n))) (x : Finset (Fin n)) : Prop :=
  ∃ T ∈ F, T ⊆ x

/-- **`k`-近似**：把 `or`（"存在一个满足项"）换成「存在 `k` 个两两不相交的满足项」。 -/
def approxFamily (k : ℕ) (F : Finset (Finset (Fin n))) :
    Finset (Finset (Finset (Fin n))) :=
  (F.powersetCard k).filter (fun G => IsDisjointFamily G)

/-- 近似后的语义。 -/
def approxEval (k : ℕ) (F : Finset (Finset (Fin n))) (x : Finset (Fin n)) : Prop :=
  ∃ G ∈ approxFamily k F, ∀ T ∈ G, T ⊆ x

instance decidableDnfEval (F : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    Decidable (dnfEval F x) := by
  unfold dnfEval
  infer_instance

instance decidableApproxEval (k : ℕ) (F : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    Decidable (approxEval k F x) := by
  unfold approxEval
  infer_instance

/-- **单边误差**：近似为真 ⇒ 原函数为真（近似只会漏报，绝不虚报）。 -/
theorem approxEval_sound {k : ℕ} (hk : 1 ≤ k) {F : Finset (Finset (Fin n))}
    {x : Finset (Fin n)} (h : approxEval k F x) : dnfEval F x := by
  obtain ⟨G, hG, hGx⟩ := h
  rw [approxFamily, mem_filter, mem_powersetCard] at hG
  obtain ⟨⟨hGsub, hGcard⟩, _⟩ := hG
  have hne : G.Nonempty := card_pos.mp (by omega)
  obtain ⟨T, hT⟩ := hne
  exact ⟨T, hGsub hT, hGx T hT⟩

/-- 非平凡实例：`k = 1` 时近似与原函数**等价**（不是空真条件）。 -/
theorem approxEval_one (F : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    approxEval 1 F x ↔ dnfEval F x := by
  constructor
  · exact approxEval_sound (k := 1) le_rfl
  · rintro ⟨T, hT, hTx⟩
    refine ⟨{T}, ?_, ?_⟩
    · rw [approxFamily, mem_filter, mem_powersetCard]
      refine ⟨⟨by rw [singleton_subset_iff]; exact hT, by simp⟩, ?_⟩
      unfold IsDisjointFamily
      intro A hA B hB hAB
      rw [mem_singleton] at hA hB
      exact absurd (hA.trans hB.symm) hAB
    · intro U hU
      rw [mem_singleton] at hU
      subst hU
      exact hTx

/-- **规模界**：近似族的规模至多 `C(|F|, k)`（固定 `k` 时是 `|F|` 的多项式）。 -/
theorem approx_size_le (k : ℕ) (F : Finset (Finset (Fin n))) :
    (approxFamily k F).card ≤ F.card.choose k := by
  have h := card_le_card (filter_subset (fun G => IsDisjointFamily G) (F.powersetCard k))
  rwa [card_powersetCard] at h

/-! ## 档 2b · 单调电路 → DNF：让近似真的作用在「门」上 -/

/-- 把 1-集（真变量集合）变成布尔赋值。 -/
def toAssign (x : Finset (Fin n)) : Fin n → Bool := fun i => decide (i ∈ x)

/-- 把布尔赋值变回 1-集。 -/
def ofAssign (x : Fin n → Bool) : Finset (Fin n) := univ.filter (fun i => x i)

theorem toAssign_ofAssign (x : Fin n → Bool) : toAssign (ofAssign x) = x := by
  funext i
  simp [toAssign, ofAssign]

/-- 电路的**极小项展开**（DNF）：`var` 给单元集，`or` 取并，`and` 取逐项并。 -/
def dnfOf : MCirc n → Finset (Finset (Fin n))
  | .var i => {{i}}
  | .constT => {∅}
  | .and a b => ((dnfOf a) ×ˢ (dnfOf b)).image (fun p => p.1 ∪ p.2)
  | .or a b => dnfOf a ∪ dnfOf b

/-- **语义桥**：极小项展开与原电路在同一个输入上等价。 -/
theorem eval_dnfOf (c : MCirc n) (x : Finset (Fin n)) :
    dnfEval (dnfOf c) x ↔ c.eval (toAssign x) = true := by
  induction c with
  | var i =>
      constructor
      · rintro ⟨T, hT, hTx⟩
        rw [dnfOf, mem_singleton] at hT
        subst hT
        have hix : i ∈ x := hTx (by simp)
        simpa [MCirc.eval, toAssign, decide_eq_true_eq] using hix
      · intro h
        refine ⟨{i}, by simp [dnfOf], ?_⟩
        intro j hj
        rw [mem_singleton] at hj
        subst hj
        simpa [MCirc.eval, toAssign, decide_eq_true_eq] using h
  | constT =>
      constructor
      · rintro ⟨T, hT, -⟩
        rw [dnfOf, mem_singleton] at hT
        subst hT
        simp [MCirc.eval]
      · intro _
        exact ⟨∅, by simp [dnfOf], by simp⟩
  | and a b iha ihb =>
      constructor
      · rintro ⟨T, hT, hTx⟩
        rw [dnfOf, mem_image] at hT
        obtain ⟨p, hp, rfl⟩ := hT
        rw [mem_product] at hp
        obtain ⟨hU1, hU2⟩ := union_subset_iff.mp hTx
        rw [MCirc.eval, Bool.and_eq_true]
        exact ⟨(iha).mp ⟨p.1, hp.1, hU1⟩, (ihb).mp ⟨p.2, hp.2, hU2⟩⟩
      · intro h
        rw [MCirc.eval, Bool.and_eq_true] at h
        obtain ⟨ha, hb⟩ := h
        obtain ⟨A, hA, hAx⟩ := (iha).mpr ha
        obtain ⟨B, hB, hBx⟩ := (ihb).mpr hb
        refine ⟨A ∪ B, ?_, ?_⟩
        · rw [dnfOf, mem_image]
          exact ⟨(A, B), by rw [mem_product]; exact ⟨hA, hB⟩, rfl⟩
        · intro j hj
          rw [mem_union] at hj
          rcases hj with hj | hj
          · exact hAx hj
          · exact hBx hj
  | or a b iha ihb =>
      constructor
      · rintro ⟨T, hT, hTx⟩
        rw [dnfOf, mem_union] at hT
        rw [MCirc.eval, Bool.or_eq_true]
        rcases hT with hT | hT
        · exact Or.inl ((iha).mp ⟨T, hT, hTx⟩)
        · exact Or.inr ((ihb).mp ⟨T, hT, hTx⟩)
      · intro h
        rw [MCirc.eval, Bool.or_eq_true] at h
        rcases h with h | h
        · obtain ⟨T, hT, hTx⟩ := (iha).mpr h
          exact ⟨T, by rw [dnfOf, mem_union]; exact Or.inl hT, hTx⟩
        · obtain ⟨T, hT, hTx⟩ := (ihb).mpr h
          exact ⟨T, by rw [dnfOf, mem_union]; exact Or.inr hT, hTx⟩

/-- **DNF 展开的规模界**：门数为 `s` 的电路，其极小项不超过 `2^s`。 -/
theorem dnfOf_card_le (c : MCirc n) : (dnfOf c).card ≤ 2 ^ c.size := by
  induction c with
  | var i => simp [dnfOf, MCirc.size]
  | constT => simp [dnfOf, MCirc.size]
  | and a b iha ihb =>
      calc (dnfOf (MCirc.and a b)).card
          ≤ (dnfOf a).card * (dnfOf b).card := by
            simp only [dnfOf]
            calc (((dnfOf a) ×ˢ (dnfOf b)).image (fun p => p.1 ∪ p.2)).card
                ≤ ((dnfOf a) ×ˢ (dnfOf b)).card := card_image_le
              _ = (dnfOf a).card * (dnfOf b).card := card_product _ _
        _ ≤ 2 ^ a.size * 2 ^ b.size := Nat.mul_le_mul iha ihb
        _ = 2 ^ (a.size + b.size) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (1 + a.size + b.size) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
  | or a b iha ihb =>
      calc (dnfOf (MCirc.or a b)).card
          ≤ (dnfOf a).card + (dnfOf b).card := by
            simp only [dnfOf]; exact card_union_le _ _
        _ ≤ 2 ^ a.size + 2 ^ b.size := Nat.add_le_add iha ihb
        _ ≤ 2 ^ (1 + a.size + b.size) := by
            have h1 : 2 ^ a.size ≤ 2 ^ (a.size + b.size) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            have h2 : 2 ^ b.size ≤ 2 ^ (a.size + b.size) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            have h3 : 2 ^ (a.size + b.size) + 2 ^ (a.size + b.size)
                = 2 ^ (1 + a.size + b.size) := by
              rw [show 1 + a.size + b.size = (a.size + b.size) + 1 by omega,
                Nat.pow_succ]
              ring
            omega

/-- **电路层近似**：`or` 门被换成「`k` 个互不相交的满足者」后，为真 ⇒ 原电路为真。 -/
theorem circ_approx_sound {k : ℕ} (hk : 1 ≤ k) (c : MCirc n) (x : Finset (Fin n))
    (h : approxEval k (dnfOf c) x) : c.eval (toAssign x) = true :=
  (eval_dnfOf c x).mp (approxEval_sound hk h)

/-- **电路层规模界**：近似族 ≤ `C(2^size, k)`（固定 `k` 时是 `2^size` 的多项式）。 -/
theorem circ_approx_size_le (k : ℕ) (c : MCirc n) :
    (approxFamily k (dnfOf c)).card ≤ (2 ^ c.size).choose k :=
  (approx_size_le k (dnfOf c)).trans (Nat.choose_le_choose k (dnfOf_card_le c))

/-! ## 档 3 · 误差估计（随机 `k`-子集上） -/

/-- **单项概率**：随机 `k`-子集包含固定项 `T` 的概率 = `C(n-|T|,k-|T|)/C(n,k)`。 -/
theorem prob_term (T : Finset (Fin n)) {k : ℕ} (hk : T.card ≤ k) :
    prob (kSubset n k) (fun R => T ⊆ R)
      = ((n - T.card).choose (k - T.card) : ℚ) / (n.choose k : ℚ) := by
  rw [prob_eq_card, card_filter_subset_eq_choose T hk, card_kSubset]

/-- **误差估计（并集界）**：随机 `k`-子集上，"原函数真但 `k`-近似假"的概率不超过
逐项组合数之比之和。 -/
theorem prob_error_le (F : Finset (Finset (Fin n))) {k : ℕ}
    (_hk : 1 ≤ k) (hkn : k ≤ n) (hFk : ∀ T ∈ F, T.card ≤ k) :
    prob (kSubset n k) (fun R => dnfEval F R ∧ ¬ approxEval k F R)
      ≤ ∑ T ∈ F, ((n - T.card).choose (k - T.card) : ℚ) / (n.choose k : ℚ) := by
  have hS : (kSubset n k).Nonempty := by
    rw [← card_pos, card_kSubset]
    exact Nat.choose_pos hkn
  calc prob (kSubset n k) (fun R => dnfEval F R ∧ ¬ approxEval k F R)
      ≤ prob (kSubset n k) (fun R => ∃ T ∈ F, T ⊆ R) := by
        apply prob_mono (S := kSubset n k) hS
        intro R _ h
        exact h.1
    _ ≤ ∑ T ∈ F, prob (kSubset n k) (fun R => T ⊆ R) :=
        prob_exists_le (kSubset n k) F (fun T R => T ⊆ R) hS
    _ = ∑ T ∈ F, ((n - T.card).choose (k - T.card) : ℚ) / (n.choose k : ℚ) := by
        refine sum_congr rfl (fun T hT => ?_)
        exact prob_term T (hFk T hT)

/-- **误差估计（整齐版）**：所有项大小都是 `k` 时，误差 ≤ `|F| / C(n,k)`。 -/
theorem prob_error_le_uniform (F : Finset (Finset (Fin n))) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hFk : ∀ T ∈ F, T.card = k) :
    prob (kSubset n k) (fun R => dnfEval F R ∧ ¬ approxEval k F R)
      ≤ (F.card : ℚ) / (n.choose k : ℚ) := by
  refine (prob_error_le F hk hkn (fun T hT => by rw [hFk T hT])).trans ?_
  have hterm : ∀ T ∈ F, ((n - T.card).choose (k - T.card) : ℚ) / (n.choose k : ℚ)
      = 1 / (n.choose k : ℚ) := by
    intro T hT
    rw [hFk T hT, Nat.sub_self]
    simp
  have hEq : (∑ T ∈ F, ((n - T.card).choose (k - T.card) : ℚ) / (n.choose k : ℚ))
      = (F.card : ℚ) / (n.choose k : ℚ) := by
    calc ∑ T ∈ F, ((n - T.card).choose (k - T.card) : ℚ) / (n.choose k : ℚ)
        = ∑ _T ∈ F, 1 / (n.choose k : ℚ) := sum_congr rfl hterm
      _ = (F.card : ℚ) * (1 / (n.choose k : ℚ)) := by rw [sum_const, nsmul_eq_mul]
      _ = (F.card : ℚ) / (n.choose k : ℚ) := by rw [mul_one_div]
  rw [hEq]

/-- **电路层误差估计**：随机 `k`-子集上，"电路为真但近似为假"的概率 ≤ 逐项组合数之比之和。 -/
theorem circ_prob_error_le (c : MCirc n) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hFk : ∀ T ∈ dnfOf c, T.card ≤ k) :
    prob (kSubset n k)
        (fun R => c.eval (toAssign R) = true ∧ ¬ approxEval k (dnfOf c) R)
      ≤ ∑ T ∈ dnfOf c, ((n - T.card).choose (k - T.card) : ℚ) / (n.choose k : ℚ) := by
  have h := prob_error_le (dnfOf c) hk hkn hFk
  simpa only [eval_dnfOf] using h

/-- **期望（双重计数）**：随机 `k`-子集下，"被包含的项数"的期望
= `Σ_T C(n-|T|,k-|T|)/C(n,k)`。（并集界 / Markov 的组合来源。） -/
theorem expect_num_terms (F : Finset (Finset (Fin n))) {k : ℕ} (_hkn : k ≤ n)
    (hFk : ∀ T ∈ F, T.card ≤ k) :
    PvsNP.Measure.expect (kSubset n k) (fun R => ((F.filter (fun T => T ⊆ R)).card : ℚ))
      = ∑ T ∈ F, ((n - T.card).choose (k - T.card) : ℚ) / (n.choose k : ℚ) := by
  have hnum : ∑ R ∈ kSubset n k, (F.filter (fun T => T ⊆ R)).card
      = ∑ T ∈ F, (n - T.card).choose (k - T.card) := by
    have step1 : ∀ R ∈ kSubset n k, (F.filter (fun T => T ⊆ R)).card
        = ∑ T ∈ F, (if T ⊆ R then 1 else 0) := by
      intro R _
      rw [card_filter]
    calc ∑ R ∈ kSubset n k, (F.filter (fun T => T ⊆ R)).card
        = ∑ R ∈ kSubset n k, ∑ T ∈ F, (if T ⊆ R then (1 : ℕ) else 0) :=
            sum_congr rfl step1
      _ = ∑ T ∈ F, ∑ R ∈ kSubset n k, (if T ⊆ R then (1 : ℕ) else 0) := sum_comm
      _ = ∑ T ∈ F, ((kSubset n k).filter (fun R => T ⊆ R)).card := by
            refine sum_congr rfl (fun T _ => ?_)
            rw [card_filter]
      _ = ∑ T ∈ F, (n - T.card).choose (k - T.card) :=
            sum_congr rfl (fun T hT => card_filter_subset_eq_choose T (hFk T hT))
  have hcast : (∑ R ∈ kSubset n k, ((F.filter (fun T => T ⊆ R)).card : ℚ))
      = ∑ T ∈ F, ((n - T.card).choose (k - T.card) : ℚ) := by
    rw [← Nat.cast_sum, hnum, Nat.cast_sum]
  unfold PvsNP.Measure.expect
  rw [card_kSubset, hcast, sum_div]

/-! ## 档 4 · CLIQUE 的单调电路下界（能做到的诚实版本） -/

/-- **敏感下界**：若函数的每个坐标都能找到一对"只差这一个坐标"的输入使输出不同，
则任何算它的单调电路规模 ≥ `n`（每个坐标都落在依赖集里）。 -/
theorem dep_of_sensitive (c : MCirc n) {f : (Fin n → Bool) → Bool}
    (hc : ∀ x, c.eval x = f x) {i : Fin n} {x y : Fin n → Bool}
    (hxy : ∀ j, j ≠ i → x j = y j) (hdiff : f x ≠ f y) : i ∈ c.dep := by
  by_contra hi
  have hcongr : c.eval x = c.eval y :=
    MCirc.eval_congr c (fun j hj => hxy j (fun hji => hi (hji ▸ hj)))
  rw [hc x, hc y] at hcongr
  exact hdiff hcongr

theorem size_lower_of_sensitive (c : MCirc n) {f : (Fin n → Bool) → Bool}
    (hc : ∀ x, c.eval x = f x)
    (hsens : ∀ i, ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y) : n ≤ c.size := by
  have hdep : c.dep = univ := by
    refine eq_univ_of_forall (fun i => ?_)
    obtain ⟨x, y, hxy, hd⟩ := hsens i
    exact dep_of_sensitive c hc hxy hd
  have h := MCirc.dep_card_le c
  rw [hdep] at h
  simpa using h

/-- K₄ 的 6 条边（变量编号在这里写死；`x i = true` 表示第 `i` 条边存在）：
`0:(0,1) 1:(0,2) 2:(0,3) 3:(1,2) 4:(1,3) 5:(2,3)`。 -/
def edgeEndsList : List (Fin 4 × Fin 4) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- **CLIQUE₃（K₄ 上的三角形判定）**：四个三角形对应四个三边组合。 -/
def hasTriangle (x : Fin 6 → Bool) : Bool :=
  (x 0 && x 1 && x 3) || (x 0 && x 2 && x 4) || (x 1 && x 2 && x 5) || (x 3 && x 4 && x 5)

/-- 三角形判定是单调的（CLIQUE 是单调函数）。 -/
theorem hasTriangle_mono {x y : Fin 6 → Bool} (h : ∀ i, x i = true → y i = true)
    (hx : hasTriangle x = true) : hasTriangle y = true := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h3 := h 3; have h4 := h 4; have h5 := h 5
  simp only [hasTriangle, Bool.or_eq_true, Bool.and_eq_true] at hx ⊢
  tauto

/-- **每个坐标都敏感**（逐点给出两条只差该坐标的见证图）。 -/
theorem hasTriangle_sensitive (i : Fin 6) :
    ∃ x y : Fin 6 → Bool, (∀ j, j ≠ i → x j = y j) ∧
      hasTriangle x ≠ hasTriangle y := by
  fin_cases i
  · exact ⟨fun j => decide (j ∈ ({0, 1, 3} : Finset (Fin 6))),
      fun j => decide (j ∈ ({1, 3} : Finset (Fin 6))), by decide, by decide⟩
  · exact ⟨fun j => decide (j ∈ ({0, 1, 3} : Finset (Fin 6))),
      fun j => decide (j ∈ ({0, 3} : Finset (Fin 6))), by decide, by decide⟩
  · exact ⟨fun j => decide (j ∈ ({0, 2, 4} : Finset (Fin 6))),
      fun j => decide (j ∈ ({0, 4} : Finset (Fin 6))), by decide, by decide⟩
  · exact ⟨fun j => decide (j ∈ ({0, 1, 3} : Finset (Fin 6))),
      fun j => decide (j ∈ ({0, 1} : Finset (Fin 6))), by decide, by decide⟩
  · exact ⟨fun j => decide (j ∈ ({0, 2, 4} : Finset (Fin 6))),
      fun j => decide (j ∈ ({0, 2} : Finset (Fin 6))), by decide, by decide⟩
  · exact ⟨fun j => decide (j ∈ ({1, 2, 5} : Finset (Fin 6))),
      fun j => decide (j ∈ ({1, 2} : Finset (Fin 6))), by decide, by decide⟩

/-- **主定理（线性档）**：K₄ 上算 CLIQUE₃ 的单调电路规模 ≥ 6 = C(4,2)（每条边都必须被读）。 -/
theorem clique_lower_bound (c : MCirc 6) (hc : ∀ x, c.eval x = hasTriangle x) :
    6 ≤ c.size :=
  size_lower_of_sensitive c hc hasTriangle_sensitive

/-- 三变量合取门（用二元 `and` 拼）。 -/
def and3 (i j l : Fin 6) : MCirc 6 := .and (.and (.var i) (.var j)) (.var l)

/-- 显式的 CLIQUE₃（K₄）单调电路：四个三角形先各自合取，再或起来。 -/
def triCircuit : MCirc 6 :=
  .or (.or (.or (and3 0 1 3) (and3 0 2 4)) (and3 1 2 5)) (and3 3 4 5)

theorem triCircuit_eval (x : Fin 6 → Bool) : triCircuit.eval x = hasTriangle x := by
  simp [triCircuit, and3, MCirc.eval, hasTriangle]

/-- 上界：CLIQUE₃（K₄）确实有规模 23 的单调电路（4 个 and3 各 5 门 + 3 个 or 门）。 -/
theorem triCircuit_size : triCircuit.size = 23 := by
  simp [triCircuit, and3, MCirc.size]

/-- **上界定理**：CLIQUE₃（K₄）的单调电路规模 ≤ 23。 -/
theorem clique_upper_bound : ∃ c : MCirc 6, (∀ x, c.eval x = hasTriangle x) ∧ c.size = 23 :=
  ⟨triCircuit, triCircuit_eval, triCircuit_size⟩

/-- **夹逼**：`6 ≤ size(CLIQUE₃ on K₄) ≤ 23`，线性下界是真的、且不空。 -/
theorem clique_size_sandwich :
    (∀ c : MCirc 6, (∀ x, c.eval x = hasTriangle x) → 6 ≤ c.size) ∧
      ∃ c : MCirc 6, (∀ x, c.eval x = hasTriangle x) ∧ c.size = 23 :=
  ⟨clique_lower_bound, clique_upper_bound⟩

/-! ## 非平凡实例（`#eval`，编译时打印） -/

/-- 示例 DNF：4 个项，`Fin 6` 上。 -/
def demoF : Finset (Finset (Fin 6)) :=
  {{0, 1}, {2, 3}, {4, 5}, {0, 2}}

-- n = 6 的 3-子集个数 = C(6,3) = 20
#eval (kSubset 6 3).card
-- 4 个项里取 2 个：C(4,2) = 6（近似族的规模上界）
#eval demoF.card.choose 2
-- 实际的 2-近似族规模（只数"两两不相交"的二元子族）：应为 4
#eval (approxFamily 2 demoF).card
-- 期望的分子：n=6, k=3, 4 个大小为 2 的项 → 4·C(4,1) = 16，除以 C(6,3)=20 得 4/5
#eval ((6 - 2).choose (3 - 2) * 4, (6 : ℕ).choose 3)
-- 误差的组合数之比：n=10, k=3, 项大小 2 → C(8,1)/C(10,3) = 8/120 = 1/15
#eval ((10 - 2).choose (3 - 2), (10 : ℕ).choose 3)
#eval ((8 : ℚ) / 120)
-- 显式 CLIQUE₃ 电路的门数（应为 23）
#eval triCircuit.size
-- 电路 → DNF：极小项个数（4 个三角形 → 4 个项）
#eval (dnfOf triCircuit).card
-- 电路层 k=2 近似族的规模（只数两两不相交的项对；四个三角形两两都相交 → 0）
#eval (approxFamily 2 (dnfOf triCircuit)).card
-- 电路层规模上界 C(2^4, 2) = 120（小电路 size=4 的形状）
-- CLIQUE₃ 在三角形 {0,1,3} 与去掉边 0 后：真 / 假
#eval hasTriangle (fun j => decide (j ∈ ({0, 1, 3} : Finset (Fin 6))))
#eval hasTriangle (fun j => decide (j ∈ ({1, 3} : Finset (Fin 6))))

end PvsNP.Razborov
