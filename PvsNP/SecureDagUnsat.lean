/-
S2-N130 · F1 的机检：`SecureAgainstSmallDag` 在 `c ≥ 1` 时不可满足

## 这份文件在回答什么（读之前先看这 10 行）

`SecureAgainstSmallDag C c n₀`（`NaturalSecureDag.lean:44`）说：**所有** DAG 规模
`≤ 2^(c·m)` 的测试 `S`，对所有 `h ∉ C m`，都有 `advPoint S h ≤ (1/2)·2^(-c·m)`。

远端 R2 提出 F1：`c ≥ 1` 时这条假设**不可满足**，于是所有以它为前提的「屏障头条」都是空定理。
本文件把它机检化。结论（与卡上的形状有一处**关键**出入）：

1. ✅ 「单点求值」测试 `S = {f | f a = true}` 的 DAG 规模是 1（`hasDag_var`），密度恰 `1/2`
   （用「在 `a` 处翻转取值」的对合证，不用数真值表），
   而 `advPoint S h = |1/2 - PrPoint h S| = 1/2` **对任意 `h` 都成立**。
2. ✅ 于是 `c ≥ 1`、`m ≥ 1` 时 `1/2 ≤ (1/2)·2^(-c·m)` 是假（右边 `≤ 1/4`），
   故 `¬ SecureAgainstSmallDag C c n₀` ——**但必须有见证 `h ∉ C m` 在某个 `m ≥ n₀`、`m ≥ 1` 层上**。
3. ⚠️ 卡上那条**无条件**的 `∀ C, ¬ SecureAgainstSmallDag C c n₀` **是假的**：
   `C := fun _ => univ` 时 `h ∉ C m` 无解，假设真空成立（`secureAgainstSmallDag_univ`）。
   正确的形状是「**用上 usefulness 之后才空**」：
   `SecureAgainstSmallDag C c n₀`（`c ≥ 1`）逼出 `∀ m ≥ n₀, 1 ≤ m → C m = univ`
   （`secureAgainstSmallDag_all_univ`）。
4. ✅ 更强的**一条总结**（`large_secure_witness_false`，不带任何附加条件）：同一层上
   `largeness + 见证 h ∉ C m + 安全假设` 就是矛盾。`c ≥ 1` 且 `m ≥ 1` 走单点测试；
   `m = 0` 或 `c = 0` 时 `c·m = 0`，largeness 自己就逼 `C m = univ`（`eq_univ_of_large_at_zero`），
   见证消失。屏障头条全都另外假设了见证（usefulness），所以它们一律假设集矛盾、结论真空真。

零 sorry / 零 admit / 零新公理；公理只许 `propext / Classical.choice / Quot.sound`。
-/
import PvsNP.NaturalSecureDag

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

namespace PvsNP.Natural

open Classical
open PvsNP.DagModel

/-! ## §1 单点求值测试：`S = {f | f a = true}`

`BoolFn m = (Fin m → Bool) → Bool`，所以「投影」不能按坐标 `i : Fin m` 写，
要按**点** `a : Fin m → Bool` 写：`f a = true`。它在真值表向量上就是第
`⟨Nat.ofBits a, _⟩` 位，正是 `hasDag_var` 的投影（`m = 0` 也有唯一的 `a`，不必排除）。 -/

/-- `a` 处的单点求值测试。 -/
def projSet {m : ℕ} (a : Fin m → Bool) : Set (BoolFn m) :=
  {f | f a = true}

/-- 在 `a` 处翻转函数值（`f a ↦ !(f a)`，其余不动）。 -/
def flipAt {m : ℕ} (a : Fin m → Bool) (f : BoolFn m) : BoolFn m :=
  fun x => if x = a then !(f x) else f x

theorem flipAt_flipAt {m : ℕ} (a : Fin m → Bool) (f : BoolFn m) :
    flipAt a (flipAt a f) = f := by
  funext x
  by_cases hx : x = a
  · simp [flipAt, hx]
  · simp [flipAt, hx]

/-- 翻转把 `projSet a` 与它的补集对换。 -/
theorem flipAt_mem_iff {m : ℕ} (a : Fin m → Bool) (f : BoolFn m) :
    flipAt a f ∈ projSet a ↔ f ∉ projSet a := by
  show (if a = a then !(f a) else f a) = true ↔ ¬ (f a = true)
  rw [ite_eq_left rfl]
  cases f a <;> simp

/-- `decide (b = true) = b`，实例作为**显式参数**（库里的 `decide` 用的是 `propDecidable`，
所以实例不能交给类型类搜索）。 -/
theorem decide_eq_self_of (b : Bool) (inst : Decidable (b = true)) :
    @decide (b = true) inst = b := by
  cases inst with
  | isTrue h => cases b <;> simp_all
  | isFalse h => cases b <;> simp_all

/-- 对偶形式：翻转后**不**在 `projSet a` 里 ⟺ 原来在（`card_bij` 直接用）。 -/
theorem flipAt_not_mem_iff {m : ℕ} (a : Fin m → Bool) (f : BoolFn m) :
    flipAt a f ∉ projSet a ↔ f ∈ projSet a := by
  rw [← flipAt_mem_iff a (flipAt a f), flipAt_flipAt]

/-- `projSet a` 与补集等基数（`flipAt` 给出显式双射，**不用数真值表**）。 -/
theorem card_filter_projSet_eq {m : ℕ} (a : Fin m → Bool) :
    (Finset.univ.filter (· ∈ projSet a)).card
      = (Finset.univ.filter (· ∉ projSet a)).card := by
  classical
  refine Finset.card_bij (fun f _ => flipAt a f) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (flipAt_not_mem_iff a f).2 hf
  · intro f₁ _ f₂ _ h
    have h1 : flipAt a (flipAt a f₁) = flipAt a (flipAt a f₂) := by rw [h]
    rwa [flipAt_flipAt, flipAt_flipAt] at h1
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    refine ⟨flipAt a g, ?_, flipAt_flipAt a g⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (flipAt_mem_iff a g).2 hg

/-- 于是 `projSet a` 恰好含一半函数：`2·|S| = 2^(2^m)`。 -/
theorem two_mul_card_projSet {m : ℕ} (a : Fin m → Bool) :
    2 * (Finset.univ.filter (· ∈ projSet a)).card = 2 ^ (2 ^ m) := by
  classical
  have hsplit : (Finset.univ.filter (· ∈ projSet a)).card
      + (Finset.univ.filter (· ∉ projSet a)).card = Fintype.card (BoolFn m) := by
    rw [← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not (· ∈ projSet a)
  have hc : Fintype.card (BoolFn m) = 2 ^ (2 ^ m) := by
    simp [BoolFn, Fintype.card_fin]
  have hsum : (Finset.univ.filter (· ∈ projSet a)).card * 2 = 2 ^ (2 ^ m) := by
    have h := hsplit
    rw [card_filter_projSet_eq a, hc] at h
    omega
  omega

/-- **密度恰好 `1/2`。** -/
theorem PrFunSet_projSet {m : ℕ} (a : Fin m → Bool) : PrFunSet (projSet a) = 1 / 2 := by
  unfold PrFunSet
  have h := two_mul_card_projSet a
  have hcast : (2 : ℚ) * ((Finset.univ.filter (· ∈ projSet a)).card : ℚ)
      = (2 : ℚ) ^ (2 ^ m) := by
    have h2 : ((2 * (Finset.univ.filter (· ∈ projSet a)).card : ℕ) : ℚ)
        = ((2 ^ (2 ^ m) : ℕ) : ℚ) := by rw [h]
    push_cast at h2 ⊢
    linarith
  have hN : ((2 : ℚ) ^ (2 ^ m)) ≠ 0 := by positivity
  rw [div_eq_iff hN]
  linarith

/-- **单点求值测试的优势恰为 `1/2`，与 `h` 无关**（`PrPoint` 只取 0 或 1）。 -/
theorem advPoint_projSet {m : ℕ} (a : Fin m → Bool) (h : BoolFn m) :
    advPoint (projSet a) h = 1 / 2 := by
  unfold advPoint
  rw [PrFunSet_projSet]
  unfold PrPoint
  by_cases hh : h ∈ projSet a
  · rw [ite_eq_left hh]
    norm_num
  · rw [ite_eq_right hh]
    norm_num

/-! ## §2 这个测试是规模 1 的 DAG -/

/-- **`TestSmallDag (projSet a) s` 对一切 `s ≥ 1` 成立**：规模 1 的变量 DAG，
输出的正是真值表向量第 `⟨Nat.ofBits a, _⟩` 位。 -/
theorem testSmallDag_projSet {m : ℕ} (a : Fin m → Bool) {s : ℕ} (hs : 1 ≤ s) :
    TestSmallDag (projSet a) s := by
  unfold TestSmallDag
  refine ⟨Dag.var (⟨Nat.ofBits (fun i => a i),
    Nat.ofBits_lt_two_pow (fun i => a i)⟩ : Fin (2 ^ m)).val, ?_, ?_⟩
  · rw [Dag.size_var]
    exact hs
  · intro v
    rw [Dag.evalFin, eval_var_extend]
    congr 1
    change v ⟨Nat.ofBits (fun i => a i), Nat.ofBits_lt_two_pow (fun i => a i)⟩
        = decide (decode v ∈ projSet a)
    have key : (decode v ∈ projSet a)
        ↔ v ⟨Nat.ofBits (fun i => a i), Nat.ofBits_lt_two_pow (fun i => a i)⟩ = true := by
      simp [projSet, decode, Set.mem_ofPred_eq]
    rw [key]
    exact (@decide_eq_self_of _ (propDecidable _)).symm

/-! ## §3 核心：`c ≥ 1` + 一个见证 ⇒ 安全假设不成立

注意量词：`SecureAgainstSmallDag` 只对 `h ∉ C m` 承诺，所以**必须有见证**；
没有见证（`C m = univ`）时它是真空成立的，见 §4。 -/

/-- `c ≥ 1`、`m ≥ 1`、且第 `m` 层有函数落在 `C` 外 ⇒ 安全假设失败。 -/
theorem not_secureAgainstSmallDag_of_witness {C : Property} {c n₀ : ℕ} (hc : 0 < c)
    {m : ℕ} (hm : n₀ ≤ m) (hm1 : 1 ≤ m) {h : BoolFn m} (hout : h ∉ C m) :
    ¬ SecureAgainstSmallDag C c n₀ := by
  intro hsec
  -- 取任一点（`fun _ => false` 就行；`m = 0` 时它是唯一的点）。
  have hsmall : TestSmallDag (projSet (fun _ => false)) (2 ^ (c * m)) :=
    testSmallDag_projSet (m := m) (fun _ => false) Nat.one_le_two_pow
  have hbound := hsec m hm (projSet (fun _ => false)) hsmall h hout
  rw [advPoint_projSet] at hbound
  -- `c·m ≥ 1 ⇒ 2^(c·m) ≥ 2 ⇒ (1/2)·2^(-c·m) ≤ 1/4 < 1/2`。
  have hcm : c * m ≠ 0 := by positivity
  have h2nat : 2 ≤ 2 ^ (c * m) := Nat.succ_le_of_lt (Nat.one_lt_two_pow hcm)
  have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ (c * m) := by exact_mod_cast h2nat
  have hinv : (1 : ℚ) / 2 ^ (c * m) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) h2
  have hquarter : (1 : ℚ) / 2 * (1 / 2 ^ (c * m)) ≤ 1 / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℚ) ≤ 1 / 2)
    linarith
  linarith

/-- 卡上的目标形状，加一条「见证必须在某个 `m ≥ 1` 层」（这条不可省，见 §4）。 -/
theorem not_secureAgainstSmallDag_of_pos {C : Property} {c n₀ : ℕ} (hc : 0 < c)
    (hwit : ∃ m, n₀ ≤ m ∧ 1 ≤ m ∧ ∃ h : BoolFn m, h ∉ C m) :
    ¬ SecureAgainstSmallDag C c n₀ := by
  obtain ⟨m, hm, hm1, h, hout⟩ := hwit
  exact not_secureAgainstSmallDag_of_witness hc hm hm1 hout

/-! ## §4 无条件版本是**假的**：`C = univ` 的反例 -/

/-- `C := fun _ => univ` 时，安全假设真空成立（`h ∉ univ` 无解）。 -/
theorem secureAgainstSmallDag_univ {c n₀ : ℕ} :
    SecureAgainstSmallDag (fun n => (Set.univ : Set (BoolFn n))) c n₀ := by
  intro m hm S hS h hout
  exact absurd (by simp : h ∈ (fun n => (Set.univ : Set (BoolFn n))) m) hout

/-- 因此卡上「对**一切** `C` 都有 `¬ SecureAgainstSmallDag C c n₀`」是假的。 -/
theorem f1_unconditional_false :
    ¬ (∀ (C : Property) (c n₀ : ℕ), 0 < c → ¬ SecureAgainstSmallDag C c n₀) := by
  intro hbad
  exact hbad (fun n => Set.univ) 1 0 one_pos secureAgainstSmallDag_univ

/-! ## §5 正确形状：`c ≥ 1` 的安全假设逼出「`C m` 全是全集」 -/

/-- 正确形状：`c ≥ 1` 的安全假设逼出「`C m` 全是全集」。 -/
theorem secureAgainstSmallDag_all_univ {C : Property} {c n₀ : ℕ} (hc : 0 < c)
    (hsec : SecureAgainstSmallDag C c n₀) :
    ∀ m ≥ n₀, 1 ≤ m → C m = Set.univ := by
  intro m hm hm1
  by_contra hne
  have hsub : ¬ (Set.univ ⊆ C m) :=
    fun hs => hne (Set.eq_univ_iff_forall.2 fun x => hs (Set.mem_univ x))
  obtain ⟨h, -, hout⟩ := Set.not_subset.1 hsub
  exact not_secureAgainstSmallDag_of_witness hc hm hm1 hout hsec

/-- **直接后果（影响面用）**：`c ≥ 1` 的安全假设 + 一个从第 `N` 层起就永远落在 `C` 外的
函数族 ⇒ 矛盾。屏障头条的「usefulness ⇒ `F n ∉ C n` 最终成立」正好是这个形状。 -/
theorem false_of_secure_and_eventually_out {C : Property} {c n₀ : ℕ} (hc : 0 < c)
    (hsec : SecureAgainstSmallDag C c n₀) {F : BoolSeq} {N : ℕ}
    (hout : ∀ n ≥ N, F n ∉ C n) : False :=
  not_secureAgainstSmallDag_of_witness (m := max N (max n₀ 1)) hc
    (le_trans (le_max_left n₀ 1) (le_max_right N (max n₀ 1)))
    (le_trans (le_max_right n₀ 1) (le_max_right N (max n₀ 1)))
    (hout _ (le_max_left N (max n₀ 1))) hsec

/-! ## §6 `c = 0` 一侧：单点测试恰好打平，但 largeness 自己就把 `C m` 逼成全集

`c = 0` 时 `2^(0·m) = 1`，界是 `1/2`，单点测试恰好打平（不构成反例）。
但屏障头条不只假设安全，还假设 **largeness 与见证在同一层**：`c = 0` 的 largeness
是 `2^(2^m) ≤ |C m| · 1`，而 `|C m| ≤ 2^(2^m)`，所以 `C m = univ`——见证直接没了。
于是所有屏障定理（`c ≥ 1` 走 §3，`c = 0` 走这一节）的假设集都是矛盾的。 -/

/-- **`c = 0` 时的 largeness ⇒ `C m = univ`**（`2^(2^m) ≤ |C m|` 且 `|C m| ≤ 2^(2^m)`）。 -/
theorem eq_univ_of_large_at_zero {C : Property} {m : ℕ}
    (hL : 2 ^ (2 ^ m) ≤ (Finset.univ.filter (· ∈ C m)).card * 2 ^ (0 * m)) :
    C m = Set.univ := by
  classical
  have h1 : (Finset.univ.filter (· ∈ C m)).card * 2 ^ (0 * m)
      = (Finset.univ.filter (· ∈ C m)).card := by simp
  rw [h1] at hL
  have hc : Fintype.card (BoolFn m) = 2 ^ (2 ^ m) := by
    simp [BoolFn, Fintype.card_fin]
  have hcard : (Finset.univ.filter (· ∈ C m)).card ≤ 2 ^ (2 ^ m) := by
    have h := Finset.card_filter_le (s := (Finset.univ : Finset (BoolFn m)))
      (p := (· ∈ C m))
    rw [Finset.card_univ, hc] at h
    exact h
  have hEq : (Finset.univ.filter (· ∈ C m)).card = Fintype.card (BoolFn m) := by
    rw [hc]
    omega
  have huniv : (Finset.univ.filter (· ∈ C m)) = Finset.univ :=
    Finset.eq_univ_of_card _ hEq
  refine Set.eq_univ_iff_forall.2 fun f => ?_
  have hmem : f ∈ Finset.univ.filter (· ∈ C m) := by rw [huniv]; exact Finset.mem_univ f
  simpa using hmem

/-- **影响面核心（无任何附加条件，也不依赖 `hsize`）**：同一层上「largeness + 见证 + 安全假设」
就是矛盾。三条路覆盖所有情形：`m = 0` 或 `c = 0` 时 `c·m = 0`，largeness 自己就把 `C m`
逼成全集（见证消失）；`c ≥ 1` 且 `m ≥ 1` 时用 §3（单点测试打败安全）。 -/
theorem large_secure_witness_false {C : Property} {c n₀ m : ℕ} (hm : n₀ ≤ m)
    (hL : 2 ^ (2 ^ m) ≤ (Finset.univ.filter (· ∈ C m)).card * 2 ^ (c * m))
    (hsec : SecureAgainstSmallDag C c n₀) {h : BoolFn m} (hout : h ∉ C m) : False := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have huniv : C 0 = Set.univ :=
      eq_univ_of_large_at_zero (C := C) (m := 0) (by simpa using hL)
    rw [huniv] at hout
    exact hout (Set.mem_univ h)
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · have huniv : C m = Set.univ :=
        eq_univ_of_large_at_zero (C := C) (m := m) (by simpa using hL)
      rw [huniv] at hout
      exact hout (Set.mem_univ h)
    · exact not_secureAgainstSmallDag_of_witness hc hm hm0 hout hsec

/-- `c = 0` 时单点测试恰好命中界，不产生矛盾（记录用，不参与主定理）。 -/
theorem projSet_tight_at_zero {C : Property} {n₀ : ℕ} {m : ℕ} {h : BoolFn m}
    (a : Fin m → Bool) : advPoint (projSet a) h = (1 / 2) * (1 / 2 ^ (0 * m : ℕ)) := by
  rw [advPoint_projSet]
  norm_num

/-! ## 公理审计 -/

#print axioms PvsNP.Natural.advPoint_projSet
#print axioms PvsNP.Natural.testSmallDag_projSet
#print axioms PvsNP.Natural.not_secureAgainstSmallDag_of_witness
#print axioms PvsNP.Natural.not_secureAgainstSmallDag_of_pos
#print axioms PvsNP.Natural.secureAgainstSmallDag_univ
#print axioms PvsNP.Natural.f1_unconditional_false
#print axioms PvsNP.Natural.secureAgainstSmallDag_all_univ
#print axioms PvsNP.Natural.eq_univ_of_large_at_zero
#print axioms PvsNP.Natural.large_secure_witness_false
#print axioms PvsNP.Natural.false_of_secure_and_eventually_out

end PvsNP.Natural
