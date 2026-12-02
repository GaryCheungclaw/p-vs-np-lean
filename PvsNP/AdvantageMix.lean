/-
S2-L7do · 换 advantage 口径：直接用混合分布，绕开乘积形式

## 这份文件做什么

L7dl 的 `advKey = |PrKeyIn - PrFunSet|` 是**两个概率相减**，所以任何下界都得
额外假设「`C m` 内的 key 输出独立/均匀」才能写成乘积。本文件不再修 `λ`，
而是**换 advantage 的定义方式**：

* `MixPr C λ S`：一个**单一混合分布**在 `S` 上的质量 ——
  `C m` 外按权重 `λ` 均匀取，`C m` 内按权重 `1 - λ` 均匀取；
* `advMix C λ S = |PrFunSet S - MixPr C λ S|`：**abs 里只有一次减法**，
  没有任何内部乘积，`PrFunSet` 与「混合质量」的关系**直接进定义**。

## 结果（照实说）

1. `MixPr_univ`：`MixPr C λ univ = 1`（两部分都是 1，`λ + (1-λ) = 1`）——它确是分布。
2. `MixPr_C`：`MixPr C λ (C m) = 1 - λ`（混合分布落在 `C m` 里的质量恰好 `1-λ`，
   这是**定义级恒等式**，不是 key 平均给出的不等式）。
3. `mix_adv_ge`：`δ - (1 - λ) ≤ advMix C λ (C m)` —— 只用 `|a - b| ≥ a - b`，
   不假设任何独立性。
4. `mix_beats_prf`：`IsPRFMix` + `UsefulDense` + `λ > 1 - ε` ⇒ `False`。
5. **阈值没有变**（`mix_gap_iff_lambda`，与 L7dl `gap_iff_lambda` 逐字同形：
   `δ - (1-λ) > ε ⟺ λ > 1 - ε`）。换口径**没有**降低门槛：墙不是乘积形式的假账。

## 换口径的代价（关键、必须照实写）

`IsPRFMix` 的定义里**根本不用 `F`**：`advMix` 只关乎 `(C, λ)`，与函数族无关。
故 `IsPRFMix` 对任意 `F` 同真同假（`IsPRFMix_F_indep`），**它不再是「这一族是
伪随机」的陈述**，而是关于 `(C, λ)` 的陈述。它并非恒假（`λ = 1` 一侧仍可满足），
但它对 `F` 是平凡的：一旦配上一个满足 `UsefulDense` 且 `λ > 1 - ε` 的世界，
`IsPRFMix` 对**每一个** `F` 都为假。所以这个口径买到的只是「去掉乘积假设」，
代价是「PRF 变成只关于性质的话」。

零 sorry / 零 admit / 零新公理；公理只许 `propext / Classical.choice / Quot.sound`。
-/
import PvsNP.UsefulnessWeak

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP.Natural

open Classical
open PvsNP.DagModel
open PvsNP.BarrierInf (LargeAt)

/-! ## §1 混合分布：`C m` 外权重 `λ`、`C m` 内权重 `1 - λ` -/

/-- **混合分布**在集合 `S` 上的质量：`C m` 外按 `λ` 均匀、`C m` 内按 `1 - λ` 均匀。
分母做 `0` 保护（空集分支记 0），故对任意 `C, λ, S` 都有定义。 -/
noncomputable def MixPr {m : ℕ} (C : Property) (lam : ℚ) (S : Set (BoolFn m)) : ℚ :=
  lam * (if (Finset.univ.filter (fun h : BoolFn m => h ∉ C m)).card = 0 then 0
      else ((Finset.univ.filter (fun h : BoolFn m => h ∈ S ∧ h ∉ C m)).card : ℚ)
        / ((Finset.univ.filter (fun h : BoolFn m => h ∉ C m)).card : ℚ))
  + (1 - lam) * (if (Finset.univ.filter (fun h : BoolFn m => h ∈ C m)).card = 0 then 0
      else ((Finset.univ.filter (fun h : BoolFn m => h ∈ S ∧ h ∈ C m)).card : ℚ)
        / ((Finset.univ.filter (fun h : BoolFn m => h ∈ C m)).card : ℚ))

/-- **它是分布**：整块空间上的总质量 `= λ + (1 - λ) = 1`（两部分各自归一）。 -/
theorem MixPr_univ {m : ℕ} (C : Property) (lam : ℚ)
    (hin : (Finset.univ.filter (fun h : BoolFn m => h ∈ C m)).card ≠ 0)
    (hout : (Finset.univ.filter (fun h : BoolFn m => h ∉ C m)).card ≠ 0) :
    MixPr C lam (Set.univ : Set (BoolFn m)) = 1 := by
  unfold MixPr
  simp only [Set.mem_univ, true_and]
  have hco : ((Finset.univ.filter (fun h : BoolFn m => h ∉ C m)).card : ℚ) ≠ 0 := by
    exact_mod_cast hout
  have hci : ((Finset.univ.filter (fun h : BoolFn m => h ∈ C m)).card : ℚ) ≠ 0 := by
    exact_mod_cast hin
  have e1 : (if (Finset.univ.filter (fun h : BoolFn m => h ∉ C m)).card = 0 then (0 : ℚ)
      else ((Finset.univ.filter (fun h : BoolFn m => h ∉ C m)).card : ℚ)
        / ((Finset.univ.filter (fun h : BoolFn m => h ∉ C m)).card : ℚ)) = 1 := by
    simp [hout]
  have e2 : (if (Finset.univ.filter (fun h : BoolFn m => h ∈ C m)).card = 0 then (0 : ℚ)
      else ((Finset.univ.filter (fun h : BoolFn m => h ∈ C m)).card : ℚ)
        / ((Finset.univ.filter (fun h : BoolFn m => h ∈ C m)).card : ℚ)) = 1 := by
    simp [hin]
  rw [e1, e2]
  ring

/-- **关键恒等式**：混合分布落在 `C m` 里的质量**恰好**是 `1 - λ`。
（`C m` 外那半项被 `h ∈ C m ∧ h ∉ C m` 抹成 0；`C m` 内那半项 `card / card = 1`。） -/
theorem MixPr_C {m : ℕ} (C : Property) (lam : ℚ)
    (hne : (Finset.univ.filter (fun h : BoolFn m => h ∈ C m)).card ≠ 0) :
    MixPr C lam (C m) = 1 - lam := by
  unfold MixPr
  have h1 : (Finset.univ.filter (fun h : BoolFn m => h ∈ C m ∧ h ∉ C m)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro h - ⟨ha, hb⟩
    exact hb ha
  have h2 : (Finset.univ.filter (fun h : BoolFn m => h ∈ C m ∧ h ∈ C m))
      = Finset.univ.filter (fun h : BoolFn m => h ∈ C m) := by
    apply Finset.filter_congr; intro h _; simp
  rw [h1, h2, Finset.card_empty, Nat.cast_zero]
  have hc : ((Finset.univ.filter (fun h : BoolFn m => h ∈ C m)).card : ℚ) ≠ 0 := by
    exact_mod_cast hne
  have e1 : (if (Finset.univ.filter (fun h : BoolFn m => h ∉ C m)).card = 0 then (0 : ℚ)
      else (0 : ℚ) / ((Finset.univ.filter (fun h : BoolFn m => h ∉ C m)).card : ℚ)) = 0 := by
    by_cases ho : (Finset.univ.filter (fun h : BoolFn m => h ∉ C m)).card = 0 <;> simp [ho]
  have e2 : (if (Finset.univ.filter (fun h : BoolFn m => h ∈ C m)).card = 0 then (0 : ℚ)
      else ((Finset.univ.filter (fun h : BoolFn m => h ∈ C m)).card : ℚ)
        / ((Finset.univ.filter (fun h : BoolFn m => h ∈ C m)).card : ℚ)) = 1 := by
    simp [hne]
  rw [e1, e2, mul_zero, zero_add, mul_one]

/-- `LargeAt` ⇒ `C m` 非空（`2^(2^m) ≤ |C m| · 2^(c·m)` 不能有 `|C m| = 0`）。 -/
theorem card_pos_of_largeAt {C : Property} {c m : ℕ} (hL : LargeAt C c m) :
    0 < (Finset.univ.filter (fun h : BoolFn m => h ∈ C m)).card := by
  unfold LargeAt at hL
  by_contra h
  have h0 : (Finset.univ.filter (fun h : BoolFn m => h ∈ C m)).card = 0 :=
    Nat.eq_zero_of_not_pos h
  rw [h0, Nat.zero_mul] at hL
  have hp : (0 : ℕ) < 2 ^ (2 ^ m) := by positivity
  omega

/-! ## §2 `advMix`：单一减法 -/

/-- **混合口径的 advantage**：`|PrFunSet S - MixPr C λ S|`。
abs 里**只有一次减法**，没有乘积、没有独立性假设。 -/
noncomputable def advMix {m : ℕ} (C : Property) (lam : ℚ) (S : Set (BoolFn m)) : ℚ :=
  |PrFunSet S - MixPr C lam S|

/-- **显式下界**：`UsefulDense` 给 `PrFunSet ≥ δ`，`MixPr C λ (C m) = 1 - λ`，
而 `|a - b| ≥ a - b`，所以 `advMix ≥ δ - (1 - λ)`。全程无乘积假设。 -/
theorem mix_adv_ge {C : Property} {c m : ℕ} {lam : ℚ} (hd : UsefulDense C c m)
    (hne : (Finset.univ.filter (fun h : BoolFn m => h ∈ C m)).card ≠ 0) :
    usefulnessDelta c m - (1 - lam) ≤ advMix C lam (C m) := by
  have hdens : usefulnessDelta c m ≤ PrFunSet (C m) := usefulDense_density hd
  have hmix : MixPr C lam (C m) = 1 - lam := MixPr_C C lam hne
  unfold advMix
  rw [hmix]
  have key : PrFunSet (C m) - (1 - lam) ≤ |PrFunSet (C m) - (1 - lam)| := le_abs_self _
  linarith

/-! ## §3 `IsPRFMix`：混合口径下的 PRF（注意：定义里 `F` 不被用到） -/

/-- **混合口径 PRF**：每个小测试 `S` 在「均匀函数」与「混合分布」上的偏差 `≤ ε`。
⚠️ 定义体里 `F` **完全不被使用** —— 这不是笔误，见 `IsPRFMix_F_indep`。 -/
noncomputable def IsPRFMix (F : (n : ℕ) → (Fin n → Bool) → BoolFn n) (C : Property)
    (c n₀ : ℕ) (lam : ℚ) : Prop :=
  ∀ n ≥ n₀, ∀ S : Set (BoolFn n), TestSmallDag S (2 ^ (c * n)) → advMix C lam S ≤ prfEps c n

/-- **换口径的代价（核心诚实点）**：`IsPRFMix` 对任意两个函数族 `F, G` 同真同假。
它已不是「这一族是伪随机」，而是关于 `(C, λ)` 的陈述。 -/
theorem IsPRFMix_F_indep (F G : (n : ℕ) → (Fin n → Bool) → BoolFn n)
    (C : Property) (c n₀ : ℕ) (lam : ℚ) :
    IsPRFMix F C c n₀ lam ↔ IsPRFMix G C c n₀ lam :=
  Iff.rfl

/-- **合流（唯一验收）**：`IsPRFMix` + `UsefulDense` + `λ > 1 - ε` ⇒ `False`。
证明只用 `mix_adv_ge` 与 `mix_gap_iff_lambda`，不碰 `F`。 -/
theorem mix_beats_prf {F : (n : ℕ) → (Fin n → Bool) → BoolFn n}
    {C : Property} {c n₀ : ℕ} {lam : ℚ} (hPRF : IsPRFMix F C c n₀ lam) {m : ℕ}
    (hm : n₀ ≤ m) (hsmall : TestSmallDag (C m) (2 ^ (c * m)))
    (hd : UsefulDense C c m) (hlam : 1 - prfEps c m < lam) : False := by
  have hne : (Finset.univ.filter (fun h : BoolFn m => h ∈ C m)).card ≠ 0 :=
    ne_of_gt (card_pos_of_largeAt hd.mass)
  have hlb := mix_adv_ge (c := c) (lam := lam) hd hne
  have hub := hPRF m hm (C m) hsmall
  have hgap : prfEps c m < usefulnessDelta c m - (1 - lam) := by
    rw [usefulnessDelta_eq_two_prfEps]; linarith
  linarith

/-! ## §4 阈值：与 L7dl 逐字同形（换口径不降门槛） -/

/-- **精确阈值**：`δ - (1 - λ) > ε ⟺ λ > 1 - ε`。
与 `UsefulnessWeak.gap_iff_lambda` 形状**逐字相同** —— 换 advantage 口径没有降低门槛。 -/
theorem mix_gap_iff_lambda {c m : ℕ} {lam : ℚ} :
    prfEps c m < usefulnessDelta c m - (1 - lam) ↔ 1 - prfEps c m < lam := by
  rw [usefulnessDelta_eq_two_prfEps]
  constructor <;> intro h <;> linarith

/-- 负结果：只要 `ε ≤ 1 - λ`（含所有固定 `λ < 1`、`ε` 小的时候），阈值必假。 -/
theorem mix_no_gap_of_small_lam {c m : ℕ} {lam : ℚ} (h : prfEps c m ≤ 1 - lam) :
    ¬ (prfEps c m < usefulnessDelta c m - (1 - lam)) := by
  rw [usefulnessDelta_eq_two_prfEps]
  intro hc
  linarith

/-- `λ = 1/2` 在 `ε ≤ 1/4` 时仍不够（与 L7dl `half_lambda_not_enough` 同结论）。 -/
theorem mix_half_not_enough {c m : ℕ} (hq : prfEps c m ≤ 1 / 4) :
    ¬ (prfEps c m < usefulnessDelta c m - (1 - 1 / 2)) :=
  mix_no_gap_of_small_lam (by linarith)

/-- 具体数：`c = 1, m = 1` 时阈值仍是 `λ > 3/4`（不是 `λ > 1/2`）。 -/
theorem mix_concrete_c1_m1 :
    prfEps 1 1 = 1 / 4 ∧ usefulnessDelta 1 1 = 1 / 2 ∧ (1 : ℚ) - prfEps 1 1 = 3 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold prfEps; norm_num
  · unfold usefulnessDelta; norm_num
  · have hε : prfEps 1 1 = 1 / 4 := by unfold prfEps; norm_num
    rw [hε]; norm_num

/-! ## 公理审计 -/

#print axioms PvsNP.Natural.MixPr_univ
#print axioms PvsNP.Natural.MixPr_C
#print axioms PvsNP.Natural.card_pos_of_largeAt
#print axioms PvsNP.Natural.mix_adv_ge
#print axioms PvsNP.Natural.IsPRFMix_F_indep
#print axioms PvsNP.Natural.mix_beats_prf
#print axioms PvsNP.Natural.mix_gap_iff_lambda
#print axioms PvsNP.Natural.mix_no_gap_of_small_lam
#print axioms PvsNP.Natural.mix_half_not_enough
#print axioms PvsNP.Natural.mix_concrete_c1_m1

end PvsNP.Natural
