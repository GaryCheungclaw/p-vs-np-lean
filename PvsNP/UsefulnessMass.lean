/-
S2-L7di · 把 usefulness 从「一个点」升级成「一段质量」：RR 链条的合流点

## 这份文件补什么

`PRFLayer.lean` 的 `natural_gives_distinguisher` 只给出**一个点** `h ∉ C m` 被分开，
而 `IsPRF` 只约束 **key 平均**（`PrKeyIn`）；`two_prfEps_lt_one` 说明 `2ε < 1`，
所以「单个 key 逃出」与 `IsPRF` 相容。那条缝就是 RR 没合上的地方。

本文件做三件事：

1. `UsefulDense C c m`：usefulness 的**质量版** —— 被分开的集合 `C m` 占均匀测度
   `≥ δ := 2^(-c·m)`，**并且**仍有一个见证 `h ∉ C m`。这是 `LargeAt` + `witness`。
2. `usefulDense_from_large`：`LargeAt`（第一次真正被消费）给出质量那一半。
   `large_alone_not_useful`：**largeness 单独不够** —— `C ≡ univ` 每层都大，
   却没有任何见证。这就是 B.3 的答案：`large` 只买「质量」，不买「点」；
   两个字段缺一不可，不是定义冗余。
3. `usefulDense_beats_prf`：`UsefulDense` + 「PRF 的每个 key 输出都在 `C m` 外」
   ⇒ `False`。**这是 RR 的合流点**：质量 `δ = 2ε > ε` 撑得起区分优势，
   而单点版（`UsefulAt`）撑不起 —— 见 `PRFLayer.single_escape_compatible`。

## δ 与 ε 的关系（显式，不藏）

`ε = (1/2)·2^(-c·m)`，`δ = 2^(-c·m) = 2ε`，故 `ε < δ`（`usefulnessDelta_gt_prfEps`）。
质量只要 `≥ δ` 就已经压过 PRF 允许的优势上限；若只给「一个点」，
`PrKeyIn` 的 key 平均里那一点质量可以是 `2^(-m)` 级别，压不过 `ε` 之外的余量。

零 sorry / 零 admit / 零新公理；公理只许 `propext / Classical.choice / Quot.sound`。
-/
import PvsNP.PRFLayer

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP.Natural

open Classical
open PvsNP.DagModel
open PvsNP.BarrierInf (LargeAt)

/-! ## §1 δ：质量下界就是 `2^(-c·m)`，恰为 `2ε` -/

/-- 质量阈值：`δ = 2^(-c·m)`。 -/
noncomputable def usefulnessDelta (c m : ℕ) : ℚ := 1 / 2 ^ (c * m)

/-- **`ε < δ`**：`δ = 2ε` 且 `ε > 0`。这就是「点」与「质量」的分水岭。 -/
theorem usefulnessDelta_gt_prfEps (c m : ℕ) : prfEps c m < usefulnessDelta c m := by
  unfold prfEps usefulnessDelta
  have hp : (0 : ℚ) < 1 / 2 ^ (c * m) := by positivity
  linarith

/-- 数值版：`δ = 2ε`（显式等式，卡上要求「δ 与 ε 的关系不许藏」）。 -/
theorem usefulnessDelta_eq_two_prfEps (c m : ℕ) :
    usefulnessDelta c m = 2 * prfEps c m := by
  unfold usefulnessDelta prfEps; ring

/-! ## §2 `UsefulDense`：质量 + 见证，两半分开记

`LargeAt` 的形状是 `2^(2^m) ≤ |C m| · 2^(c·m)`，等价于 `PrFunSet (C m) ≥ δ`。
把它和「有一个函数被排除」打包，就是 usefulness 的质量版。 -/

/-- **`UsefulDense`**：`C` 在 `m` 层「够大」（质量 `≥ δ`）**且** 排除至少一个函数。
两个字段都必需：`large` 给质量，`witness` 给点（见 §3 反例）。 -/
structure UsefulDense (C : Property) (c m : ℕ) : Prop where
  /-- 质量：`C m` 占均匀测度 `≥ δ = 2^(-c·m)`。 -/
  mass : LargeAt C c m
  /-- 见证：至少一个函数被排除（usefulness 的「点」）。 -/
  witness : ∃ h : BoolFn m, h ∉ C m

/-- **largeness 第一次被消费**：`LargeAt` + 见证 ⇒ `UsefulDense`。 -/
theorem usefulDense_from_large {C : Property} {c m : ℕ}
    (hL : LargeAt C c m) (hw : ∃ h : BoolFn m, h ∉ C m) : UsefulDense C c m :=
  ⟨hL, hw⟩

/-- **质量的条件密度**：`LargeAt` ⇒ `PrFunSet (C m) ≥ δ`。
这是 §4 与 `advKey` 接头的桥（`PrFunSet` 的分母 `2^(2^m)` 与 `LargeAt` 的左边逐字一致）。 -/
theorem PrFunSet_ge_delta_of_largeAt {C : Property} {c m : ℕ} (hL : LargeAt C c m) :
    usefulnessDelta c m ≤ PrFunSet (C m) := by
  unfold usefulnessDelta PrFunSet LargeAt at *
  have h1 : (2 : ℚ) ^ (2 ^ m)
      ≤ ((Finset.univ.filter (· ∈ C m)).card : ℚ) * (2 : ℚ) ^ (c * m) := by
    exact_mod_cast hL
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  simpa using h1

/-- 质量版直接给出密度：`UsefulDense` ⇒ `PrFunSet ≥ δ`。 -/
theorem usefulDense_density {C : Property} {c m : ℕ} (h : UsefulDense C c m) :
    usefulnessDelta c m ≤ PrFunSet (C m) :=
  PrFunSet_ge_delta_of_largeAt h.mass

/-! ## §3 B.3 的答案：`large` 单独不够（反例，不是「尚未消费」）

`C ≡ univ` 在**每一层**都满足 `LargeAt`（`|C m| = 2^(2^m)`，右边乘 `2^(c·m) ≥ 1`），
但 `∃ h, h ∉ univ` 是假的。所以：
* `large` 字段能被消费 —— 它恰好买「质量 `≥ δ`」；
* 但它**买不到见证**，`witness` 必须是独立字段。 -/

/-- `C ≡ univ` 每层都 large。 -/
theorem largeAt_univ (c m : ℕ) : LargeAt (fun _ => Set.univ) c m := by
  unfold LargeAt
  have hfilter : (Finset.univ.filter
      (fun x : BoolFn m => x ∈ (fun _ => Set.univ : ℕ → Set (BoolFn m)) m)) = Finset.univ := by
    ext x; simp
  have h2 : 2 ^ (2 ^ m) ≤ (Finset.univ : Finset (BoolFn m)).card * 2 ^ (c * m) := by
    have hcard : Fintype.card (BoolFn m) = 2 ^ (2 ^ m) := by simp [BoolFn]
    rw [← hcard, ← Finset.card_univ]
    exact Nat.le_mul_of_pos_right (n := Fintype.card (BoolFn m)) (m := 2 ^ (c * m))
      (by positivity)
  simpa only [hfilter] using h2

/-- **反例（B.3 的答案）**：存在一个每层都 large 的性质，却没有任何见证。
故 `UsefulDense` 的两个字段互不蕴含；`large` 只提供质量那一半。 -/
theorem large_alone_not_useful :
    ∃ (C : Property) (c m : ℕ), LargeAt C c m ∧ ¬ ∃ h : BoolFn m, h ∉ C m :=
  ⟨fun _ => Set.univ, 1, 0, largeAt_univ 1 0, by simp⟩

/-- 对照：`LargeAt` 与 `UsefulDense` 的差别只在 `witness`，质量逐字相同。 -/
theorem usefulDense_mass_iff_largeAt {C : Property} {c m : ℕ} (hw : ∃ h : BoolFn m, h ∉ C m) :
    UsefulDense C c m ↔ LargeAt C c m :=
  ⟨fun h => h.mass, fun h => usefulDense_from_large h hw⟩

/-! ## §4 合流：`UsefulDense` + PRF 全体输出在外 ⇒ `False`

RR 的正确假设不是「有一个点逃出」，而是「PRF 的每个 key 输出都逃出」（前者太弱，
`PRFLayer.single_escape_compatible` 已说明它与 `IsPRF` 相容）。
质量给 `PrFunSet ≥ δ = 2ε > ε`；全体逃出给 `PrKeyIn = 0`；
于是 `advKey = PrFunSet ≥ δ > ε`，与 `IsPRF` 的 `advKey ≤ ε` 矛盾。 -/

theorem usefulDense_beats_prf {F : (n : ℕ) → (Fin n → Bool) → BoolFn n}
    {C : Property} {c n₀ : ℕ} (hPRF : IsPRF F c n₀) {m : ℕ} (hm : n₀ ≤ m)
    (hsmall : TestSmallDag (C m) (2 ^ (c * m)))
    (hd : UsefulDense C c m)
    (hout : ∀ k : Fin m → Bool, F m k ∉ C m) : False := by
  have hdelta := usefulDense_density hd
  have hK : PrKeyIn (F m) (C m) = 0 := by
    unfold PrKeyIn
    have hempty : (Finset.univ.filter (fun k : Fin m → Bool => F m k ∈ C m)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _ hk
      exact hout k hk
    rw [hempty]; simp
  have hb := hPRF m hm (C m) hsmall
  have hlow : usefulnessDelta c m ≤ advKey (F m) (C m) := by
    unfold advKey
    rw [hK]
    have hp : (0 : ℚ) ≤ PrFunSet (C m) := PrFunSet_nonneg _
    rw [show (0 : ℚ) - PrFunSet (C m) = -PrFunSet (C m) by ring, abs_neg,
      abs_of_nonneg hp]
    exact hdelta
  have hsep := usefulnessDelta_gt_prfEps c m
  linarith

/-- 对照（点版为什么不够）：单点逃出 + `2ε < 1` 时，「逃出质量严格为正」与 `IsPRF`
并不矛盾 —— 呼应 `PRFLayer.gap_strictly_positive`。质量版才是合流点。 -/
theorem point_mass_still_positive {c m : ℕ} (h : 0 < c * m) :
    0 < 1 - 2 * prfEps c m :=
  (gap_strictly_positive h).2

/-! ## 公理审计 -/

#print axioms PvsNP.Natural.usefulnessDelta_gt_prfEps
#print axioms PvsNP.Natural.usefulnessDelta_eq_two_prfEps
#print axioms PvsNP.Natural.usefulDense_from_large
#print axioms PvsNP.Natural.PrFunSet_ge_delta_of_largeAt
#print axioms PvsNP.Natural.usefulDense_density
#print axioms PvsNP.Natural.largeAt_univ
#print axioms PvsNP.Natural.large_alone_not_useful
#print axioms PvsNP.Natural.usefulDense_mass_iff_largeAt
#print axioms PvsNP.Natural.usefulDense_beats_prf
#print axioms PvsNP.Natural.point_mass_still_positive

end PvsNP.Natural
