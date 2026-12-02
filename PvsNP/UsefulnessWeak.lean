/-
S2-L7dl · 弱化合流前提：从「所有 key 逃出」到「正比例 key 逃出」

## 这份文件回答什么

`UsefulnessMass.usefulDense_beats_prf` 的最后一个前提是

  `hout : ∀ k, F m k ∉ C m`（**每一个** key 都逃出 `C m`）

RR 的标准形状只要求「**正比例**的 key 逃出」。本文件把它换成质量假设
`KeyMassOutside F C m λ`（`C m` 外的 key 质量 `≥ λ`），并把算术算到底。

## 算术（显式，不藏）

记 `δ = usefulnessDelta c m = 2^(-c·m) = 2ε`（`usefulnessDelta_eq_two_prfEps`）。

* `UsefulDense` 给 `PrFunSet (C m) ≥ δ`；
* `KeyMassOutside λ` 给 `PrKeyIn (F m) (C m) ≤ 1 - λ`；
* 故当 `1 - λ < δ` 时 `PrKeyIn < PrFunSet`，且

  `advKey = PrFunSet - PrKeyIn ≥ δ - (1 - λ) = δ + λ - 1`

**注意：这里不是 `λ · δ`。** `advKey` 是**概率之差**（`|PrKeyIn - PrFunSet|`），
不是乘积；乘积形式 `λδ` 需要「`C m` 内的 key 输出独立、均匀」这类额外假设，
`IsPRF` 的 key 平均**不提供**它，所以本文件不写 `λδ ≥ ...` 那种假账。

于是 `IsPRF`（`advKey ≤ ε`）与上式矛盾，当且仅当

  `δ - (1 - λ) > ε  ⟺  2ε - 1 + λ > ε  ⟺  λ > 1 - ε`

（`gap_iff_lambda`，逐行 `linarith`）。代 `λ = 1/2`：要 `ε > 1/2`，而
`c ≥ 1, m ≥ 1` 时 `ε ≤ 1/4`，**恒不成立**（`half_lambda_not_enough`）。
更一般地任何固定比例 `λ < 1` 都要求 `ε > 1 - λ`（`no_gap_of_small_eps`）。

**结论（照实说）：** 「正比例 key 逃出」在这个模型里撑不起合流；可行阈值是
`λ > 1 - ε`，即 `λ` 必须随 `m` 趋于 **1**。`λ = 1`（原来那条「全部逃出」）
正是它的极限情形（`full_lambda_works`）。这不是把原前提换个写法，而是把
缺口量化了：差 `ε`，而 `ε = 2^(-c·m)`。

零 sorry / 零 admit / 零新公理；公理只许 `propext / Classical.choice / Quot.sound`。
-/
import PvsNP.UsefulnessMass

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP.Natural

open Classical
open PvsNP.DagModel
open PvsNP.BarrierInf (LargeAt)

/-! ## §1 `KeyMassOutside`：`C m` 之外的 key 质量 `≥ λ` -/

/-- `C m` 之外的 key 比例（相对 key 均匀）：`1 - PrKeyIn`。 -/
noncomputable def PrKeyOut {n m : ℕ} (F : (Fin n → Bool) → BoolFn m)
    (S : Set (BoolFn m)) : ℚ :=
  1 - PrKeyIn F S

/-- **弱化前提**：`C m` 之外的 key 质量 `≥ λ`。`λ = 1` 退化为「全部逃出」。 -/
def KeyMassOutside (F : (n : ℕ) → (Fin n → Bool) → BoolFn n) (C : Property)
    (m : ℕ) (lam : ℚ) : Prop :=
  lam ≤ PrKeyOut (F m) (C m)

theorem PrKeyOut_nonneg {n m : ℕ} (F : (Fin n → Bool) → BoolFn m) (S : Set (BoolFn m)) :
    0 ≤ PrKeyOut F S := by
  unfold PrKeyOut
  have := PrKeyIn_le_one F S
  linarith

theorem PrKeyOut_le_one {n m : ℕ} (F : (Fin n → Bool) → BoolFn m) (S : Set (BoolFn m)) :
    PrKeyOut F S ≤ 1 := by
  unfold PrKeyOut
  have := PrKeyIn_nonneg F S
  linarith

/-- `PrKeyIn = 1 - PrKeyOut`（定义级展开，后面做 `linarith` 的入口）。 -/
theorem PrKeyIn_eq_one_sub_PrKeyOut {n m : ℕ} (F : (Fin n → Bool) → BoolFn m)
    (S : Set (BoolFn m)) : PrKeyIn F S = 1 - PrKeyOut F S := by
  unfold PrKeyOut; ring

/-- `KeyMassOutside λ` 的直接后果：`PrKeyIn ≤ 1 - λ`。 -/
theorem keyMassOutside_PrKeyIn_le {F : (n : ℕ) → (Fin n → Bool) → BoolFn n}
    {C : Property} {m : ℕ} {lam : ℚ} (h : KeyMassOutside F C m lam) :
    PrKeyIn (F m) (C m) ≤ 1 - lam := by
  unfold KeyMassOutside PrKeyOut at h
  linarith

/-! ## §2 显式下界：`advKey ≥ δ - (1 - λ)`（不是 `λδ`） -/

/-- **关键显式下界**。`UsefulDense`（密度 `≥ δ`）+ `KeyMassOutside λ`
+ `1 - λ < δ` ⇒ `advKey ≥ δ - (1 - λ)`。

`1 - λ < δ` 保证 `PrKeyIn < PrFunSet`，绝对值才取成 `PrFunSet - PrKeyIn`。 -/
theorem advKey_ge_of_keyMassOutside {F : (n : ℕ) → (Fin n → Bool) → BoolFn n}
    {C : Property} {c m : ℕ} {lam : ℚ}
    (hd : UsefulDense C c m) (hout : KeyMassOutside F C m lam)
    (hbig : 1 - lam < usefulnessDelta c m) :
    usefulnessDelta c m - (1 - lam) ≤ advKey (F m) (C m) := by
  have hdens : usefulnessDelta c m ≤ PrFunSet (C m) := usefulDense_density hd
  have hK : PrKeyIn (F m) (C m) ≤ 1 - lam := keyMassOutside_PrKeyIn_le hout
  have hlt : PrKeyIn (F m) (C m) < PrFunSet (C m) :=
    lt_of_le_of_lt hK (lt_of_lt_of_le hbig hdens)
  have hneg : PrKeyIn (F m) (C m) - PrFunSet (C m) ≤ 0 := by linarith
  unfold advKey
  rw [abs_of_nonpos hneg]
  linarith

/-! ## §3 合流：`IsPRF` + 弱化前提 + 阈值 ⇒ `False` -/

/-- **弱化版合流（唯一验收）**：把 `∀k, F m k ∉ C m` 换成「`C m` 外 key 质量 `≥ λ`」，
只要 `λ > 1 - ε`（等价地 `δ - (1 - λ) > ε`），矛盾照旧。

`usefulDense_beats_prf` 是 `λ = 1` 的特例（此时 `δ - 0 = 2ε > ε`）。 -/
theorem keyMassOutside_beats_prf {F : (n : ℕ) → (Fin n → Bool) → BoolFn n}
    {C : Property} {c n₀ : ℕ} (hPRF : IsPRF F c n₀) {m : ℕ} (hm : n₀ ≤ m)
    (hsmall : TestSmallDag (C m) (2 ^ (c * m)))
    (hd : UsefulDense C c m) {lam : ℚ} (hout : KeyMassOutside F C m lam)
    (hgap : prfEps c m < usefulnessDelta c m - (1 - lam)) : False := by
  have hbig : 1 - lam < usefulnessDelta c m := by
    have hp := prfEps_pos c m; linarith
  have hlb := advKey_ge_of_keyMassOutside hd hout hbig
  have hub := hPRF m hm (C m) hsmall
  linarith

/-- **阈值的精确形状**：`δ - (1 - λ) > ε ⟺ λ > 1 - ε`（用 `δ = 2ε` 显式换算）。 -/
theorem gap_iff_lambda {c m : ℕ} {lam : ℚ} :
    prfEps c m < usefulnessDelta c m - (1 - lam) ↔ 1 - prfEps c m < lam := by
  rw [usefulnessDelta_eq_two_prfEps]
  constructor <;> intro h <;> linarith

/-- **λ 形式的合流**：阈值直接写成 `λ > 1 - ε`。 -/
theorem keyMassOutside_beats_prf' {F : (n : ℕ) → (Fin n → Bool) → BoolFn n}
    {C : Property} {c n₀ : ℕ} (hPRF : IsPRF F c n₀) {m : ℕ} (hm : n₀ ≤ m)
    (hsmall : TestSmallDag (C m) (2 ^ (c * m)))
    (hd : UsefulDense C c m) {lam : ℚ} (hout : KeyMassOutside F C m lam)
    (hlam : 1 - prfEps c m < lam) : False :=
  keyMassOutside_beats_prf hPRF hm hsmall hd hout ((gap_iff_lambda).2 hlam)

/-! ## §4 负结果：正比例 `λ < 1` 撑不起合流 -/

/-- **任何固定比例 `λ < 1` 都不够**：只要 `ε ≤ 1 - λ`（含所有 `λ ≤ 1 - ε`），
阈值 `δ - (1 - λ) > ε` 必假。也就是说 `λ` 必须随层变、且趋于 1。 -/
theorem no_gap_of_small_eps {c m : ℕ} {lam : ℚ} (h : prfEps c m ≤ 1 - lam) :
    ¬ (prfEps c m < usefulnessDelta c m - (1 - lam)) := by
  rw [usefulnessDelta_eq_two_prfEps]; intro hc; linarith

/-- **`λ = 1/2` 明确不够**（`ε ≤ 1/4` 时恒假）：要过阈值得 `ε > 1/2`。 -/
theorem half_lambda_not_enough {c m : ℕ} (hq : prfEps c m ≤ 1 / 4) :
    ¬ (prfEps c m < usefulnessDelta c m - (1 - 1 / 2)) := by
  have h : prfEps c m ≤ 1 - (1 / 2 : ℚ) := by linarith
  exact no_gap_of_small_eps h

/-- 具体数：`c = 1, m = 1` 时 `ε = 1/4`、`δ = 1/2`，阈值是 `λ > 3/4`（不是 `λ > 1/2`）。 -/
theorem concrete_c1_m1 :
    prfEps 1 1 = 1 / 4 ∧ usefulnessDelta 1 1 = 1 / 2 ∧ (1 : ℚ) - prfEps 1 1 = 3 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold prfEps; norm_num
  · unfold usefulnessDelta; norm_num
  · have hε : prfEps 1 1 = 1 / 4 := by unfold prfEps; norm_num
    rw [hε]; norm_num

/-- `c = 1, m = 1` 上 `λ = 1/2` 不过阈值（显式实例，和 `half_lambda_not_enough` 呼应）。 -/
theorem concrete_half_fails :
    ¬ (prfEps 1 1 < usefulnessDelta 1 1 - (1 - 1 / 2)) :=
  half_lambda_not_enough (by rw [concrete_c1_m1.1])

/-- **`λ = 1` 可行**（`δ - 0 = 2ε > ε`）：原前提正是阈值的极限。 -/
theorem full_lambda_works (c m : ℕ) :
    prfEps c m < usefulnessDelta c m - (1 - 1) := by
  rw [usefulnessDelta_eq_two_prfEps]
  have hp := prfEps_pos c m
  linarith

/-! ## 公理审计 -/

#print axioms PvsNP.Natural.PrKeyOut_nonneg
#print axioms PvsNP.Natural.PrKeyOut_le_one
#print axioms PvsNP.Natural.keyMassOutside_PrKeyIn_le
#print axioms PvsNP.Natural.advKey_ge_of_keyMassOutside
#print axioms PvsNP.Natural.keyMassOutside_beats_prf
#print axioms PvsNP.Natural.gap_iff_lambda
#print axioms PvsNP.Natural.keyMassOutside_beats_prf'
#print axioms PvsNP.Natural.no_gap_of_small_eps
#print axioms PvsNP.Natural.half_lambda_not_enough
#print axioms PvsNP.Natural.concrete_c1_m1
#print axioms PvsNP.Natural.concrete_half_fails
#print axioms PvsNP.Natural.full_lambda_works

end PvsNP.Natural
