import PvsNP.NaturalBarrier

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

/-!
# S2-N11 · 单层否证：自然证明屏障**只需要一个层**

## 口径（写死）

Razborov–Rudich 的渐近版说的是「不存在整套自然性质」。本文档把它压到**一个层 `m`**：

> 在一个固定的层上，「large + 有 `2^{c·m}` 规模的判定器 + 该层存在被排除的函数 + 该层与均匀
> 不可区分」这四件事**不可能同时成立**。

这比渐近版更强：不用全序列，不用 `∀ᶠ`，只用第 `m` 层的一层数据。证明是纯组装 ——
把 `NaturalBarrier.lean` 的链条（`prU_lower_of_large` 的比例下界 + `PrPoint_zero_of_not_mem`
+ `advPoint` 的化简）在单层上接一遍；不重证任何 RR 内容，不改 `NaturalBarrier.lean`。

⚠️ 一处对齐：`natural_barrier` 的前提是**全层** `hsize : ∀ m, ...` 与
`hL : ∀ n ≥ n₀, ...`，而本卡的 `OneLevelNatural` 只给**一层**。因此这里直接在层 `m` 上
使用同一条链条（陈述按卡，未削弱）。见文件末尾 `natural_barrier_single_of_global` 的说明。

零 sorry / 零 admit；公理只许 `propext / Classical.choice / Quot.sound`。
-/

namespace PvsNP.Natural

open Classical

/-! ## §1 单层定义 -/

/-- **单层自然性质**：在 `m` 层上 large、判定器规模 `≤ 2^(c·m)`、并且该层存在一个被排除的函数。 -/
structure OneLevelNatural (C : Property) (c m : ℕ) : Prop where
  /-- 这一层至少占 `2^{-c·m}` 的比例。 -/
  large : 2 ^ (2 ^ m) ≤ (Finset.univ.filter (· ∈ C m)).card * 2 ^ (c * m)
  /-- 这一层的判定器有 `2^(c·m)` 规模的电路。 -/
  small : HasCircuitOfSize (testFn C m) (2 ^ (c * m))
  /-- 这一层确有函数被排除（usefulness 在单层上的痕迹）。 -/
  witness : ∃ h : BoolFn m, h ∉ C m

/-- **在这一层上与均匀不可区分**：每个被排除的函数上的点区分优势都 `< 2^{-c·m}/2`。 -/
noncomputable def IndistinguishableAt (C : Property) (c m : ℕ) : Prop :=
  ∀ h : BoolFn m, h ∉ C m → advPoint (C m) h ≤ (1 / 2) * (1 / 2 ^ (c * m))

/-- 单层 large ⇒ 均匀侧的比例下界（`prU_lower_of_large` 在 `n₀ := m` 的一层读法）。 -/
theorem large_implies_large_measure {C : Property} {c m : ℕ}
    (hlarge : 2 ^ (2 ^ m) ≤ (Finset.univ.filter (· ∈ C m)).card * 2 ^ (c * m)) :
    (1 : ℚ) / 2 ^ (c * m) ≤ PrU C m := by
  have hE : (0 : ℚ) < 2 ^ (c * m) := pow_pos (by norm_num) _
  have hD : (0 : ℚ) < 2 ^ (2 ^ m) := pow_pos (by norm_num) _
  have hQ : ((2 : ℚ) ^ (2 ^ m)) ≤
      ((Finset.univ.filter (· ∈ C m)).card : ℚ) * (2 : ℚ) ^ (c * m) := by
    exact_mod_cast hlarge
  unfold PrU
  rw [div_le_div_iff₀ hE hD]
  simpa using hQ

/-! ## §2 单层心脏 + 主定理 -/

/-- **单层心脏（点版）**：`large` + 一个被排除的具体函数 + 该函数上优势很小 ⇒ 矛盾。

这就是 `natural_barrier` 的链条，但 `hL`/`hsize` 都只在这一层用（`hsize` 甚至用不到：
它是用来把判定器规模与优势绑定的论文口径，数学上矛盾只来自 large 与「被排除 ⇒ 优势 = PrU」）。 -/
theorem no_single_level_natural_pointwise (C : Property) {c m : ℕ}
    (hlarge : 2 ^ (2 ^ m) ≤ (Finset.univ.filter (· ∈ C m)).card * 2 ^ (c * m))
    (h : BoolFn m) (havoid : h ∉ C m)
    (hsec : advPoint (C m) h ≤ (1 / 2) * (1 / 2 ^ (c * m))) : False := by
  -- ① large ⇒ 均匀侧下界
  have hlow : (1 : ℚ) / 2 ^ (c * m) ≤ PrU C m := large_implies_large_measure hlarge
  -- ② 被排除 ⇒ 生成侧为 0
  have hz : PrPoint h (C m) = 0 := PrPoint_zero_of_not_mem havoid
  -- ③ 优势正好等于均匀侧概率
  have hadv : advPoint (C m) h = PrU C m := by
    unfold advPoint
    rw [PrFunSet_eq_PrU, hz, sub_zero, abs_of_nonneg (PrU_nonneg C m)]
  -- ④ 与「不可区分」冲突
  have hbound := hsec
  rw [hadv] at hbound
  have hpos : (0 : ℚ) < 1 / 2 ^ (c * m) := by positivity
  linarith

/-- **单层否证（主定理）**：一个层上不可能同时 large + 小判定器 + 有被排除的函数 + 与均匀不可区分。 -/
theorem no_single_level_natural (C : Property) (c m : ℕ)
    (hnat : OneLevelNatural C c m) (hind : IndistinguishableAt C c m) : False := by
  obtain ⟨hlarge, _hsmall, ⟨h, hw⟩⟩ := hnat
  exact no_single_level_natural_pointwise C hlarge h hw (hind h hw)

/-! ## §2b 与 `NaturalBarrier.natural_barrier` 的关系（不改原文件，只记一条桥） -/

/-- 把全层版的 `natural_barrier` 落到单层：若 `hL`、`hsize` 在全层给出，则第 `m` 层的心脏成立。
（这条用来核对「单层心脏」确实是原定理的实例，而不是新公理。） -/
theorem natural_barrier_single_of_global (C : Property) {c n₀ : ℕ}
    (hL : ∀ n ≥ n₀,
      2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n))
    (hsize : ∀ m, HasCircuitOfSize (testFn C m) (2 ^ (c * m)))
    {m : ℕ} (hm : n₀ ≤ m) (h : BoolFn m) (havoid : h ∉ C m)
    (hsec : advPoint (C m) h ≤ (1 / 2) * (1 / 2 ^ (c * m))) : False :=
  natural_barrier C hL hsize hm h havoid hsec

/-! ## §3 包装成「有 P/poly 安全的函数 ⇒ 没有自然证明」的口径 -/

/-- **被生成器否证**：若 `C` 在层 `m` 是单层自然的，且存在一个 P/poly 里的函数 `F`，
它在层 `m` 被 `C` 排除、且在该层与均匀不可区分，则矛盾。

（`F : BoolSeq = (n : ℕ) → BoolFn n`，与 `PPoly : Set BoolSeq` 对齐；卡里的
`F : ℕ → BoolFn m` 是「常数族」，这里用逐层族，取 `F m` 即为其第 `m` 层。） -/
theorem natural_proof_refuted_by_generator (C : Property) (c m : ℕ) (F : BoolSeq)
    (hnat : OneLevelNatural C c m)
    (_hF : F ∈ PPoly) (hout : F m ∉ C m)
    (hsec : advPoint (C m) (F m) ≤ (1 / 2) * (1 / 2 ^ (c * m))) : False := by
  obtain ⟨hlarge, _hsmall, _hwit⟩ := hnat
  exact no_single_level_natural_pointwise C hlarge (F m) hout hsec

/-- **一句话版本**：`Large + Small + UsefulAgainstPPoly` 与「存在一个 P/poly 函数在所有层
与均匀函数 `2^{-c·m}/2`-不可区分」不相容。（直接接 `natural_barrier_of_useful`。） -/
theorem natural_versus_generator (C : Property) {c n₀ : ℕ}
    (hL : ∀ n ≥ n₀,
      2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n))
    (hsize : ∀ m, HasCircuitOfSize (testFn C m) (2 ^ (c * m)))
    (hU : UsefulAgainstPPoly C) (F : BoolSeq) (hF : F ∈ PPoly)
    (hsec : ∀ m ≥ n₀, advPoint (C m) (F m) ≤ (1 / 2) * (1 / 2 ^ (c * m))) : False :=
  natural_barrier_of_useful C hL hsize hU F hF hsec

/-! ## §4 两条可读推论 -/

/-- 在单层「与均匀不可区分」的前提下，**这一层不可能是单层自然的**（于是不可能 large + 小判定器）。 -/
theorem not_large_and_small_of_indistinguishable (C : Property) (c m : ℕ)
    (hind : IndistinguishableAt C c m) : ¬ OneLevelNatural C c m :=
  fun hnat => no_single_level_natural C c m hnat hind

/-- `OneLevelNatural` ⇒ 这一层的均匀比例下界（论文里直接引这条）。 -/
theorem one_level_large_measure (C : Property) {c m : ℕ}
    (hnat : OneLevelNatural C c m) : (1 : ℚ) / 2 ^ (c * m) ≤ PrU C m :=
  large_implies_large_measure hnat.large

/-- 同一条的「只有 large 假设」读法，签名与卡一致。 -/
theorem large_implies_large_measure' {C : Property} {c m : ℕ}
    (hlarge : 2 ^ (2 ^ m) ≤ (Finset.univ.filter (· ∈ C m)).card * 2 ^ (c * m)) :
    (1 : ℚ) / 2 ^ (c * m) ≤ PrU C m :=
  large_implies_large_measure hlarge

end PvsNP.Natural

#print axioms PvsNP.Natural.large_implies_large_measure
#print axioms PvsNP.Natural.no_single_level_natural_pointwise
#print axioms PvsNP.Natural.no_single_level_natural
#print axioms PvsNP.Natural.natural_barrier_single_of_global
#print axioms PvsNP.Natural.natural_proof_refuted_by_generator
#print axioms PvsNP.Natural.natural_versus_generator
#print axioms PvsNP.Natural.not_large_and_small_of_indistinguishable
#print axioms PvsNP.Natural.one_level_large_measure
#print axioms PvsNP.Natural.large_implies_large_measure'
