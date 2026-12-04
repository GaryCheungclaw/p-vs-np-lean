/-
  PvsNP/UnionBound.lean — R3：并集界（有限计数形式，不用概率测度）

  ## 0. 这一层要什么

  AC⁰ 收缩那一层反复要用的一句话是：

  > 有 `m` 个坏事件，每个坏事件的概率 ≤ p，则「至少一个坏事件发生」的概率 ≤ m·p。

  本文件把它做成**纯有限计数不等式**（不引入测度/概率空间）：

      |⋃ᵢ Bᵢ| ≤ ∑ᵢ |Bᵢ|

  用 `Finset.card_biUnion_le`（`Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean`：
  `#(s.biUnion t) ≤ ∑ a ∈ s, #(t a)`）直接得到，或等价地对 `m` 归纳。

  ## 1. 结果清单

  * `badCount bad i` — 第 `i` 个坏事件命中的世界数；
  * `union_bound_count` — 主定理：并的计数 ≤ 各计数之和（**不用概率**）；
  * `union_bound_ratio` — ℚ 推论：每个 `badCount i ≤ (pnum/pden)·|Ω|` ⇒
    并 ≤ `m·(pnum/pden)·|Ω|`；
  * `union_bound_ratio_div` — 占比版：`|Ω| > 0` ⇒ 并的占比 ≤ `m·pnum/pden`；
  * §4 非空真检验：`Ω = Fin 4`、`m = 2` 的具体例子，左边 **3**、右边 **4**
    （`decide` 机检 + `#eval` 打印），说明不等式**不退化**（不是 `0 ≤ 0`）。

  ## 2. 诚实条款（重要）

  1. 并集界**不紧**：当 `m` 个事件高度重叠时，右边 `∑|Bᵢ|` 会比左边 `|⋃Bᵢ|`
     大一个可达 `log` 因子的量级；经典情形 `m = poly(n)`、`p = 1/poly(n)`
     时右边是 `m·p`，而要的常常是 `m·p ≪ 1` —— 这一步**只用并集界是不够的**。
  2. 真正的「开关引理」需要更精细的「限制后独立性 / 条件化」：把坏事件限制到
     一个子立方体上使它们近乎独立，再逐层乘起来。本文件**不**做那件事，
     只交这个**可用但不最优**的计数版本，作为那一层的算术底座。
  3. 本文件零 sorry / 零 admit / 零新 axiom；只依赖 mathlib 标准三条。
-/

import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs

open Finset

namespace UnionBound

/-! ## 3. 主定理：有限计数形式的并集界 -/

section Count

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- 第 `i` 个坏事件命中的世界数（`bad i ω = true` 的世界 `ω` 的个数）。 -/
def badCount {m : ℕ} (bad : Fin m → Ω → Bool) (i : Fin m) : ℕ :=
  (Finset.univ.filter (fun ω => bad i ω = true)).card

/-- 「至少一个坏事件发生」的世界集合，写法上就是各坏集合的并。 -/
def badUnion {m : ℕ} (bad : Fin m → Ω → Bool) : Finset Ω :=
  Finset.univ.filter (fun ω => ∃ i, bad i ω = true)

/-- 并 = 各坏集合的 `biUnion`（集合层面的恒等式，供下面重写用）。 -/
theorem badUnion_eq_biUnion {m : ℕ} (bad : Fin m → Ω → Bool) :
    badUnion bad
      = Finset.univ.biUnion
          (fun i : Fin m => Finset.univ.filter (fun ω => bad i ω = true)) := by
  apply Finset.ext
  intro ω
  simp [badUnion, Finset.mem_biUnion]

/-- **主定理（并集界，计数形式）**：
    `|⋃ᵢ Bᵢ| ≤ ∑ᵢ |Bᵢ|`。
    证明只用 `Finset.card_biUnion_le`，不涉及任何概率/测度。 -/
theorem union_bound_count {m : ℕ} (bad : Fin m → Ω → Bool) :
    (badUnion bad).card ≤ ∑ i : Fin m, badCount bad i := by
  rw [badUnion_eq_biUnion]
  calc (Finset.univ.biUnion
          (fun i : Fin m => Finset.univ.filter (fun ω => bad i ω = true))).card
      ≤ ∑ i ∈ (Finset.univ : Finset (Fin m)),
          (Finset.univ.filter (fun ω => bad i ω = true)).card :=
        Finset.card_biUnion_le
    _ = ∑ i : Fin m, badCount bad i := by
        simp [badCount]

/-! ## 4. 推论：占比形式（ℚ） -/

/-- 若每个坏集合的计数 ≤ `(pnum/pden)·|Ω|`，则并的计数 ≤ `m·(pnum/pden)·|Ω|`。 -/
theorem union_bound_ratio {m : ℕ} (bad : Fin m → Ω → Bool)
    (pnum pden : ℕ) (_hden : 0 < pden)
    (h : ∀ i : Fin m,
      (badCount bad i : ℚ) ≤ (pnum : ℚ) / (pden : ℚ) * (Fintype.card Ω : ℚ)) :
    (badUnion bad).card
      ≤ (m : ℚ) * ((pnum : ℚ) / (pden : ℚ) * (Fintype.card Ω : ℚ)) := by
  have h1 : ((badUnion bad).card : ℚ) ≤ ∑ i : Fin m, (badCount bad i : ℚ) := by
    exact_mod_cast union_bound_count bad
  have h2 : ∑ i : Fin m, (badCount bad i : ℚ)
      ≤ ∑ _i : Fin m, ((pnum : ℚ) / (pden : ℚ) * (Fintype.card Ω : ℚ)) :=
    Finset.sum_le_sum (fun i _ => h i)
  calc ((badUnion bad).card : ℚ)
      ≤ ∑ i : Fin m, (badCount bad i : ℚ) := h1
    _ ≤ ∑ _i : Fin m, ((pnum : ℚ) / (pden : ℚ) * (Fintype.card Ω : ℚ)) := h2
    _ = (m : ℚ) * ((pnum : ℚ) / (pden : ℚ) * (Fintype.card Ω : ℚ)) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- 占比版：`|Ω| > 0` 时，并的**占比** `|⋃Bᵢ| / |Ω| ≤ m·pnum/pden`。 -/
theorem union_bound_ratio_div {m : ℕ} (bad : Fin m → Ω → Bool)
    (pnum pden : ℕ) (hden : 0 < pden) (hΩ : 0 < Fintype.card Ω)
    (h : ∀ i : Fin m,
      (badCount bad i : ℚ) ≤ (pnum : ℚ) / (pden : ℚ) * (Fintype.card Ω : ℚ)) :
    ((badUnion bad).card : ℚ) / (Fintype.card Ω : ℚ)
      ≤ (m : ℚ) * ((pnum : ℚ) / (pden : ℚ)) := by
  have hc : (0 : ℚ) < (Fintype.card Ω : ℚ) := by exact_mod_cast hΩ
  rw [div_le_iff₀ hc]
  calc ((badUnion bad).card : ℚ)
      ≤ (m : ℚ) * ((pnum : ℚ) / (pden : ℚ) * (Fintype.card Ω : ℚ)) :=
        union_bound_ratio bad pnum pden hden h
    _ = (m : ℚ) * ((pnum : ℚ) / (pden : ℚ)) * (Fintype.card Ω : ℚ) := by ring

end Count

/-! ## 5. 非空真检验：`Ω = Fin 4`，两个坏事件，左 3 右 4

`bad0 = {0,1}`，`bad1 = {1,2}`（在 `Fin 4 = {0,1,2,3}` 上）。
并 = `{0,1,2}`（大小 **3**），各计数之和 = `2 + 2 =` **4**。
左边严格小于右边 ⇒ 不等式**不是**空真的 `0 ≤ 0`，是真实的非平凡界。 -/

/-- 两个具体坏事件：`i = 0` 命中 `{0,1}`，`i = 1` 命中 `{1,2}`。 -/
def exBad (i : Fin 2) (ω : Fin 4) : Bool :=
  if i = 0 then decide (ω = 0 ∨ ω = 1) else decide (ω = 1 ∨ ω = 2)

/-- 机检：并的计数 = 3。 -/
theorem exBad_union_card : (badUnion exBad).card = 3 := by decide

/-- 机检：各计数之和 = 4。 -/
theorem exBad_sum_card : (∑ i : Fin 2, badCount exBad i) = 4 := by decide

/-- 机检：不等式在这个具体例子上成立且**严格**（3 ≤ 4 且 3 ≠ 4）。 -/
theorem exBad_strict : (badUnion exBad).card < ∑ i : Fin 2, badCount exBad i := by
  decide

-- 打印证据（与上面 `decide` 证明的两个数字一致）
#eval (badUnion exBad).card            -- 期望 3
#eval (∑ i : Fin 2, badCount exBad i)  -- 期望 4

/-! ## 6. 一句话总结

`union_bound_count` 给出了「并 ≤ 和」的**纯计数**版本；`union_bound_ratio(_div)` 把它
翻译成 `m·p` 形。诚实地讲：这一层**不紧**，离真正的开关引理还差「限制后独立性」。
-/

end UnionBound
