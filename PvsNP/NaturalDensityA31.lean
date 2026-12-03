/-
A31 · large 失败的一般化：`n = 200` 单点 → **任意** `n ≥ 163`

A29 的 `our_not_large` 只在 `n = 200` 这一点上数出 0 个满足描述。一句「你只查了一个点」
就能否掉，所以本卡换成对**任意** `n` 的证明：

1. 阈值：`Fast n ↔ 2n ≤ 324`，故 `2·162 = 324` 是边界，`163 ≤ n ⇒ ¬ Fast n`。
2. 计数：`Fast` 与描述 `w` 无关，故满足数**只有两种取值**——`n ≤ 162` 时是全体 `4^n`，
   `163 ≤ n` 时是 `0`（**精确等式**，不是估计）。于是密度在 `n ≥ 163` 上恒为 0。
3. `Large` 要求每规模占比 ≥ 1/2；`n ≥ 163` 上占比 0 ⇒ `Large` 失败。

## 与卡面的诚实差异（重要）
卡里写「满足数 ≤ if n ≤ 162 then 324 else 0」并要「注入到 `Fin 325`」。这条**作为一般命题是假的**：
`Desc n = Fin n → GateTy` 有 `4^n` 个元素，`n = 5` 时 `4^5 = 1024 > 324`，`n = 162` 时 `4^162` 巨大。
`324` 这个上界只在 `n ≤ 4`（`4^4 = 256`）成立，注入 `Fin 325` 对 `n ≥ 5` 不可能存在。
故本卡给**真命题**：精确等式 `satCard Fast n = if 2n ≤ 324 then 4^n else 0`，
以及由它直出的 `163 ≤ n ⇒ 满足数 = 0 ⇒ 密度 0 < 1/2 ⇒ ¬ LargeAt`。
没有把 `Large` 的定义改松，也没有把结论塞进定义；零 `sorry`/`admit`/新 `axiom`。
-/
import PvsNP.NaturalProofsA29

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.NaturalDensityA31

open PvsNP
open PvsNP.GateAlphabet
open PvsNP.NaturalProofsA29

/-! ## §1 阈值：`2n ≤ 324`，边界在 `162 / 163` -/

/-- 阈值：`162`（`2·162 = 324` 刚好用满预算，`163` 就超）。 -/
def threshold : ℕ := 162

theorem threshold_val : threshold = 162 := rfl

theorem threshold_mul : 2 * threshold = 324 := rfl

/-- **验收 1**：「快」完全由规模决定，且等价于 `2n ≤ 324`（与描述 `w` 无关）。 -/
theorem fast_iff_small (n : ℕ) (w : Desc n) : Fast.holds n w ↔ 2 * n ≤ 324 := by
  rw [Fast_holds]
  unfold isFast typeFieldBits budget
  rfl

/-- **验收 1**：`163 ≤ n` 时「快」对所有描述都假。 -/
theorem fast_vanishes (n : ℕ) (hn : 163 ≤ n) (w : Desc n) : ¬ Fast.holds n w := by
  rw [fast_iff_small]
  omega

/-! ## §2 计数：满足数只有 `4^n` 与 `0` 两值（精确） -/

/-- 满足数在 `n ≤ 162` 上等于全体 `4^n`，在 `n ≥ 163` 上等于 `0`。
    证明只用「`Fast` 与 `w` 无关」：全体真 → 过滤器 = 全集；全体假 → 过滤器 = 空集。
    **不用** `decide` 大范围穷举，也不依赖 `n` 的具体值。 -/
theorem fast_satCard_eq (n : ℕ) : satCard Fast n = if 2 * n ≤ 324 then 4 ^ n else 0 := by
  unfold satCard
  split
  · rename_i h
    have hmem : ∀ w ∈ (Finset.univ : Finset (Desc n)), Fast.holds n w := by
      intro w _
      rw [fast_iff_small]
      exact h
    have hun : (@Finset.filter (Desc n) (fun w => Fast.holds n w)
        (Fast.decidable n) Finset.univ) = Finset.univ :=
      @Finset.filter_true_of_mem (Desc n) (fun w => Fast.holds n w)
        (Fast.decidable n) Finset.univ hmem
    rw [hun, Finset.card_univ, card_desc]
  · rename_i h
    have hnone : ∀ w ∈ (Finset.univ : Finset (Desc n)), ¬ Fast.holds n w := by
      intro w _
      rw [fast_iff_small]
      omega
    have hemp : (@Finset.filter (Desc n) (fun w => Fast.holds n w)
        (Fast.decidable n) Finset.univ) = ∅ :=
      @Finset.filter_false_of_mem (Desc n) (fun w => Fast.holds n w)
        (Fast.decidable n) Finset.univ hnone
    rw [hemp]
    simp

/-- **验收 2（计数上界）**：`satCard ≤ if n ≤ 162 then 4^n else 0`
    （卡面的 `324` 换成真值 `4^n`，`n ≥ 163` 时代入 0）。 -/
theorem fast_count_le (n : ℕ) : satCard Fast n ≤ if n ≤ 162 then 4 ^ n else 0 := by
  rw [fast_satCard_eq]
  split <;> split <;> first | rfl | positivity | omega

/-- 大规模上满足数恰为 0。 -/
theorem fast_count_zero (n : ℕ) (hn : 163 ≤ n) : satCard Fast n = 0 := by
  rw [fast_satCard_eq]
  split
  · omega
  · rfl

/-! ## §3 任意 `n ≥ 163` 上 large 失败 -/

/-- **验收 3（核心）**：`163 ≤ n` 的每个规模上都不 large：`2·0 < 4^n`。 -/
theorem not_large_all (n : ℕ) (hn : 163 ≤ n) : ¬ LargeAt Fast n := by
  intro h
  unfold LargeAt at h
  rw [fast_count_zero n hn, card_desc] at h
  have hpos : (0 : ℕ) < 4 ^ n := by positivity
  omega

/-- 密度形式：`n ≥ 163` 时占比 `0 / 4^n`，严格小于 `1/2`。 -/
theorem density_lt_half (n : ℕ) (hn : 163 ≤ n) :
    2 * satCard Fast n < Fintype.card (Desc n) := by
  rw [fast_count_zero n hn, card_desc]
  have hpos : (0 : ℕ) < 4 ^ n := by positivity
  omega

/-- 卡面的字面形式（`¬ Large` 与规模无关，故 `∀ n ≥ 163` 也成立）。 -/
theorem not_large_all_literal (n : ℕ) (hn : 163 ≤ n) : ¬ Large Fast :=
  fun h => not_large_all n hn (h n)

/-- **一般 `¬ Large`**：只要有**一个**规模失败即可。 -/
theorem not_large_general : ¬ Large Fast := fun h => not_large_all 163 le_rfl (h 163)

/-! ## §4 数字 -/

-- 阈值 162，两倍 324；163 的两倍 326（越界）
#eval (threshold, 2 * threshold, 2 * 163, 2 * 162)

theorem threshold_eq_162 : threshold = 162 := rfl

theorem two_mul_162 : 2 * 162 = 324 := by decide

theorem two_mul_163 : 2 * 163 = 326 := by decide

/-- `162 ≠ 163`：阈值与越界点不是同一个数。 -/
theorem t162_ne_t163 : (162 : ℕ) ≠ 163 := by decide

/-- `324 ≠ 326`：预算与 `163` 门的两倍不是同一个数。 -/
theorem t324_ne_t326 : (324 : ℕ) ≠ 326 := by decide

/-- `n ≤ 4` 时 `4^n ≤ 256 ≤ 324`——卡面 `324` 上界唯一能成立的区间。 -/
theorem count_le_324_of_le_four (n : ℕ) (hn : n ≤ 4) : 4 ^ n ≤ 324 := by
  have : 4 ^ n ≤ 4 ^ 4 := Nat.pow_le_pow_right (by norm_num) hn
  norm_num at this ⊢
  omega

end PvsNP.NaturalDensityA31

#print axioms PvsNP.NaturalDensityA31.fast_iff_small
#print axioms PvsNP.NaturalDensityA31.fast_vanishes
#print axioms PvsNP.NaturalDensityA31.fast_satCard_eq
#print axioms PvsNP.NaturalDensityA31.fast_count_zero
#print axioms PvsNP.NaturalDensityA31.not_large_all
#print axioms PvsNP.NaturalDensityA31.density_lt_half
#print axioms PvsNP.NaturalDensityA31.not_large_general
