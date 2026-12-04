/-
  PvsNP/FaceFormulaNumeric.lean — §UUUU1 一般 n「面拆分」的**数值公式**机检

  口径（诚实条款）：
  本文件只机检**数值公式**本身，即
      faceBound n   = 2 * ⌊3·2^{n-2} / n⌋
      pigeonBound n =     ⌊3·2^{n-1} / n⌋
  以及二者的关系。**没有**机检「每个可定义集都满足 faceBound」这一几何/组合命题
  （后者要对一般 n 证劈半恒等式，本卡不做）。

  已手算并逐个 `decide` 验证的数值表（n = 3..12）：
      n | faceBound | pigeonBound | 严格? | n ∣ 3·2^{n-1}?
      3 |     4     |      4      |  否   | 是（12/3=4）
      4 |     6     |      6      |  否   | 是（24/4=6）
      5 |     8     |      9      |  是   | 否
      6 |    16     |     16      |  否   | 是（96/6=16）
      7 |    26     |     27      |  是   | 否
      8 |    48     |     48      |  否   | 是（384/8=48）
      9 |    84     |     85      |  是   | 否
     10 |   152     |    153      |  是   | 否
     11 |   278     |    279      |  是   | 否
     12 |   512     |    512      |  否   | 是（6144/12=512）

  ⚠️ 本卡原计划要证的**一般**严格性刻画
      faceBound n < pigeonBound n ↔ ¬ (n ∣ 3·2^{n-1})     (∀ n ≥ 3)
  **是假的**：n = 15 时 faceBound 15 = pigeonBound 15 = 3276，
  但 15 ∤ 3·2^{14} = 49152（49152 = 15·3276 + 12）。
  所以一般形式只可能交第 3 条（`face_le_pigeon`）+ 有限范围 n=3..12 的枚举验证，
  外加 n=15 的反例机检（`strictness_claim_false`）。
  真正的严格性条件是 `2 * (3·2^{n-2} % n) ≥ n`（见报告 §UUUU1 的手算分析）。
-/
import Mathlib.Tactic

namespace PvsNP

/-- 数值“面界”：`2 * ⌊3·2^{n-2} / n⌋`。 -/
def faceBound (n : Nat) : Nat := 2 * (3 * 2 ^ (n - 2) / n)

/-- 鸽笼界：`⌊3·2^{n-1} / n⌋`。 -/
def pigeonBound (n : Nat) : Nat := 3 * 2 ^ (n - 1) / n

/-! ## 1 纯算术引理：`2⌊a/n⌋ ≤ ⌊2a/n⌋` -/

/-- 对任意 `a n`（含 `n = 0`）都有 `2 * (a / n) ≤ (2 * a) / n`。 -/
theorem two_mul_div_le (a n : Nat) : 2 * (a / n) ≤ 2 * a / n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · rw [Nat.le_div_iff_mul_le hn]
    calc
      2 * (a / n) * n = 2 * ((a / n) * n) := by rw [Nat.mul_assoc]
      _ ≤ 2 * a := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self a n)

/-- 指数搬移：`3 * 2^{n-1} = 2 * (3 * 2^{n-2})`（`n ≥ 2`）。 -/
theorem three_pow_sub (n : Nat) (hn : 2 ≤ n) :
    3 * 2 ^ (n - 1) = 2 * (3 * 2 ^ (n - 2)) := by
  have hk : n - 1 = (n - 2) + 1 := by omega
  rw [hk, pow_succ]
  ac_rfl

/-! ## 2 主定理：面界 ≤ 鸽笼界（一般 n） -/

/-- 对一切 `n ≥ 3`，数值面界不超过鸽笼界。 -/
theorem face_le_pigeon (n : Nat) (hn : 3 ≤ n) : faceBound n ≤ pigeonBound n := by
  unfold faceBound pigeonBound
  rw [three_pow_sub n (by omega)]
  exact two_mul_div_le (3 * 2 ^ (n - 2)) n

/-! ## 3 有限枚举：n = 3..12 的数值与严格性 -/

-- 数值表（逐个 `decide`）
theorem val3 : faceBound 3 = 4 ∧ pigeonBound 3 = 4 := by decide
theorem val4 : faceBound 4 = 6 ∧ pigeonBound 4 = 6 := by decide
theorem val5 : faceBound 5 = 8 ∧ pigeonBound 5 = 9 := by decide
theorem val6 : faceBound 6 = 16 ∧ pigeonBound 6 = 16 := by decide
theorem val7 : faceBound 7 = 26 ∧ pigeonBound 7 = 27 := by decide
theorem val8 : faceBound 8 = 48 ∧ pigeonBound 8 = 48 := by decide
theorem val9 : faceBound 9 = 84 ∧ pigeonBound 9 = 85 := by decide
theorem val10 : faceBound 10 = 152 ∧ pigeonBound 10 = 153 := by decide
theorem val11 : faceBound 11 = 278 ∧ pigeonBound 11 = 279 := by decide
theorem val12 : faceBound 12 = 512 ∧ pigeonBound 12 = 512 := by decide

-- 严格性 ⇔ 不整除（仅在 n = 3..12 这一有限段内成立；一般形式见下节反例）
theorem strict3 : (faceBound 3 < pigeonBound 3) ↔ ¬ (3 ∣ 3 * 2 ^ (3 - 1)) := by decide
theorem strict4 : (faceBound 4 < pigeonBound 4) ↔ ¬ (4 ∣ 3 * 2 ^ (4 - 1)) := by decide
theorem strict5 : (faceBound 5 < pigeonBound 5) ↔ ¬ (5 ∣ 3 * 2 ^ (5 - 1)) := by decide
theorem strict6 : (faceBound 6 < pigeonBound 6) ↔ ¬ (6 ∣ 3 * 2 ^ (6 - 1)) := by decide
theorem strict7 : (faceBound 7 < pigeonBound 7) ↔ ¬ (7 ∣ 3 * 2 ^ (7 - 1)) := by decide
theorem strict8 : (faceBound 8 < pigeonBound 8) ↔ ¬ (8 ∣ 3 * 2 ^ (8 - 1)) := by decide
theorem strict9 : (faceBound 9 < pigeonBound 9) ↔ ¬ (9 ∣ 3 * 2 ^ (9 - 1)) := by decide
theorem strict10 : (faceBound 10 < pigeonBound 10) ↔ ¬ (10 ∣ 3 * 2 ^ (10 - 1)) := by decide
theorem strict11 : (faceBound 11 < pigeonBound 11) ↔ ¬ (11 ∣ 3 * 2 ^ (11 - 1)) := by decide
theorem strict12 : (faceBound 12 < pigeonBound 12) ↔ ¬ (12 ∣ 3 * 2 ^ (12 - 1)) := by decide

/-! ## 4 一般严格性刻画的否证（n = 15） -/

/-- n = 15：两边相等，但 15 不整除 `3 * 2^14`。 -/
theorem counterexample15 :
    faceBound 15 = pigeonBound 15 ∧ ¬ (15 ∣ 3 * 2 ^ (15 - 1)) := by
  decide

/-- 因此原计划的一般刻画（`∀ n ≥ 3, face < pigeon ↔ n ∤ 3·2^{n-1}`）是假的。 -/
theorem strictness_claim_false :
    ¬ (∀ n, 3 ≤ n →
        (faceBound n < pigeonBound n ↔ ¬ (n ∣ 3 * 2 ^ (n - 1)))) := by
  intro h
  have h15 := h 15 (by decide)
  have hlt : faceBound 15 < pigeonBound 15 := h15.mpr (by decide)
  exact absurd hlt (by decide)

end PvsNP
