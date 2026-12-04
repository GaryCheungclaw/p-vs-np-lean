import PvsNP.TwoRoundCount
/-!
  PvsNP/ContractionThreshold.lean —— R14：把 R7 的负结果做成**精确判据**。

  R7（`PvsNP/TwoRound.lean` §4）在逐项宽度记账（每项宽度恒 = k，残余宽度记账不共享变量）
  下得到：一轮两轮迭代的界里每项乘上因子 `2·3^k / 4^k`，而

  * `k = 2`：`2·3² = 18 > 16 = 4²` —— **界变大**，无收缩（这就是 R7 的负结果）；
  * `k = 3`：`2·3³ = 54 < 64 = 4³` —— 界缩小。

  本文件把「k 多大才收缩」证成完整判据：

  * `contraction_threshold`：`2·3^k < 4^k ↔ 3 ≤ k`（**最小 k = 3**，一般形式）；
  * `contraction_iff`：`m` 个宽度 `k` 的项、一轮后总界严格变小
    `↔ 0 < m ∧ 3 ≤ k`（m = 0 时两边都是 0，不严格变小的边角情形被 `0 < m` 排掉）；
  * `r7_no_contraction`：R7 的 `k = 2`（m > 0）落在判据的**反侧**——界严格变大。

  **诚实条款**：这只是「逐项宽度记账」这一种估计法的阈值——它假设残余项仍按宽度 k 计，
  且各项之间不共享变量。换更强的估计（例如考虑项之间共享变量、或按实际残余宽度
  `d'_t = d_t - a_t` 记账，界里多出 `(4/3)^{a_t}`）可能改变阈值，本文件不涉及。
  零 sorry / admit / 新 axiom。
-/
namespace PvsNP.TwoRound
open Finset

/-! ## §1 单步放大：`2·3^k < 4^k ⇒ 2·3^{k+1} < 4^{k+1}` -/
lemma contract_step (k : ℕ) (h : 2 * 3 ^ k < 4 ^ k) :
    2 * 3 ^ (k + 1) < 4 ^ (k + 1) := by
  have h1 : 2 * 3 ^ (k + 1) = 3 * (2 * 3 ^ k) := by rw [pow_succ]; ring
  have h2 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ]; ring
  rw [h1, h2]
  have h3 : 3 * (2 * 3 ^ k) < 3 * 4 ^ k :=
    Nat.mul_lt_mul_of_pos_left h (by norm_num)
  have h4 : 3 * 4 ^ k ≤ 4 * 4 ^ k := Nat.mul_le_mul_right _ (by norm_num)
  omega

/-! ## §2 阈值：最小 k = 3，且对所有 k 精确 -/
/-- **`contraction_threshold`**：`2·3^k < 4^k` 当且仅当 `k ≥ 3`。最小值 k = 3。 -/
theorem contraction_threshold (k : ℕ) : 2 * 3 ^ k < 4 ^ k ↔ 3 ≤ k := by
  constructor
  · intro h
    by_contra hk
    have hk2 : k ≤ 2 := by omega
    interval_cases k <;> norm_num at h
  · intro hk
    have key : ∀ j : ℕ, 2 * 3 ^ (j + 3) < 4 ^ (j + 3) := by
      intro j
      induction j with
      | zero => norm_num
      | succ j ih =>
        have := contract_step (j + 3) ih
        simpa [Nat.succ_eq_add_one, add_assoc] using this
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    exact key j

/-- 阈值两侧的具体数字：`k = 2` 不成立（18 > 16），`k = 3` 成立（54 < 64）。 -/
theorem contraction_threshold_min :
    ¬ (2 * 3 ^ 2 < 4 ^ 2) ∧ 2 * 3 ^ 3 < 4 ^ 3 := by norm_num

/-! ## §3 充要判据（m 项 × 宽度 k） -/
/-- **`contraction_iff`**：`m` 个宽度 `k` 的项，一轮逐项宽度记账后总界
`m·2·3^k` 严格小于 `m·4^k`，当且仅当 `m > 0` 且 `k ≥ 3`。 -/
theorem contraction_iff (m k : ℕ) :
    m * (2 * 3 ^ k) < m * 4 ^ k ↔ 0 < m ∧ 3 ≤ k := by
  constructor
  · intro h
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with hm0 | hpos
      · subst hm0; simp at h
      · exact hpos
    refine ⟨hm, ?_⟩
    by_contra hk
    have hk2 : k ≤ 2 := by omega
    have hle : 4 ^ k ≤ 2 * 3 ^ k := by
      interval_cases k <;> norm_num
    have hmono : m * 4 ^ k ≤ m * (2 * 3 ^ k) := Nat.mul_le_mul_left m hle
    omega
  · rintro ⟨hm, hk⟩
    exact Nat.mul_lt_mul_of_pos_left ((contraction_threshold k).2 hk) hm

/-- **R7 负结果的位置**：`k = 2`（m > 0）在判据的**反侧**，界严格**变大**。 -/
theorem r7_no_contraction {m : ℕ} (hm : 0 < m) : m * 4 ^ 2 < m * (2 * 3 ^ 2) := by
  have h : 4 ^ 2 < 2 * 3 ^ 2 := by norm_num
  exact Nat.mul_lt_mul_of_pos_left h hm

/-- m = 0 的边角：两边都 0，不严格小于（`contraction_iff` 里 `0 < m` 不是冗余的）。 -/
theorem contraction_zero_terms :
    ¬ (0 * (2 * 3 ^ 3) < 0 * 4 ^ 3) := by norm_num

/-! ## §4 对照表 k = 1..6 -/
-- (k, 2·3^k, 4^k, 是否收缩)
#eval (List.range 6).map fun j =>
  let k := j + 1
  (k, 2 * 3 ^ k, 4 ^ k, decide (2 * 3 ^ k < 4 ^ k))

end PvsNP.TwoRound
