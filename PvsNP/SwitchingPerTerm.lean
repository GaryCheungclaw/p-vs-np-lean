/-
  PvsNP/SwitchingPerTerm.lean — §AN1：Håstad「按项条件化」的可证形状

  ## 已有机检件（本文件只引用，不重证）

  `SurvivalUnionBound` 里已经有「逐项」这条线的全部核心：

  * `survWeight_eq_pow`：单个项在随机限制下的存活概率 = `(1 - p/2)^宽度`
    —— 这就是「先固定一个项、再逐坐标独立决定是否赋值」得到的乘积形状
    （每个支撑坐标「不被杀」的三种可能合计权重 `1 - p/2`，逐坐标相乘）。
  * `badWeight_le_sum`：`坏权重 ≤ Σ_{坏项} 该项存活权重`（对项逐个求和）
    —— 即任务书的 `perTermBound`，已存在。
  * `survival_prob_le`：`坏权重 ≤ |d| · (1-p/2)^t`（全部项，指数降到阈值 t）。

  ## 本文件新增（薄壳 + 一个小实例）

  1. `badWeight_le_perTermSum`：把上面两条合成为任务书要求的显式形状
        `坏权重 ≤ Σ_{坏项 i} (1 - p/2)^{w_i}`（命名即任务书的 perTermBound）。
  2. `badWeight_le_wideCount`：wideTerms_only —— 只按「宽项」的**个数**计数：
        `坏权重 ≤ (#宽项) · (1 - p/2)^t`（#宽项 = 宽度 > t 的项数，而不是 |d|）。
  3. `badWeight_le_widthMul`：更紧的一步 —— 若所有坏项宽度**恰为 w**，则
        `坏权重 ≤ (#坏项) · (1 - p/2)^w`（指数用真实宽度，不用阈值 t）。
  4. 具体收紧实例（n=4、全部规范化宽 2 项，共 24 条；t=1、p=1/4）：
     * `ptD_perTerm_sum`：`Σ_i (1-p/2)^{w_i} = 24·(7/8)^2 = 147/8`；
     * `ptD_badWeight_le_perTerm`：`坏权重 ≤ 147/8`；
     * `ptD_badWeight_le_wide`：wide-only 界 `≤ 24·(7/8) = 21`；
     * 与 `SwitchingGap.gap_4_2` 的全局并集界 `88/3` 比较：
       `147/8 < 64/3 < 88/3`，收紧 `88/3 → 147/8`（差 `263/24 ≈ 10.96`，
       比值 `≈ 0.626`）；但 `1 < 147/8` —— **纯逐项求和仍离 1 很远**。
       这与已知的「全局并集界判死」一致：真正需要的是对「残余宽度分布」做
       条件化 + Chernoff 界（库里还没有），而不是把并集界按项再算一遍。

  零 sorry / admit / 新 axiom；不用 native_decide；未设 maxRecDepth/maxHeartbeats；
  唯一的 `decide` 只涉及 `Fin 4` 上的小型等式（无枚举爆炸）。
-/
import PvsNP.SwitchingGap

namespace PvsNP.SwitchingPerTerm

open Finset
open PvsNP.SurvivalUnionBound

set_option linter.unusedVariables false

/-! ## §1 逐项界（引用 + 薄壳合成） -/

/-- **perTermBound**（任务书形状）：坏权重 ≤ 各坏项存活权重之和
    = `Σ_{坏项 i} (1 - p/2)^{w_i}`。由 `badWeight_le_sum` + `survWeight_eq_pow` 合成。 -/
theorem badWeight_le_perTermSum {k : ℕ} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (d : List (Term k)) (t : ℕ) :
    badWeight p d t ≤ lsum (badTerms d t) (fun T => (1 - p / 2) ^ T.width) := by
  refine le_trans (badWeight_le_sum hp0 hp1 d t) ?_
  exact sum_map_le (fun T _ => le_of_eq (survWeight_eq_pow p T))

/-- **wideTerms_only**（任务书形状）：只数宽度 > t 的项：
    `坏权重 ≤ (#宽项) · (1 - p/2)^t`。 -/
theorem badWeight_le_wideCount {k : ℕ} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (d : List (Term k)) (t : ℕ) :
    badWeight p d t ≤ ((badTerms d t).length : ℚ) * (1 - p / 2) ^ t := by
  have h1 := badWeight_le_sum hp0 hp1 d t
  have h2 : lsum (badTerms d t) (fun T => survWeight p T)
      ≤ lsum (badTerms d t) (fun _ => (1 - p / 2) ^ t) :=
    sum_map_le (fun T hT => survWeight_le_pow_of_lt hp0 hp1 T (mem_badTerms.mp hT).2)
  have h3 : lsum (badTerms d t) (fun _ => (1 - p / 2) ^ t)
      = ((badTerms d t).length : ℚ) * (1 - p / 2) ^ t :=
    sum_map_const (badTerms d t) _
  calc badWeight p d t
      ≤ lsum (badTerms d t) (fun T => survWeight p T) := h1
    _ ≤ lsum (badTerms d t) (fun _ => (1 - p / 2) ^ t) := h2
    _ = ((badTerms d t).length : ℚ) * (1 - p / 2) ^ t := h3

/-- **按真实宽度收紧**：若每个坏项的宽度都恰为 `w`，指数用 `w`（比阈值 `t` 更紧，
    因为 `(1-p/2)^w ≤ (1-p/2)^t` 当 `w ≥ t`）。 -/
theorem badWeight_le_widthMul {k : ℕ} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (d : List (Term k)) (t w : ℕ)
    (hw : ∀ T ∈ badTerms d t, T.width = w) :
    badWeight p d t ≤ ((badTerms d t).length : ℚ) * (1 - p / 2) ^ w := by
  have h1 := badWeight_le_sum hp0 hp1 d t
  have hle : lsum (badTerms d t) (fun T => survWeight p T)
      ≤ lsum (badTerms d t) (fun _ => (1 - p / 2) ^ w) :=
    sum_map_le (fun T hT => by rw [survWeight_eq_pow p T, hw T hT])
  have hge : lsum (badTerms d t) (fun _ => (1 - p / 2) ^ w)
      ≤ lsum (badTerms d t) (fun T => survWeight p T) :=
    sum_map_le (fun T hT => by rw [survWeight_eq_pow p T, hw T hT])
  have h2 : lsum (badTerms d t) (fun T => survWeight p T)
      = lsum (badTerms d t) (fun _ => (1 - p / 2) ^ w) := le_antisymm hle hge
  have h3 : lsum (badTerms d t) (fun _ => (1 - p / 2) ^ w)
      = ((badTerms d t).length : ℚ) * (1 - p / 2) ^ w :=
    sum_map_const (badTerms d t) _
  calc badWeight p d t
      ≤ lsum (badTerms d t) (fun T => survWeight p T) := h1
    _ = lsum (badTerms d t) (fun _ => (1 - p / 2) ^ w) := h2
    _ = ((badTerms d t).length : ℚ) * (1 - p / 2) ^ w := h3

/-! ## §2 实例：n = 4、全部规范化宽 2 项（6 支撑 × 4 极性 = 24 条） -/

/-- 支撑 `{a,b}`（要求 `a ≠ b`）、极性 `va, vb`，支撑外取 `false`（规范化）。 -/
def mkT (a b : Fin 4) (va vb : Bool) : Term 4 :=
  { supp := {a, b}, pol := fun i => if i = a then va else if i = b then vb else false }

/-- `mkT` 的宽度恰为 2。 -/
lemma mkT_width {a b : Fin 4} (h : a ≠ b) (va vb : Bool) : (mkT a b va vb).width = 2 := by
  show ({a, b} : Finset (Fin 4)).card = 2
  exact Finset.card_pair_eq_two_iff.mpr h

/-- 全部 24 条宽 2 规范化项（与 `SwitchingGap.fullD` 同一族：6 个 2-支撑 × 4 极性）。 -/
def ptD : List (Term 4) :=
  [ mkT 0 1 false false, mkT 0 1 false true,
    mkT 0 1 true false,  mkT 0 1 true true,
    mkT 0 2 false false, mkT 0 2 false true,
    mkT 0 2 true false,  mkT 0 2 true true,
    mkT 0 3 false false, mkT 0 3 false true,
    mkT 0 3 true false,  mkT 0 3 true true,
    mkT 1 2 false false, mkT 1 2 false true,
    mkT 1 2 true false,  mkT 1 2 true true,
    mkT 1 3 false false, mkT 1 3 false true,
    mkT 1 3 true false,  mkT 1 3 true true,
    mkT 2 3 false false, mkT 2 3 false true,
    mkT 2 3 true false,  mkT 2 3 true true ]

theorem ptD_length : ptD.length = 24 := by simp [ptD]

/-- `ptD` 中每条项的宽度都是 2。 -/
theorem ptD_width {T : Term 4} (hT : T ∈ ptD) : T.width = 2 := by
  simp only [ptD, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact mkT_width (by decide) _ _

/-! ## §3 数值：逐项界 = 147/8 (= 18.375)，对比全局并集界 88/3 (≈ 29.33) -/

/-- 逐项乘积之和：`Σ_{i∈ptD} (1-(1/4)/2)^{w_i} = 24·(7/8)^2 = 147/8`。 -/
theorem ptD_perTerm_sum :
    lsum ptD (fun T => survWeight (1 / 4) T) = 147 / 8 := by
  have hle : lsum ptD (fun T => survWeight (1 / 4) T)
      ≤ lsum ptD (fun _ => (1 - (1 / 4) / 2) ^ 2) :=
    sum_map_le (fun T hT => by rw [survWeight_eq_pow (1 / 4) T, ptD_width hT])
  have hge : lsum ptD (fun _ => (1 - (1 / 4) / 2) ^ 2)
      ≤ lsum ptD (fun T => survWeight (1 / 4) T) :=
    sum_map_le (fun T hT => by rw [survWeight_eq_pow (1 / 4) T, ptD_width hT])
  have h : lsum ptD (fun T => survWeight (1 / 4) T)
      = lsum ptD (fun _ => (1 - (1 / 4) / 2) ^ 2) := le_antisymm hle hge
  rw [h, sum_map_const, ptD_length]
  norm_num

/-- 逐项界：`坏权重 ≤ 147/8`（全部坏项宽度恰为 2）。 -/
theorem ptD_badWeight_le_perTerm :
    badWeight (1 / 4) ptD 1 ≤ 147 / 8 := by
  have hp0 : (0 : ℚ) ≤ 1 / 4 := by norm_num
  have hp1 : (1 : ℚ) / 4 ≤ 1 := by norm_num
  have hw : ∀ T ∈ badTerms ptD 1, T.width = 2 := fun T hT => ptD_width (mem_badTerms.mp hT).1
  have h := badWeight_le_widthMul hp0 hp1 ptD 1 2 hw
  have hlen : ((badTerms ptD 1).length : ℚ) ≤ 24 := by
    have h1 : (badTerms ptD 1).length ≤ ptD.length := by
      unfold badTerms
      exact List.length_filter_le _ _
    have h2 : ptD.length = 24 := ptD_length
    exact_mod_cast h1.trans (le_of_eq h2)
  have hc : (0 : ℚ) ≤ (1 - (1 / 4) / 2) ^ 2 := by positivity
  have hmain : badWeight (1 / 4) ptD 1 ≤ 24 * (1 - (1 / 4) / 2) ^ 2 :=
    le_trans h (mul_le_mul_of_nonneg_right hlen hc)
  have he : 24 * (1 - (1 : ℚ) / 4 / 2) ^ 2 = 147 / 8 := by norm_num
  rw [he] at hmain
  exact hmain

/-- wideTerms_only 的数值版：`坏权重 ≤ 24·(7/8) = 21`。 -/
theorem ptD_badWeight_le_wide :
    badWeight (1 / 4) ptD 1 ≤ 24 * (1 - (1 / 4) / 2) ^ 1 := by
  have hp0 : (0 : ℚ) ≤ 1 / 4 := by norm_num
  have hp1 : (1 : ℚ) / 4 ≤ 1 := by norm_num
  have h := badWeight_le_wideCount hp0 hp1 ptD 1
  have hlen : ((badTerms ptD 1).length : ℚ) ≤ 24 := by
    have h1 : (badTerms ptD 1).length ≤ ptD.length := by
      unfold badTerms
      exact List.length_filter_le _ _
    have h2 : ptD.length = 24 := ptD_length
    exact_mod_cast h1.trans (le_of_eq h2)
  have hc : (0 : ℚ) ≤ (1 - (1 / 4) / 2) ^ 1 := by positivity
  exact le_trans h (mul_le_mul_of_nonneg_right hlen hc)

/-- 同项数（24）下，全局并集界退出的值 `24/(1+1·(1/4)/2) = 64/3`。 -/
theorem sameCount_unionBound : (24 : ℚ) / (1 + (1 : ℚ) * (1 / 4) / 2) = 64 / 3 := by
  norm_num

/-- 收紧链：`147/8 < 64/3 < 88/3`。 -/
theorem perTerm_lt_sameCount : (147 / 8 : ℚ) < 64 / 3 := by norm_num

theorem sameCount_lt_gap : (64 / 3 : ℚ) < 88 / 3 := by norm_num

/-- 与 `SwitchingGap.gap_4_2` 的 `88/3` 直接比较。 -/
theorem perTerm_lt_unionBound : (147 / 8 : ℚ) < 88 / 3 := by norm_num

/-- 差：`88/3 - 147/8 = 263/24`。 -/
theorem gap_reduction : (88 : ℚ) / 3 - 147 / 8 = 263 / 24 := by norm_num

/-- ⚠️ 但逐项界仍 > 1（仍旧真空）：这是「并集界这条路」的真实缺口，不是笔误。 -/
theorem perTerm_gt_one : (1 : ℚ) < 147 / 8 := by norm_num

theorem wide_gt_one : (1 : ℚ) < 21 := by norm_num

end PvsNP.SwitchingPerTerm
