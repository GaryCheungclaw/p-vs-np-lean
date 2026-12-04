/-
  PvsNP/OptimalDepth.lean  —  M2h：**塔的最优深度**（复合深度是不是越深越好？）

  ## 这张卡要说什么（结论先说）

  任务书预期「代价先降后升 ⇒ 存在内部最优深度 `t*`」。
  **按 `SavingDecay` 的真实口径算，这个预期是错的**，本文件把这个反例
  **写成定理**并把正确形状证死：

  * `towerCost n k t = 2^n / (n+2)^(k-t)`：这就是 M2f（`ced3587`，
    `PvsNP/SavingDecay.lean`）里那张数值表的公式本身
    ——「底层节省指数 `k` 的塔叠 `t` 层 ⇒ 界 `2^n/(n+2)^(k-t)`」，
    `t ≥ k` 时按 `Nat` 减法饱和退化成 `2^n`。**没有另造公式。**

  * `towerCost_mono`（一般 `n, k`）：`towerCost n k` 关于 `t` **单调不减**。
    所以不存在「先降后升」的下降段：`no_strict_initial_drop`
    证第一步就不严格下降（`t=0` 与 `t=1` 同为 0）。

  * `no_interior_strict_min`（一般 `n, k`）：**不存在内部严格最优深度** ——
    任何 `t > 0` 都被 `t-1` 弱支配。这就是「越深越差」的一般形式。

  * `optimal_depth_is_zero`（一般 `n, k`）：闭式答案是 **`t* = 0`**，
    对所有 `n, k` 成立（`t=0` 达到最小；与 `t=1` 并列当且仅当二者同值）。

  * `exists_optimal_depth`：任务书要求的**具体点**版本 —— `n = 10, k = 4`、
    `t ≤ 6` 范围内存在 `t*` 使代价最小（取 `t* = 0`，值 0）。

  * `cost_landscape`：`n = 10, k = 4`、`t = 0..6` 的完整序列
    `0, 0, 7, 85, 1024, 1024, 1024`（机检，逐项）。

  ## 诚实边界（不把标签当结论）

  * 能说「一般」的只有 `towerCost_mono` / `no_interior_strict_min` /
    `optimal_depth_is_zero`——它们是**关于定义 `towerCost` 的算术事实**，
    不含任何未证假设，对一切 `n, k` 成立。
  * 但 `towerCost` 只是 **M2f 已证时间界的数值**，不是对任意算法的「真实运行代价」。
    因此「更深永远更差」是**在这个上界口径下**的结论；
    若换成「界 + 门数开销」等别的代价模型，形状可能不同，本文件不声称。
  * `0, 0, 7, 85, 1024, ...` 这一串是**一个参数点**（`n=10, k=4`）的机检值，
    不冒充一般序列；一般性由上面的单调性定理承担。

  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/

import PvsNP.SavingDecay

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP
namespace OptimalDepth

open PvsNP.SavingDecay

/-! ## §1 定义：与 `SavingDecay` §5 数值表同一公式 -/

/-- `t` 层塔（底层节省指数 `k`）的代价口径 = M2f 的界：
    `2^n / (n+2)^(k-t)`；`t ≥ k` 时 `k-t = 0`（`Nat` 饱和），退化为 `2^n`。 -/
def towerCost (n k t : Nat) : Nat := 2 ^ n / (n + 2) ^ (k - t)

/-! ## §2 数值地形：`n = 10, k = 4`，`t = 0..6`（机检） -/

#eval (List.range 7).map (fun t => (t, towerCost 10 4 t))

/-- 逐项机检：`n = 10, k = 4` 的代价序列 `0, 0, 7, 85, 1024, 1024, 1024`。
    **这是一个参数点**，不是一般结论。 -/
theorem cost_landscape :
    towerCost 10 4 0 = 0 ∧ towerCost 10 4 1 = 0 ∧ towerCost 10 4 2 = 7 ∧
    towerCost 10 4 3 = 85 ∧ towerCost 10 4 4 = 1024 ∧
    towerCost 10 4 5 = 1024 ∧ towerCost 10 4 6 = 1024 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [towerCost]

/-- 任务书要求的**具体点**最优深度：`n = 10, k = 4`、`t ≤ 6` 内
    存在 `t*` 使 `towerCost` 取最小（取 `t* = 0`，最小值 0）。 -/
theorem exists_optimal_depth :
    ∃ tstar : Nat, tstar ≤ 6 ∧
      ∀ t : Nat, t ≤ 6 → towerCost 10 4 tstar ≤ towerCost 10 4 t := by
  refine ⟨0, by norm_num, ?_⟩
  intro t _
  have h0 : towerCost 10 4 0 = 0 := by norm_num [towerCost]
  rw [h0]
  exact Nat.zero_le _

/-! ## §3 一般形状：单调不减 ⇒ 没有内部最优 -/

/-- **主定理（一般 `n, k`）**：`towerCost n k` 关于深度 `t` 单调不减。
    证明只用「扩张分母使商变小」：`k - t' ≤ k - t ⇒ (n+2)^(k-t') ≤ (n+2)^(k-t)`。 -/
theorem towerCost_mono (n k : Nat) : Monotone (towerCost n k) := by
  intro t t' htt
  unfold towerCost
  have h1 : k - t' ≤ k - t := by omega
  have h2 : (n + 2) ^ (k - t') ≤ (n + 2) ^ (k - t) :=
    Nat.pow_le_pow_right (by omega) h1
  exact Nat.div_le_div_left h2 (by positivity)

/-- **闭式答案（一般 `n, k`）**：`t* = 0` 就是最优深度。 -/
theorem optimal_depth_is_zero (n k : Nat) :
    ∀ t : Nat, towerCost n k 0 ≤ towerCost n k t :=
  fun t => towerCost_mono n k (Nat.zero_le t)

/-- **「越深越差」（一般 `n, k`）**：更深不减代代价。 -/
theorem deeper_is_worse (n k : Nat) {t t' : Nat} (h : t ≤ t') :
    towerCost n k t ≤ towerCost n k t' :=
  towerCost_mono n k h

/-- 任务书 `t > t* + 2` 的具体形态（`t* = 0`，故 `t ≥ 3`）：
    越过最优深度 2 层之后，代价关于深度仍单调不减。 -/
theorem deeper_is_worse_beyond (t t' : Nat) (h3 : 3 ≤ t) (htt : t ≤ t') :
    towerCost 10 4 t ≤ towerCost 10 4 t' :=
  towerCost_mono 10 4 htt

/-- **不存在内部严格最优深度（一般 `n, k`）**：
    对任何 `t > 0`，「`t` 严格优于所有深度」为假 —— 取 `t-1` 即可弱支配它。
    这正是任务书预期「内部最优点 `∃t*, ∀t`」的**反例定理**（严格版）。 -/
theorem no_interior_strict_min (n k : Nat) {t : Nat} (ht : 0 < t) :
    ¬ (∀ s : Nat, towerCost n k t < towerCost n k s) := by
  intro H
  have hprev : towerCost n k (t - 1) ≤ towerCost n k t :=
    towerCost_mono n k (by omega)
  have hlt : towerCost n k t < towerCost n k (t - 1) := H (t - 1)
  omega

/-- 任务书预期的「先降后升」在起点就被否定：第一步**不**严格下降。 -/
theorem no_strict_initial_drop : ¬ (towerCost 10 4 1 < towerCost 10 4 0) := by
  have h0 : towerCost 10 4 0 = 0 := by norm_num [towerCost]
  have h1 : towerCost 10 4 1 = 0 := by norm_num [towerCost]
  omega

/-! ## §4 第二个参数点：形状一致（排除「只有 10,4 这个点特殊」） -/

#eval (List.range 9).map (fun t => (t, towerCost 5 6 t))
#eval (List.range 6).map (fun t => (t, towerCost 20 3 t))

/-- `n = 5, k = 6` 的点也单调（用一般定理检查一次，非逐项列举）。 -/
theorem landscape_5_6_mono : ∀ t : Nat, towerCost 5 6 0 ≤ towerCost 5 6 t :=
  optimal_depth_is_zero 5 6

/-! ## §5 饱和形态（`t ≥ k` 时代价恒为 `2^n`） -/

/-- `t ≥ k`：指数饱和为 0，代价恒等于 `2^n`（此后**再深也不变**，只是更差于 `t=0`）。 -/
theorem towerCost_of_ge (n k t : Nat) (h : k ≤ t) : towerCost n k t = 2 ^ n := by
  unfold towerCost
  rw [Nat.sub_eq_zero_of_le h, pow_zero, Nat.div_one]

/-- 推论：`t = k` 时正好归零档（与 `decay_barrier` 的 `2^n` 一致）。 -/
theorem towerCost_at_k (n k : Nat) : towerCost n k k = 2 ^ n :=
  towerCost_of_ge n k k (Nat.le_refl k)

/-! ### 收尾审计（编译时自动跑） -/

#print axioms towerCost_mono
#print axioms optimal_depth_is_zero
#print axioms no_interior_strict_min
#print axioms exists_optimal_depth
#print axioms cost_landscape

end OptimalDepth
end PvsNP
