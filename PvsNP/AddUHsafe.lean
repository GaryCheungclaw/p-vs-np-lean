/-
# D35（二）：`addU` 的有界 `hsafe`（`∀ j < addSteps p q`, 不停机）

沿用 `MulUHsafe.no_halt_upto`（停机冻结 ⟹ 端点状态非停机态即全程不停）：
`addU` 的唯一停机出口是 `2 --(读 hz, 右移)--> accept 9`，所以只需一条「只谈状态」的
倒数第二步引理 `phaseB_pred`：`run (s+1)` 之后状态是 `2`。`phaseA_p0` / `phaseA_p1`
（`AddU.lean` 已有）直接复用，不用重证。

这两条退化分支（`p = 0` / `q = 0`）D34 估的是「60–80 行体力活」，实际
（`no_halt_upto` + 一条 `phaseB_pred` + 两句算术）约 45 行。

零 sorry / 零 admit；公理 ⊆ `{propext, Quot.sound, Classical.choice}`；不改任何已存在 `.lean`。
-/
import PvsNP.AddU
import PvsNP.MulUHsafe

namespace PvsNP
namespace AddUHsafe

open PvsNP.HeadTM3
open PvsNP.AddU
open PvsNP.MulUHsafe (no_halt_upto)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2000000

/-- 相 B 的**倒数第二步**（只谈状态）：`cfH 1 (hw^s ++ hz :: L) [hz]` 走 `s+1` 步后状态是 `2`
（最后一步才是 `2 -- hz --> 9`）。 -/
theorem phaseB_pred (s : ℕ) (L : List ΓH) :
    (addU.run (s + 1) (cfH 1 (List.replicate s hw ++ hz :: L) [hz])).state = 2 := by
  rcases Nat.eq_zero_or_pos s with hs0 | hs
  · -- `s = 0`：一步左移落到 `hz` 上，状态 2
    subst hs0
    simp only [List.replicate_zero, List.nil_append]
    rw [run_one]
    rw [step_left 1 2 hz hz (by decide) (by decide) d1_hz hz L []]
    rfl
  · -- `s ≥ 1`：先左移到最右格（状态 2），再左行走过 `hw^{s-1}` 吃掉被占格
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    rw [show List.replicate (s'+1) hw ++ hz :: L = hw :: (List.replicate s' hw ++ hz :: L) from by
        rw [List.replicate_succ, List.cons_append]]
    rw [show s' + 1 + 1 = 1 + (s' + 1) from by omega, TM.run_add (m := 1), run_one]
    rw [step_left 1 2 hz hz (by decide) (by decide) d1_hz hw (List.replicate s' hw ++ hz :: L) []]
    rw [walkL_hz L s' (hz :: [])]
    rfl

/-- **`addU_hsafe`**：`addU` 从 `hw^p ++ [hx] ++ hw^q ++ [hz]` 出发，
`addSteps p q` **之前**的每一步都未停机（最后一步正好进 accept `9`）。 -/
theorem addU_hsafe (p q : ℕ) (L : List ΓH) :
    ∀ j, j < addSteps p q →
      ¬ addU.halted (addU.run j (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))) := by
  rcases Nat.eq_zero_or_pos p with hp0 | hp
  · -- `p = 0`（含 `q = 0`）
    subst hp0
    have hN : addSteps 0 q = (1 + q) + (q + 2) := by unfold addSteps; omega
    have hcomp : addU.run ((1 + q) + (q + 1)) (cfH 0 L (hx :: (List.replicate q hw ++ [hz])))
        = addU.run (q + 1) (cfH 1 (List.replicate q hw ++ hz :: L) [hz]) := by
      rw [TM.run_add (m := 1 + q), phaseA_p0 q L]
    have hpred : (addU.run ((1 + q) + (q + 1)) (cfH 0 L (hx :: (List.replicate q hw ++ [hz])))).state
        = 2 := by
      rw [hcomp]
      exact phaseB_pred q L
    have h1 : (addU.run ((1 + q) + (q + 1)) (cfH 0 L (hx :: (List.replicate q hw ++ [hz])))).state
        ≠ addU.accept := by
      rw [hpred]; show (2 : ℕ) ≠ 9; decide
    have h2 : (addU.run ((1 + q) + (q + 1)) (cfH 0 L (hx :: (List.replicate q hw ++ [hz])))).state
        ≠ addU.reject := by
      rw [hpred]; show (2 : ℕ) ≠ 99; decide
    intro j hj
    rw [hN] at hj
    exact no_halt_upto addU (cfH 0 L (hx :: (List.replicate q hw ++ [hz])))
      ((1 + q) + (q + 1)) h1 h2 j (by omega)
  · -- `p ≥ 1`
    have hN : addSteps p q = (1 + (p + q)) + ((p + q) + 2) := by unfold addSteps; omega
    have hcomp : addU.run ((1 + (p + q)) + ((p + q) + 1))
          (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))
        = addU.run ((p + q) + 1) (cfH 1 (List.replicate (p + q) hw ++ hz :: L) [hz]) := by
      rw [TM.run_add (m := 1 + (p + q)), phaseA_p1 p q L hp]
    have hpred : (addU.run ((1 + (p + q)) + ((p + q) + 1))
          (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))).state = 2 := by
      rw [hcomp]
      exact phaseB_pred (p + q) L
    have h1 : (addU.run ((1 + (p + q)) + ((p + q) + 1))
          (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))).state
        ≠ addU.accept := by
      rw [hpred]; show (2 : ℕ) ≠ 9; decide
    have h2 : (addU.run ((1 + (p + q)) + ((p + q) + 1))
          (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))).state
        ≠ addU.reject := by
      rw [hpred]; show (2 : ℕ) ≠ 99; decide
    intro j hj
    rw [hN] at hj
    exact no_halt_upto addU (cfH 0 L (List.replicate p hw ++ (hx :: (List.replicate q hw ++ [hz]))))
      ((1 + (p + q)) + ((p + q) + 1)) h1 h2 j (by omega)

end AddUHsafe
end PvsNP
