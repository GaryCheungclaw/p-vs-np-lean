/-
# L123 · 零预算（`m = 0`）两笔数值账：纯算术

L121 已经把 `hzeroM` 剥成一句「空输入上接受 ⟺ `RejB B []`」（`eq_nil_of_eval_zero`：
`q.eval |x| = 0` ⇒ `x = []`），剩下的只有两笔数值账（`htrace`）：

* **步数**：`T0 ≤ configCount k 3 d`，其中接受时刻 `T0 = 1 + (Σl + |l|) + 4 + N`，
  `N ≤ b + 1`（`CleanHaltsPTB` 的内层停机时刻 `t ≤ b`，`loopZero_accept_of_reject` 取 `K = t+1`）；
* **空间**：`m = 0` 全程 `space ≤ d`。

本文件**只做算术**（不造机器、不改任何已存在 `.lean`），机检以下事实：

| # | 定理 | 内容 |
|---|---|---|
| 1 | `dV6_pos` | `0 < dV6`（故 `0 ^ dV6 = 0`） |
| 2 | `S_v6_zero` | 空输入 `S 0 = dV6`（所有界塌到常数 `d`） |
| 3 | `T_v6_zero` | 空输入 `T 0 = configCount k 3 dV6` |
| 4 | `OAcceptsInSpace_mono` | 预算 `S/T` 单调（加大预算只会更容易） |
| 5 | `space_fix` | `t ≤ b`、`K+2 ≤ dV6` ⇒ `t + K + 2 ≤ dV6 + b` |
| 6 | `step_fix` | `1 ≤ k`、`K+2 ≤ dV6` ⇒ `b + K + 5 ≤ configCount k 3 (dV6 + b)` |
| 7 | `no_uniform_step` / `no_uniform_space` | 账**不能**对 `b`/`t` 一致（`d` 固定时必败） |
| 8 | `hzeroM_zero_mono_d` | 零分支：把 `d` 加大，预算只会更宽（`S 0 = d` 单调） |

## 结论（说清楚，不藏）

1. **步数账**：只要 `K + 2 ≤ dV6`（`K = 2 + Σl + |l|`），把常数从 `dV6` 换成
   `dV6 + b`（`b` 是 `CleanHaltsPTB` 的内层停机界）后，`b + K + 5 ≤ configCount k 3 (dV6+b)`
   **是纯算术、已机检**（`step_fix`）。
2. **空间账**：`m = 0` 的链空间约 `K + 2 + t`（`t` = B 在空输入上的实际停机时刻），
   `dV6` **不含 `b`**，所以 `t + K + 2 ≤ dV6` 对 `t` 不可能一致（`no_uniform_space`）。
   修法和步数一样：**`dV6` 要调，加 `b` 项**（`dV6b = dV6 + b`），此时 `space_fix` 给出
   `t + K + 2 ≤ dV6 + b`，且 `hzeroM_zero_mono_d` 保证「加大 `d` 不会破坏零分支」。

即：**两笔账都归结为同一句话「`d` 必须含 `b`」**；`dV6` 原来的值不够大，要调成
`dV6 + b`（`b := b 0`）。这不是口径问题，是本文件的机检结论。
-/

import PvsNP.SliceFamilyZeroM
import PvsNP.SliceFamilyV6

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace PvsNP
namespace SliceFamilyZeroMNum

open Polynomial
open PvsNP (OAcceptsInSpace configCount)
open PvsNP.SliceFamilyCoeffs (coeffsOf sliceMachineForAll sliceMachineForAll_S sliceMachineForAll_T)

/-! ## §1 `dV6` 在空输入上的塌缩 -/

/-- `dV6 ≥ 1`：`dV6 = normE + PspE + 1`。 -/
theorem dV6_pos (c1 csp ksp : ℕ) (tab : List Bool) :
    0 < SliceFamilyV6.dV6 c1 csp ksp tab := by
  unfold SliceFamilyV6.dV6
  omega

/-- 空输入上 `0 ^ dV6 = 0`（`dV6 ≥ 1`）。 -/
theorem pow_zero_dV6 (c1 csp ksp : ℕ) (tab : List Bool) :
    0 ^ SliceFamilyV6.dV6 c1 csp ksp tab = 0 :=
  Nat.zero_pow (by have := dV6_pos c1 csp ksp tab; omega)

/-- 空输入的空间预算塌到常数：`S 0 = dV6`。 -/
theorem S_v6_zero {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (q : ℕ[X]) (c1 csp ksp : ℕ) :
    (sliceMachineForAll B l Hof CT
        (SliceFamilyV6.dV6 c1 csp ksp (l.flatMap CodeBits.unary)) q).S 0
      = SliceFamilyV6.dV6 c1 csp ksp (l.flatMap CodeBits.unary) := by
  rw [sliceMachineForAll_S, pow_zero_dV6, Nat.zero_add]

/-- 空输入的步数预算：`T 0 = configCount k 3 dV6`。 -/
theorem T_v6_zero {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (q : ℕ[X]) (c1 csp ksp : ℕ) :
    (sliceMachineForAll B l Hof CT
        (SliceFamilyV6.dV6 c1 csp ksp (l.flatMap CodeBits.unary)) q).T 0
      = configCount (Fintype.card (SliceFamilyFront.FrontState QH QCT Qb l) + 1) 3
          (SliceFamilyV6.dV6 c1 csp ksp (l.flatMap CodeBits.unary)) := by
  rw [sliceMachineForAll_T, pow_zero_dV6, Nat.zero_add]

/-! ## §2 预算单调：加大 `S/T` 只会更容易 -/

/-- **`OAcceptsInSpace` 对预算单调**：在 `(S,T)` 内接受 ⇒ 在更大的 `(S',T')` 内接受。 -/
theorem OAcceptsInSpace_mono {k m : ℕ} (M : OTM (Fin k) (Fin m))
    (A : List Bool → Bool) {x : List Bool} {S T S' T' : ℕ}
    (hSS : S ≤ S') (hTT : T ≤ T')
    (h : OAcceptsInSpace M A x S T) : OAcceptsInSpace M A x S' T' := by
  obtain ⟨hacc, hsp⟩ := h
  have hhalt : M.toTM.halted (M.orun A T (M.oinit x)).cfg := Or.inl hacc
  have hrunT' : M.orun A T' (M.oinit x) = M.orun A T (M.oinit x) := by
    rw [show T' = T + (T' - T) by omega, OTM.orun_add]
    exact OTM.orun_of_halted M A hhalt (T' - T)
  refine ⟨?_, ?_⟩
  · rw [hrunT']; exact hacc
  · intro t ht
    by_cases hle : t ≤ T
    · exact le_trans (hsp t hle) hSS
    · have hrunT : M.orun A t (M.oinit x) = M.orun A T (M.oinit x) := by
        rw [show t = T + (t - T) by omega, OTM.orun_add]
        exact OTM.orun_of_halted M A hhalt (t - T)
      rw [hrunT]
      exact le_trans (hsp T le_rfl) hSS

/-! ## §3 `4^n ≥ n + 3`（`n ≥ 1`）—— 步数账的核心算术 -/

theorem four_pow_ge {n : ℕ} (hn : 1 ≤ n) : n + 3 ≤ 4 ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ]
      have hprev := ih (by omega : 1 ≤ k + 1)
      nlinarith [hprev]

/-! ## §4 修正后的常数 `dV6 + b` 上两笔账都是纯算术 -/

/-- 修正常数：`dV6` 加上 B 在空输入上的内层停机界 `b`。 -/
noncomputable def dV6b (c1 csp ksp : ℕ) (tab : List Bool) (b : ℕ) : ℕ :=
  SliceFamilyV6.dV6 c1 csp ksp tab + b

theorem dV6_le_dV6b (c1 csp ksp : ℕ) (tab : List Bool) (b : ℕ) :
    SliceFamilyV6.dV6 c1 csp ksp tab ≤ dV6b c1 csp ksp tab b := by
  unfold dV6b; omega

/-- **空间账**：`t ≤ b` 且 `K + 2 ≤ dV6` ⇒ `t + K + 2 ≤ dV6 + b`。
链在空输入上的空间约 `K + 2 + t`（`K` = 左侧 `K` 格 + `t` 步内 B 的游走），
`dV6 + b` 两条都盖住。 -/
theorem space_fix {K t b d : ℕ} (hK : K + 2 ≤ d) (ht : t ≤ b) :
    t + K + 2 ≤ d + b := by omega

/-- **步数账**：`1 ≤ k`、`K + 2 ≤ dV6` ⇒ `b + K + 5 ≤ configCount k 3 (dV6 + b)`。
接受时刻 `T0 = 1 + (Σl+|l|) + 4 + N ≤ b + K + 5`（`K = 2 + Σl + |l|`）。 -/
theorem step_fix {k b K dV6 : ℕ} (hk : 1 ≤ k) (hK : K + 2 ≤ dV6) :
    b + K + 5 ≤ configCount k 3 (dV6 + b) := by
  have hD : 1 ≤ dV6 + b := by omega
  have h1 : dV6 + b + 3 ≤ 4 ^ (dV6 + b) := four_pow_ge hD
  have h2 : 4 ^ (dV6 + b) ≤ configCount k 3 (dV6 + b) := by
    have h := pow_le_configCount (k := k) (m := 3) (S := dV6 + b) hk
    norm_num at h
    exact h
  omega

/-! ## §5 反证：账**不能**对 `b` / `t` 一致（`d` 固定时必败） -/

/-- **步数账对 `b` 不能一致**：若 `d` 不含 `b`，则 `b + K + 5 ≤ configCount k 3 d`
不可能对任意 `b` 成立（取 `b = configCount + 1` 即破）。这正是「`dV6` 要调、加 `b`」的形式证明。 -/
theorem no_uniform_step (k d K : ℕ) :
    ¬ ∀ b : ℕ, b + K + 5 ≤ configCount k 3 d := by
  intro h
  have := h (configCount k 3 d + 1)
  omega

/-- **空间账对 `t` 不能一致**：`t + K + 2 ≤ d` 不可能对任意停机时刻 `t` 成立。
`m = 0` 的链空间随 B 的停机时刻线性增长，故空间界必须自带 `b`（或停机时刻）。 -/
theorem no_uniform_space (K d : ℕ) :
    ¬ ∀ t : ℕ, t + K + 2 ≤ d := by
  intro h
  have := h (d + 1)
  omega

/-! ## §6 零分支：加大 `d` 不破坏预算（`S 0 = d` 单调） -/

/-- **零分支预算单调**：`1 ≤ d ≤ d'` 时，`x = []` 上在 `d` 内接受 ⇒ 在 `d'` 内接受。
（`S 0 = d`、`T 0 = configCount k 3 d`，两者都随 `d` 增大。） -/
theorem hzeroM_zero_mono_d {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (A : List Bool → Bool) (q : ℕ[X]) {d d' : ℕ}
    (hd : 1 ≤ d) (hdd : d ≤ d')
    (h : OAcceptsInSpace (sliceMachineForAll B l Hof CT d q).M A []
          ((sliceMachineForAll B l Hof CT d q).S 0)
          ((sliceMachineForAll B l Hof CT d q).T 0)) :
    OAcceptsInSpace (sliceMachineForAll B l Hof CT d' q).M A []
        ((sliceMachineForAll B l Hof CT d' q).S 0)
        ((sliceMachineForAll B l Hof CT d' q).T 0) := by
  have hM : (sliceMachineForAll B l Hof CT d q).M
      = (sliceMachineForAll B l Hof CT d' q).M := rfl
  rw [hM] at h
  have hS : (sliceMachineForAll B l Hof CT d q).S 0
      ≤ (sliceMachineForAll B l Hof CT d' q).S 0 := by
    rw [sliceMachineForAll_S, sliceMachineForAll_S,
      Nat.zero_pow (by omega : 0 < d), Nat.zero_pow (by omega : 0 < d')]
    omega
  have hT : (sliceMachineForAll B l Hof CT d q).T 0
      ≤ (sliceMachineForAll B l Hof CT d' q).T 0 := by
    rw [sliceMachineForAll_T, sliceMachineForAll_T]
    exact configCount_mono (by
      rw [Nat.zero_pow (by omega : 0 < d), Nat.zero_pow (by omega : 0 < d')]
      omega)
  exact OAcceptsInSpace_mono (sliceMachineForAll B l Hof CT d' q).M A hS hT h

end SliceFamilyZeroMNum
end PvsNP

/-! 公理审计：只应出现 `propext` / `Classical.choice` / `Quot.sound`。 -/
#print axioms PvsNP.SliceFamilyZeroMNum.dV6_pos
#print axioms PvsNP.SliceFamilyZeroMNum.S_v6_zero
#print axioms PvsNP.SliceFamilyZeroMNum.T_v6_zero
#print axioms PvsNP.SliceFamilyZeroMNum.OAcceptsInSpace_mono
#print axioms PvsNP.SliceFamilyZeroMNum.four_pow_ge
#print axioms PvsNP.SliceFamilyZeroMNum.space_fix
#print axioms PvsNP.SliceFamilyZeroMNum.step_fix
#print axioms PvsNP.SliceFamilyZeroMNum.no_uniform_step
#print axioms PvsNP.SliceFamilyZeroMNum.no_uniform_space
#print axioms PvsNP.SliceFamilyZeroMNum.hzeroM_zero_mono_d
