/-
  PvsNP/TC0Barrier.lean — M2d：TC⁰ 断点的机器可检验版本

  ## 这张卡回答什么

  Williams 路线要推到 TC⁰（= `ACC⁰∘THR` 再往上的一般阈值电路），需要的原料是
  一条算法命题：

      存在 `k ≥ 1`，THR-SAT 可在 `2^n / (n+2)^k` 时间内判定。

  已知**最好**的通用做法就是暴力枚举全部 `2^n` 个赋值。本文件把
  「暴力枚举为什么不够」变成定理，而不是一句口头描述：

  * `bruteTHRSAT`：用 `THRCircuit.CircuitT` 的 `eval` 做暴力枚举的判定器；
  * `bruteTHRSAT_time`：**精确**代价 `2^n * (1 + evalCost n c)`，
    `evalCost n c = size c`（一次求值要走的门数）；
  * `brute_does_not_save`：`¬ ∃ k, ∀ n c, time n c ≤ 2^n / (n+2)^k`
    —— 暴力**不满足** `FastTHRSATAt` 的时间要求（无条件定理，
    用一个规模 1 的电路在 `n = 1` 上直接反证：`4 ≤ 1/3^k ≤ 2`）；
  * `no_brute_csatSolver`：暴力连 `WilliamsEngine.CSATSolver` 都装不进去
    （那个接口的 `saving` 字段就要求 `time ≤ 2^n/n`）；
  * `tc0_route_needs_new_algorithm`：若真的存在满足节省界的判定器，
    那它**必须不是**暴力那台（时间函数不同）。

  ## 诚实的边界（重要）

  `brute_does_not_save` 只证「暴力不行」，**不证「没有更快的」**。
  后者等价于 Williams 缺口本身，是 P vs NP 级别的公开问题。这里把它
  显式命名成 `NoFastTHRSAT : Prop` 并注「未知」，不做任何伪装。

  另外：`WilliamsTHR.FastTHRSATAt` 用的是 `WilliamsEngine.CSATSolver`，
  它多一个 `saving : time ≤ 2^n/n` 字段；本文件的 `THRSolver` 故意**去掉**
  这个字段，因为暴力恰恰不满足它 —— 这正是 `no_brute_csatSolver` 的内容。
  两者不冲突：`THRSolver` 是「判定器」，`CSATSolver` 是「判定器 + 节省」，
  而本文件证明暴力只能属于前者。

  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/

import PvsNP.THRCircuit
import PvsNP.WilliamsTHR

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP
namespace TC0Barrier

open PvsNP.THRCircuit

/-! ## §1 把 `CircuitT` 装进 `CircuitClass` -/

/-- 带阈值门的电路类：电路是 `Σ d, CircuitT n d`（深度预算作为数据携带）。

    用 `THRCircuit.CircuitT`（`GateT` 语义，含 `thrG`），而不是
    `WilliamsTHR.ThrCircuit`；两者语义相同，选前者是因为任务书要求
    「用 `GateT` 的 `eval` 做暴力」 —— 这样时间定理直接落在同一个 `eval` 上。 -/
def THRTClass : RouteWilliams3.CircuitClass where
  Circuit := fun n => Sigma (fun d => CircuitT n d)
  size := fun _ c => c.2.size
  eval := fun _ c x => c.2.eval x
  truthTable := fun n c => c.2.truthTable
  truthTable_length := fun n c => CircuitT.truthTable_length c.2

/-! ## §2 判定器接口（不含 `saving`）与暴力实例 -/

/-- THR-SAT 判定器：给答案 + 声明代价 + 正确性。**故意不含 `saving`** ——
    因为要证的就是「暴力给不出节省」，若把 `saving` 写进接口，
    暴力连实例都造不出来，定理就变成同义反复。 -/
structure THRSolver where
  decide : (n : Nat) → THRTClass.Circuit n → Bool
  time : (n : Nat) → THRTClass.Circuit n → Nat
  correct : ∀ (n : Nat) (c : THRTClass.Circuit n),
    decide n c = true ↔ RouteWilliams3.Satisfiable THRTClass n c

/-- 单次求值的门数（本文件的代价模型：`eval` 走一遍全部门）。 -/
def evalCost (n : Nat) (c : THRTClass.Circuit n) : Nat := THRTClass.size n c

/-- 暴力 THR-SAT：把全部 `2^n` 个赋值喂给 `GateT` 语义的 `eval`，
    任一为真即可满足。写法照 `AlgoFromLowerBound.bruteCSAT`。 -/
def bruteTHRSAT : THRSolver where
  decide := fun n c => (allBools n).any (fun x => THRTClass.eval n c x)
  time := fun n c => (allBools n).length * (evalCost n c + 1)
  correct := by
    intro n c
    show (allBools n).any (fun x => THRTClass.eval n c x) = true ↔ _
    rw [List.any_eq_true]
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨x, (mem_allBools n x).mp hx, he⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨x, (mem_allBools n x).mpr hx, he⟩

/-- **时间闭式**：`2^n * (1 + evalCost n c)`。 -/
theorem bruteTHRSAT_time (n : Nat) (c : THRTClass.Circuit n) :
    bruteTHRSAT.time n c = 2 ^ n * (1 + evalCost n c) := by
  show (allBools n).length * (evalCost n c + 1) = 2 ^ n * (1 + evalCost n c)
  rw [allBools_length, Nat.add_comm]

/-- 暴力至少要走 `2^n` 步（`1 + evalCost ≥ 1`）。 -/
theorem two_pow_le_bruteTime (n : Nat) (c : THRTClass.Circuit n) :
    2 ^ n ≤ bruteTHRSAT.time n c := by
  rw [bruteTHRSAT_time]
  exact Nat.le_mul_of_pos_right _ (by omega)

/-! ## §3 反例电路：规模 1，`n = 1` 时暴力走 4 步 -/

/-- 一个规模 1 的电路（一个 `andG`，操作数越界读 `false`；这里只用它的规模）。 -/
def unitCircuit : THRTClass.Circuit 1 := ⟨1, ⟨[[GateT.andG 0 0]]⟩⟩

theorem unitCircuit_size : evalCost 1 unitCircuit = 1 := by decide

theorem unitCircuit_time : bruteTHRSAT.time 1 unitCircuit = 4 := by
  rw [bruteTHRSAT_time, unitCircuit_size]
  norm_num

/-- 目标界在 `n = 1` 上 ≤ 2（对**任意** `k`，包括 `k = 0`）。 -/
theorem bound_at_one (k : Nat) : 2 ^ (1 : Nat) / (1 + 2) ^ k ≤ 2 := by
  cases k with
  | zero => norm_num
  | succ j =>
    have hge : 3 ≤ 3 ^ (j + 1) := by
      rw [pow_succ]
      have h1 : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by decide)
      omega
    have hzero : 2 ^ (1 : Nat) / (1 + 2) ^ (j + 1) = 0 := by
      rw [show 2 ^ (1 : Nat) = 2 from rfl]
      have h2 : (1 + 2) ^ (j + 1) = 3 ^ (j + 1) := by norm_num
      rw [h2]
      exact Nat.div_eq_of_lt (by omega)
    omega

/-! ## §4 主定理：暴力不满足节省界 -/

/-- **`brute_does_not_save`（无条件）**：不存在 `k` 使暴力在**所有**实例上
    达到 `2^n/(n+2)^k`。

    反证只用一台电路：`n = 1`、规模 1，暴力走 `2 * (1+1) = 4` 步，
    而界 `2/3^k ≤ 2`。 -/
theorem brute_does_not_save :
    ¬ (∃ k : Nat, ∀ (n : Nat) (c : THRTClass.Circuit n),
        bruteTHRSAT.time n c ≤ 2 ^ n / (n + 2) ^ k) := by
  rintro ⟨k, h⟩
  have h1 := h 1 unitCircuit
  rw [unitCircuit_time] at h1
  have h2 := bound_at_one k
  omega

/-- 逐指数版本（方便直接接 `FastTHRSATAt`）：对每个 `k`，暴力都不达标。 -/
theorem brute_not_fast (k : Nat) :
    ¬ (∀ (n : Nat) (c : THRTClass.Circuit n),
        bruteTHRSAT.time n c ≤ 2 ^ n / (n + 2) ^ k) := by
  intro h
  exact brute_does_not_save ⟨k, h⟩

/-! ## §5 与 `CSATSolver` 的关系：暴力装不进「节省」接口 -/

/-- **暴力不是任何 `CSATSolver` 的时间函数**：只要 `unitCircuit` 落在那台
    `CSATSolver` 的规模门槛内，且它的时间在该实例上等于暴力，就与
    `saving`（`≤ 2^n/n`）撞上 `brute_does_not_save`（`n = 1` 处 `4 vs 2`）。 -/
theorem no_brute_csatSolver (A : WilliamsEngine.CSATSolver THRTClass)
    (hlim : THRTClass.size 1 unitCircuit ≤ A.sizeLimit 1)
    (h : A.time 1 unitCircuit = bruteTHRSAT.time 1 unitCircuit) : False := by
  have hs : A.time 1 unitCircuit ≤ 2 ^ (1 : Nat) / 1 := A.saving 1 unitCircuit hlim
  rw [h, unitCircuit_time] at hs
  norm_num at hs

/-! ## §6 推论：若真有快算法，它必须是「非暴力型」 -/

/-- 本文件的 `FastTHRSATAt k`：存在一台判定器，在**所有**实例上
    达到 `2^n/(n+2)^k`。（比 `WilliamsTHR.FastTHRSATAt` 弱：没有规模门槛、
    没有 `saving` 字段 —— 因为这里只需要「时间上界」这件事本身。） -/
def FastTHRSATAt (k : Nat) : Prop :=
  ∃ A : THRSolver, ∀ (n : Nat) (c : THRTClass.Circuit n),
    A.time n c ≤ 2 ^ n / (n + 2) ^ k

/-- 「下一个缺口」的别名（对应 `WilliamsTHR.FastTHRSAT`）。 -/
def FastTHRSAT : Prop := ∃ k : Nat, FastTHRSATAt k

/-- **`NoFastTHRSAT`（未知！）**：没有任何 `k` 能让 THR-SAT 快过
    `2^n/(n+2)^k`。这正是 Williams 缺口本身，是 P vs NP 级别的公开问题；
    本文件**不**证明它，也不假设它。`brute_does_not_save` 只否定
    「暴力是那台快算法」，与它无关。 -/
def NoFastTHRSAT : Prop := ¬ FastTHRSAT

/-- **推论（条件式）**：若 `FastTHRSATAt k` 成立，则存在一台达到该界的判定器，
    且它的时间函数**不等于**暴力 —— 即「必须有非枚举型的算法」。

    无条件性说明：定理本身无额外假设；但它的前提 `FastTHRSATAt k`
    就是公开问题，不能去掉（去掉就是证明 `NoFastTHRSAT` 的反面）。
    结论里「≠ 暴力」这一半是 `brute_does_not_save` 的直接产物。 -/
theorem tc0_route_needs_new_algorithm {k : Nat} (h : FastTHRSATAt k) :
    ∃ A : THRSolver,
      (∀ (n : Nat) (c : THRTClass.Circuit n), A.time n c ≤ 2 ^ n / (n + 2) ^ k) ∧
      A.time ≠ bruteTHRSAT.time := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A, hA, ?_⟩
  intro heq
  apply brute_does_not_save
  refine ⟨k, fun n c => ?_⟩
  have hEq : A.time n c = bruteTHRSAT.time n c := by rw [heq]
  rw [← hEq]
  exact hA n c

/-! ## §7 `#eval`：n = 3、4 的暴力步数 vs 目标界 -/

/-- 表格：`(n, 暴力步数(规模 3), 2^n/(n+2), 暴力 / 界)`。
    最后一列按整数除法；理论上暴力是界的 `(1+3)(n+2) = 4(n+2)` 倍。 -/
def ratioTable : List (Nat × Nat × Nat × Nat) :=
  [3, 4].map (fun n =>
    let s := 3
    let t := 2 ^ n * (1 + s)
    let b := 2 ^ n / (n + 2)
    (n, t, b, t / b))

#eval ratioTable
#eval (List.range 3).map (fun n => 2 ^ n)          -- 枚举条数 1,2,4
#eval bruteTHRSAT.time 1 unitCircuit
#eval (2 ^ (1 : Nat) / (1 + 2) ^ 0, 2 ^ (1 : Nat) / (1 + 2) ^ 1)

/-! 实测（lean 4.35.0，2026-12-04）：
```
ratioTable = [(3, 32, 1, 32), (4, 64, 2, 32)]
bruteTHRSAT.time 1 unitCircuit = 4
(2/3^0, 2/3^1) = (2, 0)
```
即 `n = 3` 暴力 32 步 vs 界 1；`n = 4` 暴力 64 步 vs 界 2。 -/

/-! ## §8 收尾审计 -/

#print axioms bruteTHRSAT_time
#print axioms two_pow_le_bruteTime
#print axioms brute_does_not_save
#print axioms no_brute_csatSolver
#print axioms tc0_route_needs_new_algorithm

end TC0Barrier
end PvsNP
