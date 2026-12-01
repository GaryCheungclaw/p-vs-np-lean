/-
S2-N56 · 把两条放宽合起来：弱判定 **且** 无 `m = 0` 补丁

## 背景（回归）

两条放宽各自独立做成了，但只能二选一：

* `BridgeWeak`（`S2-N54`）：`hdec` 弱到「只要真值表那一步算对」（`WeakDecidesInTime`），
  但证明体里仍然调 `BridgeClosed.hasDagCircuitOfSize_testFn_zero` —— `m = 0` 补丁又回来了；
* `NaturalNoPatch`（`S2-N50`）：把补丁拿掉了（见证层取 `m := max N (max n₀ 1) ≥ 1`，
  只用 `polyTimeBridge_to_smallDag … hm`），但用的是原来的强 `hdec`（`DecidesInTime`）。

本文件把两者接起来：弱判定 + 无补丁。

* §1 `natural_barrier_secure_dag_layer_weak`：单层屏障的端到端版，输入直接是桥
  （`PolyTimeBridge C K`）+ `Large` + `UsefulAgainstPPoly`；证明 = `NaturalNoPatch` 的做法
  （见证层 `≥ 1`，`m = 0` 不出现），完全不经过 `hasDagCircuitOfSize_testFn_zero`。
* §2 `no_natural_property_dag_closed_final`：头条。`hNat : NaturalAgainstPPolyWeak C`
  （构造性只要求真值表算对）+ `hsec : ∀ c, SecureAgainstSmallDag C c 1`（从 `m = 1` 起）⇒ `False`。

零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.BridgeWeak
import PvsNP.NaturalNoPatch

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP.BarrierFinal

open PvsNP.Natural
open PvsNP.DagModel
open Classical

/-! ## §1 单层屏障（端到端，见证层 `≥ 1`，不经过 `m = 0`）

与 `NaturalNoPatch.natural_barrier_dag_closed_ge1` 同一证明，只是把 `hNat` 拆成
`Large` + `UsefulAgainstPPoly`、桥由调用方直接给出——这样 §2 可以直接接上弱版桥
（`BridgeOpen.polyTimeBridge_closed_exists_weak`），无需 `DecidesInTime`。 -/
theorem natural_barrier_secure_dag_layer_weak (C : Property) (K : ℕ)
    (hL : Large C) (hU : UsefulAgainstPPoly C)
    (hbridge : PolyTimeBridge C K)
    (hsec : ∀ c : ℕ, SecureAgainstSmallDag C c 1)
    (F : BoolSeq) (hF : F ∈ PPoly) : False := by
  -- `Large` 常数与桥次数对齐到 `c* = max c₀ (K+1)`。
  obtain ⟨c₀, n₀, hL₀⟩ := hL
  -- usefulness：给出 `C` 之外的一层门槛。
  obtain ⟨N, hN⟩ := eventually_out hU hF
  set c : ℕ := max c₀ (K + 1) with hcdef
  set m : ℕ := max N (max n₀ 1) with hmdef
  have hc₀ : c₀ ≤ c := le_max_left _ _
  have hKc : K + 1 ≤ c := le_max_right _ _
  have hmN : N ≤ m := le_max_left _ _
  have hmn : n₀ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  -- 关键：见证层 `≥ 1` —— `m = 0` 这一层在证明里根本不出现。
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  -- large 在 `c*` 上（常数放大，门槛不变）。
  have hlarge : 2 ^ (2 ^ m) ≤
      (Finset.univ.filter (· ∈ C m)).card * 2 ^ (c * m) :=
    large_at_bigger_c hL₀ hc₀ m hmn
  -- 桥 + 规模记账 ⇒ 本层判定器是 `2^(c·m)` 规模的小 DAG；只用 `m ≥ 1` 的那半条算术。
  have hsize : HasDagCircuitOfSize (testFn C m) (2 ^ (c * m)) :=
    PvsNP.SizeArith.hasDagCircuitOfSize_mono
      (polyTimeBridge_to_smallDag C K hbridge m hm1)
      (pow_le_pow_right' (a := 2) (by norm_num) (Nat.mul_le_mul_right m hKc))
  -- 安全假设抬高到见证层（`n₀ = 1 ⇒ m`）。
  have hsecm : SecureAgainstSmallDag C c m := secure_mono (hsec c) hm1
  exact natural_barrier_secure_dag_layer C c m hlarge hsize hsecm (F m) (hN m hmN)

/-! ## §2 终局头条：弱判定 + 无 `m = 0` 补丁 -/

/-- **同时**要：弱判定（`NaturalAgainstPPolyWeak`，不要求 `L ∈ P`、不要求停机）
+ 安全假设从 `m ≥ 1` 起（无 `m = 0` 补丁）⇒ 任意 `P/poly` 族都塌缩成矛盾。 -/
theorem no_natural_property_dag_closed_final (C : Property)
    (hNat : PvsNP.BridgeOpen.NaturalAgainstPPolyWeak C)
    (hsec : ∀ c : ℕ, SecureAgainstSmallDag C c 1)
    (F : BoolSeq) (hF : F ∈ PPoly) : False := by
  -- 弱构造性拆出机器；`polyTimeBridge_closed_exists_weak` 只要真值表那一步算对。
  obtain ⟨L, k, m, M, p, hdec, hC⟩ := hNat.1
  obtain ⟨K, hbridge⟩ :=
    PvsNP.BridgeOpen.polyTimeBridge_closed_exists_weak C L k m M p hdec hC
  exact natural_barrier_secure_dag_layer_weak C K hNat.2.1 hNat.2.2 hbridge hsec F hF

end PvsNP.BarrierFinal

/-! ## 公理审计 -/

#print axioms PvsNP.BarrierFinal.natural_barrier_secure_dag_layer_weak
#print axioms PvsNP.BarrierFinal.no_natural_property_dag_closed_final
