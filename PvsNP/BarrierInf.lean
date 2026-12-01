/-
S2-N60 · 只要求「无穷多层大」：把 `Large` 的全称拿掉

## 这张卡做什么

`Large C`（`NaturalProofs.lean:121`）要求**每一层**（`n ≥ n₀`）都不小。
但 RW 那条屏障的实际证明只吃**一层** large（见 `AUDIT2_自然性质三件套.md` §A：
`natural_barrier_secure_dag` 里 `hL` 只在 `prU_lower_of_large` 用一次）。
所以「每一层都不小」是从没被消费的额外强度。

本文件把它弱化成 `LargeInf`：**存在无穷多个 `n` 那一层不小**（常数 `c` 固定）。
然后**拆参**重述头条：`ConstructiveWeak` + `UsefulAgainstPPoly` + `LargeInf` + 安全 ⇒ `False`。
⚠️ 不塞 `NaturalAgainstPPolyWeak`（它内含 `Large`，那样等于没拿掉）。

零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
-/
import PvsNP.BarrierFinal

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP.BarrierInf

open PvsNP.Natural
open PvsNP.DagModel
open Classical

/-! ## §1 `LargeInf`：只要求「无穷多层的某层不小」

形状照抄 `AUDIT2_自然性质三件套.md` §A 机检通过的那条：
`∃ c, ∀ N, ∃ n ≥ N, 2^(2^n) ≤ |C n| · 2^(c·n)`。
**`c` 必须固定**（§C-2：每层各自不同的 `c` 抬不到统一的 `c*`）。 -/

/-- 「某一层上不小」：层 `n` 占 `2^{-c·n}` 以上的比例。 -/
def LargeAt (C : Property) (c n : ℕ) : Prop :=
  2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n)

/-- 只要求「无穷多层不小」：存在一个固定常数 `c`，对任意门槛 `N` 都有 `n ≥ N` 使 `C` 在该层大。
这与 `Large` 的区别：**不要求 `n₀` 之后每一层都大**，只要求无穷多个（可以很稀疏）。 -/
def LargeInf (C : Property) : Prop :=
  ∃ c : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ LargeAt C c n

/-! ## §2 单层用法 -/

/-- 从 `LargeInf` 取出「某个超过门槛 `N` 且够大的那一层」（连同它的固定常数 `c`）。 -/
theorem largeInf_above {C : Property} (h : LargeInf C) (N : ℕ) :
    ∃ c : ℕ, ∃ n : ℕ, N ≤ n ∧ LargeAt C c n := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨n, hn, hL⟩ := hc N
  exact ⟨c, n, hn, hL⟩

/-- `LargeAt` 的常数可以放大：`c ≤ c'` 时同一层仍大（与 `large_at_bigger_c` 同一算术）。 -/
theorem largeAt_mono_c {C : Property} {c c' n : ℕ}
    (h : LargeAt C c n) (hc : c ≤ c') : LargeAt C c' n :=
  le_trans h
    (Nat.mul_le_mul le_rfl
      (pow_le_pow_right' (a := 2) (by norm_num) (Nat.mul_le_mul_right n hc)))

/-! ## §3 终局头条：弱判定 + 无 `m = 0` 补丁 + 只要求无穷多层大

证明与 `BarrierFinal.natural_barrier_secure_dag_layer_weak` 同一流水线，唯一差别在
「取哪一层」：那边从 `Large` 的尾巴随手取 `max N n₀`，这边从 `LargeInf` 见证的无穷多层里
取一层 `n ≥ max N 1`。取出的这一层同时满足：`≥ 1`（安全假设的 `n₀ = 1`）、
`≥ N`（`F` 在该层逃出 `C`）、在该层大（`LargeInf` 的见证）。 -/

/-- **终局头条**：`ConstructiveWeak C` + `UsefulAgainstPPoly C` + `LargeInf C`
+ 「从 `m ≥ 1` 起尺寸敏感安全」 + 任意 `P/poly` 族 ⇒ 矛盾。

**前提里没有 `Large`**：`C` 只在无穷多（可稀疏）的层上大即可。 -/
theorem natural_barrier_inf (C : Property)
    (hcon : PvsNP.BridgeOpen.ConstructiveWeak C)
    (hU : UsefulAgainstPPoly C)
    (hInf : LargeInf C)
    (hsec : ∀ c : ℕ, SecureAgainstSmallDag C c 1)
    (F : BoolSeq) (hF : F ∈ PPoly) : False := by
  -- 弱构造性 ⇒ 桥（与 `BarrierFinal` §2 同一条）。
  obtain ⟨L, k, m₀, M, p, hdec, hC⟩ := hcon
  obtain ⟨K, hbridge⟩ :=
    PvsNP.BridgeOpen.polyTimeBridge_closed_exists_weak C L k m₀ M p hdec hC
  -- usefulness ⇒ `F` 在某条尾巴上全部逃出 `C`。
  obtain ⟨N, hN⟩ := eventually_out hU hF
  -- `LargeInf` ⇒ 取一层 `n ≥ max N 1`，固定常数 `c₀`。
  obtain ⟨c₀, n, hn, hnL⟩ := largeInf_above hInf (max N 1)
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hNn : N ≤ n := le_trans (le_max_left N 1) hn
  -- 常数对齐：`c = max c₀ (K+1)`。
  set c : ℕ := max c₀ (K + 1) with hcdef
  have hc₀ : c₀ ≤ c := le_max_left _ _
  have hKc : K + 1 ≤ c := le_max_right _ _
  -- 本层大（常数放大）。
  have hlarge : LargeAt C c n := largeAt_mono_c hnL hc₀
  -- 桥 + 规模记账 ⇒ 本层判定器是 `2^(c·n)` 规模的小 DAG（只用 `n ≥ 1`）。
  have hsize : HasDagCircuitOfSize (testFn C n) (2 ^ (c * n)) :=
    PvsNP.SizeArith.hasDagCircuitOfSize_mono
      (polyTimeBridge_to_smallDag C K hbridge n hn1)
      (pow_le_pow_right' (a := 2) (by norm_num) (Nat.mul_le_mul_right n hKc))
  -- 安全假设抬高到本层（`n₀ = 1 ≤ n`）。
  have hsecn : SecureAgainstSmallDag C c n :=
    PvsNP.Natural.secure_mono (hsec c) hn1
  exact natural_barrier_secure_dag_layer
    C c n hlarge hsize hsecn (F n) (hN n hNn)

end PvsNP.BarrierInf

/-! ## 公理审计 -/

#print axioms PvsNP.BarrierInf.largeInf_above
#print axioms PvsNP.BarrierInf.largeAt_mono_c
#print axioms PvsNP.BarrierInf.natural_barrier_inf
