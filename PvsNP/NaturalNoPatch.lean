/-
S2-N50 · 把 `m = 0` 的补丁从自然证明屏障的前提里拿掉

## 两条定理的假设强弱关系（先说清楚）

* `PvsNP.BridgeClosed.no_natural_property_dag_closed`（旧，保留不动）
  `hsec : ∀ c, SecureAgainstSmallDag C c 0` —— 从 `m = 0` 起就要安全。
  因为 `natural_barrier_dag_closed` 需要 `∀ m, HasDagCircuitOfSize (testFn C m) (2^(c·m))`
  （`TestHasSmallDag` 是全 `m` 量词），而桥在 `m = 0` 只承诺 `1 + k` 规模，所以旧路线必须
  额外带一块 `h0 : HasDagCircuitOfSize (testFn C 0) 1`（`hasDagCircuitOfSize_testFn_zero`）。

* `no_natural_property_dag_closed_ge1`（本文件）
  `hsec : ∀ c, SecureAgainstSmallDag C c 1` —— 从 `m = 1` 起才要求安全。
  **假设严格更弱**：`SecureAgainstSmallDag.mono` 给出 `n₀ = 0 ⇒ n₀ = 1`，反向不成立
  （`m = 0` 那一层不再被承诺），所以新定理不能从旧的推出来，是实质收紧。
  代价：屏障必须在 `m ≥ 1` 的层上使用；`Large` 的门槛 `n₀` 可以取 `0`，于是把见证层取成
  `m := max N (max n₀ 1) ≥ 1` 即可，`m = 0` 这一层**根本不出现在证明里**，
  `h0` 那块补丁也就不是前提的一部分了。

零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext / Classical.choice / Quot.sound`。
-/
import PvsNP.BridgeClosed

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false
-- `letI := hQfin …` 必须是实例（`finMachine` 要用），但目标是命题，故关掉这条风格提示。
set_option linter.style.haveILetI false

namespace PvsNP.Natural

open Classical
open PvsNP.DagModel

/-! ## §1 安全假设对门槛 `n₀` 单调（门槛抬高 ⇒ 承诺变弱） -/

/-- **单调性**：从 `n₀` 起安全 ⇒ 从更大的 `n₀' ≥ n₀` 起也安全。

`SecureAgainstSmallDag C c n₀` 的定义是 `∀ m ≥ n₀, …`（见 `NaturalSecureDag.lean`），
所以这就是把量词的门槛往上挪：`fun m hm => h m (le_trans hle hm)`。
（同一条已在 `NaturalFinal.lean` 里以 `SecureAgainstSmallDag.mono` 出现过，这里独立补一遍，
让本文件自足。） -/
theorem secure_mono {C : Property} {c n₀ n₀' : ℕ}
    (h : SecureAgainstSmallDag C c n₀) (hle : n₀ ≤ n₀') :
    SecureAgainstSmallDag C c n₀' := by
  intro m hm S hS g hg
  exact h m (le_trans hle hm) S hS g hg

/-! ## §2 单层屏障（规模假设只在这一层给）

旧 `natural_barrier_secure_dag` 的 `hsizeD : ∀ m, HasDagCircuitOfSize (testFn C m) (2^(c·m))`
是全 `m` 量词 —— `m = 0` 那一层的唯一用途就是让这个量词闭嘴，而 `m = 0` 本身在证明里
只用一次（作用在 `C m` 上，`m` 是见证层）。把这一处改成「只在这一层给」，
全量词就消失了，`m = 0` 的补丁也随之消失。 -/

/-- **单层版自然证明屏障**：在**固定层** `m` 上，large + 判定器是小 DAG + 尺寸敏感安全
⇒ 该层不能有被排除的函数。

与 `natural_barrier_secure_dag` 的证明逐字相同，只是 `hsizeD` 换成单点 `hsize`，
`hsec` 的 `n₀` 直接取 `m`（故 `hm` 是 `le_refl`）。 -/
theorem natural_barrier_secure_dag_layer (C : Property) (c m : ℕ)
    (hlarge : 2 ^ (2 ^ m) ≤ (Finset.univ.filter (· ∈ C m)).card * 2 ^ (c * m))
    (hsize : HasDagCircuitOfSize (testFn C m) (2 ^ (c * m)))
    (hsec : SecureAgainstSmallDag C c m)
    (g : BoolFn m) (havoid : g ∉ C m) : False := by
  -- ① 本层判定器是小 DAG 测试。
  have hsmall : TestSmallDag (C m) (2 ^ (c * m)) :=
    (testSmallDag_layer C m _).2 hsize
  -- ② 安全假设作用在 `S := C m` 上。
  have hbound : advPoint (C m) g ≤ (1 / 2) * (1 / 2 ^ (c * m)) :=
    hsec m (le_refl m) (C m) hsmall g havoid
  -- ③ large ⇒ 均匀侧下界。
  have hlow : (1 : ℚ) / 2 ^ (c * m) ≤ PrU C m :=
    large_implies_large_measure (C := C) (c := c) (m := m) hlarge
  -- ④ 被排除 ⇒ 优势 = 均匀侧概率。
  have hadv : advPoint (C m) g = PrU C m := by
    unfold advPoint
    rw [PrFunSet_eq_PrU, PrPoint_zero_of_not_mem havoid, sub_zero,
      abs_of_nonneg (PrU_nonneg C m)]
  -- ⑤ 冲突。
  rw [hadv] at hbound
  have hpos : (0 : ℚ) < 1 / 2 ^ (c * m) := by positivity
  linarith

/-- **端到端（`n₀ = 1`，无 `m = 0` 补丁）**：`NaturalAgainstPPoly` + 桥 + 「从 `m ≥ 1` 起
尺寸敏感安全」⇒ 矛盾。

与 `natural_barrier_dag_closed` 的区别只有两处：
* 安全的门槛从 `0` 抬到 `1`；
* 见证层取 `m := max N (max n₀ 1) ≥ 1`，于是 `hsizeD` 只在 `m ≥ 1` 上需要，
  `testHasSmallDag_of_polyBridge` 的 `h0` 参数没有来源也不需要。 -/
theorem natural_barrier_dag_closed_ge1 (C : Property) (hNat : NaturalAgainstPPoly C) (k : ℕ)
    (hbridge : PolyTimeBridge C k)
    (hsec : ∀ c, SecureAgainstSmallDag C c 1)
    (F : BoolSeq) (hF : F ∈ PPoly) : False := by
  -- `Large` 的常数与桥的次数对齐到 `c* = max c₀ (k+1)`。
  obtain ⟨c₀, n₀, hL₀⟩ := hNat.2.1
  -- usefulness 给出一个「`C` 之外」的层门槛。
  obtain ⟨N, hN⟩ := eventually_out hNat.2.2 hF
  set c : ℕ := max c₀ (k + 1) with hcdef
  set m : ℕ := max N (max n₀ 1) with hmdef
  have hc₀ : c₀ ≤ c := le_max_left _ _
  have hkc : k + 1 ≤ c := le_max_right _ _
  have hmN : N ≤ m := le_max_left _ _
  have hmn : n₀ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  -- 关键：见证层严格 ≥ 1，`m = 0` 不在考虑范围内。
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  -- large 在 `c*` 上（`Large` 的 `c₀` 放大），门槛 `n₀` 不变。
  have hlarge : 2 ^ (2 ^ m) ≤
      (Finset.univ.filter (· ∈ C m)).card * 2 ^ (c * m) :=
    large_at_bigger_c hL₀ hc₀ m hmn
  -- 桥 + 规模记账 ⇒ 本层判定器是 `2^(c·m)` 规模的小 DAG（只用 `m ≥ 1` 的那半条）。
  have hsize : HasDagCircuitOfSize (testFn C m) (2 ^ (c * m)) :=
    PvsNP.SizeArith.hasDagCircuitOfSize_mono
      (polyTimeBridge_to_smallDag C k hbridge m hm1)
      (pow_le_pow_right' (a := 2) (by norm_num) (Nat.mul_le_mul_right m hkc))
  -- 安全假设抬高到见证层。
  have hsecm : SecureAgainstSmallDag C c m := secure_mono (hsec c) hm1
  exact natural_barrier_secure_dag_layer C c m hlarge hsize hsecm (F m) (hN m hmN)

/-- **头条定理（收紧版，无 `m = 0` 补丁）**：`NaturalAgainstPPoly` + 「从 `m ≥ 1` 起
尺寸敏感安全」+ 任意 `P/poly` 函数族 ⇒ 矛盾。

内部与 `PvsNP.BridgeClosed.no_natural_property_dag_closed` 完全同一条流水线
（`Constructive` → `L ∈ P` → 机器 → `∃ K, PolyTimeBridge C K`），
只是最后一跳换成 `natural_barrier_dag_closed_ge1`，**不再需要
`hasDagCircuitOfSize_testFn_zero`**。 -/
theorem no_natural_property_dag_closed_ge1 (C : Property) (hNat : NaturalAgainstPPoly C)
    (hsec : ∀ c : ℕ, SecureAgainstSmallDag C c 1) (F : BoolSeq) (hF : F ∈ PPoly) : False := by
  obtain ⟨L, hLP, hC⟩ := hNat.1
  obtain ⟨Q, Γ, hQfin, hQdec, hΓfin, M, hPM⟩ := hLP
  letI := hQfin
  letI := hQdec
  letI := hΓfin
  obtain ⟨p, hdec⟩ := hPM
  obtain ⟨K, hbridge⟩ :=
    PvsNP.BridgeClosed.polyTimeBridge_closed_exists C L (Fintype.card Q) (Fintype.card Γ)
      (PvsNP.BridgeClosed.finMachine M) p
      (PvsNP.BridgeClosed.decidesInTime_finMachine M L (fun n => p.eval n) hdec) hC
  exact natural_barrier_dag_closed_ge1 C hNat K hbridge hsec F hF

end PvsNP.Natural

/-! ## 公理审计 -/

#print axioms PvsNP.Natural.secure_mono
#print axioms PvsNP.Natural.natural_barrier_secure_dag_layer
#print axioms PvsNP.Natural.natural_barrier_dag_closed_ge1
#print axioms PvsNP.Natural.no_natural_property_dag_closed_ge1
