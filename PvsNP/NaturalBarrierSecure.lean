import PvsNP.NaturalBarrier

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

/-!
# S2-N19 · 修正版自然证明屏障（`hsize` 真的出现在证明里）

**旧的 `natural_barrier` / `natural_barrier_test` / `natural_barrier_of_useful` 不承载
Razborov–Rudich 的信息**：它们的 `hsize`（判定器规模 `≤ 2^(c·m)`）一次都没有被使用，
诚实内容只是 largeness 算术（`large ⇒ PrU ≥ 2^(-cm)` 且 `h ∉ C m ⇒ PrPoint = 0`，
故优势 `≥ 2^(-cm) > ½·2^(-cm)`）。那与「小电路」和 PRG 安全都无关。

RR 的关键恰恰是：**安全假设只对「规模 `≤ 2^(c·m)` 的电路」成立**，
而「判定器小」（`hsize`）正是让这条安全假设能作用在判定器身上的许可证。

本文件是修正版：§1 把「安全」写成尺寸敏感的形式，§2 的主定理第一步就消费 `hsize`，
§3 接 `UsefulAgainstPPoly`，§4 把旧陈述的漏洞本身机检下来（去掉尺寸限制即纯 largeness 矛盾）。
旧文件 `NaturalBarrier.lean` 一行不动，保留作为历史记录。

零 sorry / 零 admit / 零新公理；公理只许 `propext / Classical.choice / Quot.sound`。
-/

namespace PvsNP.Natural

open Classical

/-! ## 1. 尺寸敏感的「小测试」与「安全」 -/

/-- 集合 `S`（用它的真值表判定器计）有 `s` 规模的电路。
与 `testFn` 的口径逐字一致（见 `testSmall_layer`）。 -/
noncomputable def TestSmall {m : ℕ} (S : Set (BoolFn m)) (s : ℕ) : Prop :=
  HasCircuitOfSize (fun v : Fin (2 ^ m) → Bool => decide (decode v ∈ S)) s

/-- `TestSmall` 与 `hsize` 的口径对齐：`C` 在第 `m` 层的测试就是 `testFn C m`（定义上同一件事）。 -/
theorem testSmall_layer (C : Property) (m s : ℕ) :
    TestSmall (C m) s ↔ HasCircuitOfSize (testFn C m) s := Iff.rfl

/-- **尺寸敏感的安全假设**：任何规模 `≤ 2^(c·m)` 的测试 `S`，
都分辨不出「均匀函数」与「`C m` 之外的那个具体函数 `h`」。

注意这里**只对规模 `≤ 2^(c·m)` 的测试**作承诺 —— 这正是不承载 RR 信息的旧版本所缺失的限制，
也是 `hsize` 得以进入证明的原因。 -/
def SecureAgainstSmall (C : Property) (c n₀ : ℕ) : Prop :=
  ∀ m ≥ n₀, ∀ S : Set (BoolFn m), TestSmall S (2 ^ (c * m)) →
    ∀ h : BoolFn m, h ∉ C m →
      advPoint S h ≤ (1 / 2) * (1 / 2 ^ (c * m))

/-! ## 2. 修正后的主定理：`hsize` 是第一步 -/

/-- **自然证明屏障（尺寸敏感版）**。

若
* `C` 在第 `m` 层 large（`hL`，`n₀ ≤ m`）；
* `C` 的判定器规模 `≤ 2^(c·m)`（`hsize`）——**它使判定器成为「小测试」**；
* 尺寸敏感的安全假设成立（`hsec`，只对 `≤ 2^(c·m)` 的测试承诺）；
* 有一个具体函数 `h ∉ C m`（usefulness 给的，见 §3），

则矛盾。与旧版不同，`hsize` 在这里是必需的：没有它，`hsec` 无法作用到 `C m` 的判定器上。 -/
theorem natural_barrier_secure (C : Property) {c n₀ : ℕ}
    (hL : ∀ n ≥ n₀,
      2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n))
    (hsize : ∀ m, HasCircuitOfSize (testFn C m) (2 ^ (c * m)))
    (hsec : SecureAgainstSmall C c n₀)
    {m : ℕ} (hm : n₀ ≤ m) (h : BoolFn m) (havoid : h ∉ C m) : False := by
  -- ① `hsize` 的唯一用处：`C m` 的判定器本身是一个规模 `≤ 2^(c·m)` 的测试。
  have hsmall : TestSmall (C m) (2 ^ (c * m)) :=
    (testSmall_layer C m _).2 (hsize m)
  -- ② 于是尺寸敏感的安全假设可以作用在 `S := C m` 上。
  have hbound : advPoint (C m) h ≤ (1 / 2) * (1 / 2 ^ (c * m)) :=
    hsec m hm (C m) hsmall h havoid
  -- ③ largeness ⇒ 均匀侧接受概率下界。
  have hlow : (1 : ℚ) / 2 ^ (c * m) ≤ PrU C m := prU_lower_of_large C hL m hm
  -- ④ `h ∉ C m` ⇒ 生成侧为 0，故优势恰好等于均匀侧概率。
  have hadv : advPoint (C m) h = PrU C m := by
    unfold advPoint
    rw [PrFunSet_eq_PrU, PrPoint_zero_of_not_mem havoid, sub_zero,
      abs_of_nonneg (PrU_nonneg C m)]
  -- ⑤ `PrU ≥ 2^(-cm)` 与 `PrU ≤ ½·2^(-cm)` 冲突。
  rw [hadv] at hbound
  have hpos : (0 : ℚ) < 1 / 2 ^ (c * m) := by positivity
  linarith

/-! ## 3. 接 usefulness：`h ∉ C m` 由 `UsefulAgainstPPoly` 提供 -/

/-- **修正版自然证明屏障（最终形状）**：large + 判定器小 + 尺寸敏感安全 + useful against `P/poly`
⇒ 矛盾。（旧版 `natural_barrier_of_useful` 同样没用 `hsize`；这里是它的修正版。） -/
theorem natural_barrier_secure_of_useful (C : Property) {c n₀ : ℕ}
    (hL : ∀ n ≥ n₀,
      2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n))
    (hsize : ∀ m, HasCircuitOfSize (testFn C m) (2 ^ (c * m)))
    (hsec : SecureAgainstSmall C c n₀)
    (hU : UsefulAgainstPPoly C) (F : BoolSeq) (hF : F ∈ PPoly) : False := by
  obtain ⟨N, hN⟩ := eventually_out hU hF
  have hm : n₀ ≤ max N n₀ := le_max_right _ _
  exact natural_barrier_secure C hL hsize hsec hm (F (max N n₀))
    (hN (max N n₀) (le_max_left _ _))

/-! ## 4. 把漏洞本身机检下来（去掉尺寸限制 = 纯 largeness 矛盾） -/

/-- **诊断引理**：一旦**去掉**「只对规模 `≤ 2^(c·m)` 的测试承诺」这条限制，
「安全上界 + largeness + 有一个被排除的函数」就直接矛盾 —— **与电路规模完全无关**。

这就是旧 `natural_barrier` 的诚实内容，也是为什么旧陈述不承载 RR 的信息：
`hsize` 在证明里可以整个删掉。 -/
theorem pure_largeness_barrier (C : Property) {c n₀ : ℕ}
    (hL : ∀ n ≥ n₀,
      2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n))
    {m : ℕ} (hm : n₀ ≤ m) (h : BoolFn m) (havoid : h ∉ C m) :
    ¬ (advPoint (C m) h ≤ (1 / 2) * (1 / 2 ^ (c * m))) := by
  intro hb
  have hlow : (1 : ℚ) / 2 ^ (c * m) ≤ PrU C m := prU_lower_of_large C hL m hm
  have hadv : advPoint (C m) h = PrU C m := by
    unfold advPoint
    rw [PrFunSet_eq_PrU, PrPoint_zero_of_not_mem havoid, sub_zero,
      abs_of_nonneg (PrU_nonneg C m)]
  rw [hadv] at hb
  have hpos : (0 : ℚ) < 1 / 2 ^ (c * m) := by positivity
  linarith

end PvsNP.Natural

#print axioms PvsNP.Natural.natural_barrier_secure
#print axioms PvsNP.Natural.natural_barrier_secure_of_useful
#print axioms PvsNP.Natural.pure_largeness_barrier
