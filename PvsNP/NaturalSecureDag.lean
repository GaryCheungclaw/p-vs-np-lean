/-
S2-N20 · 把「尺寸敏感」修正铺到 DAG 口径与单层口径

## 这个文件在修什么（读之前先看这 8 行）

`NaturalNoGo.lean` 的 `no_single_level_natural` 与 `DagBridge.lean` 的
`natural_barrier_dag` / `no_single_level_natural_dag` **都带同一个漏洞**：安全假设
（「不可区分」）不限尺寸，于是「判定器小」这条假设在证明里被架空——定理退化成
纯 largeness 算术（`large ⇒ PrU ≥ 2^(-cm)`，`h ∉ C m ⇒ PrPoint = 0`，故优势 ≥ `2^(-cm)`），
与「小电路」和在 `≤ 2^(c·m)` 规模上成立的 PRG 安全假设都无关。
`NaturalBarrierSecure.lean` 已在公式口径修好（`TestSmall` + `SecureAgainstSmall`）。
本文件是把同一修正铺到 **DAG 口径**（§1）和 **单层口径**（§2）的版本：安全假设只对
DAG 规模 `≤ 2^(c·m)` 的测试承诺，主定理第一步就用 `hsizeD m` 把判定器认成「小测试」。
旧文件（`NaturalNoGo.lean` / `DagBridge.lean` / `NaturalBarrier.lean`）一行不动，保留作历史记录。

零 sorry / 零 admit / 零新公理；公理只许 `propext / Classical.choice / Quot.sound`。
-/
import PvsNP.NaturalBarrierSecure
import PvsNP.DagBridge

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP.Natural

open Classical
open PvsNP.DagModel

/-! ## §1 DAG 口径的尺寸敏感安全 -/

/-- DAG 口径：集合 `S` 的判定器有 `s` 规模的 DAG。
（判定器写成 `decode v ∈ S`，与 `testFn`、`TestSmall` 的口径逐字一致。） -/
noncomputable def TestSmallDag {m : ℕ} (S : Set (BoolFn m)) (s : ℕ) : Prop :=
  HasDagCircuitOfSize (fun v : Fin (2 ^ m) → Bool => decide (decode v ∈ S)) s

/-- `TestSmallDag` 与 `hsizeD` 的口径对齐：`C` 在第 `m` 层的测试就是 `testFn C m`。 -/
theorem testSmallDag_layer (C : Property) (m s : ℕ) :
    TestSmallDag (C m) s ↔ HasDagCircuitOfSize (testFn C m) s := Iff.rfl

/-- **DAG 口径的尺寸敏感安全假设**：任何 DAG 规模 `≤ 2^(c·m)` 的测试 `S`，
都分辨不出「均匀函数」与「`C m` 之外的那个具体函数 `h`」。
（注意：承诺只覆盖小 DAG —— 这正是旧版缺失的限制，也是 `hsizeD` 进入证明的原因。） -/
def SecureAgainstSmallDag (C : Property) (c n₀ : ℕ) : Prop :=
  ∀ m ≥ n₀, ∀ S : Set (BoolFn m), TestSmallDag S (2 ^ (c * m)) →
    ∀ h : BoolFn m, h ∉ C m → advPoint S h ≤ (1 / 2) * (1 / 2 ^ (c * m))

/-- **DAG 口径的自然证明屏障（尺寸敏感版）**。

证明结构照 `natural_barrier_secure` 抄，只有第 ① 步的来源不同（`hsizeD m` 经
`testSmallDag_layer` 变成 `TestSmallDag (C m) _`）；这一步**不可省**：
没有它，`hsec`（只对小 DAG 承诺）无法作用在 `C m` 的判定器上。 -/
theorem natural_barrier_secure_dag (C : Property) {c n₀ : ℕ}
    (hL : ∀ n ≥ n₀,
      2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n))
    (hsizeD : ∀ m, HasDagCircuitOfSize (testFn C m) (2 ^ (c * m)))
    (hsec : SecureAgainstSmallDag C c n₀)
    {m : ℕ} (hm : n₀ ≤ m) (h : BoolFn m) (havoid : h ∉ C m) : False := by
  -- ① `hsizeD` 的唯一用处：`C m` 的判定器本身是规模 `≤ 2^(c·m)` 的 DAG 测试。
  have hsmall : TestSmallDag (C m) (2 ^ (c * m)) :=
    (testSmallDag_layer C m _).2 (hsizeD m)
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

/-! ## §2 单层自然性质（DAG 口径 · 修正版结构体） -/

/-- **单层自然性质（DAG 版）**：在 `m` 层上 large、DAG 判定器规模 `≤ 2^(c·m)`、
并且该层存在一个被排除的函数。 -/
structure OneLevelNaturalDag (C : Property) (c m : ℕ) : Prop where
  /-- 这一层至少占 `2^{-c·m}` 的比例。 -/
  large : 2 ^ (2 ^ m) ≤ (Finset.univ.filter (· ∈ C m)).card * 2 ^ (c * m)
  /-- 这一层的判定器有 `2^(c·m)` 规模的 **DAG**。 -/
  small : HasDagCircuitOfSize (testFn C m) (2 ^ (c * m))
  /-- 这一层确有函数被排除（usefulness 在单层上的痕迹）。 -/
  witness : ∃ h : BoolFn m, h ∉ C m

/-- **单层「尺寸敏感不可区分」（DAG 版）**：只对 DAG 规模 `≤ 2^(c·m)` 的测试承诺。 -/
def IndistinguishableAtSmall (C : Property) (c m : ℕ) : Prop :=
  ∀ S : Set (BoolFn m), TestSmallDag S (2 ^ (c * m)) →
    ∀ h : BoolFn m, h ∉ C m → advPoint S h ≤ (1 / 2) * (1 / 2 ^ (c * m))

/-- **单层否证（DAG 口径 · 修正版）**：一个层上「large + 小 **DAG** 判定器 + 有被排除的
函数 + 尺寸敏感不可区分」四件事不可能同时成立。
与旧 `no_single_level_natural_dag` 的区别：`small` 经由 `TestSmallDag` 被 `hind` 真正消费
（旧版把 `hsizeD` 写成 `have _ := hsizeD` 直接丢掉）。 -/
theorem no_single_level_natural_dag (C : Property) (c m : ℕ)
    (hnat : OneLevelNaturalDag C c m) (hind : IndistinguishableAtSmall C c m) : False := by
  obtain ⟨hlarge, hsmall, ⟨h, hw⟩⟩ := hnat
  -- ① 本层判定器是小 DAG 测试（这里 `small` 是第一次、也是唯一一次被消费）。
  have htest : TestSmallDag (C m) (2 ^ (c * m)) :=
    (testSmallDag_layer C m _).2 hsmall
  -- ② 尺寸敏感不可区分作用在 `S := C m` 上。
  have hbound : advPoint (C m) h ≤ (1 / 2) * (1 / 2 ^ (c * m)) :=
    hind (C m) htest h hw
  -- ③ large ⇒ 均匀侧下界。
  have hlow : (1 : ℚ) / 2 ^ (c * m) ≤ PrU C m :=
    large_implies_large_measure (C := C) (c := c) (m := m) hlarge
  -- ④ 被排除 ⇒ 优势恰好等于均匀侧概率。
  have hadv : advPoint (C m) h = PrU C m := by
    unfold advPoint
    rw [PrFunSet_eq_PrU, PrPoint_zero_of_not_mem hw, sub_zero,
      abs_of_nonneg (PrU_nonneg C m)]
  -- ⑤ 冲突。
  rw [hadv] at hbound
  have hpos : (0 : ℚ) < 1 / 2 ^ (c * m) := by positivity
  linarith

end PvsNP.Natural

/-! ## 公理审计 -/

#print axioms PvsNP.Natural.natural_barrier_secure_dag
#print axioms PvsNP.Natural.no_single_level_natural_dag
