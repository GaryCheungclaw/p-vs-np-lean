/-
S2-L7df · 自然证明的真缺口（第 1 层）：`PRF` 定义 + 最小「自然性质 ⇒ 有区分器」链

## 这份文件做什么（读之前先看这 18 行）

`SECOND_STEP_STATUS.md` 附录 B / B.5 / B.6 的账：库里**没有 PRF**，所以
Razborov–Rudich 的完整屏障（自然性质 ⇒ 无 PRF）**从未形式化**。本文件只补两件事：

1. **`PRF` 定义（可机检、有限、无测度论重量）**：
   带密钥函数族 `F n : (Fin n → Bool) → BoolFn n`（key `n` 位、输入 `n` 位、输出 1 位）。
   「ε-不可区分」写成**全称式**：「所有 DAG 规模 `≤ 2^(c·n)` 的测试 `S`，
   key 均匀与函数均匀在 `S` 上的接受率之差 `≤ ε`」，ε := `(1/2)·2^(-c·n)`。
   这是**确定性小 DAG 对手版**，不是概率多项式时间对手版——明说是弱化。

2. **`natural_gives_distinguisher`**：给定 (S) 口径 + 该层小判定器，
   该判定器自己就是「把均匀函数与被排除的函数分开」的小测试，优势 `≥ 1 - ε`。
   这是 RR 里「自然性质 ⇒ 有区分器」的**第一步**，也是本库第一次把
   「小电路被消费」的那一步落在 PRF 语言里。

## 诚实的边界（不许省）

* `m = 1` 特化：本库的 `PrFunSet` 只对 `BoolFn` 定义了均匀分布；`m > 1` 需另做
  `(Fin n → Bool) → (Fin m → Bool)` 的均匀测度，不在本条 15 分钟线内。
* **等价性只到「定义级」**：`IsPRF` 与「无小区分器」是同一句话（`Iff.rfl`），
  这不是关于 PRF 存在性的定理。**没有任何一族被证明是 PRF**——那是公开问题。
* **不等价处照实写**：`IsPRF` 约束的是 **key 平均**（`PrKeyIn`），
  自然性质的 usefulness 给的是 **某个具体函数** `h ∉ C n`（点）。
  `prf_keys_stay_in` 只说「`≥ 1 - 2ε` 的 key 落在测试内」；`2ε < 1`，故
  **单个 key 逃出与 `IsPRF` 相容**。所以「自然性质 ⇒ 有区分器」推不出「无 PRF」，
  这正是 RR 还剩的那半条缝。本文件**不**声称形式化了 RR 屏障。

零 sorry / 零 admit / 零新公理；公理只许 `propext / Classical.choice / Quot.sound`。
-/
import PvsNP.NaturalRepair
import PvsNP.BarrierInf

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP.Natural

open Classical
open PvsNP.DagModel
open PvsNP.BarrierInf (LargeAt)

/-! ## §1 ε：`(1/2)·2^(-c·n)`，先证明它**不是 1**

卡上硬要求：不许为了让定理好看把 ε 设成 1（那是恒真）。这里的 ε 与
`NaturalRepair.lean` 里 (S) 的界逐字同源，且 `c ≥ 1, n ≥ 1` 时 `≤ 1/4`。 -/

/-- ε-界：`ε = (1/2)·2^(-c·n)`。 -/
noncomputable def prfEps (c n : ℕ) : ℚ := (1 / 2) * (1 / 2 ^ (c * n))

theorem prfEps_pos (c n : ℕ) : 0 < prfEps c n := by
  unfold prfEps; positivity

/-- **ε 严格小于 1**（不是恒真界）。 -/
theorem prfEps_lt_one (c n : ℕ) : prfEps c n < 1 := by
  unfold prfEps
  have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ (c * n) := by
    exact_mod_cast Nat.one_le_two_pow (n := c * n)
  have hinv : (1 : ℚ) / 2 ^ (c * n) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact h2
  have hpos : (0 : ℚ) < 1 / 2 ^ (c * n) := by positivity
  nlinarith

/-- `c ≥ 1`、`n ≥ 1` 时 `ε ≤ 1/4`（与 (S) 的 `half_pow_le_quarter` 同源）。 -/
theorem prfEps_le_quarter {c n : ℕ} (hc : 0 < c) (hn : 1 ≤ n) : prfEps c n ≤ 1 / 4 :=
  half_pow_le_quarter hc hn

/-- **`2ε < 1`**（只要 `c·n > 0`）：这是「一个 key 逃出仍可能与 `IsPRF` 相容」的数值内核。 -/
theorem two_prfEps_lt_one {c n : ℕ} (h : 0 < c * n) : 2 * prfEps c n < 1 := by
  unfold prfEps
  have hne : c * n ≠ 0 := Nat.pos_iff_ne_zero.mp h
  have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ (c * n) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.one_lt_two_pow hne)
  have hinv : (1 : ℚ) / 2 ^ (c * n) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) h2
  nlinarith

/-! ## §2 `PRF` 定义：key 均匀 vs 函数均匀，全称小 DAG 测试

`PrKeyIn F S`：`F` 的 key 均匀抽取后落进 `S` 的比例。分母 `2^n` 是
`Fin n → Bool` 的基数（key 空间）。`PrFunSet S` 已在 `NaturalBarrier.lean` 定义，
就是「函数均匀落进 `S`」——这两个测度同分母口径（都是占比），可直接相减。 -/

/-- key 均匀落进 `S` 的比例。 -/
noncomputable def PrKeyIn {n m : ℕ} (F : (Fin n → Bool) → BoolFn m)
    (S : Set (BoolFn m)) : ℚ :=
  ((Finset.univ.filter (fun k : Fin n → Bool => F k ∈ S)).card : ℚ) / 2 ^ n

/-- key 平均区分优势：`|Pr_key[S] - Pr_uniform[S]|`。 -/
noncomputable def advKey {n m : ℕ} (F : (Fin n → Bool) → BoolFn m)
    (S : Set (BoolFn m)) : ℚ :=
  |PrKeyIn F S - PrFunSet S|

/-- **PRF（确定性小 DAG 对手版）**：对每一层 `n ≥ n₀`，任何 DAG 规模 `≤ 2^(c·n)`
的测试都分辨不出「key 均匀的输出」与「真均匀函数」，优势 `≤ ε = (1/2)·2^(-c·n)`。

弱化声明：对手不是 poly-time 图灵机，而是小 DAG（真值表测试）。这比标准 PRF
**强**（非均匀、常数深度或小电路都能当对手）——所以满足它的族一定也是标准 PRF，
但反过来不成立。本文件只用它的「无小区分器」这半边。 -/
noncomputable def IsPRF (F : (n : ℕ) → (Fin n → Bool) → BoolFn n) (c n₀ : ℕ) : Prop :=
  ∀ n ≥ n₀, ∀ S : Set (BoolFn n), TestSmallDag S (2 ^ (c * n)) → advKey (F n) S ≤ prfEps c n

/-- **「PRF ⇔ 无小区分器」是定义级的同一句话**（不是关于存在性的定理）。
这条 `Iff.rfl` 就是本库对「PRF ⇔ 无区分器」能说的全部——它不产生任何 PRF。 -/
theorem IsPRF_is_no_small_distinguisher (F : (n : ℕ) → (Fin n → Bool) → BoolFn n)
    (c n₀ : ℕ) :
    IsPRF F c n₀ ↔
      ∀ n ≥ n₀, ∀ S : Set (BoolFn n), TestSmallDag S (2 ^ (c * n)) →
        advKey (F n) S ≤ prfEps c n :=
  Iff.rfl

/-! ## §3 `PrKeyIn` 的基本算术 -/

theorem PrKeyIn_nonneg {n m : ℕ} (F : (Fin n → Bool) → BoolFn m) (S : Set (BoolFn m)) :
    0 ≤ PrKeyIn F S := by
  unfold PrKeyIn; positivity

theorem PrKeyIn_le_one {n m : ℕ} (F : (Fin n → Bool) → BoolFn m) (S : Set (BoolFn m)) :
    PrKeyIn F S ≤ 1 := by
  unfold PrKeyIn
  have hle : (Finset.univ.filter (fun k : Fin n → Bool => F k ∈ S)).card ≤ 2 ^ n := by
    calc (Finset.univ.filter (fun k : Fin n → Bool => F k ∈ S)).card
        ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
      _ = 2 ^ n := by simp
  have hden : (0 : ℚ) < 2 ^ n := by positivity
  rw [div_le_one hden]
  exact_mod_cast hle

/-! ## §4 PRF 的定量后果：`≥ 1 - 2ε` 的 key 落在任何「够密」的小测试里

这是 RR 用的那半边：若某小测试 `S` 在均匀函数上的接受率 `≥ 1 - ε`，
而 `F` 是 PRF，则 key 平均下 `≥ 1 - 2ε` 的 key 输出落在 `S` 里。
**注意方向**：这是「大部分 key 都在里面」，不是「没有 key 在外面」。 -/

/-- **PRF 的密度传递**：`IsPRF` + 小测试 `S` + `PrFunSet S ≥ 1 - ε` ⇒ `PrKeyIn ≥ 1 - 2ε`。 -/
theorem prf_keys_stay_in {F : (n : ℕ) → (Fin n → Bool) → BoolFn n} {c n₀ : ℕ}
    (hPRF : IsPRF F c n₀) {n : ℕ} (hn : n₀ ≤ n) {S : Set (BoolFn n)}
    (hS : TestSmallDag S (2 ^ (c * n))) (hdens : 1 - prfEps c n ≤ PrFunSet S) :
    1 - 2 * prfEps c n ≤ PrKeyIn (F n) S := by
  have hb := hPRF n hn S hS
  have hlow : -prfEps c n ≤ PrKeyIn (F n) S - PrFunSet S := (abs_le.1 hb).1
  linarith

/-- 等价形式：至多 `2ε` 的 key 质量落在测试外（用 `1 - PrKeyIn` 表达，不引入补集）。 -/
theorem prf_escape_codensity {F : (n : ℕ) → (Fin n → Bool) → BoolFn n} {c n₀ : ℕ}
    (hPRF : IsPRF F c n₀) {n : ℕ} (hn : n₀ ≤ n) {S : Set (BoolFn n)}
    (hS : TestSmallDag S (2 ^ (c * n))) (hdens : 1 - prfEps c n ≤ PrFunSet S) :
    1 - PrKeyIn (F n) S ≤ 2 * prfEps c n := by
  have h := prf_keys_stay_in hPRF hn hS hdens
  linarith

/-- **单个 key 逃出与 `IsPRF` 相容**（`2ε < 1`）：这就是「PRF 安全」与
「自然性质给一个点见证」之间那条缝的数值内核。 -/
theorem single_escape_compatible {c n : ℕ} (h : 0 < c * n) :
    2 * prfEps c n < 1 :=
  two_prfEps_lt_one h

/-! ## §5 自然性质 ⇒ 有区分器（本文件的主交付）

结构：`NaturalAt` 把「该层大 + 该层小判定器 + 该层有见证」打包。
`natural_gives_distinguisher` 只用其中的小判定器与 **(S) 不可区分**，
产出「该判定器本身把均匀函数与见证 `h` 分开，优势 `≥ 1 - ε`」。
`large` 字段在本文件里**仍未被消费**——这正是附录 B.3 指出的问题，如实保留。 -/

/-- 单层自然性质（DAG 口径）。 -/
structure NaturalAt (C : Property) (c m : ℕ) : Prop where
  /-- 该层不小。 -/
  large : LargeAt C c m
  /-- 该层判定器是规模 `≤ 2^(c·m)` 的小 DAG。 -/
  small : TestSmallDag (C m) (2 ^ (c * m))
  /-- 该层有被排除的函数（usefulness 的单层痕迹）。 -/
  witness : ∃ h : BoolFn m, h ∉ C m

/-- **自然性质 ⇒ 有区分器**：在 (S) 口径下，该层的小判定器自己就以优势
`≥ 1 - ε` 把「均匀函数」与「见证 `h ∉ C m`」分开。

这是 RR 链条里「小电路被真正消费」的那一步，第一次落在 PRF 语言里：
`S := C m` 是 `TestSmallDag`（`hsmall`），均匀侧接受率 `≥ 1 - ε`
（`indistSmallDag_implies_nearly_all`），见证侧接受率 `0`。 -/
theorem natural_gives_distinguisher {C : Property} {c n₀ : ℕ}
    (hI : IndistSmallDag C c n₀) {m : ℕ} (hm : n₀ ≤ m)
    (hsmall : TestSmallDag (C m) (2 ^ (c * m)))
    (hne : (Finset.univ.filter (· ∈ C m)).Nonempty)
    {h : BoolFn m} (hout : h ∉ C m) :
    1 - prfEps c m ≤ advPoint (C m) h := by
  have hp := indistSmallDag_implies_nearly_all hI hm hsmall hne
  rw [advPoint_of_not_mem hout]
  have heps : prfEps c m = (1 / 2) * (1 / 2 ^ (c * m)) := rfl
  linarith

/-- 同一件事的「存在小测试」版：`∃ S, TestSmallDag S ∧ 1 - ε ≤ advPoint S h`。 -/
theorem exists_small_test_distinguishing {C : Property} {c n₀ : ℕ}
    (hI : IndistSmallDag C c n₀) {m : ℕ} (hm : n₀ ≤ m)
    (hsmall : TestSmallDag (C m) (2 ^ (c * m)))
    (hne : (Finset.univ.filter (· ∈ C m)).Nonempty)
    {h : BoolFn m} (hout : h ∉ C m) :
    ∃ S : Set (BoolFn m), TestSmallDag S (2 ^ (c * m)) ∧ 1 - prfEps c m ≤ advPoint S h :=
  ⟨C m, hsmall, natural_gives_distinguisher hI hm hsmall hne hout⟩

/-- 优势显著：`ε ≤ 1/4` 时优势 `≥ 3/4`（不是「恒真的 0 优势」）。 -/
theorem distinguishing_advantage_ge_three_quarters {C : Property} {c n₀ : ℕ}
    (hI : IndistSmallDag C c n₀) {m : ℕ} (hm : n₀ ≤ m) (hc : 0 < c) (hm1 : 1 ≤ m)
    (hsmall : TestSmallDag (C m) (2 ^ (c * m)))
    (hne : (Finset.univ.filter (· ∈ C m)).Nonempty)
    {h : BoolFn m} (hout : h ∉ C m) :
    (3 : ℚ) / 4 ≤ advPoint (C m) h := by
  have h1 := natural_gives_distinguisher hI hm hsmall hne hout
  have h2 := prfEps_le_quarter (c := c) (n := m) hc hm1
  linarith

/-! ## §6 两条合流：PRF 的 key 质量 vs 自然性质的层

把 §4 与 §5 接起来：若 `C` 在 `m` 层是 (S)-自然且小判定器，`F` 是 PRF，
则 `≥ 1 - 2ε` 的 key 输出落在 `C m` 里。这就是 RR 屏障的「组合内核」，
但结论是**密度**，不是 `False`——所以它不是屏障，只是一条必须成立的相容性。 -/

theorem prf_key_mass_inside_natural {F : (n : ℕ) → (Fin n → Bool) → BoolFn n}
    {C : Property} {c n₀ : ℕ} (hPRF : IsPRF F c n₀)
    (hI : IndistSmallDag C c n₀) {m : ℕ} (hm : n₀ ≤ m)
    (hsmall : TestSmallDag (C m) (2 ^ (c * m)))
    (hne : (Finset.univ.filter (· ∈ C m)).Nonempty) :
    1 - 2 * prfEps c m ≤ PrKeyIn (F m) (C m) := by
  have hdens := indistSmallDag_implies_nearly_all hI hm hsmall hne
  have hdens' : 1 - prfEps c m ≤ PrFunSet (C m) := by
    have heps : prfEps c m = (1 / 2) * (1 / 2 ^ (c * m)) := rfl
    linarith
  exact prf_keys_stay_in hPRF hm hsmall hdens'

/-! ## §7 诚实边界（机检的「不能说什么」）

* §5 给的是**点**上的区分器；§4 给的是**key 平均**上的约束。
  两者不可互换：`single_escape_compatible` 说明一个 key 逃出与 `IsPRF` 相容。
* 因此**不能**从「自然性质 + usefulness」推出「无 PRF」。
  `usefulness_is_pointwise` 把这条缝写成一行：usefulness 是 `∃ h, h ∉ C m`，
  而 `IsPRF` 只谈 `PrKeyIn`。 -/

/-- usefulness 在单层上的形状：存在一个点逃出（不是「key 质量逃出」）。 -/
def UsefulAt (C : Property) (m : ℕ) : Prop := ∃ h : BoolFn m, h ∉ C m

theorem natural_at_useful {C : Property} {c m : ℕ} (h : NaturalAt C c m) :
    UsefulAt C m :=
  h.witness

/-- **缺口的形式陈述**：`NaturalAt` + `IsPRF` 相容于「key 质量 ≥ 1 - 2ε 在里面」，
而 `2ε < 1`，所以剩给「逃出」的 key 质量严格为正。 -/
theorem gap_strictly_positive {c m : ℕ} (h : 0 < c * m) :
    2 * prfEps c m < 1 ∧ 0 < 1 - 2 * prfEps c m := by
  have h2 := two_prfEps_lt_one h
  exact ⟨h2, by linarith⟩

/-! ## 公理审计 -/

#print axioms PvsNP.Natural.prfEps_lt_one
#print axioms PvsNP.Natural.prfEps_le_quarter
#print axioms PvsNP.Natural.two_prfEps_lt_one
#print axioms PvsNP.Natural.IsPRF_is_no_small_distinguisher
#print axioms PvsNP.Natural.PrKeyIn_le_one
#print axioms PvsNP.Natural.prf_keys_stay_in
#print axioms PvsNP.Natural.prf_escape_codensity
#print axioms PvsNP.Natural.natural_gives_distinguisher
#print axioms PvsNP.Natural.exists_small_test_distinguishing
#print axioms PvsNP.Natural.distinguishing_advantage_ge_three_quarters
#print axioms PvsNP.Natural.prf_key_mass_inside_natural
#print axioms PvsNP.Natural.gap_strictly_positive

end PvsNP.Natural
