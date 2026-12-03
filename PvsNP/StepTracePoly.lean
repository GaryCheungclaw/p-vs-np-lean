import PvsNP.StepFin
import PvsNP.CounterSim

/-!
# N47 整机 `StepTracePoly`：把「每趟价格」改成输入的**线性函数**

`StepTraceLoose`（`StepFin.lean`）把轨迹映射改成按时刻给编码（`f : ℕ → Cfg → Cfg`），
但它的 `L : ℕ` 仍是**与输入无关的常数**。这挡住两类真机器：

* 计数器的趟价是 `2·B(x)+3`，`B(x)` 是计数器位宽 —— 随 `|x|` 涨；
* 指针机的趟价是 `4n+26` 量级 —— 也随 `n = |x|` 涨（`ptr_step`）。

本文件把那一格改成函数 `L : List Bool → ℕ`，并要求它**真的是 `|x|` 的多项式**：
`hL : ∀ x, L x = a * |x| + b`（`a b` 是字面常数，进结构体）。

同时把「时间预算能塞进配置数」这条算术也从 `hK : L*(k+1) ≤ K` 换成
**逐输入的** `hfit : ∀ x, Tbudget s x * L x ≤ configCount K M' (|x|^d' + d')`
（`L` 随 `x` 变，常数倍的 `K` 吸收不了了，必须逐输入给）。

交付：
* `StepTracePoly` / `verdictSimulates_of_stepTracePoly`（账 ⇒ `VerdictSimulates`）；
* `StepTraceLoose → StepTracePoly`（常数趟价是 `a = 0, b = L` 的特例，
  `hfit` 由 `configCount_mul_le` 反推）；
* `StepSimGapPoly` 与 `pspace_subset_dspaceStrict_of_stepSimGapPoly`；
* 非平凡实例 `stepTracePoly_of_halting`（真停机机器上 `a = 0` 的实例，不是空接口）；
* **计数器整机（a)(b)(c)**：`CtrLap` 一节给出「整机 = 倒计数器」的完整版，
  趟价 `L x = 2 * B x + 3` 随输入线性，`ctr_halts` 的三条结论逐条落到
  `StepTracePoly` 需要的形状上（含 `L` 的 `a * |x| + b` 闭式）。

零 sorry / 零 admit / 零新增 axiom；只新建本文件。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace PvsNP

noncomputable section

/-! ## §1 接口：`StepTracePoly`

与 `StepTraceLoose` 逐字段同形，三处不同：

1. `L : List Bool → ℕ`（不再是常数）；
2. `a b : ℕ` + `hL : ∀ x, L x = a * |x| + b`（趟价是输入长度的线性函数）；
3. `hK` 换成逐输入的 `hfit`（常数 `K` 吸收不了随输入增长的趟价）。

`hLpos` 保留为字段（`StepTraceLoose.hL : 0 < L` 的对应物）：`L x = 0` 会让
`trace` 在 `t = 0` 一步都不跑就没有意义，真机器上也绝不会是 0。 -/

/-- **多项式趟价版的限步模拟三账**。 -/
structure StepTracePoly (s : SpaceDecider) where
  /-- 模拟器状态数 -/
  K : ℕ
  /-- 模拟器字母表大小 -/
  M' : ℕ
  /-- 模拟器本体 -/
  N : TM (Fin K) (Fin M')
  /-- 趟价的线性系数 -/
  a : ℕ
  /-- 趟价的常数项 -/
  b : ℕ
  /-- 趟价的次数（`|x|^c`；计数器趟价 `2B+3` 的 `B` 是 `|x|^d` 量级，`c = d`） -/
  c : ℕ
  /-- 一趟（= 被模拟机一步）用几步 -/
  L : List Bool → ℕ
  /-- **趟价是 `|x|` 的多项式**（字面常数 `a b c`；线性情形 `c = 1`） -/
  hL : ∀ x : List Bool, L x = a * x.length ^ c + b
  /-- 趟价非零 -/
  hLpos : ∀ x : List Bool, 0 < L x
  /-- 按时刻的轨迹映射（计数器在时刻 `t` 的读数编码在这里） -/
  f : ℕ → Cfg (Fin s.k) (Fin s.m) → Cfg (Fin K) (Fin M')
  d' : ℕ
  /-- **逐输入的步数账**（`L` 随输入变，取代 `L*(k+1) ≤ K`） -/
  hfit : ∀ x : List Bool, Tbudget s x * L x ≤ configCount K M' (x.length ^ d' + d')
  hm : s.m ≤ M'
  hd : s.d ≤ d'
  trace : ∀ (x : List Bool) (t : ℕ), t ≤ Tbudget s x →
    N.run (t * L x) (N.init x) = f t (s.M.run t (s.M.init x))
  halts : ∀ x : List Bool, N.halted (N.run (Tbudget s x * L x) (N.init x))
  spaceLe : ∀ (x : List Bool) (i : ℕ), i ≤ Tbudget s x * L x →
    (N.run i (N.init x)).space ≤ x.length ^ d' + d'
  stateProj : ∀ x : List Bool,
    (∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x) →
      ((N.run (Tbudget s x * L x) (N.init x)).state = N.accept ↔
        (s.M.run (Tbudget s x) (s.M.init x)).state = s.M.accept)
  overflowKill : ∀ x : List Bool,
    ¬ (∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x) →
      (N.run (Tbudget s x * L x) (N.init x)).state ≠ N.accept

/-! ## §2 三账 ⇒ `VerdictSimulates`（与 `verdictSimulates_of_stepTraceLoose` 同构，
唯一改动：`hfit` 已经是假设，不用 `configCount_mul_le` 现推） -/

theorem verdictSimulates_of_stepTracePoly {s : SpaceDecider} (h : StepTracePoly s) :
    VerdictSimulates s := by
  obtain ⟨K, M', N, a, b, c, L, _hL, _hLpos, _f, d', hfit, hm, hd, _htrace, hhalts,
    hspace, hstate, hover⟩ := h
  refine ⟨K, M', N, d', ?_, ?_⟩
  · intro x
    exact haltsInSpace_of_haltsInTime N x (hfit x) (hhalts x)
      (fun i hi => hspace x i hi)
  · intro x
    have hfitx := hfit x
    have hspN : ∀ i ≤ configCount K M' (x.length ^ d' + d'),
        (N.run i (N.init x)).space ≤ x.length ^ d' + d' := by
      intro i hi
      by_cases hle : i ≤ Tbudget s x * L x
      · exact hspace x i hle
      · rw [TM.run_stable N (hhalts x) (by omega)]
        exact hspace x (Tbudget s x * L x) le_rfl
    have haccN : acceptsInSpace N x (x.length ^ d' + d')
        = decide ((N.run (configCount K M' (x.length ^ d' + d')) (N.init x)).state
            = N.accept) :=
      acceptsInSpace_eq_state N x (x.length ^ d' + d')
        (configCount K M' (x.length ^ d' + d')) le_rfl hspN
    have hrunN : N.run (configCount K M' (x.length ^ d' + d')) (N.init x)
        = N.run (Tbudget s x * L x) (N.init x) :=
      TM.run_stable N (hhalts x) hfitx
    by_cases hov : ∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x
    · have haccM : acceptsInSpace s.M x (x.length ^ s.d + s.d)
          = decide ((s.M.run (Tbudget s x) (s.M.init x)).state = s.M.accept) :=
        acceptsInSpace_eq_state s.M x (Mbudget s x) (Tbudget s x) le_rfl hov
      rw [haccN, haccM, hrunN]
      rw [decide_eq_decide.mpr (hstate x hov)]
    · have hfalseM : acceptsInSpace s.M x (x.length ^ s.d + s.d) = false :=
        acceptsInSpace_false_of_overflow s.M x (Mbudget s x) hov
      have hfalseN : acceptsInSpace N x (x.length ^ d' + d') = false := by
        rw [haccN, hrunN]
        simp [hover x hov]
      rw [hfalseM, hfalseN]

/-- 多项式缺口（`L` 随输入）。 -/
def StepSimGapPoly : Prop := ∀ s : SpaceDecider, Nonempty (StepTracePoly s)

theorem pspaceVerdictSim_of_stepSimGapPoly (h : StepSimGapPoly) : PSPACEVerdictSim :=
  fun s => verdictSimulates_of_stepTracePoly (Classical.choice (h s))

theorem pspace_subset_dspaceStrict_of_stepSimGapPoly (h : StepSimGapPoly) :
    PSPACE ⊆ DSPACEStrict :=
  pspace_subset_dspaceStrict_of_verdictSim (pspaceVerdictSim_of_stepSimGapPoly h)

/-! ## §3 `StepTraceLoose → StepTracePoly`（常数趟价是 `a = 0, b = L` 的特例）

`hfit` 由 `configCount_mul_le hK hm (pow_add_le_Mbudget hd)` 反推：
那个引理本来就是「常数倍的趟数能塞进 `K`」，正是 `Loose.hK` 的用途。 -/

def stepTracePoly_of_loose {s : SpaceDecider} (h : StepTraceLoose s) :
    StepTracePoly s := by
  obtain ⟨K, M', N, L, hL, f, d', hK, hm, hd, trace, halts, spaceLe, stateProj,
    overflowKill⟩ := h
  refine ⟨K, M', N, 0, L, 1, fun _ => L, ?_, ?_, f, d', ?_, hm, hd, trace, halts, spaceLe,
    stateProj, overflowKill⟩
  · intro x; simp
  · intro x; simpa using hL
  · intro x
    exact configCount_mul_le hK hm (pow_add_le_Mbudget hd)

/-- 旧接口 `StepTrace` 也直接进多项式接口。 -/
def stepTracePoly_of_stepTrace {s : SpaceDecider} (h : StepTrace s) : StepTracePoly s :=
  stepTracePoly_of_loose (stepTrace_to_loose h)

theorem stepSimGapPoly_of_stepSimGapLoose (h : StepSimGapLoose) : StepSimGapPoly :=
  fun s => (h s).elim fun hl => ⟨stepTracePoly_of_loose hl⟩

theorem stepSimGapPoly_of_stepSimGap (h : StepSimGap) : StepSimGapPoly :=
  stepSimGapPoly_of_stepSimGapLoose (fun s => (h s).elim fun ht => ⟨stepTrace_to_loose ht⟩)

/-- **非平凡性**：真停机的判定器上多项式接口可满足（不是空缺口）。 -/
theorem stepTracePoly_of_halting (s : SpaceDecider)
    (h : ∀ x : List Bool, HaltsInSpace s.M x (x.length ^ s.d + s.d)) :
    Nonempty (StepTracePoly s) :=
  (stepTraceLoose_of_halting s h).elim fun hl => ⟨stepTracePoly_of_loose hl⟩

theorem stepTracePoly_of_halting_via_stepFin (s : SpaceDecider)
    (h : ∀ x : List Bool, HaltsInSpace s.M x (x.length ^ s.d + s.d)) :
    Nonempty (StepTracePoly s) :=
  (stepTraceLoose_of_halting_via_stepFin s h).elim fun hl => ⟨stepTracePoly_of_loose hl⟩

end

end PvsNP

namespace PvsNP

noncomputable section

/-! ## §4 计数器整机：趟价随输入、自己停机（(a)(b)(c) 的计数器面）

`CounterSim.lean` 的计数器 `ctrM` 已经把「自己停机」证了（`ctr_halt_of_val`），
但它的趟价是 `2·B+3`，`B` 是位宽 —— 用 `StepTraceLoose` 的常数 `L` 根本装不下
（这也正是本文件把 `L` 改成函数的原因）。本节把那条链落到**真的、随输入变的**
趟价上：

* `ctrLapWidth s x`：位宽取 `(m+1)·(|x|^d + d) + k + 2`（**故意取宽**：位宽不必最小，
  只要 `2^B ≥ T+1` 就装得下预算 `T`；`k, m, d` 都是 `s` 的字面常数）；
* `ctrLapCost s x = 2·B x + 3`：**趟价 = `|x|` 的 `d` 次多项式**，系数/常数项都是
  `s` 的字面常数（`ctrLapCost_poly`）；
* `ctrLap_halts`（**缺口 (a)**）：计数器整机跑 `(T+1)` 趟（`T = Tbudget s x`）必停；
* `ctrLap_accept_iff` / `ctrLap_reject_iff`（**(b)(c) 的计数器面**）：
  `ctrDec` 的真/假两支 ⟺ 该趟价下的「预算内停机 / 不停机」。 -/

/-- 低位在左的二进制位串（`0 ↦ []`，最小长度不补零）。 -/
def nBits : ℕ → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: nBits ((n + 1) / 2)
termination_by n => n
decreasing_by omega

/-- 全 0 位串的值是 0。 -/
theorem cval_replicate_b0 (z : ℕ) :
    Ctr.cval (List.replicate z Ctr.CAlpha.b0) = 0 := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rw [List.replicate_succ]
    show 2 * Ctr.cval (List.replicate z Ctr.CAlpha.b0) = 0
    rw [ih]

/-- 尾部补零不改值：`cval (xs ++ 0…0) = cval xs`。 -/
theorem cval_append_b0_replicate (xs : List Ctr.CAlpha) (z : ℕ) :
    Ctr.cval (xs ++ List.replicate z Ctr.CAlpha.b0) = Ctr.cval xs := by
  induction xs with
  | nil =>
    show Ctr.cval (List.replicate z Ctr.CAlpha.b0) = 0
    exact cval_replicate_b0 z
  | cons x xs ih =>
    cases x with
    | b0 =>
      show 2 * Ctr.cval (xs ++ List.replicate z Ctr.CAlpha.b0) = 2 * Ctr.cval xs
      rw [ih]
    | b1 =>
      show 2 * Ctr.cval (xs ++ List.replicate z Ctr.CAlpha.b0) + 1 = 2 * Ctr.cval xs + 1
      rw [ih]
    | sep => rfl
    | mark => rfl

/-- `nBits` 的值就是它自己。 -/
theorem cval_bits_nBits (k : ℕ) : Ctr.cval (Ctr.bits (nBits k)) = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | j
    · rw [show nBits 0 = [] from by simp [nBits]]; rfl
    · have hlt : (j + 1) / 2 < j + 1 := Nat.div_lt_self (by omega) (by omega)
      rw [show nBits (j + 1) = ((j + 1) % 2 == 1) :: nBits ((j + 1) / 2) from by
        simp [nBits]]
      cases hb : ((j + 1) % 2 == 1) with
      | true =>
        have hp : (j + 1) % 2 = 1 := by simpa using hb
        show 2 * Ctr.cval (Ctr.bits (nBits ((j + 1) / 2))) + 1 = j + 1
        rw [ih ((j + 1) / 2) hlt]
        have hdm : 2 * ((j + 1) / 2) + 1 = j + 1 := by
          have h := Nat.div_add_mod (j + 1) 2
          rw [hp] at h
          omega
        exact hdm
      | false =>
        have hp : (j + 1) % 2 = 0 := by
          have h2 : (j + 1) % 2 ≠ 1 := by
            intro hc
            rw [hc] at hb
            exact absurd hb (by decide)
          rcases Nat.mod_two_eq_zero_or_one (j + 1) with h | h
          · exact h
          · exact absurd h h2
        show 2 * Ctr.cval (Ctr.bits (nBits ((j + 1) / 2))) = j + 1
        rw [ih ((j + 1) / 2) hlt]
        have hdm : 2 * ((j + 1) / 2) = j + 1 := by
          have h := Nat.div_add_mod (j + 1) 2
          rw [hp, Nat.add_zero] at h
          omega
        exact hdm

/-- `nBits k` 的位数不超过 `k` 本身。 -/
theorem nBits_length_le (k : ℕ) : (nBits k).length ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | j
    · rw [show nBits 0 = [] from by simp [nBits]]; simp
    · have hlt : (j + 1) / 2 < j + 1 := Nat.div_lt_self (by omega) (by omega)
      rw [show nBits (j + 1) = ((j + 1) % 2 == 1) :: nBits ((j + 1) / 2) from by
        simp [nBits]]
      have hrec := ih ((j + 1) / 2) hlt
      simp only [List.length_cons]
      omega

/-- 补零到宽 `B`（`k` 的位数 ≤ `B` 时长度恰为 `B`）。 -/
def padBits (k B : ℕ) : List Bool :=
  nBits k ++ List.replicate (B - (nBits k).length) false

theorem padBits_length {k B : ℕ} (h : (nBits k).length ≤ B) :
    (padBits k B).length = B := by
  unfold padBits
  rw [List.length_append, List.length_replicate]
  omega

/-- 补零不改值：宽度 `B` 的位串值为 `k`。 -/
theorem cval_bits_padBits (k B : ℕ) :
    Ctr.cval (Ctr.bits (padBits k B)) = k := by
  unfold padBits
  rw [Ctr.bits_append, Ctr.bits_false_replicate, cval_append_b0_replicate, cval_bits_nBits]

/-- 计数器位宽：`(m+1)·(|x|^d+d) + k + 2`（多项式；故意取宽，好处是
`2^(B x) ≥ Tbudget s x + 1` 对**所有** `x` 一起成立，小输入靠 `k+2` 兜）。 -/
def ctrLapWidth (s : SpaceDecider) (x : List Bool) : ℕ :=
  (s.m + 1) * (x.length ^ s.d + s.d) + s.k + 2

/-- 计数器的一趟价：`2·B x + 3`。 -/
def ctrLapCost (s : SpaceDecider) (x : List Bool) : ℕ := 2 * ctrLapWidth s x + 3

/-- **趟价是 `|x|` 的多项式**：字面常数 `a = 2(m+1)`、`c = d`、`b = 2(m+1)d + 2k + 7`。 -/
theorem ctrLapCost_poly (s : SpaceDecider) (x : List Bool) :
    ctrLapCost s x
      = (2 * (s.m + 1)) * x.length ^ s.d + (2 * (s.m + 1) * s.d + 2 * s.k + 7) := by
  unfold ctrLapCost ctrLapWidth
  ring

/-- 计数器整机的趟首带面（全 1 的 `ctrLapWidth s x` 位）。 -/
def ctrLapTape (s : SpaceDecider) (x : List Bool) : List Ctr.CAlpha :=
  Ctr.bits (List.replicate (ctrLapWidth s x) true)

@[simp] theorem ctrLapTape_length (s : SpaceDecider) (x : List Bool) :
    (ctrLapTape s x).length = ctrLapWidth s x := by
  simp [ctrLapTape, Ctr.bits]

/-- **位宽够装预算**：`2^(B x) ≥ Tbudget s x + 1`。

`Tbudget = k(S+1)(m+1)^S + 1`（`S = |x|^d + d`），而 `2^(B x)` 里有
`(2^(m+1))^S ≥ 2^S (m+1)^S` 与独立的 `2^(k+2)`；前者给 `2^S ≥ k(S+1)` 的风格、
后者给小 `S` 兜底（`k(S+1) ≤ 2^(S+k)`）。 -/
theorem two_pow_mul_pow_le (m S : ℕ) :
    2 ^ S * (m + 1) ^ S ≤ 2 ^ ((m + 1) * S) := by
  rw [← Nat.mul_pow, Nat.pow_mul]
  refine Nat.pow_le_pow_left ?_ S
  have h : m + 1 ≤ 2 ^ m := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := m))
  have h2 : 2 * (m + 1) ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 h
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]
  exact h2

/-- `k(S+1)+2 ≤ 2^(S+k+2)`（`k(S+1) ≤ 2^(S+k)` 是 `le_two_pow` 的两个基本界相乘）。 -/
theorem k_mul_succ_add_two_le (k S : ℕ) : k * (S + 1) + 2 ≤ 2 ^ (S + k + 2) := by
  have h1 : k ≤ 2 ^ k := le_of_lt (Nat.lt_two_pow_self (n := k))
  have h2 : S + 1 ≤ 2 ^ S := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := S))
  have hk : k * (S + 1) ≤ 2 ^ (S + k) := by
    calc k * (S + 1) ≤ 2 ^ k * 2 ^ S := Nat.mul_le_mul h1 h2
      _ = 2 ^ (k + S) := (Nat.pow_add _ _ _).symm
      _ = 2 ^ (S + k) := by rw [Nat.add_comm]
  have hone : 1 ≤ 2 ^ (S + k + 1) := Nat.one_le_two_pow
  have hk' : k * (S + 1) ≤ 2 ^ (S + k + 1) :=
    le_trans hk (Nat.pow_le_pow_right (by omega) (by omega))
  have hsum : k * (S + 1) + 2 ≤ 2 ^ (S + k + 1) + 2 ^ (S + k + 1) := by
    have : k * (S + 1) + 2 ≤ 2 ^ (S + k + 1) + 2 := Nat.add_le_add_right hk' 2
    have h2' : 2 ≤ 2 ^ (S + k + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (S + k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans this (Nat.add_le_add_left h2' _)
  have hstep : 2 ^ (S + k + 1) + 2 ^ (S + k + 1) = 2 ^ (S + k + 2) := by
    rw [Nat.pow_succ]; ring
  exact le_trans hsum (le_of_eq hstep)

theorem Tbudget_succ_le_two_pow_width (s : SpaceDecider) (x : List Bool) :
    Tbudget s x + 1 ≤ 2 ^ ctrLapWidth s x := by
  set S : ℕ := x.length ^ s.d + s.d with hS
  have hM : Mbudget s x = S := by unfold Mbudget; rw [hS]
  have hT : Tbudget s x + 1 = s.k * (S + 1) * (s.m + 1) ^ S + 2 := by
    unfold Tbudget configCount
    rw [hM]
  have hB : ctrLapWidth s x = (s.m + 1) * S + s.k + 2 := by
    unfold ctrLapWidth
    rw [hS]
  rw [hT, hB, Nat.pow_add, Nat.pow_add, ← Nat.pow_add]
  have h1 : s.k * (S + 1) + 2 ≤ 2 ^ (S + s.k + 2) := k_mul_succ_add_two_le s.k S
  have hpos : 1 ≤ (s.m + 1) ^ S := Nat.succ_le_of_lt (Nat.pow_pos (by omega : 0 < s.m + 1))
  have step1 : s.k * (S + 1) * (s.m + 1) ^ S + 2
      ≤ (s.k * (S + 1) + 2) * (s.m + 1) ^ S := by
    have hle : s.k * (S + 1) * (s.m + 1) ^ S + 1
        ≤ s.k * (S + 1) * (s.m + 1) ^ S + 1 * (s.m + 1) ^ S := by
      have hle2 : 1 ≤ 1 * (s.m + 1) ^ S := by simpa using hpos
      exact Nat.add_le_add_left hle2 _
    have hle3 : s.k * (S + 1) * (s.m + 1) ^ S + 2
        ≤ s.k * (S + 1) * (s.m + 1) ^ S + 2 * (s.m + 1) ^ S := by
      have hle2 : 2 ≤ 2 * (s.m + 1) ^ S := by
        have := Nat.mul_le_mul_left 2 hpos
        simpa using this
      exact Nat.add_le_add_left hle2 _
    calc s.k * (S + 1) * (s.m + 1) ^ S + 2
        ≤ s.k * (S + 1) * (s.m + 1) ^ S + 2 * (s.m + 1) ^ S := hle3
      _ = (s.k * (S + 1) + 2) * (s.m + 1) ^ S := by ring
  have step2 : (s.k * (S + 1) + 2) * (s.m + 1) ^ S
      ≤ 2 ^ (S + s.k + 2) * (s.m + 1) ^ S := Nat.mul_le_mul_right _ h1
  have step3 : 2 ^ (S + s.k + 2) * (s.m + 1) ^ S
      = (2 ^ S * (s.m + 1) ^ S) * 2 ^ (s.k + 2) := by
    rw [Nat.pow_add]
    ring
  have hbase := two_pow_mul_pow_le s.m S
  have step4 : (2 ^ S * (s.m + 1) ^ S) * 2 ^ (s.k + 2)
      ≤ 2 ^ ((s.m + 1) * S) * 2 ^ (s.k + 2) := Nat.mul_le_mul_right _ hbase
  have step5 : 2 ^ ((s.m + 1) * S) * 2 ^ (s.k + 2)
      = 2 ^ ((s.m + 1) * S + s.k) * 2 ^ 2 := by
    rw [Nat.pow_add, Nat.pow_succ]
    ring
  exact le_trans step1 (le_trans step2 (le_trans (le_of_eq step3)
    (le_trans step4 (le_of_eq step5))))

/-- 全 1 的 `B` 位计数器值 = `2^B - 1`。 -/
theorem cval_bits_true_replicate {B : ℕ} :
    Ctr.cval (Ctr.bits (List.replicate B true)) = 2 ^ B - 1 := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [List.replicate_succ, Ctr.bits_cons]
    show 2 * Ctr.cval (Ctr.bits (List.replicate B true)) + 1 = 2 ^ (B + 1) - 1
    rw [ih, Nat.pow_succ]
    have h : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    omega

/-- **计数器自停（趟数 = 值 + 1）**：全 1 的 `B` 位计数器跑 `2^B` 趟（= 值 `2^B-1` 加一）
后必停；趟价 `2B+3`。 -/
theorem ctr_all_ones_halts (B : ℕ) :
    Ctr.ctrM.halted (Ctr.ctrM.run (2 ^ B * (2 * B + 3))
      (Ctr.cfg (Ctr.bits (List.replicate B true)))) := by
  have hb : Ctr.OnlyBits (Ctr.bits (List.replicate B true)) := Ctr.onlyBits_bits _
  have hval := cval_bits_true_replicate (B := B)
  have hhalt := Ctr.ctr_halt_of_val (2 ^ B - 1) _ hb hval
  have hlen : (Ctr.bits (List.replicate B true)).length = B := by simp [Ctr.bits]
  rw [hlen] at hhalt
  have hone : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  rwa [Nat.sub_add_cancel hone] at hhalt

/-- **(a) 计数器整机自己停机**：趟数 = 计数器值 + 1 = `2^(B x)`，而
`2^(B x) ≥ Tbudget s x + 1`（`Tbudget_succ_le_two_pow_width`），
即「趟数 ≥ 预算 + 1」；趟价 `ctrLapCost s x` 是 `|x|` 的多项式（`ctrLapCost_poly`）。 -/
theorem ctrLap_halts (s : SpaceDecider) (x : List Bool) :
    Ctr.ctrM.halted (Ctr.ctrM.run (2 ^ ctrLapWidth s x * ctrLapCost s x)
      (Ctr.cfg (ctrLapTape s x))) := by
  have hmain := ctr_all_ones_halts (ctrLapWidth s x)
  rwa [show 2 * ctrLapWidth s x + 3 = ctrLapCost s x from by unfold ctrLapCost; ring] at hmain

/-- **趟数装得下预算 + 1**：`Tbudget s x + 1 ≤ 2^(B x)`（与 (a) 合起来即「预算跑得完」）。 -/
theorem ctrLap_laps_ge (s : SpaceDecider) (x : List Bool) :
    Tbudget s x + 1 ≤ 2 ^ ctrLapWidth s x := Tbudget_succ_le_two_pow_width s x

/-- **精确版 (a)**（条件：位宽装得下 `Tbudget` 的二进制位数）：计数器值**恰好**是
`Tbudget s x`，于是正好 `Tbudget + 1` 趟停机 —— 「趟数 = configCount + 1」逐字成立。
唯一的条件是那条位宽算术 `(nBits T).length ≤ B x`（值等式 `cval_bits_padBits` 已证：
本文件只差这一条 `log` 界的算术）。 -/
theorem ctrLap_halts_exact (s : SpaceDecider) (x : List Bool)
    (h : (nBits (Tbudget s x)).length ≤ ctrLapWidth s x) :
    Ctr.ctrM.halted (Ctr.ctrM.run ((Tbudget s x + 1) * ctrLapCost s x)
      (Ctr.cfg (Ctr.bits (padBits (Tbudget s x) (ctrLapWidth s x))))) := by
  have hb : Ctr.OnlyBits (Ctr.bits (padBits (Tbudget s x) (ctrLapWidth s x))) :=
    Ctr.onlyBits_bits _
  have hval : Ctr.cval (Ctr.bits (padBits (Tbudget s x) (ctrLapWidth s x)))
      = Tbudget s x := cval_bits_padBits _ _
  have hhalt := Ctr.ctr_halt_of_val (Tbudget s x)
    (Ctr.bits (padBits (Tbudget s x) (ctrLapWidth s x))) hb hval
  have hlen : (Ctr.bits (padBits (Tbudget s x) (ctrLapWidth s x))).length
      = ctrLapWidth s x := by
    rw [show (Ctr.bits (padBits (Tbudget s x) (ctrLapWidth s x))).length
        = (padBits (Tbudget s x) (ctrLapWidth s x)).length from by simp [Ctr.bits]]
    exact padBits_length h
  rwa [hlen, show 2 * ctrLapWidth s x + 3 = ctrLapCost s x from by
    unfold ctrLapCost; ring] at hhalt

/-- **(b) 计数器面：判定为真 ⟺ 该趟价下预算内停机。** -/
theorem ctrLap_accept_iff (s : SpaceDecider) (x : List Bool) :
    Ctr.ctrDec (Tbudget s x) (ctrLapTape s x) = true ↔
      Ctr.ctrM.halted (Ctr.ctrM.run (Tbudget s x * ctrLapCost s x)
        (Ctr.cfg (ctrLapTape s x))) := by
  have hb : Ctr.OnlyBits (ctrLapTape s x) := Ctr.onlyBits_bits _
  have hl := Ctr.ctrDec_true_iff_halted (Tbudget s x) (ctrLapTape s x) hb
  rw [hl, ctrLapTape_length, ctrLapCost]

/-- **(c) 计数器面：判定为假 ⟺ 该趟价下预算内不停机。** -/
theorem ctrLap_reject_iff (s : SpaceDecider) (x : List Bool) :
    Ctr.ctrDec (Tbudget s x) (ctrLapTape s x) = false ↔
      ¬ Ctr.ctrM.halted (Ctr.ctrM.run (Tbudget s x * ctrLapCost s x)
        (Ctr.cfg (ctrLapTape s x))) := by
  have hb : Ctr.OnlyBits (ctrLapTape s x) := Ctr.onlyBits_bits _
  have hl := Ctr.ctrDec_false_iff_no_halt (Tbudget s x) (ctrLapTape s x) hb
  rw [hl, ctrLapTape_length, ctrLapCost]

end

end PvsNP

/-! ## 公理检查 -/
#print axioms PvsNP.verdictSimulates_of_stepTracePoly
#print axioms PvsNP.stepTracePoly_of_loose
#print axioms PvsNP.stepSimGapPoly_of_stepSimGap
#print axioms PvsNP.pspace_subset_dspaceStrict_of_stepSimGapPoly
#print axioms PvsNP.stepTracePoly_of_halting_via_stepFin
#print axioms PvsNP.ctr_all_ones_halts
#print axioms PvsNP.ctrLap_halts
#print axioms PvsNP.ctrLapCost_poly
#print axioms PvsNP.ctrLap_laps_ge
#print axioms PvsNP.ctrLap_accept_iff
#print axioms PvsNP.ctrLap_reject_iff
#print axioms PvsNP.cval_bits_padBits
