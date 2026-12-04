/-
  PvsNP/Bernoulli.lean — R20：把「更紧」真正形式化

  背景。`PvsNP/Independence.lean` 的 `union_sharper` 证明了「至少一个未定」的权重
  恰为 `1-(1-q)^m`，但结尾只用了自反的 `≤`（`le_rfl`）复述这个等式；文档却宣称
  「比并集界 `m·q` 更紧」。也就是说：等式有了，**与并集界的比较**没有形式化。
  本文件补上这一块（独立成文件，自带定义，不 import 仓库内其它模块）。

  核心（Bernoulli / 并集界的经典一步）：
    对 `q ∈ [0,1]`、`m : ℕ`，有 `1 - (1-q)^m ≤ m*q`。
  即「乘积界 ≤ 并集界」，于是「更紧」名副其实（并在 `q ≠ 0`、`m ≥ 2` 时严格更紧）。

  诚实条款（必读）。本文件只建立**两个界之间的关系**。它**不改进任何下界强度**：
  DNF 下界真正需要的是「m 个项并集权重」的下界，而 `1-(1-q)^m ≤ m*q` 恰恰是在
  **上界方向**收紧了「并集界」，不能把 `m*q` 的下界用途换成 `1-(1-q)^m`。真正的
  收紧需要**开关（switching）引理**来限制坏事件的交叠，本文件不涉及。

  零 sorry / 零 admit / 零新 axiom。

  判死条件（本卡纪律）：若 `1-(1-q)^m ≤ m*q` 在 `q ∈ [0,1]` 不成立（即存在反例），
  本文件不可能编译通过；届时须立刻报告反例。已先行手算核对 m=1,2,3（见 §4 的
  `example`），无异常。
-/
import Mathlib.Tactic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Rat.Defs

namespace PvsNP.Bernoulli

/-! ## §0 具体数字预验（动笔前的算术直觉）

`q = 1/2`：
- m=1：`1-(1/2) = 1/2 = 1·(1/2)`（取等）
- m=2：`1-(1/2)^2 = 3/4 ≤ 1 = 2·(1/2)`（严格）
- m=3：`1-(1/2)^3 = 7/8 ≤ 3/2`（严格）

`q = 0`：两边恒为 0（取等，任何 m）。
`q = 1`：左边 `1-(0)^m = 1`，右边 `m`；m≥2 时严格。
可见等号恰在 `q = 0` 或 `m ≤ 1` 时出现。 -/

/-- **Bernoulli 上界（并集界 ≥ 乘积界）**：`1-(1-q)^m ≤ m·q`，`q ∈ [0,1]`。
    取 `a = -q` 代入 Mathlib 的 `one_add_mul_le_pow`（需 `-2 ≤ a`，由 `q ≤ 1 ≤ 2`）。 -/
theorem bernoulli_upper {q : ℚ} (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) :
    1 - (1 - q) ^ m ≤ (m : ℚ) * q := by
  have h : 1 - (m : ℚ) * q ≤ (1 - q) ^ m := by
    have := one_add_mul_le_pow (a := -q) (by linarith : (-2 : ℚ) ≤ -q) m
    simpa only [sub_eq_add_neg, mul_neg] using this
  linarith

/-! ## §1 等号成立的条件

给定 `q ∈ [0,1]`：等号 **当且仅当** `q = 0` 或 `m ≤ 1`；
严格 **当且仅当** `0 < q` 且 `2 ≤ m`。 -/

/-- `q = 0` 时等号恒成立。 -/
theorem bernoulli_eq_zero (m : ℕ) : 1 - (1 - 0) ^ m = (m : ℚ) * 0 := by
  simp

/-- `m ≤ 1` 时等号恒成立（m=0 两边 0；m=1 两边 q）。 -/
theorem bernoulli_eq_small (q : ℚ) (m : ℕ) (hm : m ≤ 1) :
    1 - (1 - q) ^ m = (m : ℚ) * q := by
  interval_cases m <;> simp

/-- **严格情形**：`q ∈ [0,1]`、`0 < q`、`2 ≤ m` 时 `1-(1-q)^m < m·q`。
    归纳：`1-(1-q)^{n+1} = (1-(1-q)^n) + (1-q)^n·q`，
    第一项严格小于 `n·q`，第二项 `≤ q`（因 `(1-q)^n ≤ 1`、`q ≥ 0`）。 -/
theorem strict_when {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {m : ℕ}
    (hm : 2 ≤ m) (hqpos : 0 < q) : 1 - (1 - q) ^ m < (m : ℚ) * q := by
  have hnn : 0 ≤ 1 - q := by linarith
  have hle1 : 1 - q ≤ 1 := by linarith
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  clear hm
  induction n with
  | zero =>
      -- m = 2：1-(1-q)^2 = 2q - q^2 < 2q
      have hsq : 0 < q ^ 2 := sq_pos_of_pos hqpos
      show 1 - (1 - q) ^ (0 + 2) < ((0 + 2 : ℕ) : ℚ) * q
      norm_num only [Nat.zero_add, Nat.cast_ofNat]
      rw [pow_two]
      nlinarith
  | succ n ih =>
      -- m = n+3，ih : 1-(1-q)^(n+2) < (n+2)·q
      show 1 - (1 - q) ^ (n + 2 + 1) < ((n + 2 + 1 : ℕ) : ℚ) * q
      have hpow_le : (1 - q) ^ (n + 2) ≤ 1 := pow_le_one₀ hnn hle1
      have hxq : (1 - q) ^ (n + 2) * q ≤ q := by nlinarith
      have hid : 1 - (1 - q) ^ (n + 2 + 1)
          = (1 - (1 - q) ^ (n + 2)) + (1 - q) ^ (n + 2) * q := by
        rw [pow_succ]; ring
      rw [hid]
      have hstep : (1 - (1 - q) ^ (n + 2)) + (1 - q) ^ (n + 2) * q
          < ((n + 2 : ℕ) : ℚ) * q + q :=
        add_lt_add_of_lt_of_le ih hxq
      push_cast at hstep ⊢
      linarith

/-- **等号刻画（`iff`）**：`q ∈ [0,1]` 时，等号 `⟺ q = 0 ∨ m ≤ 1`。 -/
theorem bernoulli_eq_iff {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) :
    (1 - (1 - q) ^ m = (m : ℚ) * q) ↔ (q = 0 ∨ m ≤ 1) := by
  constructor
  · intro he
    by_contra h
    push Not at h
    obtain ⟨hqne, hm1⟩ := h
    have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqne)
    have hm2 : 2 ≤ m := by omega
    exact absurd he (ne_of_lt (strict_when hq0 hq1 hm2 hqpos))
  · rintro (rfl | hm)
    · exact bernoulli_eq_zero m
    · exact bernoulli_eq_small q m hm

/-- **严格当且仅当**：`q ∈ [0,1]` 下，`1-(1-q)^m < m·q ⟺ 0 < q ∧ 2 ≤ m`。 -/
theorem strict_iff {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) :
    (1 - (1 - q) ^ m < (m : ℚ) * q) ↔ (0 < q ∧ 2 ≤ m) := by
  constructor
  · intro hlt
    constructor
    · by_cases h : 0 < q
      · exact h
      · push Not at h
        have hqZ : q = 0 := le_antisymm h hq0
        rw [hqZ] at hlt
        simp at hlt
    · by_contra hm
      push Not at hm
      have heq := bernoulli_eq_small q m (by omega : m ≤ 1)
      exact absurd heq (ne_of_lt hlt)
  · rintro ⟨hqpos, hm2⟩
    exact strict_when hq0 hq1 hm2 hqpos

/-! ## §2 单块未定概率 `qprob k` 落在单位区间 -/

/-- 单块「保持未定」的概率 `q = (3/4)^k - (1/4)^k`。 -/
def qprob (k : ℕ) : ℚ := (3 / 4 : ℚ) ^ k - (1 / 4 : ℚ) ^ k

/-- `qprob k ∈ [0,1]`。 -/
theorem qprob_in_unit (k : ℕ) : 0 ≤ qprob k ∧ qprob k ≤ 1 := by
  constructor
  · unfold qprob
    have hmono : (1 / 4 : ℚ) ^ k ≤ (3 / 4 : ℚ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    linarith
  · unfold qprob
    have h3 : (3 / 4 : ℚ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1 : 0 ≤ (1 / 4 : ℚ) ^ k := pow_nonneg (by norm_num) k
    linarith

/-- `k ≥ 1` 时 `qprob k > 0`（k=1 时恰为 1/2）。 -/
theorem qprob_pos {k : ℕ} (hk : 1 ≤ k) : 0 < qprob k := by
  unfold qprob
  have hlt : (1 / 4 : ℚ) ^ k < (3 / 4 : ℚ) ^ k :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega : k ≠ 0)
  linarith

/-! ## §3 合并：`q = qprob k` 时的「乘积界 ≤ 并集界」 -/

/-- **`union_sharper_real`**：把 §0 的上界与 §2 的单位区间合起来。
    这正是 `Independence.union_sharper` 文档所宣称、但原文件未形式化的比较：
    `1-(1-qprob k)^m ≤ m·qprob k`。 -/
theorem union_sharper_real (m k : ℕ) :
    1 - (1 - qprob k) ^ m ≤ (m : ℚ) * qprob k :=
  bernoulli_upper (qprob_in_unit k).1 (qprob_in_unit k).2 m

/-- 严格版：`k ≥ 1`（故 `qprob k > 0`）、`m ≥ 2` 时严格更紧。 -/
theorem union_sharper_real_strict {m k : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) :
    1 - (1 - qprob k) ^ m < (m : ℚ) * qprob k :=
  strict_when (qprob_in_unit k).1 (qprob_in_unit k).2 hm (qprob_pos hk)

/-! ## §4 具体数字核对 -/

-- q(2) = 1/2
example : qprob 2 = (1 / 2 : ℚ) := by norm_num [qprob]
-- m=1：取等
example : 1 - (1 - qprob 2) ^ 1 = (1 : ℚ) * qprob 2 := by norm_num [qprob]
-- m=2：3/4 ≤ 1
example : 1 - (1 - qprob 2) ^ 2 = (3 / 4 : ℚ) := by norm_num [qprob]
example : (2 : ℚ) * qprob 2 = 1 := by norm_num [qprob]
-- m=3：7/8 ≤ 3/2
example : 1 - (1 - qprob 2) ^ 3 = (7 / 8 : ℚ) := by norm_num [qprob]
example : 1 - (1 - qprob 2) ^ 3 < (3 : ℚ) * qprob 2 := by norm_num [qprob]
-- q = 0 取等；q = 1 在 m=2 严格
example : 1 - (1 - (0 : ℚ)) ^ 5 = (5 : ℚ) * 0 := by norm_num
example : 1 - (1 - (1 : ℚ)) ^ 2 < (2 : ℚ) * 1 := by norm_num

/-! ## §5 `#eval` 对照表：乘积界 vs 并集界（k,m ∈ {2,3,4}） -/

/-- 一行对照：`(乘积界, 并集界, 乘积界是否严格小于并集界)`。 -/
def cmp (k m : ℕ) : ℚ × ℚ × Bool :=
  let p := 1 - (1 - qprob k) ^ m
  let u := (m : ℚ) * qprob k
  (p, u, decide (p < u))

#eval (List.range' 2 3).map (fun k => (List.range' 2 3).map (fun m => (k, m, cmp k m)))

-- 机检：表中每一对的乘积界都严格小于并集界
#eval (List.range' 2 3).all
  (fun k => (List.range' 2 3).all (fun m => decide (1 - (1 - qprob k) ^ m < (m : ℚ) * qprob k)))

end PvsNP.Bernoulli
