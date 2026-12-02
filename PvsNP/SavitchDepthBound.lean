/-
# L9d · 深度界：二分下去最多 `log₂ n` 层

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms` 自证）。

## 为什么做这条

L8i 已经验证：`space ≤ spaceBudget n` **无条件为假**——`back` 相永远右移，
跑得越久带子越长。真正的空间界只能靠「**递归深度有上界**」+「每层只占
`3W+1` 格」。本文件只证第一半：**减半下潜 ⇒ 层数 ≤ log₂ n**。

## 内容（按交接卡）

1. **区间模型**：`Interval` 的 `len = hi - lo`，`leftHalf` 取左半，长度严格
   变成 `len / 2`（整数除，`≤` 而非 `=` 的版本在抽象迹里用）。
2. **`descend_halves`**：每次下潜 `len' ≤ len / 2`；并证明一般迹的
   `len d * 2^d ≤ n`（这是全部界的引擎）。
3. **`depth_le_log`（唯一验收）**：`len 0 = n`、每步减半、`len d ≥ 1`
   ⇒ `d ≤ Nat.log2 n`。即「减半 ⇒ 层数 ≤ log」。
4. **`depth_bound_strict`（n = 1024）**：`d ≤ 10`（`log₂ 1024 = 10`，
   卡里写的 11 是错的），并用 `decide` / `norm_num` 机检 `2^10 = 1024`、
   `2^11 = 2048`、`Nat.log2 1024 = 10`；再给一条紧的迹（`d = 10` 可达）。
5. **一条 `≠`**：`n = 4, d = 5` 时 `len 5 = 0`，所以「层数能到 `n`」是假的；
   `d = n = 4` 同样不可能（`4 < 2^4`）。

## 诚实声明

- 这是**组合深度界**，不是 `realTM11` 的 δ 轨迹界。接回机器还需
  「每层 `3W+1` 格」那条账（L8i 的 `spaceBudget`），本卡不做。
- `Nat.log2` 是**下取整** log；因此 `n = 1024` 给 `10` 而不是 `11`。
-/

import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace PvsNP
namespace SavitchDepthBound

/-! ## §1 区间模型：长度就是 `hi - lo` -/

/-- 二分判定的子问题区间。只记两个端点，长度由 `len` 给出。 -/
structure Interval where
  /-- 左端点（含）。 -/
  lo : ℕ
  /-- 右端点（不含）。 -/
  hi : ℕ
  deriving DecidableEq, Repr

/-- 区间长度 `hi - lo`。 -/
def Interval.len (I : Interval) : ℕ := I.hi - I.lo

/-- 取左半区间：保持左端点，右端点收到 `lo + len / 2`。
    这是一次「下潜一层」，长度严格变成 `len / 2`。 -/
def Interval.leftHalf (I : Interval) : Interval :=
  ⟨I.lo, I.lo + I.len / 2⟩

/-- **左半的长度精确等于 `len / 2`**（不是不等式）。 -/
theorem Interval.len_leftHalf (I : Interval) : I.leftHalf.len = I.len / 2 := by
  simp [Interval.leftHalf, Interval.len]

/-- **`descend_halves`**：下潜一层的长度 ≤ 上一层的一半。 -/
theorem descend_halves (I : Interval) : I.leftHalf.len ≤ I.len / 2 :=
  le_of_eq (Interval.len_leftHalf I)

/-- 反复下潜 `d` 层：`iterHalf 0 = id`，`iterHalf (k+1) = leftHalf ∘ iterHalf k`。 -/
def Interval.iterHalf : ℕ → Interval → Interval
  | 0, I => I
  | k + 1, I => (Interval.iterHalf k I).leftHalf

/-- `iterHalf` 的长度迹在第 `k+1` 层恰是第 `k` 层的一半。 -/
theorem Interval.len_iterHalf_succ (I : Interval) (k : ℕ) :
    (I.iterHalf (k + 1)).len = (I.iterHalf k).len / 2 := by
  simp [Interval.iterHalf, Interval.len_leftHalf]

/-! ## §2 抽象减半迹：`len d * 2^d ≤ n` -/

/-- **引擎**：`len 0 = n` 且每步 `len (k+1) ≤ len k / 2`，则
    `len d * 2^d ≤ n`。用 `len (k+1) * 2 ≤ len k`（因为 `m / 2 * 2 ≤ m`）归纳。 -/
theorem halve_pow_le {len : ℕ → ℕ} {n : ℕ} (h0 : len 0 = n)
    (hstep : ∀ k, len (k + 1) ≤ len k / 2) :
    ∀ d, len d * 2 ^ d ≤ n := by
  intro d
  induction d with
  | zero => simp [h0]
  | succ d ih =>
    have h2 : len (d + 1) * 2 ≤ len d := by
      calc len (d + 1) * 2 ≤ (len d / 2) * 2 := Nat.mul_le_mul_right 2 (hstep d)
        _ ≤ len d := Nat.div_mul_le_self (len d) 2
    calc len (d + 1) * 2 ^ (d + 1)
        = len (d + 1) * 2 * 2 ^ d := by ring
      _ ≤ len d * 2 ^ d := Nat.mul_le_mul_right (2 ^ d) h2
      _ ≤ n := ih

/-! ## §3 唯一验收：`depth_le_log` -/

/-- **`depth_le_log`（唯一验收）**：从 `n ≥ 1` 起，每次下潜长度 ≤ 一半，
    下潜 `d` 层后长度仍 ≥ 1 ⇒ `d ≤ log₂ n`。

    证明：`halve_pow_le` 给 `len d * 2^d ≤ n`，`len d ≥ 1` 给 `2^d ≤ n`，
    再用 `Nat.le_log_of_pow_le`（底 2）。 -/
theorem depth_le_log {len : ℕ → ℕ} {n d : ℕ} (_hn : 1 ≤ n) (h0 : len 0 = n)
    (hstep : ∀ k, len (k + 1) ≤ len k / 2) (hlen : 1 ≤ len d) :
    d ≤ Nat.log2 n := by
  have hb := halve_pow_le h0 hstep d
  have h2 : 2 ^ d ≤ n := by
    calc 2 ^ d = 1 * 2 ^ d := by ring
      _ ≤ len d * 2 ^ d := Nat.mul_le_mul_right (2 ^ d) hlen
      _ ≤ n := hb
  have hlog := Nat.le_log_of_pow_le (b := 2) (by norm_num) h2
  simpa [Nat.log2_eq_log_two] using hlog

/-- 区间版：从长度为 `n` 的区间下潜 `d` 层后长度仍 ≥ 1 ⇒ `d ≤ log₂ n`。 -/
theorem interval_depth_le_log (I : Interval) (hpos : 1 ≤ I.len) (d : ℕ)
    (hlen : 1 ≤ (I.iterHalf d).len) : d ≤ Nat.log2 I.len := by
  refine depth_le_log (len := fun k => (I.iterHalf k).len) hpos ?_ ?_ hlen
  · simp [Interval.iterHalf]
  · intro k
    rw [Interval.len_iterHalf_succ]

/-- `depth_le_log` 的区间版收口（把区间迹喂给抽象定理）。 -/
theorem interval_depth_bound (I : Interval) (hpos : 1 ≤ I.len) (d : ℕ)
    (hlen : 1 ≤ (I.iterHalf d).len) : d ≤ Nat.log2 I.len :=
  interval_depth_le_log I hpos d hlen

/-! ## §4 `n = 1024` 的具体值（自己算：`log₂ 1024 = 10`） -/

/-- 数值机检：`2^10 = 1024`。 -/
theorem pow_ten : (2 : ℕ) ^ 10 = 1024 := by norm_num

/-- 数值机检：`2^11 = 2048 > 1024`，所以 11 层不可能。 -/
theorem pow_eleven : (2 : ℕ) ^ 11 = 2048 := by norm_num

/-- 机检：`Nat.log2 1024 = 10`（下取整 log）。 -/
theorem log2_1024 : Nat.log2 1024 = 10 := by decide

/-- **`depth_bound_strict`**：`n = 1024` 时任何减半迹都满足 `d ≤ 10`。 -/
theorem depth_bound_strict {len : ℕ → ℕ} (h0 : len 0 = 1024)
    (hstep : ∀ k, len (k + 1) ≤ len k / 2) {d : ℕ} (hd : 1 ≤ len d) :
    d ≤ 10 := by
  have h := depth_le_log (n := 1024) (by norm_num) h0 hstep hd
  rw [log2_1024] at h
  exact h

/-- 紧性：迹 `k ↦ 1024 / 2^k` 每步减半（等号成立）。 -/
theorem sharp_trace_halves (k : ℕ) :
    1024 / 2 ^ (k + 1) ≤ (1024 / 2 ^ k) / 2 := by
  rw [Nat.div_div_eq_div_mul, ← pow_succ]

/-- 紧性数值：该迹第 10 层长度恰为 1，所以 `d = 10` 真的可达。 -/
theorem sharp_trace_ten : 1024 / 2 ^ 10 = 1 := by norm_num

/-! ## §5 一条 `≠`：层数不能到 `n` -/

/-- **迹会归零**：若 `n < 2^d`，则任何从 `n` 减半的迹在第 `d` 层必为 `0`。 -/
theorem trace_vanishes {len : ℕ → ℕ} {n d : ℕ} (h0 : len 0 = n)
    (hstep : ∀ k, len (k + 1) ≤ len k / 2) (hlt : n < 2 ^ d) : len d = 0 := by
  have hb := halve_pow_le h0 hstep d
  rcases Nat.eq_zero_or_pos (len d) with h | h
  · exact h
  · exfalso
    have hge : 2 ^ d ≤ n := by
      calc 2 ^ d = 1 * 2 ^ d := by ring
        _ ≤ len d * 2 ^ d := Nat.mul_le_mul_right (2 ^ d) h
        _ ≤ n := hb
    omega

/-- **反例 `n = 4, d = 5`**：`4 < 2^5`，故第 5 层长度必为 0，
    「下潜到第 5 层仍 ≥ 1」不成立。 -/
theorem no_five_levels_at_four (len : ℕ → ℕ) (h0 : len 0 = 4)
    (hstep : ∀ k, len (k + 1) ≤ len k / 2) : len 5 = 0 := by
  refine trace_vanishes h0 hstep ?_
  norm_num

/-- 显式反例见证：`4 → 2 → 1 → 0 → 0 → 0`，第 5 层是 0。 -/
theorem witness_four_five : (fun k => 4 / 2 ^ k) 5 = 0 := by norm_num

/-- **`d` 不能是 `n`**：`n = 4` 时 `d = 4` 已不可能（`4 < 2^4`），
    更谈不上 `d = 5`。 -/
theorem d_eq_n_impossible : ¬ ∃ len : ℕ → ℕ,
    len 0 = 4 ∧ (∀ k, len (k + 1) ≤ len k / 2) ∧ 1 ≤ len 4 := by
  rintro ⟨len, h0, hstep, hlen⟩
  have hzero : len 4 = 0 := by
    refine trace_vanishes h0 hstep ?_
    norm_num
  omega

/-- 同一件事的 `n = 4, d = 5` 形态：第 5 层 ≥ 1 也不成立。 -/
theorem d_five_impossible : ¬ ∃ len : ℕ → ℕ,
    len 0 = 4 ∧ (∀ k, len (k + 1) ≤ len k / 2) ∧ 1 ≤ len 5 := by
  rintro ⟨len, h0, hstep, hlen⟩
  have hzero : len 5 = 0 := no_five_levels_at_four len h0 hstep
  omega

/-! ## §6 机检小结 -/

/-- 区间数值例：长度 1024 的区间下潜 10 层后长度 1（可达），下潜 11 层则
    定理说不可能保持 ≥ 1。 -/
example : (⟨0, 1024⟩ : Interval).len = 1024 := by decide

/-- `n = 4` 的 log 值机检。 -/
example : Nat.log2 4 = 2 := by decide

/-- 反例数值：`2^5 = 32 > 4`。 -/
example : (4 : ℕ) < 2 ^ 5 := by norm_num

/-! ## §7 公理表 -/

#print axioms depth_le_log
#print axioms depth_bound_strict
#print axioms trace_vanishes
#print axioms no_five_levels_at_four

end SavitchDepthBound
end PvsNP
