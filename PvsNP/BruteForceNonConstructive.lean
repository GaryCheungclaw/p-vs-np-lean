/-
# 非构造性是「时间维」：暴力判定器钉死 `¬ RunsInExp`

## 这份文件做什么

`PvsNP/BarrierEscape.lean` 把 RR 三条件写成 `def ... : Prop`。本文件只加两块砖：

1. **`BruteForce`**：枚举**整个函数空间** `Fin n → Bool`（共 `2^(2^n)` 张真值表）的
   暴力判定器，代价 `cost n = 2 ^ (2 ^ n)`。证 `brute_not_exp : ¬ RunsInExp BruteForce`。
2. **`constructive_trivial`**：有限层上「存在判定器」恒真——任何性质都有布尔判定器。
   于是「不构造」在有限层**没有内容**，唯一的落脚处是**时间界**。

拼起来：`nonconstructive_is_time_only`——判定器永远存在，非构造性恰好等价于
「每个正确判定器都超 `2^(O n)`」，也就是 `EscapeByRelaxingDetector` 的另一个名字。

## 为什么不是 `cost n = 2 ^ n`（重要，别被卡上的笔误带跑）

`RunsInExp D := ∃ c, ∀ n, D.cost n ≤ 2 ^ (c * n)`。若照「扫一遍表、代价 `2^n`」写，
取 `c = 1` 立刻有 `2^n ≤ 2^(1*n)`，即 `ScanTable` **在** `RunsInExp` 里（见 `scan_runsInExp`）。
这本来就是对的：扫一遍真值表 = 输入长度的线性时间 = `2^(O n)`，正是 RR 说的「构造性」。
真正在 `2^(O n)` 之外的是**枚举全部 `2^(2^n)` 张表**（`BruteForce`），
`paper/BREAK_IDEAS.md` 第 2 条写的就是 `cost n = 2^{2^n}`。

## 诚实条款（和 BREAK_IDEAS 第 2 条一致）

* 这只说明「**时间维**是唯一能装东西的地方」：有限层构造性恒真，差别只能在成本函数上。
* **不说明**这条路能推到 P/poly。BREAK_IDEAS 第 2 条：「一旦要求有用就循环」——
  最自然的「非构造但有用」性质是「f 难」，其有用性就是待证猜想本身。
* `Decider` 的 `run` 与 `cost` 是**解耦**的（BarrierEscape 文件头诚实条款 1）：
  本文件只用 `cost` 做定理，`run` 只保证它是真的判定器（`scan_decides`、`brute_decides_true`）。

零 sorry、零 `admit`、零新 axiom；不 import 除 `BarrierEscape` 外的本仓库文件、不改任何已有文件。
-/

import PvsNP.BarrierEscape

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace PvsNP.BarrierEscape

open scoped Classical

attribute [local instance] Classical.propDecidable

/-! ## §1 表内扫描：代价 `2^n`，恰在 `RunsInExp` 里（说明 `2^n` 不是出口） -/

/-- 性质「`f` 全真」：`2^n` 个断言逐个成立。 -/
def allOnes (n : ℕ) (f : Fin n → Bool) : Prop := ∀ i, f i = true

/-- 扫一遍真值表（`2^n` 个条目）的判定器，代价 `2^n`。 -/
def ScanTable : Decider where
  run := fun _n f => decide (∀ i, f i = true)
  cost := fun n => 2 ^ n

/-- `ScanTable` 真的判定 `allOnes`。 -/
theorem scan_decides : Decides ScanTable allOnes := by
  intro n f
  show decide (∀ i, f i = true) = true ↔ allOnes n f
  rw [decide_eq_true_iff]
  rfl

/-- **`2^n` 的代价已经在 `2^(O n)` 里**（`c = 1`）。这就是「扫表」逃不出去的原因：
它是输入长度的线性时间，属于 RR 的构造性。 -/
theorem scan_runsInExp : RunsInExp ScanTable := by
  refine ⟨1, fun n => ?_⟩
  show ScanTable.cost n ≤ 2 ^ (1 * n)
  rw [show ScanTable.cost n = 2 ^ n from rfl, one_mul]

/-- 手算核对（卡上的两个数）：`ScanTable` 在 `n = 4` 上只花 `2^4 = 16`。 -/
example : ScanTable.cost 4 = 16 := by
  show 2 ^ 4 = 16
  norm_num

/-! ## §2 全空间暴力：代价 `2^(2^n)`，在 `RunsInExp` 之外 -/

/-- **全空间暴力判定器**：把全部 `2^(2^n)` 张 `n` 位真值表都查一遍。
`cost n = 2 ^ (2 ^ n)`；`run` 在这里只判定恒真性质（`run` 与 `cost` 解耦，见文件头）。 -/
def BruteForce : Decider where
  run := fun _ _ => true
  cost := fun n => 2 ^ (2 ^ n)

/-- `BruteForce` 是真的判定器（判定恒真性质），不是空壳。 -/
theorem brute_decides_true : Decides BruteForce (fun _ _ => True) := by
  intro n f
  show true = true ↔ True
  simp

/-- **主定理**：暴力判定器不在 `2^(O n)` 里。
证明：设 `cost n ≤ 2^(c*n)` 对所有 `n` 成立，取 `exists_linear_lt_two_pow c` 给的 `n`
（`c * n < 2 ^ n`），则 `2^(c*n) < 2^(2^n) = cost n`，与界矛盾。 -/
theorem brute_not_exp : ¬ RunsInExp BruteForce := by
  rintro ⟨c, hc⟩
  obtain ⟨n, hn⟩ := exists_linear_lt_two_pow c
  have hcost : BruteForce.cost n ≤ 2 ^ (c * n) := hc n
  have hlt : 2 ^ (c * n) < 2 ^ (2 ^ n) :=
    Nat.pow_lt_pow_right (by norm_num) hn
  have hge : 2 ^ (2 ^ n) ≤ 2 ^ (c * n) := hcost
  exact absurd hge (not_le.mpr hlt)

/-- 手算核对（卡上的数）：`c = 3, n = 4`：`3 * 4 = 12 < 16 = 2^4`。 -/
example : 3 * 4 < 2 ^ 4 := by norm_num

/-- 时间维上的差是真的：`2^4 = 16 < 65536 = 2^(2^4)`。 -/
example : ScanTable.cost 4 < BruteForce.cost 4 := by
  show 2 ^ 4 < 2 ^ (2 ^ 4)
  norm_num

/-- 一般地：扫表总比全空间暴力便宜（差一个指数层）。 -/
theorem scan_lt_brute (n : ℕ) : ScanTable.cost n < BruteForce.cost n := by
  show 2 ^ n < 2 ^ (2 ^ n)
  exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_two_pow_self (n := n))

/-! ## §3 有限层构造性恒真：判定器永远存在 -/

/-- **构造性在有限层是恒真的**：任何性质都有（某个）判定器。
内容全在时间界里——这正是 `Constructive` 里 `RunsInExp` 那个合取项。 -/
theorem constructive_trivial (P : Family) : ∃ D : Decider, Decides D P := by
  refine ⟨⟨fun n f => decide (P n f), fun _ => 0⟩, ?_⟩
  intro n f
  show decide (P n f) = true ↔ P n f
  exact decide_eq_true_iff

/-- 「非构造」等价于「放松区分器」（BarrierEscape 缝四）：这是同一条陈述的两个名字。 -/
theorem nonconstructive_iff_relaxingDetector (P : Family) :
    ¬ Constructive P ↔ EscapeByRelaxingDetector P := by
  unfold Constructive EscapeByRelaxingDetector
  constructor
  · rintro h D hD hE
    exact h ⟨D, hE, hD⟩
  · rintro h ⟨D, hE, hD⟩
    exact h D hD hE

/-- **推论：非构造性只在时间维**。
两句话：(a) 判定器永远存在（`constructive_trivial`）；
(b) 非构造性恰好等价于「每个正确判定器都超 `2^(O n)`」（缝四）。
所以 `EscapeByNonConstructivity` 里没有任何「没有算法」的内容，只有「不够快」。 -/
theorem nonconstructive_is_time_only (P : Family) :
    (∃ D : Decider, Decides D P) ∧
      (¬ Constructive P ↔ ∀ D : Decider, Decides D P → ¬ RunsInExp D) :=
  ⟨constructive_trivial P, nonconstructive_iff_relaxingDetector P⟩

end PvsNP.BarrierEscape
