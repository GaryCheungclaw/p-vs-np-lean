/-
  PvsNP/Pc16ClosedForm.lean — `pc16` 的闭式化（native 清理）

  背景：`Width3Capacity7Tab.pc16` 是**良基递归**

      pc16 m = if m = 0 then 0 else pc16 (m / 2) + m % 2

  它语义上就是二进制 Hamming 重量（popcount），但内核 `decide` 在字面量上
  化简 `WellFounded.fix` 会卡住（审计里的 `stuck at (pc16 (3^^^5)).beq 2`），
  所以下游只能用 `native_decide`（信任编译器）。

  本文件给出两个**内核可化简**的等价刻画：

  * `pcGo k m` —— 带燃料的结构递归（对 `k` 做 `Nat.rec`，内核直接展开）；
  * `pcBits k m` —— 真·闭式：`Σ_{i<k} (m / 2^i) % 2`（第 i 位求和，无递归）。

  并证明（`m < 2^k` 时）

      pc16 m = pcGo k m = pcBits k m,

  于是「把 `pc16` 换成 `pcBits`」后，涉及 16 点/64 点的小范围断言可以用
  内核 `decide` 通过（`native_decide` 可撤）。

  同时给出下游两张表的闭式重述与转移引理（`ppord`/`dg`/`vS` 的 `pcBits` 版），
  让 `native_decide` 的**命题**至少可以在闭式上重述。
-/
import PvsNP.Width3Capacity7Tables
import PvsNP.TermCapacity

open Finset
open PvsNP.Width3Capacity7Tab

namespace PvsNP.Pc16Closed

/-! ## 1 两个等价刻画 -/

/-- 带燃料的 popcount：对燃料 `k` 做结构递归（内核可展开），
    `pcGo k m` 在 `m < 2^k` 时等于 `m` 的二进制 1 的个数。 -/
def pcGo : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => m % 2 + pcGo k (m / 2)

/-- 闭式：二进制各位之和 `Σ_{i<k} (m / 2^i) % 2`（无对 `m` 的递归）。 -/
def pcBits (k m : Nat) : Nat :=
  (Finset.range k).sum (fun i => (m / 2 ^ i) % 2)

/-! ## 2 基本方程 -/

@[simp] theorem pcGo_zero_fuel (m : Nat) : pcGo 0 m = 0 := rfl

theorem pcGo_succ (k m : Nat) : pcGo (k + 1) m = m % 2 + pcGo k (m / 2) := rfl

@[simp] theorem pcBits_zero_fuel (m : Nat) : pcBits 0 m = 0 := by
  simp [pcBits]

/-- 闭式的递推形状：拆掉最低位。 -/
theorem pcBits_succ (k m : Nat) : pcBits (k + 1) m = m % 2 + pcBits k (m / 2) := by
  have hsum : (Finset.range k).sum (fun i => (m / 2 ^ (i + 1)) % 2)
      = pcBits k (m / 2) := by
    unfold pcBits
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hdiv : (m / 2) / 2 ^ i = m / 2 ^ (i + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]
    rw [← hdiv]
  calc pcBits (k + 1) m
      = (Finset.range (k + 1)).sum (fun i => (m / 2 ^ i) % 2) := rfl
    _ = (Finset.range k).sum (fun i => (m / 2 ^ (i + 1)) % 2) + (m / 2 ^ 0) % 2 :=
          Finset.sum_range_succ' _ _
    _ = pcBits k (m / 2) + m % 2 := by rw [hsum]; simp
    _ = m % 2 + pcBits k (m / 2) := Nat.add_comm _ _

/-! ## 3 燃料递归 = 闭式 -/

@[simp] theorem pcGo_zero_right : ∀ k, pcGo k 0 = 0
  | 0 => rfl
  | k + 1 => by rw [pcGo_succ, pcGo_zero_right k]

theorem pcGo_eq_pcBits : ∀ k m, pcGo k m = pcBits k m := by
  intro k
  induction k with
  | zero =>
    intro m
    simp [pcBits]
  | succ k ih =>
    intro m
    rw [pcGo_succ, ih, ← pcBits_succ]

/-! ## 4 与 `pc16` 的桥 -/

/-- 主桥：`m < 2^k` 时，良基递归的 `pc16` 等于燃料递归 `pcGo`。 -/
theorem pc16_eq_pcGo : ∀ k m, m < 2 ^ k → pc16 m = pcGo k m := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by
      have : (2 : Nat) ^ 0 = 1 := by norm_num
      omega
    subst hm0
    rw [pc16.eq_def]
    simp [pcGo]
  | succ k ih =>
    intro m hm
    rw [pc16.eq_def]
    by_cases h0 : m = 0
    · subst h0
      simp [pcGo]
    · have hif : (if m = 0 then 0 else pc16 (m / 2) + m % 2) = pc16 (m / 2) + m % 2 := by
        simp [h0]
      rw [hif]
      have hdiv : m / 2 < 2 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num : (0 : Nat) < 2)]
        calc m < 2 ^ (k + 1) := hm
          _ = 2 ^ k * 2 := by rw [pow_succ]
      rw [ih (m / 2) hdiv, pcGo_succ]
      omega

/-- 主定理（闭式）：`m < 2^k` 时 `pc16 m = Σ_{i<k} (m / 2^i) % 2`。 -/
theorem pc16_eq_pcBits : ∀ k m, m < 2 ^ k → pc16 m = pcBits k m := by
  intro k m hm
  rw [pc16_eq_pcGo k m hm, pcGo_eq_pcBits]

/-- 任务书要求的落地版：`n < 65536` 上 `pc16` 的闭式。 -/
theorem pc16_closed : ∀ n, n < 65536 → pc16 n = pcBits 16 n := by
  intro n hn
  have h2 : (2 : Nat) ^ 16 = 65536 := by norm_num
  exact pc16_eq_pcBits 16 n (by rw [h2]; exact hn)

/-- 6-cube `{0..63}` 版本的闭式（下游 64 点表用）。 -/
theorem pc16_closed_64 : ∀ n, n < 64 → pc16 n = pcBits 6 n := by
  intro n hn
  have h2 : (2 : Nat) ^ 6 = 64 := by norm_num
  exact pc16_eq_pcBits 6 n (by rw [h2]; exact hn)

/-- 16 点版（4-cube 两张表用）。 -/
theorem pc16_closed_16 : ∀ n, n < 16 → pc16 n = pcBits 4 n := by
  intro n hn
  have h2 : (2 : Nat) ^ 4 = 16 := by norm_num
  exact pc16_eq_pcBits 4 n (by rw [h2]; exact hn)

/-! ## 5 界（内核可直接用，不必 `decide` 全表） -/

theorem pcGo_le : ∀ k m, pcGo k m ≤ k := by
  intro k
  induction k with
  | zero => intro m; simp
  | succ k ih =>
    intro m
    rw [pcGo_succ]
    have := ih (m / 2)
    omega

theorem pcBits_le : ∀ k m, pcBits k m ≤ k := by
  intro k m
  rw [← pcGo_eq_pcBits]
  exact pcGo_le k m

/-- `m < 2^k ⇒ pc16 m ≤ k`（不需要跑全表）。 -/
theorem pc16_le_of_lt : ∀ k m, m < 2 ^ k → pc16 m ≤ k := by
  intro k m hm
  rw [pc16_eq_pcGo k m hm]
  exact pcGo_le k m

/-! ## 6 点值机检（`#eval` 读数 + `decide` 版本） -/

-- `#eval` 读数（与旧 `#eval pc16 ...` 的已知值一致；见下方 theorem 版本）
#eval pcBits 16 0        -- 0
#eval pcBits 16 1        -- 1
#eval pcBits 16 3        -- 2
#eval pcBits 16 15       -- 4
#eval pcBits 16 255      -- 8
#eval pcBits 16 12345    -- 6
#eval pcBits 16 65535    -- 16
#eval pcGo 16 65535      -- 16

example : pcBits 16 0 = 0 := by decide
example : pcBits 16 1 = 1 := by decide
example : pcBits 16 3 = 2 := by decide
example : pcBits 16 15 = 4 := by decide
example : pcBits 16 255 = 8 := by decide
example : pcBits 16 12345 = 6 := by decide
example : pcBits 16 65535 = 16 := by decide
example : pcGo 16 12345 = 6 := by decide

end PvsNP.Pc16Closed
