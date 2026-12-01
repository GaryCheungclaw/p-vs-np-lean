/-
S2-N34 · 多项式增长算术：把 `BridgeAssembly.polyTimeBridge_of_steps` 的 `hK` 证掉

`hK` 的原始形状（`PvsNP/BridgeAssembly.lean` §4）：

  `∀ m, 20000 * ((p.eval (2^m) + 1) * (k + 1) * (mm + 1))^5 * (p.eval (2^m) + 1) ≤ (2^m)^K + K`

本文件给出一条**显式** `K`（只依赖 `p.eval 1`、`p.natDegree`、`k`、`mm`），并证明之。

## 结构

* §0 小工具：`m + 1 ≤ 2^m`、`n^(D+1) = n^D * n` 两则重写。
* §1 多项式求值上界：直接复用 `PvsNP.Growth.eval_le_pow_add`
     （`p.eval n ≤ n^D + D`，`D = p.eval 1 + p.natDegree`），并给出 `∃ C d` 形式。
* §2 核心合并（真正的算术）：`2 ≤ n`、`j + 1 ≤ n^e` 时
     `20000 * ((p.eval n + 1)(k+1)(j+1))^5 * (p.eval n + 1) ≤ n^(6D + 5k + 5e + 32)`
     （`D = p.eval 1 + p.natDegree`）。
* §3 收口：`K := max (6D + 5k + 5e + 32) (左边在 m = 0 的值)`；
     `m ≥ 1` 用 §2（`n = 2^m`），`m = 0` 用 `K` 的第二分量。
* §4 两条实例：
     - `hK_holds (p) (k mm)`：桥里那条（第三因子 `mm + 1` 固定）；
     - `hK_holds_succ (p) (k)`：卡上原样（第三因子 `m + 1`）。

零 `sorry` / `admit` / 新 `axiom`；结尾 `#print axioms` 审计。
-/
import Mathlib.Tactic
import PvsNP.Growth

set_option maxHeartbeats 1000000

namespace PvsNP.PolyGrowth

open Polynomial

/-! ## §0 小工具 -/

/-- `m + 1 ≤ 2^m`（对全部 `m`，含 `m = 0`）。 -/
theorem succ_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  have := Nat.lt_two_pow_self (n := m)
  omega

/-- `1 ≤ m` 时 `2 ≤ 2^m`。 -/
theorem two_le_two_pow (m : ℕ) (hm : 1 ≤ m) : 2 ≤ 2 ^ m := by
  calc (2 : ℕ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm

/-- `n ^ (D+1) = n ^ D * n`。 -/
theorem pow_add_one_mul (n D : ℕ) : n ^ (D + 1) = n ^ D * n :=
  pow_succ n D

/-- `n ^ (D+2) = n ^ (D+1) * n`。 -/
theorem pow_add_two_mul (n D : ℕ) : n ^ (D + 2) = n ^ (D + 1) * n :=
  pow_succ n (D + 1)

/-! ## §1 多项式求值上界（复用 `Growth`） -/

/-- `D = p.eval 1 + p.natDegree`；`p.eval n ≤ n^D + D` 是 `Growth.eval_le_pow_add`。 -/
theorem eval_le_natDegree_add (p : ℕ[X]) (n : ℕ) :
    p.eval n ≤ n ^ (p.eval 1 + p.natDegree) + (p.eval 1 + p.natDegree) :=
  Growth.eval_le_pow_add p n

/-- `∃ C d, ∀ m ≥ 1, p.eval (2^m) ≤ C * (2^m)^d`（`C = 2`，`d = p.eval 1 + p.natDegree`）。 -/
theorem eval_two_pow_le (p : ℕ[X]) :
    ∃ C d : ℕ, ∀ m, 1 ≤ m → p.eval (2 ^ m) ≤ C * (2 ^ m) ^ d := by
  refine ⟨2, p.eval 1 + p.natDegree, ?_⟩
  intro m hm
  let n : ℕ := 2 ^ m
  have hn2 : 2 ≤ n := two_le_two_pow m hm
  have hp : p.eval n ≤ n ^ (p.eval 1 + p.natDegree) + (p.eval 1 + p.natDegree) :=
    Growth.eval_le_pow_add p n
  have hd : p.eval 1 + p.natDegree ≤ n ^ (p.eval 1 + p.natDegree) :=
    Growth.le_pow_self _ n hn2
  change p.eval n ≤ 2 * n ^ (p.eval 1 + p.natDegree)
  omega

/-! ## §2 核心合并：五次幂 + 线性因子压进 `n^(6D+5k+5e+32)` -/

/-- **核心算术**（本法最有内容的一条）：

`2 ≤ n`、`j + 1 ≤ n^e` 时，
`20000 * ((p.eval n + 1)(k+1)(j+1))^5 * (p.eval n + 1) ≤ n^(6D + 5k + 5e + 32)`，
其中 `D = p.eval 1 + p.natDegree`。

各项分别：
* `20000 ≤ n^15`（`2^15 = 32768 ≥ 20000`）；
* `p.eval n + 1 ≤ n^(D+2)`：`p.eval n ≤ n^D + D ≤ 2n^D ≤ n^(D+1)`，再 `+1 ≤ +n^(D+1)`，
  合起来 `≤ 2n^(D+1) ≤ n^(D+2)`；于是 `(p.eval n + 1)^6 ≤ n^(6(D+2))`；
* `(k+1)^5 ≤ n^(5(k+1))`（`k+1 ≤ n^(k+1)`，`Growth.le_pow_self`）；
* `(j+1)^5 ≤ n^(5e)`（假设 `j+1 ≤ n^e`）。
指数相加：`15 + 6(D+2) + 5(k+1) + 5e = 6D + 5k + 5e + 32`。 -/
theorem prod_le_pow_core (p : ℕ[X]) (k j e n : ℕ) (hn : 2 ≤ n) (hj : j + 1 ≤ n ^ e) :
    20000 * (((p.eval n + 1) * (k + 1) * (j + 1)) ^ 5) * (p.eval n + 1)
      ≤ n ^ (6 * (p.eval 1 + p.natDegree) + 5 * k + 5 * e + 32) := by
  let D : ℕ := p.eval 1 + p.natDegree
  have hp : p.eval n ≤ n ^ D + D := Growth.eval_le_pow_add p n
  have hDle : D ≤ n ^ D := Growth.le_pow_self D n hn
  -- `p.eval n + 1 ≤ n^(D+2)`
  have hA1 : p.eval n + 1 ≤ n ^ (D + 2) := by
    have hstep1 : 2 * n ^ D ≤ n ^ (D + 1) := by
      rw [pow_add_one_mul]
      calc 2 * n ^ D = n ^ D * 2 := Nat.mul_comm _ _
        _ ≤ n ^ D * n := Nat.mul_le_mul_left _ hn
    have hstep2 : 2 * n ^ (D + 1) ≤ n ^ (D + 2) := by
      rw [pow_add_two_mul]
      calc 2 * n ^ (D + 1) = n ^ (D + 1) * 2 := Nat.mul_comm _ _
        _ ≤ n ^ (D + 1) * n := Nat.mul_le_mul_left _ hn
    have hpos : 0 < n ^ (D + 1) := pow_pos (by omega) _
    have c1 : p.eval n + 1 ≤ 2 * n ^ D + 1 := by omega
    have c2 : 2 * n ^ D + 1 ≤ n ^ (D + 1) + 1 := by omega
    have c3 : n ^ (D + 1) + 1 ≤ 2 * n ^ (D + 1) := by omega
    exact le_trans c1 (le_trans c2 (le_trans c3 hstep2))
  have hA6 : (p.eval n + 1) ^ 6 ≤ n ^ (6 * (D + 2)) := by
    calc (p.eval n + 1) ^ 6 ≤ (n ^ (D + 2)) ^ 6 := Nat.pow_le_pow_left hA1 6
      _ = n ^ ((D + 2) * 6) := (pow_mul n (D + 2) 6).symm
      _ = n ^ (6 * (D + 2)) := by rw [Nat.mul_comm]
  -- `(k+1)^5 ≤ n^(5(k+1))`
  have hB1 : k + 1 ≤ n ^ (k + 1) := Growth.le_pow_self (k + 1) n hn
  have hB5 : (k + 1) ^ 5 ≤ n ^ (5 * (k + 1)) := by
    calc (k + 1) ^ 5 ≤ (n ^ (k + 1)) ^ 5 := Nat.pow_le_pow_left hB1 5
      _ = n ^ ((k + 1) * 5) := (pow_mul n (k + 1) 5).symm
      _ = n ^ (5 * (k + 1)) := by rw [Nat.mul_comm]
  -- `(j+1)^5 ≤ n^(5e)`
  have hE5 : (j + 1) ^ 5 ≤ n ^ (5 * e) := by
    calc (j + 1) ^ 5 ≤ (n ^ e) ^ 5 := Nat.pow_le_pow_left hj 5
      _ = n ^ (e * 5) := (pow_mul n e 5).symm
      _ = n ^ (5 * e) := by rw [Nat.mul_comm]
  have h20000 : 20000 ≤ n ^ 15 := by
    have h2 : (2 : ℕ) ^ 15 ≤ n ^ 15 := Nat.pow_le_pow_left hn 15
    have h3 : 20000 ≤ (2 : ℕ) ^ 15 := by norm_num
    omega
  calc 20000 * (((p.eval n + 1) * (k + 1) * (j + 1)) ^ 5) * (p.eval n + 1)
      = 20000 * (p.eval n + 1) ^ 6 * (k + 1) ^ 5 * (j + 1) ^ 5 := by ring
    _ ≤ n ^ 15 * n ^ (6 * (D + 2)) * n ^ (5 * (k + 1)) * n ^ (5 * e) := by gcongr
    _ = n ^ (15 + 6 * (D + 2) + 5 * (k + 1) + 5 * e) := by
        rw [← pow_add, ← pow_add, ← pow_add]
    _ = n ^ (6 * D + 5 * k + 5 * e + 32) := by
        have hExp : 15 + 6 * (D + 2) + 5 * (k + 1) + 5 * e
            = 6 * D + 5 * k + 5 * e + 32 := by omega
        rw [hExp]

/-! ## §3 收口：显式 `K` -/

/-- **通用收口**：`j : ℕ → ℕ` 是第三因子（减一），`e` 是它的指数预算
（`j m + 1 ≤ (2^m)^e` 对 `m ≥ 1`）。取

`K := max (6·(p.eval 1 + p.natDegree) + 5k + 5e + 32) (左边在 m = 0 的值)`，

`m ≥ 1` 交给 §2（`n = 2^m`），`m = 0` 交给 `K` 的第二分量。 -/
theorem hK_holds_gen (p : ℕ[X]) (k : ℕ) (j : ℕ → ℕ) (e : ℕ)
    (hj : ∀ m, 1 ≤ m → j m + 1 ≤ (2 ^ m) ^ e) :
    ∃ K : ℕ, ∀ m,
      20000 * (((p.eval (2 ^ m) + 1) * (k + 1) * (j m + 1)) ^ 5) * (p.eval (2 ^ m) + 1)
        ≤ (2 ^ m) ^ K + K := by
  let E : ℕ := 6 * (p.eval 1 + p.natDegree) + 5 * k + 5 * e + 32
  let L₀ : ℕ := 20000 * (((p.eval (2 ^ 0) + 1) * (k + 1) * (j 0 + 1)) ^ 5)
    * (p.eval (2 ^ 0) + 1)
  refine ⟨max E L₀, ?_⟩
  intro m
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · -- `m = 0`
    subst h0
    have hK : 20000 * (((p.eval (2 ^ 0) + 1) * (k + 1) * (j 0 + 1)) ^ 5)
        * (p.eval (2 ^ 0) + 1) ≤ max E L₀ := le_max_right _ _
    have h1 : (2 ^ 0 : ℕ) ^ max E L₀ = 1 := by simp
    rw [h1]
    exact le_trans hK (by omega)
  · -- `m ≥ 1`
    have hm1 : 1 ≤ m := hpos
    let n : ℕ := 2 ^ m
    have hn2 : 2 ≤ n := two_le_two_pow m hm1
    have hj' : j m + 1 ≤ n ^ e := by
      show j m + 1 ≤ (2 ^ m) ^ e
      exact hj m hm1
    have hcore : 20000 * (((p.eval n + 1) * (k + 1) * (j m + 1)) ^ 5) * (p.eval n + 1)
        ≤ n ^ E := prod_le_pow_core p k (j m) e n hn2 hj'
    have hfin : n ^ E ≤ n ^ (max E L₀) :=
      pow_le_pow_right' (a := n) (by omega) (le_max_left _ _)
    exact le_trans (le_trans hcore hfin) (Nat.le_add_right _ _)

/-! ## §4 两条实例 -/

/-- **`BridgeAssembly.hK`**（`k`、`mm` 固定）：第三因子 `mm + 1 ≤ n^(mm+1)`。 -/
theorem hK_holds (p : ℕ[X]) (k mm : ℕ) :
    ∃ K : ℕ, ∀ m,
      20000 * (((p.eval (2 ^ m) + 1) * (k + 1) * (mm + 1)) ^ 5) * (p.eval (2 ^ m) + 1)
        ≤ (2 ^ m) ^ K + K :=
  hK_holds_gen p k (fun _ => mm) (mm + 1) (by
    intro m hm
    exact Growth.le_pow_self (mm + 1) (2 ^ m) (two_le_two_pow m hm))

/-- 卡上原样（第三因子 `m + 1 ≤ 2^m`，指数预算 `e = 1`）。 -/
theorem hK_holds_succ (p : ℕ[X]) (k : ℕ) :
    ∃ K : ℕ, ∀ m,
      20000 * (((p.eval (2 ^ m) + 1) * (k + 1) * (m + 1)) ^ 5) * (p.eval (2 ^ m) + 1)
        ≤ (2 ^ m) ^ K + K :=
  hK_holds_gen p k (fun m => m) 1 (by
    intro m hm
    show m + 1 ≤ (2 ^ m) ^ 1
    simpa using succ_le_two_pow m)

end PvsNP.PolyGrowth

#print axioms PvsNP.PolyGrowth.eval_two_pow_le
#print axioms PvsNP.PolyGrowth.prod_le_pow_core
#print axioms PvsNP.PolyGrowth.hK_holds_gen
#print axioms PvsNP.PolyGrowth.hK_holds
#print axioms PvsNP.PolyGrowth.hK_holds_succ
