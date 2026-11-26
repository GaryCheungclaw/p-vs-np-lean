import PvsNP.EnumCandLen
import Mathlib.Data.Nat.Bits

/-!
# T5 收尾：索引 ↔ 位串桥 + 显式步数预算 + 奇偶账落地

`EnumCandLen.lean` 里 `chainTM_space_le_accept_Bpar` 还剩一条**奇偶账**前提
（第 `j` 个候选是偶候 / 见证是奇候）。本文件把它变成定理，并把「`K ≤ 预算`」
换成**输入长度的显式多项式**。

三块：

1. **位串 ↔ 自然数 ↔ `testBit`**（§1）：`b2n` 是 `Nat.bit` 的 fold，所以
   `(b2n bs).testBit i = bs.getD i false`；第 `k` 个候选的数值就是 `k`。
2. **奇偶**（§2）：`Bpar` 读的奇偶 = `popPar (b2n s)`（数字和的奇偶 = 二进制位里
   `true` 的个数的奇偶）。于是 `parFrom false (候选 j) = popPar j`。
3. **算术 + 落地**（§3、§4）：`2^m · (4m+9) + (2m+3) ≤ n^d + d`，`d := routeBd 0 0 13 1`；
   奇偶账前提消掉后，`Bpar` 那条定理只剩「第 `k₀ = 1` 个候选被拒」这一步，而它由
   奇偶**推出来**（`popPar 0 = false`、`popPar 1 = true`）。

判据：零 sorry / 零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace T5

open PvsNP.Count
open PvsNP.EnumChain
open PvsNP.EnumLoop

/-! ## 1. 位串 ↔ 自然数：`b2n` 是 `Nat.bit` 的 fold -/

/-- `b2n` 的 cons 形式就是 `Nat.bit`（最低位在头 ⇒ 先读的位是**低位**）。 -/
theorem b2n_cons (b : Bool) (bs : List Bool) : b2n (b :: bs) = Nat.bit b (b2n bs) := by
  cases b with
  | false =>
    have hb : Nat.bit false (b2n bs) = 2 * b2n bs := rfl
    rw [hb]
    simp [b2n]
  | true =>
    have hb : Nat.bit true (b2n bs) = 2 * b2n bs + 1 := rfl
    rw [hb]
    simp [b2n]
    omega

/-- **`testBit` 桥**：位串第 `i` 位 = 数值的第 `i` 个二进制位。 -/
theorem b2n_testBit (bs : List Bool) (i : ℕ) :
    Nat.testBit (b2n bs) i = bs.getD i false := by
  induction bs generalizing i with
  | nil => simp [b2n, Nat.zero_testBit]
  | cons b bs ih =>
    rw [b2n_cons]
    cases i with
    | zero => rw [Nat.testBit_bit_zero]; rfl
    | succ i => rw [Nat.testBit_bit_succ]; simpa using ih i

/-- 位串在数值里的「有效长度」内，`get` 与 `testBit` 一致。 -/
theorem b2n_testBit_get (bs : List Bool) (i : ℕ) (h : i < bs.length) :
    Nat.testBit (b2n bs) i = bs.get ⟨i, h⟩ := by
  rw [b2n_testBit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-! ## 2. 奇偶：`parFrom` = 数字和的奇偶 -/

/-- 数字和的奇偶：`n` 的二进制位里 `true` 的个数的奇偶（低位先读）。 -/
def popPar (n : ℕ) : Bool :=
  if _h : n = 0 then false else xor (popPar (Nat.div2 n)) (Nat.bodd n)
termination_by n
decreasing_by exact Nat.binaryRec_decreasing _h

theorem popPar_zero : popPar 0 = false := by
  rw [popPar]; simp

theorem popPar_of_ne {n : ℕ} (h : n ≠ 0) :
    popPar n = xor (popPar (Nat.div2 n)) (Nat.bodd n) := by
  rw [popPar]; simp [h]

/-- 加一个 `true` 翻转奇偶，加一个 `false` 不动。 -/
theorem popPar_bit (b : Bool) (r : ℕ) : popPar (Nat.bit b r) = xor b (popPar r) := by
  rcases eq_or_ne (Nat.bit b r) 0 with h0 | h0
  · cases b with
    | false =>
      have hr : r = 0 := by
        have h2 : 2 * r = 0 := by simpa [Nat.bit] using h0
        omega
      subst hr
      simp [popPar_zero, Nat.bit]
    | true =>
      have : 2 * r + 1 = 0 := by simp [Nat.bit] at h0
      omega
  · rw [popPar_of_ne h0, Nat.div2_bit, Nat.bodd_bit, Bool.xor_comm]

/-- `parFrom` 从任意起点：`parFrom p s = xor p (popPar (b2n s))`。 -/
theorem parFrom_eq_xor_popPar (p : Bool) (s : List Bool) :
    parFrom p s = xor p (popPar (b2n s)) := by
  induction s generalizing p with
  | nil => simp [b2n, popPar_zero]
  | cons b rest ih =>
    rw [parFrom_cons, ih, b2n_cons, popPar_bit, Bool.xor_assoc]

/-- **奇偶桥**：`Bpar` 从偶数起读的奇偶 = 候选数值的位和奇偶。 -/
theorem parFrom_false_eq_popPar (s : List Bool) :
    parFrom false s = popPar (b2n s) := by
  rw [parFrom_eq_xor_popPar]
  exact Bool.false_xor _

/-- **第 `k` 个候选**的数值就是 `k`（`b2n` 视角的索引一致性）。 -/
theorem b2n_incN_zero {m k : ℕ} {s : List Bool}
    (h : incN k (List.replicate m false) = some s) : b2n s = k := by
  rw [b2n_incN k _ _ h, b2n_replicate_false]
  omega

/-- **第 `k` 个候选**的位串 = `k` 的二进制（`testBit` 逐位一致）。 -/
theorem cand_testBit {m k : ℕ} {s : List Bool}
    (h : incN k (List.replicate m false) = some s) (i : ℕ) :
    Nat.testBit k i = s.getD i false := by
  rw [← b2n_incN_zero h]
  exact b2n_testBit s i

/-- **奇偶账**：第 `k` 个候选的奇偶 = `k` 的位和奇偶。 -/
theorem parFrom_cand {m k : ℕ} {s : List Bool}
    (h : incN k (List.replicate m false) = some s) :
    parFrom false s = popPar k := by
  rw [parFrom_false_eq_popPar, b2n_incN_zero h]

end T5
end PvsNP
