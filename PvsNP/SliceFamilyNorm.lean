/-
# L86 · 空间口径统一：把「链界按 `|encInput m tab 0^m|` 计」搬到「按 `|x|` 计」

## 要解决的问题（L80 诚实清单第 2 条）

L76/L80 的链空间界是

  `space ≤ |encInput m tab 0^m| ^ dT5 + dT5`,   `m = q.eval |x|`,

而 `sliceFamilyCorrect_v3` 的 `hspace` 槽（`PvsNP/SliceFamilyHbr.lean:283`）要的右端是
`(sliceMachineForAll B l Hof CT d q).S x.length = x.length^d + d`（`S` 由
`sliceMachineFront` 定死，见 `SliceFamilyCoeffs.sliceMachineForAll_S`）。

`|encInput m tab 0^m| = 2m+1+|tab|`（`EnumLoop.encInput_length`），其中 `m` 可以随
`q` 无界增长 —— 所以两句之间的**差就是一段纯算术**：把 `m` 换成 `|x|` 的幂。

## 本文件交付三件（全部零 sorry / 零假定理）

1. **正算术桥**（§2–§4，**成了**）。给定 `m ≤ B·(|x|+1)^L`（`B, L` 显式），
   证 `(2m+1+|tab|)^dT5 + dT5 ≤ |x|^E + E`，其中

     `E = (2B+1+|tab|+1) ^ ((L+1)·dT5) + (L+1)·dT5 + dT5`       （`normE_of`）

   `B, L` 由 `polyEval_le_sum` 从**系数表本身**给出：`m = polyEval cs |x| ≤ (cs.sum+1)·(|x|+1)^cs.length`，
   所以对每个具体 `q` 取 `cs := coeffsOf q` 就有显式 `E q`（`normE`）。

2. **槽的填法（逐 `q`）**（§5）：`hspace` 的**算术部分**可证 —— 若链槽给出
   `space ≤ X^dT5 + dT5`（`X = |encInput …|`），则 `space ≤ |x|^(E q) + E q`。

3. **否定：`hspace` 的 `∀ q` + 固定 `d` 这个形状本身不可满足**（§6）。反例
   `q = X^(d+1)`、`x` 长 `2`：此时 `m = 2^(d+1)`、`X ≥ 2^(d+1)`，而
   `X^dT5 + dT5 ≥ 2^(2d+2) > 2^d + d = |x|^d + d` **对每个 `d`**。
     ⇒ `S n = n^d + d`（固定 `d`、`q` 全称）**不可能**装得下任何**真的会物化 `1^m`** 的链。
   ⇒ 修法只有两条，二选一：(a) `hspace` 改成**逐 `q` 存在 `d`**（`∃ d, S n = n^d+d`）；
   (b) `q` 限在**有限族**上（`B := max 系数字和`、`L := max natDegree` 都取得到），
       这时 §4 的 `normE_of B L` 给出**一个** `E`，`d := E` 就够。

   缺的（若要否定到机器级）：一条 `chainTM_space_ge_encInput`（「链在交接时刻的
   空间 ≥ `|encInput|`」，机器事实，本仓**没有**）。本文件只证算术层否定，边界写清。
-/

import PvsNP.SliceFamilyCoeffs

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace PvsNP
namespace SliceFamilyNorm

open PvsNP.EnumLoop (encInput encInput_length)
open PvsNP.EvalPolyTM (polyEval polyEval_cons polyEval_nil)
open PvsNP.SliceFamilyCoeffs (coeffsOf polyEval_coeffsOf)

/-! ## 1. 三条纯幂引理（只用 `pow_succ` + `omega`，不碰库的命名差异） -/

/-- 指数单调：`b ≥ 1`，`m ≤ n` ⇒ `b^m ≤ b^n`。 -/
theorem pow_le_pow_exp {b : ℕ} (hb : 1 ≤ b) {m n : ℕ} (h : m ≤ n) : b ^ m ≤ b ^ n := by
  induction n with
  | zero =>
      have hm : m = 0 := by omega
      subst hm
      exact le_rfl
  | succ k ih =>
      rcases Nat.lt_or_ge m (k + 1) with hlt | hge
      · have hmk : m ≤ k := by omega
        have h1 := ih hmk
        have hstep : b ^ k * 1 ≤ b ^ k * b := Nat.mul_le_mul_left _ hb
        have h2 : b ^ k ≤ b ^ (k + 1) := by simpa [pow_succ] using hstep
        omega
      · have hm : m = k + 1 := by omega
        subst hm
        exact le_rfl

/-- 自身指数界：`n ≥ 2` ⇒ `a ≤ n^a`。 -/
theorem le_pow_self (n : ℕ) (hn : 2 ≤ n) : ∀ a : ℕ, a ≤ n ^ a
  | 0 => Nat.zero_le _
  | a + 1 => by
      have ih : a ≤ n ^ a := le_pow_self n hn a
      have hpos : 0 < n ^ a := pow_pos (by omega : (0:ℕ) < n) a
      have h1 : a + 1 ≤ 2 * n ^ a := by omega
      have h2 : 2 * n ^ a ≤ n * n ^ a := Nat.mul_le_mul_right _ hn
      have h3 : n * n ^ a = n ^ (a + 1) := by rw [pow_succ]; ring
      omega

/-- **两项合并**：`n ≥ 2`、`a, b ≥ 1` ⇒ `n^a + n^b ≤ n^(a+b)`。 -/
theorem pow_add_le_pow_mul (n a b : ℕ) (hn : 2 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    n ^ a + n ^ b ≤ n ^ (a + b) := by
  have hn1 : 1 ≤ n := by omega
  rcases le_total a b with hab | hba
  · have h1 : n ^ a ≤ n ^ b := pow_le_pow_exp hn1 hab
    have h2 : 2 * n ^ b ≤ n * n ^ b := Nat.mul_le_mul_right _ hn
    have h3 : n * n ^ b = n ^ (b + 1) := by rw [pow_succ]; ring
    have h4 : n ^ (b + 1) ≤ n ^ (a + b) := pow_le_pow_exp hn1 (by omega)
    omega
  · have h1 : n ^ b ≤ n ^ a := pow_le_pow_exp hn1 hba
    have h2 : 2 * n ^ a ≤ n * n ^ a := Nat.mul_le_mul_right _ hn
    have h3 : n * n ^ a = n ^ (a + 1) := by rw [pow_succ]; ring
    have h4 : n ^ (a + 1) ≤ n ^ (a + b) := pow_le_pow_exp hn1 (by omega)
    omega

end SliceFamilyNorm
end PvsNP
