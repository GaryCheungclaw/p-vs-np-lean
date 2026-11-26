import PvsNP.CountedChain
import PvsNP.CodeEmit

/-!
# 预算算术：`n^d + d ≤ padLen (d+1) n`（`codeOracle` 路线收尾件 1）

`CodePrinter` 的链在非空输入上产出的预算字段是 `padLen (s.d+1) |x|`，
而 `PSPACE` 口径里 `s` 的预算是 `|x|^(s.d) + s.d`。要把两者接上，需要

    |x|^d + d ≤ padLen (d+1) |x|   （`d = s.d`，`|x| ≥ 1`）

本文件只做这件算术（`NOTES_CODEOR_ROUTE.md`「卡在哪 1」）：

* `pow_le_padLen`：`n^d ≤ padLen d n`（`n ≥ 1`）—— 由 `n < 2^(log₂n+1)` 直接放大；
* `pow_add_le_padLen_succ`：**上面那条**（`n ≥ 2` 走幂，`n = 1` 走 `padLen` 的常数项
  `6·2^(d+3) - 2`，因为 `1^k = 1` 纯幂放大不出来）。

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/

namespace PvsNP

/-- `padLen d n` 至少是 `n^d`（`n ≥ 1`）。

证明：`n < 2^(log₂n+1)`，所以 `n^d ≤ 2^(d(log₂n+1))`；
而 `padLen d n = 2·(2^(m+2)(n+2) - 1) ≥ 2^(m+2) ≥ 2^m`（`m = d(log₂n+1)`）。 -/
theorem pow_le_padLen (d n : ℕ) (hn : 1 ≤ n) : n ^ d ≤ padLen d n := by
  unfold padLen
  -- 幂放大
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have h1 : n ^ d ≤ (2 ^ (Nat.log 2 n + 1)) ^ d := Nat.pow_le_pow_left hlt.le d
  have h2 : (2 ^ (Nat.log 2 n + 1)) ^ d = 2 ^ (d * (Nat.log 2 n + 1)) := by
    rw [← Nat.pow_mul, Nat.mul_comm]
  -- `blk ≥ 2^m`
  have hA1 : 1 ≤ 2 ^ (d * (Nat.log 2 n + 1)) := Nat.two_pow_pos _
  have hB : 2 ^ (d * (Nat.log 2 n + 1) + 2) = 4 * 2 ^ (d * (Nat.log 2 n + 1)) := by
    rw [show d * (Nat.log 2 n + 1) + 2 = d * (Nat.log 2 n + 1) + 1 + 1 by ring]
    rw [Nat.pow_succ, Nat.pow_succ]
    ring
  have h3 : 2 ^ (d * (Nat.log 2 n + 1))
      ≤ PowProof.blk (d * (Nat.log 2 n + 1) + 2) (n + 1) := by
    unfold PowProof.blk
    set A := 2 ^ (d * (Nat.log 2 n + 1)) with hA
    set B := 2 ^ (d * (Nat.log 2 n + 1) + 2) with hBB
    have hB4 : B = 4 * A := hB
    have hB3 : B * 3 ≤ B * (n + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
    have hBpos : B + 1 ≤ B * 3 := by omega
    omega
  omega

/-- **收尾件 1**：`n^d + d ≤ padLen (d+1) n`（`n ≥ 1`）。

`n ≥ 2`：`n^d + d ≤ n^d + n^d = 2·n^d ≤ n·n^d = n^(d+1) ≤ padLen (d+1) n`；
`n = 1`：`1^d + d = d+1`，而 `padLen (d+1) 1 = 6·2^(d+3) - 2 ≥ 2^(d+3) ≥ d+3 > d+1`。 -/
theorem pow_add_le_padLen_succ (d n : ℕ) (hn : 1 ≤ n) :
    n ^ d + d ≤ padLen (d + 1) n := by
  rcases eq_or_lt_of_le hn with h | h
  · -- `n = 1`：纯幂失效，走常数项
    subst h
    have hlog : Nat.log 2 1 = 0 := Nat.log_one_right 2
    have harg : (d + 1) * (Nat.log 2 1 + 1) + 2 = d + 3 := by rw [hlog]; ring
    have hb : PowProof.blk (d + 3) (1 + 1) = 3 * 2 ^ (d + 3) - 1 := by
      unfold PowProof.blk
      norm_num
      rw [Nat.mul_comm]
    have hge : d + 1 ≤ PowProof.blk (d + 3) (1 + 1) := by
      rw [hb]
      have hpow : d + 3 ≤ 2 ^ (d + 3) := le_of_lt (Nat.lt_two_pow_self (n := d + 3))
      have hpos : 1 ≤ 2 ^ (d + 3) := Nat.two_pow_pos _
      omega
    unfold padLen
    rw [harg]
    simp only [Nat.one_pow]
    omega
  · -- `n ≥ 2`：幂放大
    have h2 : 2 ≤ n := h
    have hdn : d ≤ n ^ d :=
      le_trans (le_of_lt (Nat.lt_two_pow_self (n := d))) (Nat.pow_le_pow_left h2 d)
    have hstep : n ^ d + d ≤ n ^ (d + 1) := by
      have h3 : 2 * n ^ d ≤ n * n ^ d := Nat.mul_le_mul_right _ h2
      have h4 : n * n ^ d = n ^ (d + 1) := by rw [Nat.pow_succ]; ring
      omega
    exact le_trans hstep (pow_le_padLen (d + 1) n hn)

/-- **单调性的「诚实」版（双边）**：如果小预算下的运行**真的停机**（返回一个 halted 格局），
那么调大预算给出一模一样的结果 —— 两个方向都成立。

`CodeEmit.acceptsInSpace_mono_space` 只有「小 ⇒ 大」；反方向必须有本条的前提：
`PSPACE` 口径里的判定机在预算 `S` 上**不一定停机**（越界返回 `none`、或跑不完），
那时 `acceptsInSpace` 是 `false`，而大预算下可能变成 `true`（反例见 `PvsNP/BudgetGap.lean`）。 -/
theorem acceptsInSpace_eq_of_le_of_halts {k m : ℕ} (M : TM (Fin k) (Fin m))
    (x : List Bool) {S S' : ℕ} (hSS : S ≤ S') {c' : Cfg (Fin k) (Fin m)}
    (hrun : M.runInSpace S (configCount k m S) (M.init x) = some c') (hh : M.halted c') :
    acceptsInSpace M x S' = acceptsInSpace M x S := by
  have hle : configCount k m S ≤ configCount k m S' := configCount_mono hSS
  have hmonoT : M.runInSpace S (configCount k m S') (M.init x) = some c' :=
    runInSpace_some_mono M hrun hh hle
  have hspace : M.runInSpace S' (configCount k m S') (M.init x) = some c' :=
    TM.runInSpace_some_mono_space M hSS hmonoT
  unfold acceptsInSpace TM.acceptsInSpaceBound
  rw [hspace, hrun]

end PvsNP

#print axioms PvsNP.pow_le_padLen
#print axioms PvsNP.pow_add_le_padLen_succ
#print axioms PvsNP.acceptsInSpace_eq_of_le_of_halts
