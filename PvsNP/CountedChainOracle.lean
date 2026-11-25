import PvsNP.CountedChainGuard

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option linter.dupNamespace false
set_option linter.unusedVariables false

/-!
# 接线：`tagLang` 的语言语义 + `padLen` 的多项式性 + `T = fun n => p.eval n`

三件收口：

1. `tagLang d i` 就是「第 `i` 号机器在空间预算 `padLen d |x|` 内接受 `x`」（v2 查询串语义）；
2. `padLen d n` 有**多项式上界** `16·2^d·(n+1)^(d+1)`，因此是多项式空间预算；
3. `satTagGuard` 的时间界可以写成 `ODecidesInTime` 要求的 `fun n => p.eval n`
   （把守卫多出来的那一步吸收进常数）。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

open Polynomial

/-- `tagLang` 的语言语义：等价于「第 `i` 号机器在预算 `padLen d |x|` 内接受 `x`」。 -/
theorem tagLang_iff (d i : ℕ) (x : List Bool) :
    x ∈ tagLang d i ↔ acceptsInSpace (spaceDeciderOf i).M x (padLen d x.length) = true := by
  show (tableOracle2 (q2 x (padLen d x.length) i) = true) ↔ _
  rw [tableOracle2_q2]

/-- `padLen` 至少是 `n+1`。 -/
theorem padLen_ge (d n : ℕ) : n + 1 ≤ padLen d n := by
  unfold padLen
  have h := PadCounted.blk_pad_ge n d
  omega

/-- `padLen` 的多项式上界：`16 · 2^d · (n+1)^(d+1)`。 -/
theorem padLen_le_poly (d n : ℕ) (hn : 1 ≤ n) :
    padLen d n ≤ 16 * 2 ^ d * (n + 1) ^ (d + 1) := by
  unfold padLen
  have h := PadCounted.blk_pad_le n d hn
  calc 2 * PowProof.blk (d * (Nat.log 2 n + 1) + 2) (n + 1)
      ≤ 2 * (8 * 2 ^ d * (n + 1) ^ (d + 1)) := Nat.mul_le_mul_left 2 h
    _ = 16 * 2 ^ d * (n + 1) ^ (d + 1) := by ring

/-- **空间预算是多项式**：存在 `q ∈ ℕ[X]` 使 `padLen d n ≤ q.eval n`。 -/
theorem padLen_poly (d : ℕ) :
    ∃ q : ℕ[X], ∀ n : ℕ, 1 ≤ n → padLen d n ≤ q.eval n := by
  refine ⟨C (16 * 2 ^ d) * (X + 1) ^ (d + 1), ?_⟩
  intro n hn
  have h := padLen_le_poly d n hn
  simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one] using h

/-- **`ODecidesInTime` 形状（`T = fun n => p.eval n`）**：守卫机的时间界能把守卫的那一步
吸收进多项式常数，于是时间函数正是 `OracleP` 要的形状。 -/
theorem satTagGuard_ODecidesInTime (d i : ℕ) (hd1 : 1 ≤ d) :
    ∃ p : ℕ[X], ODecidesInTime (satTagGuard d i) tableOracle2 (tagLangGuard d i)
      (fun n => p.eval n) := by
  refine ⟨ChainProof.chainBudgetPoly d i + 1, ?_⟩
  have h := satTagGuard_decidesInTime d i hd1
  simpa [Polynomial.eval_add, Polynomial.eval_one] using h

#print axioms PvsNP.tagLang_iff
#print axioms PvsNP.padLen_poly
#print axioms PvsNP.satTagGuard_ODecidesInTime

end PvsNP
