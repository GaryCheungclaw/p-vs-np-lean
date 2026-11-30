/-
# L136 · 补 `hp`：前端步数 `frontSteps` 的多项式/常数上界

`SliceFamilyV6B.sliceFamilyCorrectOn_v6b` 只剩下一条数值前提 `hp`：

```
1 + (l.sum + l.length)
  + frontSteps (coeffsOf q) (fun n => hHSteps 0 c1 n)
      (ctSteps (tabOf l).length) [] + 3
  ≤ dV6 c1 csp ksp (l.flatMap CodeBits.unary)
```

本文件把它**证成定理**（不再是前提）。路径完全「白捡」（按闭式代数）：

* 空输入 `x = []`：`unarySteps [] = 4`、`polyEval [0,c1] 0 = 0`；
* `hHSteps 0 c1 0 = 25`（`mulSteps c1 0 = 6`，与 `c1` 无关）；
* `ctSteps L 0 = 4L + 6`，而 `|tab| = l.sum + l.length`（`V6B.tab_length`）；
* 于是 `frontSteps … [] = 4·(l.sum+l.length) + 37`，`hp` 的左边 `= 5·(l.sum+l.length) + 41`；
* 右边 `dV6 = normE [0,c1] tab + PspE … + 1`，其中
  `normE [0,c1] tab ≥ 5·|tab| + 45`（`normE_of` 的底数 `≥ |tab|+4`、指数 `≥ 2`、
  常数尾 `4·dT5 = 65668` 兜住小 `|tab|`），已经盖住左边。

零 sorry / 零假定理；不改任何已存在 `.lean`。
-/

import PvsNP.SliceFamilyV6B
import PvsNP.SliceFamilyH
import PvsNP.SliceFamilyCT

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace PvsNP
namespace SliceFamilyFrontSteps

open PvsNP.EvalPolyTM (polyEval)
open Polynomial

/-! ## §1 空输入上 `frontSteps` 的闭式 -/

/-- `x = []` 时 `frontSteps` 拆开（`|x| = 0`、`unarySteps [] = 4`）。 -/
theorem frontSteps_nil_eq (cs : List ℕ) (hs ct : ℕ → ℕ) :
    PvsNP.SliceFamilyFront.frontSteps cs hs ct []
      = 5 + (hs 0 + 1 + ct (polyEval cs 0)) := by
  rw [PvsNP.SliceFamilyFront.frontSteps_eq]
  simp only [List.length_nil, PvsNP.ChainFrontUnary.unarySteps, Nat.mul_zero, Nat.zero_add]

/-! ## §2 `hHSteps 0 c1 0 = 25`（与 `c1` 无关） -/

theorem mulRounds_zero (c1 P : ℕ) : PvsNP.SliceFamilyH.mulRounds c1 0 P = 0 := rfl

theorem hHSteps_zero (c1 : ℕ) : PvsNP.SliceFamilyH.hHSteps 0 c1 0 = 25 := by
  unfold PvsNP.SliceFamilyH.hHSteps PvsNP.SliceFamilyH.hSteps PvsNP.SliceFamilyH.mulSteps
  rw [mulRounds_zero]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]

/-! ## §3 `ctSteps L 0 = 4L + 6` -/

theorem ctSteps_zero (L : ℕ) : PvsNP.SliceFamilyCT.ctSteps L 0 = 4 * L + 6 := by
  simp only [PvsNP.SliceFamilyCT.ctSteps, Nat.mul_zero, Nat.zero_mul, Nat.zero_add]

/-! ## §4 `normE [0,c1] tab ≥ 5·|tab| + 45` -/

/-- 纯算术：底数 `≥ t+2`、指数 `≥ 2`，常数尾 `65668` 兜小 `t`。 -/
theorem five_le_pow_add (t E : ℕ) (hE : 2 ≤ E) (a : ℕ) (ha : t + 2 ≤ a) :
    5 * t + 45 ≤ a ^ E + 65668 := by
  have hpow : (t + 2) ^ 2 ≤ a ^ E :=
    Nat.le_trans (PvsNP.SliceFamilyNorm.pow_le_pow_exp (by omega) hE)
      (PvsNP.SliceFamilyNorm.pow_le_pow_base ha _)
  have h2 : 5 * t + 45 ≤ (t + 2) ^ 2 + 65668 := by
    nlinarith [sq_nonneg (t : ℤ), Nat.zero_le t]
  exact Nat.le_trans h2 (Nat.add_le_add_right hpow 65668)

/-- `normE_of` 的通用下界：底数 `≥ t+2`、指数 `≥ 2`，常数尾 `4·dT5` 兜小 `t`。 -/
theorem normE_of_ge_five (B L t : ℕ) (hL : 2 ≤ L) :
    5 * t + 45 ≤ PvsNP.SliceFamilyNorm.normE_of B L t := by
  have hbase : t + 2 ≤ 2 * B + 2 + t := by omega
  have hexp : 2 ≤ (L + 1) * PvsNP.T5.dT5 := by
    have h := PvsNP.T5.two_le_dT5
    nlinarith
  have htail : 65668 ≤ (L + 1) * PvsNP.T5.dT5 + PvsNP.T5.dT5 := by
    have h3 : 3 ≤ L + 1 := by omega
    have hmul : 3 * PvsNP.T5.dT5 ≤ (L + 1) * PvsNP.T5.dT5 :=
      Nat.mul_le_mul_right _ h3
    have hsum := Nat.add_le_add_right hmul PvsNP.T5.dT5
    have hval : 3 * PvsNP.T5.dT5 + PvsNP.T5.dT5 = 65668 := by
      rw [PvsNP.T5.dT5_val]
    omega
  unfold PvsNP.SliceFamilyNorm.normE_of
  exact Nat.le_trans (five_le_pow_add t ((L + 1) * PvsNP.T5.dT5) hexp
    (2 * B + 2 + t) hbase) (Nat.add_le_add_left htail _)

theorem normE_zero_ge (c1 : ℕ) (tab : List Bool) :
    5 * tab.length + 45 ≤ PvsNP.SliceFamilyNorm.normE [0, c1] tab := by
  unfold PvsNP.SliceFamilyNorm.normE
  simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.add_zero]
  exact normE_of_ge_five (c1 + 1) 2 tab.length (by norm_num)

/-! ## §5 `hp` 本体 -/

/-- **`hp`（`SliceFamilyV6B.sliceFamilyCorrectOn_v6b` 的第 6 个 `…` 前提）**：

钉死前端在空输入上的步数账，装进 `dV6`。`W ∈ OracleP A` 不出现（纯数值）。 -/
theorem hp_v6b (l : List ℕ) {c1 csp ksp : ℕ} (q : ℕ[X])
    (hcoeffs : PvsNP.SliceFamilyCoeffs.coeffsOf q = [0, c1]) :
    1 + (l.sum + l.length)
      + PvsNP.SliceFamilyFront.frontSteps (PvsNP.SliceFamilyCoeffs.coeffsOf q)
          (fun n => PvsNP.SliceFamilyH.hHSteps 0 c1 n)
          (PvsNP.SliceFamilyCT.ctSteps (PvsNP.SliceFamilyCT.tabOf l).length) [] + 3
    ≤ PvsNP.SliceFamilyV6.dV6 c1 csp ksp (l.flatMap PvsNP.CodeBits.unary) := by
  have htab_len : (PvsNP.SliceFamilyCT.tabOf l).length = l.sum + l.length :=
    PvsNP.SliceFamilyV6B.tab_length l
  have hpoly : polyEval (PvsNP.SliceFamilyCoeffs.coeffsOf q) 0 = 0 := by
    rw [hcoeffs, PvsNP.SliceFamilyH.polyEval_pair]
    simp
  have hfs : PvsNP.SliceFamilyFront.frontSteps (PvsNP.SliceFamilyCoeffs.coeffsOf q)
        (fun n => PvsNP.SliceFamilyH.hHSteps 0 c1 n)
        (PvsNP.SliceFamilyCT.ctSteps (PvsNP.SliceFamilyCT.tabOf l).length) []
      = 4 * (l.sum + l.length) + 37 := by
    rw [frontSteps_nil_eq, hpoly, hHSteps_zero, ctSteps_zero, htab_len]
    omega
  have hNE : 5 * (l.sum + l.length) + 45
      ≤ PvsNP.SliceFamilyNorm.normE [0, c1] (l.flatMap PvsNP.CodeBits.unary) := by
    rw [← PvsNP.SliceFamilyV6B.tab_length l]
    exact normE_zero_ge c1 (l.flatMap PvsNP.CodeBits.unary)
  rw [hfs]
  unfold PvsNP.SliceFamilyV6.dV6
  omega

/-- **逐字对齐检查**：`hp_v6b` 直接喂 `sliceFamilyCorrectOn_v6b` 的 `hp` 槽（含 `W` 量化）。 -/
example (l : List ℕ) {c1 csp ksp : ℕ} (A : List Bool → Bool) :
    ∀ W : PvsNP.Language, W ∈ PvsNP.OracleP A → ∀ (q : Polynomial ℕ),
      PvsNP.SliceFamilyCoeffs.coeffsOf q = [0, c1] →
      1 + (l.sum + l.length)
        + PvsNP.SliceFamilyFront.frontSteps (PvsNP.SliceFamilyCoeffs.coeffsOf q)
            (fun n => PvsNP.SliceFamilyH.hHSteps 0 c1 n)
            (PvsNP.SliceFamilyCT.ctSteps (PvsNP.SliceFamilyCT.tabOf l).length) [] + 3
      ≤ PvsNP.SliceFamilyV6.dV6 c1 csp ksp (l.flatMap PvsNP.CodeBits.unary) := by
  intro W _hW q hq
  exact hp_v6b l q hq

end SliceFamilyFrontSteps
end PvsNP
