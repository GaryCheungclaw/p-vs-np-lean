/-
# L47 · 预算半的逐输入收口：`Spre` 下移，`hpre` 拿掉

（对应 `NOTES_L47_BUDGETFINAL.md`；上游 `NOTES_L44_BUDGET2.md` / `NOTES_L45_PREFIXSPACE.md`）

## 要证什么

L44 的 `sliceMachineOracle_bufBudget''` 里 `hpre` 写成了**单一常数** `Spre`：

```
∀ x T, T ≤ prefixTime l m x → space(前缀跑 T 步) ≤ Spre
```

前缀空间至少 `|x|` 格（`SprePrefix = |x| + 1 + prefixTime`），所以「对全体 `x` 用同一个
常数 `Spre`」这个形状本身**不可满足**（真空前提，与 L44 抓到的 `hloopS` 真空性同源）。

本文件把它下移到逐输入层：`Spre` 直接用 `SprePrefix l m x`，由 L45 的
`hpre_prefix_space_all` 无条件供给。于是**唯一的前提**剩下 `hhalts`
（枚举段对每个输入跑完），这正是终稿第 3 条前提的最终形态。

## 收口方式（题面第 3 条）

`BufBudgetRun M A D` 本身就是「逐输入」的（`∀ x t, …`），所以无需改定义。要做的是把
`hD` 的算术从「逐输入存在一档 `D`」压成**一个常数 `D`**：

- `SprePrefix_budget`：`max (Spre+prefixTime) (max Spre (m+2+Spre) + b) ≤ 6|x| + C`，
  其中 `C = 6|tab| + 14m + 27 + b`（`|tab| = (l.flatMap CodeBits.unary).length`）。
- `linear_le_pow_add`：取 `D := 30 + C`，则 `6n + C ≤ n^D + D` 对**所有** `n` 成立
  （`n = 0` 靠 `D`；`n ∈ [1,5]` 靠 `D ≥ 30 ≥ 6n`；`n ≥ 6` 靠 `n^D ≥ n² ≥ 6n`）。

于是 `D = 30 + (6|tab| + 14m + 27 + b)` 是一个**与输入无关的常数**，
`∀ x, max … ≤ |x|^D + D` 成立 —— 这就是正确的收口。

零 sorry / 零假定理；不改任何已存在 `.lean`。
-/
import PvsNP.SliceFamilyBudget2
import PvsNP.SliceFamilyPrefixSpace

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace PvsNP

open SliceFamilyOracle
open EnumLoopOracle
open PvsNP.EnumLoop (homeAt Padded)

/-! ## §1 算术：线性式 `≤ n^(30+C) + (30+C)`（对所有 `n`） -/

/-- 关键算术：`D := 30 + C` 时，`6n + C ≤ n^D + D` 对**所有** `n : ℕ` 成立。
- `n = 0`：`0 + C ≤ D`（`D = 30 + C`）。
- `1 ≤ n ≤ 5`：`6n ≤ 30 ≤ D ≤ n^D + D`。
- `n ≥ 6`：`n^D ≥ n^2 = n·n ≥ 6n`，故 `6n + C ≤ n^D + C ≤ n^D + D`。 -/
theorem linear_le_pow_add (n C : ℕ) : 6 * n + C ≤ n ^ (30 + C) + (30 + C) := by
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0; simp
  rcases Nat.lt_or_ge n 6 with h6 | h6
  · -- `1 ≤ n ≤ 5`：`6n ≤ 30`
    have h30 : 6 * n ≤ 30 := by omega
    have hpow : 1 ≤ n ^ (30 + C) := Nat.one_le_pow (30 + C) n hnpos
    omega
  · -- `n ≥ 6`：`n^D ≥ n^2 ≥ 6n`
    have hpow : n ^ 2 ≤ n ^ (30 + C) := Nat.pow_le_pow_right hnpos (by omega)
    have hsq : n ^ 2 = n * n := pow_two n
    have hmul : 6 * n ≤ n * n := Nat.mul_le_mul_right n h6
    omega

/-! ## §2 `hD` 的逐输入常数下界 -/

/-- 终稿的 `D`：`30 + (6|tab| + 14m + 27 + b)`，`|tab| = (l.flatMap CodeBits.unary).length`。 -/
def budgetD (l : List ℕ) (m b : ℕ) : ℕ :=
  30 + (6 * (l.flatMap CodeBits.unary).length + 14 * m + 27 + b)

/-- `hD` 的逐输入形式在**单一常数** `D = budgetD l m b` 下成立
（`hpre` 取 `SprePrefix`，由 `SprePrefix_budget` + `linear_le_pow_add`）。 -/
theorem budget_le_pow (l : List ℕ) (m b : ℕ) (x : List Bool) :
    max (SprePrefix l m x + prefixTime l m x)
        (max (SprePrefix l m x) (m + 2 + SprePrefix l m x) + b)
      ≤ x.length ^ budgetD l m b + budgetD l m b := by
  have h := SprePrefix_budget l m b x
  have h2 := linear_le_pow_add x.length
    (6 * (l.flatMap CodeBits.unary).length + 14 * m + 27 + b)
  simp only [budgetD]
  omega

/-! ## §3 主定理：终稿第 3 条前提（最终形态，唯一前提 `hhalts`） -/

/-- **终稿第 3 条前提（最终形态）**：`BufBudgetRun (sliceMachineOracle B l m D).M A D`，
`D = budgetD l m b`。

前提只剩**一件真正的机器事实**：

- `hhalts`：枚举段对每个输入**跑完**（`K` 步落在出口，形状 `LoopExitShape`）——
  即终稿里“`L` 可判定”的那一面。

其余都是**机器参数**（`B` 的内层机良构 `hblank/hne/hsA/hsR/haskA/haskR/hwrA/hwrR`、
`CleanHaltsB_O B A m b`），不是需要额外证明的缺口。
`hpre` 已被 `hpre_prefix_space_all` 无条件填掉（逐输入 `Spre = SprePrefix l m x`），
不再有单一常数 `Spre` 的真空问题。 -/
theorem sliceMachineOracle_bufBudgetFinal {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : OTM Qb (Option Bool)) (l : List ℕ) (m b : ℕ) (hm : 1 ≤ m) (hl : l ≠ [])
    (A : List Bool → Bool)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept)
    (hsR : B.start ≠ B.reject) (haskA : B.ask ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
    (hc : CleanHaltsB_O B A m b)
    (hhalts : ∀ x : List Bool, ∃ (K : ℕ) (e : Cfg (Qb ⊕ Fin 6) (Option Bool)),
      (EnumLoopOracle.loopOTM B).orun A K
          (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
            OCfg (Qb ⊕ Fin 6) (Option Bool)) = ⟨e, []⟩ ∧ LoopExitShape (Qb := Qb) m e) :
    BufBudgetRun (sliceMachineOracle B l m (budgetD l m b)).M A (budgetD l m b) :=
  sliceMachineOracle_bufBudget B l m (budgetD l m b) A (fun x T => by
    obtain ⟨K, e, hK, hexit⟩ := hhalts x
    exact le_trans
      (chainOTMRaw_space_add_buf_le_halts B l m b K hm hl A (SprePrefix l m x)
        hblank hne hsA hsR haskA haskR hwrA hwrR hc x
        (hpre_prefix_space_all B l m A x) hK hexit T)
      (budget_le_pow l m b x))

end PvsNP

#print axioms PvsNP.linear_le_pow_add
#print axioms PvsNP.budget_le_pow
#print axioms PvsNP.sliceMachineOracle_bufBudgetFinal
