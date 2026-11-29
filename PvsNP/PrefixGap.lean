import PvsNP.SyncLemma

/-!
# T26 · `OtmAccept` 的**非前缀封闭**实例 —— 唯一能真否掉 `hflip` `homeAt` 形状的路

## 0. 一句话

T25 证了两条相反的线：

* `flipAccept_otmAccept_prefix_closed`（真结论）：`FlipAccept B j` 迫使
  `OtmAccept j (s ++ extra) → OtmAccept j s`（`s ≠ []`）；
* `flipAccept_of_never_otm` / `flipAccept_eagerTM` / `flipAccept_neverTM`：恒假/恒真两端都满足 `FlipAccept`。

所以「宽度守恒 + 同步引理」**否不掉** `hflip` 的 `homeAt` 形状。要真否掉，只能拿出
`OtmAccept` 的**非前缀封闭实例**：某个真实编号 `j` 上，某个证书 `y` 满足
`OtmAccept j (y ++ extra)` 但 `¬ OtmAccept j y`。本文件**造出这个实例**（§1–§5），
并由此得到一个**强结论**（§6）：

> 在那个编号 `jWalk` 上，`FlipAccept B jWalk` 对**任何**机器 `B` 都假。
> 也就是说 `hflip` 的 `homeAt` 形状在 `jWalk` 这类目标上**不可满足**，
> 不是「宽度守恒否掉它」，而是「目标语言本身就不合作」。

## 1. 机器：走右直到 blank，然后接受

`walkTM`：状态 `0` 走右、`1` 接受、`2` 拒绝；字母表 `Fin 2`，`0` 是 blank，
输入格一律写成 `1`。读非 blank 就右移，读到 blank 就进 `1`（接受）。

* 长度 `n` 的输入：第 `n` 步后头落在第一个 blank 上，第 `n+1` 步接受。
* 时间界取 `p = X * X`：`p.eval 1 = 1`（不够，1 步时还在走）、`p.eval 2 = 4`（够，已接受且驻点）。
* 于是 `[true]` 上**不接受**、`[true,true]` 上**接受** —— 非前缀封闭。

## 2. 判据

零 sorry / admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
-/

namespace PvsNP
namespace PrefixGap

open Polynomial

open PvsNP.SelfRefSem (OtmAccept)
open PvsNP.HFlipReal (FlipAccept)
open PvsNP.FlipAcceptSat (jReject enumDecider_jReject not_otmAccept_jReject)

set_option synthInstance.maxSize 4000

/-! ## 1. 走右到位机（`Q = Fin 3`, `Γ = Fin 2`） -/

/-- 走右直到读到 blank（`0`）就接受；读非 blank 就右移。状态：`0` 走、`1` 接受、`2` 拒绝。 -/
def walkTM : OTM (Fin 3) (Fin 2) where
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp := fun _ => 1
  δ := fun _ a => if a = 0 then (1, 0, Dir.stay) else (0, a, Dir.right)
  ask := 2
  yes := 0
  no := 0
  wr := fun _ _ => none

/-! ## 2. 编号（`enumDecider` 满射） -/

/-- 「读到 blank 就接受」的 decider，多项式 `X * X`。 -/
noncomputable def walkDec : OracleDecider := ⟨3, 2, walkTM, Polynomial.X * Polynomial.X⟩

/-- 取那个编号。 -/
noncomputable def jWalk : ℕ := Classical.choose (enumDecider_surjective walkDec)

theorem enumDecider_jWalk : enumDecider jWalk = walkDec :=
  Classical.choose_spec (enumDecider_surjective walkDec)

/-! ## 3. 两条具体运行 + 两个多项式取值 -/

/-- 长度 `1`、`1` 步：状态仍是 `start = 0`（还在走）。 -/
theorem walk_run_one :
    (walkTM.orun upspaceOracle 1 (walkTM.oinit [true])).cfg.state = (0 : Fin 3) := by
  simp [OTM.orun, OTM.ostep, OTM.plain, OTM.oinit, TM.init, TM.step, TM.halted, TM.move,
    walkTM]

/-- 长度 `2`、`4` 步：已在 `accept = 1`（第 3 步接受，此后驻点）。 -/
theorem walk_run_four :
    (walkTM.orun upspaceOracle 4 (walkTM.oinit [true, true])).cfg.state = (1 : Fin 3) := by
  simp [OTM.orun, OTM.ostep, OTM.plain, OTM.oinit, TM.init, TM.step, TM.halted, TM.move,
    walkTM]

theorem walk_poly_one : ((Polynomial.X * Polynomial.X : ℕ[X]).eval [true].length) = 1 := by
  simp [Polynomial.eval_mul]

theorem walk_poly_two : ((Polynomial.X * Polynomial.X : ℕ[X]).eval [true, true].length) = 4 := by
  simp [Polynomial.eval_mul]

/-! ## 4. 两个真值：`[true]` 不接受、`[true,true]` 接受 -/

/-- 单格证书**不被**接受（时间界 `1` 步不够走完）。 -/
theorem not_otmAccept_single : ¬ OtmAccept jWalk [true] := by
  unfold OtmAccept
  rw [enumDecider_jWalk]
  show ¬ (((walkTM.orun upspaceOracle ((Polynomial.X * Polynomial.X : ℕ[X]).eval [true].length)
    (walkTM.oinit [true])).cfg.state) = (1 : Fin 3))
  rw [walk_poly_one, walk_run_one]
  exact fun h => absurd h (by decide)

/-- 两格证书**被**接受（`4` 步足够，且接受后驻点）。 -/
theorem otmAccept_double : OtmAccept jWalk [true, true] := by
  unfold OtmAccept
  rw [enumDecider_jWalk]
  show (((walkTM.orun upspaceOracle ((Polynomial.X * Polynomial.X : ℕ[X]).eval [true, true].length)
    (walkTM.oinit [true, true])).cfg.state) = (1 : Fin 3))
  rw [walk_poly_two, walk_run_four]

/-! ## 5. 主定理：`OtmAccept` 存在非前缀封闭实例 -/

/-- **`OtmAccept_not_prefix_closed`**：存在真编号 `j` 与 `s ≠ []`，使得
`OtmAccept j (s ++ extra)` 真但 `OtmAccept j s` 假 —— 即在追加方向上「越加越真」。
（T25 的 `flipAccept_otmAccept_prefix_closed` 因此**不是** `OtmAccept` 的结构性质，
它纯粹是 `FlipAccept` 强加的。） -/
theorem OtmAccept_not_prefix_closed :
    ∃ (j : ℕ) (s extra : List Bool), OtmAccept j (s ++ extra) ∧ ¬ OtmAccept j s :=
  ⟨jWalk, [true], [true], by simpa using otmAccept_double, not_otmAccept_single⟩

/-- 同一条，带 `s ≠ []`（正是 `flipAccept_otmAccept_prefix_closed` 假设的形状）。 -/
theorem OtmAccept_not_prefix_closed_ne :
    ∃ (j : ℕ) (s extra : List Bool), s ≠ [] ∧ OtmAccept j (s ++ extra) ∧ ¬ OtmAccept j s :=
  ⟨jWalk, [true], [true], by simp, by simpa using otmAccept_double, not_otmAccept_single⟩

/-! ## 6. 对 `hflip` 的后果：这类目标上 `FlipAccept` **不可满足**

T25 的 `flipAccept_otmAccept_prefix_closed` 说：`FlipAccept B j` ⇒ `OtmAccept j` 在非空前缀上封闭。
所以只要目标 `j` 有「前缀缺口」，就**不存在**任何 `B` 使 `FlipAccept B j` 成立 ——
`hflip` 的 `homeAt` 形状在这些目标上是**空规格**（vacuous），而不是被宽度守恒排除的。
这就是「`hflip` 只对前缀封闭的目标 `j` 可满足」的精确写法。 -/

/-- **一般形式**：前缀缺口 ⇒ 该 `j` 上没有任何 `B` 满足 `FlipAccept`。 -/
theorem flipAccept_unsat_of_extension_gap {j : ℕ}
    (hgap : ∃ (s extra : List Bool), s ≠ [] ∧ OtmAccept j (s ++ extra) ∧ ¬ OtmAccept j s) :
    ∀ (Qb : Type) [DecidableEq Qb] (B : TM Qb (Option Bool)), ¬ FlipAccept B j := by
  obtain ⟨s, extra, hs, h1, h2⟩ := hgap
  intro Qb _ B hflip
  exact h2 (PvsNP.SyncLemma.flipAccept_otmAccept_prefix_closed B j hflip hs h1)

/-- **`flipAccept_needs_prefix_gap`**（主结论）：`jWalk` 上 `FlipAccept` 对任何机器都假。
即 `hflip` 的 `homeAt` 形状在这个**具体目标**上不可满足；活路只剩「换 `init` 形状」
或「把 `hflip` 限制到前缀封闭的 `j`」。 -/
theorem flipAccept_needs_prefix_gap :
    ∀ (Qb : Type) [DecidableEq Qb] (B : TM Qb (Option Bool)), ¬ FlipAccept B jWalk :=
  flipAccept_unsat_of_extension_gap (j := jWalk)
    ⟨[true], [true], by simp, by simpa using otmAccept_double, not_otmAccept_single⟩

/-- 具体写开：`jWalk` 上「跑到 `homeAt accept`」判据在 `[true]` 与 `[true,true]` 之间矛盾。 -/
theorem flipAccept_walk_contradiction (Qb : Type) [DecidableEq Qb] (B : TM Qb (Option Bool))
    (hflip : FlipAccept B jWalk) : False :=
  flipAccept_needs_prefix_gap Qb B hflip

/-! ## 7. 正面对照：缺口不存在时（`jAccept`）`FlipAccept` 可满足

T24 的 `flipAccept_satisfiable` 用的是恒假编号。这里补一条互补的：恒真编号上
`FlipAccept` 不可满足（`flipAccept_not_universal` 已给），而**恒假**编号上前缀封闭成立
（空真）——两端的 `OtmAccept` 都「没有缺口」，恰好都落在 `flipAccept_needs_prefix_gap`
的适用范围之外。 -/

/-- 恒假编号上 `OtmAccept` 确实前缀封闭（空真），与 §5 对照。 -/
theorem jReject_prefix_closed {s extra : List Bool} (h : OtmAccept jReject (s ++ extra)) :
    OtmAccept jReject s :=
  absurd h (not_otmAccept_jReject (s ++ extra))

/-! ## 8. 公理审计 -/

#print axioms PvsNP.PrefixGap.walk_run_one
#print axioms PvsNP.PrefixGap.walk_run_four
#print axioms PvsNP.PrefixGap.not_otmAccept_single
#print axioms PvsNP.PrefixGap.otmAccept_double
#print axioms PvsNP.PrefixGap.OtmAccept_not_prefix_closed
#print axioms PvsNP.PrefixGap.OtmAccept_not_prefix_closed_ne
#print axioms PvsNP.PrefixGap.flipAccept_unsat_of_extension_gap
#print axioms PvsNP.PrefixGap.flipAccept_needs_prefix_gap
#print axioms PvsNP.PrefixGap.flipAccept_walk_contradiction
#print axioms PvsNP.PrefixGap.jReject_prefix_closed

end PrefixGap
end PvsNP
