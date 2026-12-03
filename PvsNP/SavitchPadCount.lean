/-
# L14i · 写 `W n` 个零：计数器从哪来 —— 走 (C)，把「不行」钉成定理

本文件**只新建**，不改任何已有文件。零 `sorry` / `admit` / 新 `axiom`。

## 结论（先说）

现成的两条路都不成立，且不是「再调调」能补的：

1. **自环写零段（`realTM15w` 的 `padQ`）永远不出口**。
   `blind_pad_run`：只要某态 `q` 在空左带、任意头符/右带上一律写一格 `a` 并回到 `q`，
   那么 `run t` 恰好写 `t` 格 —— **写几格由外部步数 `t` 决定，不由机器决定**。
   `pad15w_never_halts`：这一支永远不停机。
   `pad15w_exact_iff`：`run t` 写够 `W n` 格 ⟺ `t = W n`。
   也就是说 L13v/L13x 的 `run (12 + W n)` 是**把答案当步数递进去**，不是机器的能力。

2. **带出口的写零段（L14g 的 `realTM19e`）出口是固定的**。
   `pad19_adds_two`：从 `padQ` 走完出口永远只前插 **2** 格，与输入无关（常量）。
   而 `W 4 = 4`，`W` 无界（`W 8 = 5`）⇒ 常量 2 永远不够。

## 结构性结论（精确理由）

`Cfg`（state/left/head/right）**不用加字段**；缺的是**带上计数块**：
环的出口判据必须读带面（已写格数 vs 存好的目标 `W n`），也就是 `incrW` + `readScratchW`
那套「写一格、计数加一、读到相等才走」，而不是 `Q` 里的状态或外部步数。
`106` 处右带里没有可读的计数块（见 §4 的 `readScratchW … = none`）。
-/

import PvsNP.SavitchPadExit
import PvsNP.SavitchUnifiedBase
import PvsNP.SavitchScratchDone

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 40000

namespace PvsNP
namespace SavitchPadCount

open TM SavitchStackTM SavitchRealTM SavitchBackMerge SavitchScratchPad SavitchPadAll
  SavitchEntrySeam SavitchDriverBackFix SavitchScanEntrySeam SavitchFullChain SavitchFieldFromBand
  SavitchUnifiedBase SavitchPadExit SavitchScratchDone SavitchScratchInit SavitchScratchW

/-- 纯列表账：`replicate t a ++ a :: R = replicate (t+1) a ++ R`。 -/
theorem replicate_append_cons {Γ : Type} (a : Γ) :
    ∀ (t : ℕ) (R : List Γ), List.replicate t a ++ a :: R = List.replicate (t + 1) a ++ R
  | 0, R => rfl
  | t + 1, R => by
    simp only [List.replicate_succ, List.cons_append, replicate_append_cons a t R]

/-! ## §1 一般不可能性：盲自环写零段既不出口、也不能自己数

假设（就是 `padQ` 的真实转移形状）：在空左带、任意头符 `g`、任意右带 `r`，
一步写一格 `a`、回到同一状态 `q`，头符归 `b`。 -/

theorem blind_pad_run {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {q : Q} {a b : Γ}
    (h : ∀ g r, ¬ M.halted ⟨q, [], g, r⟩ ∧ M.step ⟨q, [], g, r⟩ = ⟨q, [], b, a :: r⟩)
    (t : ℕ) (R : List Γ) :
    M.run t ⟨q, [], b, R⟩ = ⟨q, [], b, List.replicate t a ++ R⟩ := by
  induction t generalizing R with
  | zero => simp [TM.run]
  | succ t ih =>
    show M.run t (M.step ⟨q, [], b, R⟩) = _
    rw [(h b R).2, ih (a :: R), replicate_append_cons a t R]

/-- 写几格 = 走几步：格数是**外部步数**，不是输入的函子。 -/
theorem blind_pad_len {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {q : Q} {a b : Γ}
    (h : ∀ g r, ¬ M.halted ⟨q, [], g, r⟩ ∧ M.step ⟨q, [], g, r⟩ = ⟨q, [], b, a :: r⟩)
    (t : ℕ) (R : List Γ) :
    (M.run t ⟨q, [], b, R⟩).right.length = t + R.length := by
  rw [blind_pad_run M h t R]
  simp [List.length_replicate]

/-- 盲自环**永远不停机** —— 没有出口可言。 -/
theorem blind_pad_never_halts {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {q : Q} {a b : Γ}
    (h : ∀ g r, ¬ M.halted ⟨q, [], g, r⟩ ∧ M.step ⟨q, [], g, r⟩ = ⟨q, [], b, a :: r⟩)
    (t : ℕ) (R : List Γ) :
    ¬ M.halted (M.run t ⟨q, [], b, R⟩) := by
  rw [blind_pad_run M h t R]
  exact (h b (List.replicate t a ++ R)).1

/-! ## §2 落到真机 `realTM15w`：它的 `padQ` 正是盲自环 -/

/-- `realTM15w` 的 `padQ` 满足盲自环假设（`padQ ≠ accept/reject`，一步回 `padQ`）。 -/
theorem pad15w_hyp (g : Alph) (r : List Alph) :
    ¬ realTM15w.halted (⟨padQ, [], g, r⟩ : Cfg (Fin 108) Alph) ∧
    realTM15w.step (⟨padQ, [], g, r⟩ : Cfg (Fin 108) Alph)
      = ⟨padQ, [], blankA, symOf SG.z0 :: r⟩ := by
  refine ⟨?_, padQ_step_w g r⟩
  intro hh
  rcases hh with hh | hh
  · exact absurd (padQ_val ▸ congrArg Fin.val hh) (by decide)
  · exact absurd (padQ_val ▸ congrArg Fin.val hh) (by decide)

/-- 所以：`realTM15w` 的写零自环**永远不停机**。 -/
theorem pad15w_never_halts (t : ℕ) (R : List Alph) :
    ¬ realTM15w.halted (realTM15w.run t ⟨padQ, [], blankA, R⟩) :=
  blind_pad_never_halts realTM15w pad15w_hyp t R

/-- 而且写了几格完全等于走了几步：`t + R.length`。 -/
theorem pad15w_zeros (t : ℕ) (R : List Alph) :
    (realTM15w.run t ⟨padQ, [], blankA, R⟩).right.length = t + R.length :=
  blind_pad_len realTM15w pad15w_hyp t R

/-- **判决式**：`run t` 恰好写够 `W n` 格 ⟺ `t = W n`。
    即「写 `W n` 个零」只能靠**把 `W n` 当步数递进去**，机器自己不知道 `W n`。 -/
theorem pad15w_exact_iff (n t : ℕ) (R : List Alph) :
    (realTM15w.run t ⟨padQ, [], blankA, R⟩).right.length = R.length + W n ↔ t = W n := by
  rw [pad15w_zeros]
  omega

/-! ## §3 另一条路（L14g 出口式）：写零量是常量 `2` -/

/-- 出口式从 `padQ` 两步入 `106`，右带只多 **2** 格，与 `R` 无关。 -/
theorem pad19_adds_two (R : List Alph) :
    (realTM19e.run 2 (⟨up19 padQ, [], blankA, R⟩ : Cfg Q19 Alph)).right.length
      = R.length + 2 := by
  rw [pad_exit_run2]
  simp

/-- **常量不够**：`W 4 = 4`，常量 `2` 差 `2` 格；`2 ≠ 4`。 -/
theorem pad19_const_short : W 4 = 4 ∧ (2 : ℕ) ≠ 4 ∧ (2 : ℕ) < W 4 := by
  refine ⟨by decide, by decide, by decide⟩

/-- `W` 无界：`W 8 = 5 > 2`，所以常量 2 对更大的 `n` 只会差得更多。 -/
theorem W_unbounded_sample : W 8 = 5 ∧ (2 : ℕ) < W 8 := by
  refine ⟨by decide, by decide⟩

/-! ## §4 结构性结论的可检验面：`106` 处没有可读的计数块 -/

/-- `106` 处右带只有 `4` 格，`readScratchW` 在 `W 4` 处读不到任何计数（`none`）。 -/
theorem at106_no_counter :
    (realTM19e.run 10 (init19e [false])).right.length = 4 ∧
    readScratchW ((realTM19e.run 10 (init19e [false])).right) (W 4) = none := by
  refine ⟨by decide, by decide⟩

/-- 缺口：需 `1 + 4·W 4 = 17`，实有 `4`，差 `13`。 -/
theorem at106_gap :
    (1 + 4 * W 4 : ℕ) = 17 ∧
    (realTM19e.run 10 (init19e [false])).right.length = 4 ∧
    (1 + 4 * W 4) - (realTM19e.run 10 (init19e [false])).right.length = 13 := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## §5 数字（`#eval`） -/

#eval (realTM19e.run 10 (init19e [false])).state.val
#eval (realTM19e.run 10 (init19e [false])).right.length
#eval W 4
#eval W 8
#eval (realTM15w.run 4 ⟨padQ, [], blankA, []⟩).right.length
#eval (realTM15w.run 7 ⟨padQ, [], blankA, []⟩).right.length
#eval readScratchW ((realTM19e.run 10 (init19e [false])).right) (W 4)
#eval 1 + 4 * W 4

theorem seventeen_ne_four : (17 : ℕ) ≠ 4 := by decide
theorem thirteen_ne_zero : (13 : ℕ) ≠ 0 := by decide

/-! ## §6 公理表 -/

#print axioms blind_pad_run
#print axioms blind_pad_len
#print axioms blind_pad_never_halts
#print axioms pad15w_hyp
#print axioms pad15w_never_halts
#print axioms pad15w_zeros
#print axioms pad15w_exact_iff
#print axioms pad19_adds_two
#print axioms pad19_const_short
#print axioms W_unbounded_sample
#print axioms at106_no_counter
#print axioms at106_gap
#print axioms seventeen_ne_four
#print axioms thirteen_ne_zero

end SavitchPadCount
end PvsNP
