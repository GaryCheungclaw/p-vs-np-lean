/-
A19 · 无界带截断：`t` 步只可能影响头附近 `t` 格

## 本卡做了什么（4 行）
1. **头位置界**：`head_bound`——`|headAt t - headAt 0| ≤ t`（每秒最多走一格；停机不动）。
2. **可达半径（核心）**：`beyond_reach`——离初始头超过 `t` 的格子跑 `t` 步后**根本没被动过**
   （`cellAt t p = cellAt 0 p`），对 `t` 归纳，用 `cell_local` + 头位置界。
3. **有限截断**：`truncate_ok`——两个配置初始状态相同、且初始带上窗口
   `|p - headAt 0| ≤ t` 内逐格相同，则跑 `t` 步后窗口内逐格仍相同；配合
   `change_within_window`（变了的格子必在窗口内），无界带就能截成 `2t+1` 格的有限对象。
4. **数字**：受影响格数 `2·t+1`（`t=3` 时 7）；`7 ≠ 3`、`9 ≠ 19`。

零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SpaceTimeBand

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.SpaceTimeTruncate

open PvsNP
open PvsNP.SpaceTime

variable {Q Γ : Type} [DecidableEq Q]
variable (M : TM Q Γ)

/-! ## §0 头每步只走 `-1/0/+1` -/

/-- 一步后的头坐标只可能是原坐标、`+1` 或 `-1`（停机则原地）。 -/
lemma headStep_cases (c : Cfg Q Γ) (h : ℤ) :
    headStep M c h = h ∨ headStep M c h = h + 1 ∨ headStep M c h = h - 1 := by
  unfold headStep
  by_cases hh : M.halted c
  · rw [ite_eq_left hh]; exact Or.inl rfl
  · rw [ite_eq_right hh]
    rcases hd : M.δ c.state c.head with ⟨s, a, d⟩
    cases d with
    | stay => exact Or.inl (by simp [shift])
    | right => exact Or.inr (Or.inl (by simp [shift]))
    | left => exact Or.inr (Or.inr (by simp [shift]; ring))

/-- **验收 3 / 头位置界**：`t` 步后头离起点不超过 `t`。 -/
theorem head_bound (c : Cfg Q Γ) (t : ℕ) :
    (headAt M c t - headAt M c 0).natAbs ≤ t := by
  have key : (headAt M c t).natAbs ≤ t := by
    induction t with
    | zero => simp [headAt]
    | succ t ih =>
        show (headStep M (M.run t c) (headAt M c t)).natAbs ≤ t + 1
        rcases headStep_cases M (M.run t c) (headAt M c t) with h | h | h
        · rw [h]; omega
        · rw [h]
          have := Int.natAbs_add_le (headAt M c t) (1 : ℤ)
          simp only [Int.natAbs_one] at this
          omega
        · rw [h]
          have := Int.natAbs_add_le (headAt M c t) (-1 : ℤ)
          simp at this
          omega
  simpa [headAt] using key

/-! ## §1 可达半径：半径外的格子 `t` 步内没被碰过 -/

/-- **验收 1（核心）**：`|p - headAt 0| > t` ⇒ 跑 `t` 步，第 `p` 格还是初值。 -/
theorem beyond_reach (c : Cfg Q Γ) (t : ℕ) (p : ℤ)
    (h : (p - headAt M c 0).natAbs > t) : cellAt M c t p = cellAt M c 0 p := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hp : (p - headAt M c 0).natAbs > t := by omega
      have hne : p ≠ headAt M c t := by
        intro he
        have hb := head_bound M c t
        rw [he] at hp
        omega
      rw [cell_local M c t p]
      by_cases hh : M.halted (M.run t c)
      · rw [ite_eq_left hh]; exact ih hp
      · rw [ite_eq_right hh]
        have h2 : ¬ (headAt M c t = p) := fun h' => hne h'.symm
        rw [ite_eq_right h2]; exact ih hp

/-- 与 `beyond_reach` 等价的「变了的格子必在窗口内」。 -/
theorem change_within_window (c : Cfg Q Γ) (t : ℕ) (p : ℤ)
    (hp : cellAt M c t p ≠ cellAt M c 0 p) :
    (p - headAt M c 0).natAbs ≤ t := by
  by_contra h
  exact hp (beyond_reach M c t p (by omega))

/-! ## §2 有限截断：窗口内容决定窗口内的 `t` 步取值 -/

/-- `step` 之后的状态只由旧状态、停机性、`δ` 决定（显式式）。 -/
lemma step_state (c : Cfg Q Γ) :
    (M.step c).state
      = if M.halted c then c.state else (M.δ c.state c.head).1 := by
  unfold TM.step
  by_cases hh : M.halted c
  · rw [ite_eq_left hh, ite_eq_left hh]
  · rw [ite_eq_right hh, ite_eq_right hh]
    rcases hd : M.δ c.state c.head with ⟨s, a, d⟩
    cases d with
    | stay => rfl
    | left => cases c.left <;> rfl
    | right => cases c.right <;> rfl

/-- 头格处 `cellAt` 就是配置的头符号。 -/
lemma cellAt_headAt (c : Cfg Q Γ) (s : ℕ) :
    cellAt M c s (headAt M c s) = (M.run s c).head := by
  simp [cellAt, cellRel]

/-- **不变量**：初始状态相同 + 窗口内初始格相同 ⇒ `s ≤ t` 步后
「状态相同 ∧ 头位置相同 ∧ 窗口内逐格相同」。 -/
lemma window_agree (c c' : Cfg Q Γ) (t s : ℕ) (hs : s ≤ t)
    (hstate : c.state = c'.state)
    (hwin : ∀ p, (p - headAt M c 0).natAbs ≤ t → cellAt M c 0 p = cellAt M c' 0 p) :
    (M.run s c).state = (M.run s c').state ∧
    headAt M c s = headAt M c' s ∧
    (∀ p, (p - headAt M c 0).natAbs ≤ t → cellAt M c s p = cellAt M c' s p) := by
  induction s with
  | zero =>
      refine ⟨hstate, rfl, ?_⟩
      intro p hp
      exact hwin p hp
  | succ s ih =>
      have hs' : s ≤ t := by omega
      obtain ⟨hst, hhd, hcell⟩ := ih hs'
      have hhiff : M.halted (M.run s c) = M.halted (M.run s c') := by
        unfold TM.halted; rw [hst]
      have hhead_in : (headAt M c s - headAt M c 0).natAbs ≤ t := by
        have := head_bound M c s
        omega
      have hcellhead : (M.run s c).head = (M.run s c').head := by
        have h1 : cellAt M c s (headAt M c s) = (M.run s c).head :=
          cellAt_headAt M c s
        have h2 : cellAt M c' s (headAt M c s) = (M.run s c').head := by
          rw [hhd]; exact cellAt_headAt M c' s
        rw [← h1, ← h2]
        exact hcell (headAt M c s) hhead_in
      have hstateStep : (M.step (M.run s c)).state = (M.step (M.run s c')).state := by
        rw [step_state M (M.run s c), step_state M (M.run s c')]
        by_cases hh : M.halted (M.run s c')
        · have hh0 : M.halted (M.run s c) := by rw [hhiff]; exact hh
          rw [ite_eq_left hh0, ite_eq_left hh, hst]
        · have hh0 : ¬ M.halted (M.run s c) := by rw [hhiff]; exact hh
          rw [ite_eq_right hh0, ite_eq_right hh, hst, hcellhead]
      have hheadStep : headAt M c (s + 1) = headAt M c' (s + 1) := by
        show headStep M (M.run s c) (headAt M c s)
          = headStep M (M.run s c') (headAt M c' s)
        unfold headStep
        by_cases hh : M.halted (M.run s c')
        · have hh0 : M.halted (M.run s c) := by rw [hhiff]; exact hh
          rw [ite_eq_left hh0, ite_eq_left hh, hhd]
        · have hh0 : ¬ M.halted (M.run s c) := by rw [hhiff]; exact hh
          rw [ite_eq_right hh0, ite_eq_right hh, hhd, hst, hcellhead]
      have hcellStep : ∀ p, (p - headAt M c 0).natAbs ≤ t →
          cellAt M c (s + 1) p = cellAt M c' (s + 1) p := by
        intro p hp
        rw [cell_local M c s p, cell_local M c' s p]
        by_cases hh : M.halted (M.run s c')
        · have hh0 : M.halted (M.run s c) := by rw [hhiff]; exact hh
          rw [ite_eq_left hh0, ite_eq_left hh]; exact hcell p hp
        · have hh0 : ¬ M.halted (M.run s c) := by rw [hhiff]; exact hh
          rw [ite_eq_right hh0, ite_eq_right hh]
          by_cases hpq : headAt M c' s = p
          · have hpqc : headAt M c s = p := by rw [hhd]; exact hpq
            rw [ite_eq_left hpqc, ite_eq_left hpq]
            unfold writeSym
            rw [hst, hcellhead]
          · have hpqc : ¬ (headAt M c s = p) := by rw [hhd]; exact hpq
            rw [ite_eq_right hpqc, ite_eq_right hpq]
            exact hcell p hp
      refine ⟨?_, hheadStep, hcellStep⟩
      show (M.run (s + 1) c).state = (M.run (s + 1) c').state
      rw [run_succ M c s, run_succ M c' s]
      exact hstateStep

/-- **验收 2**：初始窗口（半径 `t`）内容 + 初始状态决定 `t` 步后窗口内全部取值。
两个初始配置在窗口内一致（且状态相同）⇒ 跑 `t` 步后窗口内仍一致。 -/
theorem truncate_ok (c c' : Cfg Q Γ) (t : ℕ)
    (hstate : c.state = c'.state)
    (hwin : ∀ p, (p - headAt M c 0).natAbs ≤ t → cellAt M c 0 p = cellAt M c' 0 p) :
    ∀ p, (p - headAt M c 0).natAbs ≤ t → cellAt M c t p = cellAt M c' t p :=
  (window_agree M c c' t t le_rfl hstate hwin).2.2

/-! ## §3 数字：受影响格数 `2t+1` -/

/-- 半径 `t` 的窗口格数：`2t+1`。 -/
def affectedCells (t : ℕ) : ℕ := 2 * t + 1

/-- `t = 3` 时受影响 `2·3+1 = 7` 格。 -/
theorem affected_three : affectedCells 3 = 7 := rfl

theorem seven_ne_three : (7 : ℕ) ≠ 3 := by decide
theorem nine_ne_nineteen : (9 : ℕ) ≠ 19 := by decide

-- 受影响格数（t=3）应为 7，与 3 不同；每格门数 9 与 19 不同
#eval affectedCells 3
#eval ((7 : ℕ) == 3)
#eval ((9 : ℕ) == 19)

end PvsNP.SpaceTimeTruncate

#print axioms PvsNP.SpaceTimeTruncate.head_bound
#print axioms PvsNP.SpaceTimeTruncate.beyond_reach
#print axioms PvsNP.SpaceTimeTruncate.change_within_window
#print axioms PvsNP.SpaceTimeTruncate.truncate_ok
#print axioms PvsNP.SpaceTimeTruncate.seven_ne_three
#print axioms PvsNP.SpaceTimeTruncate.nine_ne_nineteen
