/-
A19 · 无界带截断：`t` 步只可能影响头附近 `t` 格

## 本卡做了什么（4 行）
1. **头位置界**（验收 3）：`headAt_natAbs_le`：`|headAt t| ≤ t`（每步位移 `∈ {-1,0,1}`）。
2. **可达半径**（验收 1）：`beyond_reach`：`|p - headAt 0| > t ⇒ cellAt t p = cellAt 0 p`，
   对 `t` 归纳——`t+1` 时用「头在 `t` 时刻到不了 `p`」（正是头位置界），故 `p` 格没被写。
3. **因果锥 / 有限截断**（验收 2）：`truncate_ok`：初始带上**半径 `t` 窗口**的内容
   （加状态、头符号）决定时刻 `t` **半径 `t` 窗口**内的全部 `cellAt`。窗口外的格子由
   `beyond_reach` 说明「就是初始值、没被动过」，两半合起来 = 整条无界带被 `2t+1` 格截断。
4. **数字**：`#eval`：`t = 3` 时受影响格数 `2·3+1 = 7`；证 `7 ≠ 3`、`9 ≠ 19`；
   并在 `demoR` 上 `#eval` 验证距离 5 的格 3 步后没变。

## 诚实边界
`truncate_ok` 只谈**窗口内**的时刻 `t` 取值（`|p| ≤ t`）。窗口外是 `beyond_reach` 的
「原封不动」，不是「被窗口决定」——这是真话：初始带窗口外可以是任意符号，它们在 `t` 步内
根本没被读/写过。两句话拼起来才是完整的有限截断陈述。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SpaceTimeBand

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.SpaceTimeTruncate

open PvsNP
open PvsNP.SpaceTime
open PvsNP.SpaceTimeBand

variable {Q Γ : Type} [DecidableEq Q]
variable (M : TM Q Γ)

/-! ## §0 位移不超过 1，进而头走不出 `t` -/

/-- `x + shift d` 离原点不超过 `|x| + 1`。 -/
lemma natAbs_shift_le (x : ℤ) (d : Dir) : (x + shift d).natAbs ≤ x.natAbs + 1 := by
  cases d with
  | left =>
      show (x + (-1 : ℤ)).natAbs ≤ x.natAbs + 1
      calc (x + (-1 : ℤ)).natAbs ≤ x.natAbs + (-1 : ℤ).natAbs := Int.natAbs_add_le _ _
        _ = x.natAbs + 1 := by norm_num
  | right =>
      show (x + (1 : ℤ)).natAbs ≤ x.natAbs + 1
      calc (x + (1 : ℤ)).natAbs ≤ x.natAbs + (1 : ℤ).natAbs := Int.natAbs_add_le _ _
        _ = x.natAbs + 1 := by norm_num
  | stay =>
      show (x + (0 : ℤ)).natAbs ≤ x.natAbs + 1
      simp

/-- **验收 3**：`t` 步后头离出发点不超过 `t`（`headAt 0 = 0`）。 -/
theorem headAt_natAbs_le (c : Cfg Q Γ) (t : ℕ) : (headAt M c t).natAbs ≤ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [headAt_succ]
      by_cases h : M.halted (M.run t c)
      · simp only [headStep, h, ite_true]
        omega
      · simp only [headStep, h, ite_false]
        have := natAbs_shift_le (headAt M c t) ((M.δ (M.run t c).state (M.run t c).head).2.2)
        omega

/-! ## §1 可达半径：超半径的格原封不动 -/

/-- **验收 1（核心）**：`t` 步之内，离初始头位置超过 `t` 的格**没被碰过**。 -/
theorem beyond_reach (c : Cfg Q Γ) (t : ℕ) (p : ℤ)
    (h : t < (p - headAt M c 0).natAbs) : cellAt M c t p = cellAt M c 0 p := by
  have h0 : headAt M c 0 = (0 : ℤ) := rfl
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
      rw [h0, sub_zero] at h
      have hh : t < p.natAbs := by omega
      -- 头在 `t` 时刻到不了 `p`
      have hne : headAt M c t ≠ p := by
        intro e
        have hb := headAt_natAbs_le M c t
        rw [e] at hb
        omega
      rw [cell_local M c t p]
      by_cases hhalt : M.halted (M.run t c)
      · rw [ite_eq_left hhalt]
        exact ih p (by rw [h0, sub_zero]; exact hh)
      · rw [ite_eq_right hhalt, ite_eq_right hne]
        exact ih p (by rw [h0, sub_zero]; exact hh)

/-! ## §2 因果锥：窗口内容决定窗口内取值 -/

omit [DecidableEq Q] in
lemma halted_congr {c c' : Cfg Q Γ} (h : c.state = c'.state) :
    (M.halted c ↔ M.halted c') := by
  unfold TM.halted
  rw [h]

omit [DecidableEq Q] in
/-- `move` 不改状态。 -/
lemma move_state (s : Q) (l : List Γ) (a : Γ) (r : List Γ) (d : Dir) :
    (M.move s l a r d).state = s := by
  cases d with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

/-- 一步之后的状态只由「旧状态 + 头符号 + 是否停机」决定。 -/
lemma step_state (c : Cfg Q Γ) :
    (M.step c).state
      = if M.halted c then c.state else (M.δ c.state c.head).1 := by
  by_cases h : M.halted c
  · simp [TM.step, h]
  · simp [TM.step, h, move_state M]

/-- **因果锥**：初始带 `|k| ≤ t` 的窗口（+ 状态 + 头符号）一致 ⇒ 每一时刻
`s ≤ t`、窗口 `|p| ≤ t` 内的取值、状态、头位置全都一致。 -/
theorem cone_agree (c c' : Cfg Q Γ) (t : ℕ)
    (hst : c.state = c'.state) (hhd : c.head = c'.head)
    (hwin : ∀ k : ℤ, k.natAbs ≤ t → cellRel M c k = cellRel M c' k) :
    ∀ s : ℕ, s ≤ t →
      (M.run s c).state = (M.run s c').state ∧
      headAt M c s = headAt M c' s ∧
      (∀ p : ℤ, p.natAbs ≤ t → cellAt M c s p = cellAt M c' s p) := by
  intro s
  induction s with
  | zero =>
      intro _
      refine ⟨hst, rfl, ?_⟩
      intro p hp
      have h0 : cellAt M c 0 p = cellRel M c p := by
        show cellRel M c (p - (0 : ℤ)) = cellRel M c p
        rw [sub_zero]
      have h1 : cellAt M c' 0 p = cellRel M c' p := by
        show cellRel M c' (p - (0 : ℤ)) = cellRel M c' p
        rw [sub_zero]
      rw [h0, h1]
      exact hwin p hp
  | succ s ih =>
      intro hs
      obtain ⟨ihst, ihhead, ihcell⟩ := ih (by omega)
      -- 头符号一致：头格 = `cellAt s (headAt s)`，且在窗口内
      have hheadsym : (M.run s c).head = (M.run s c').head := by
        have h1 : cellAt M c s (headAt M c s) = (M.run s c).head := by
          simp only [cellAt]
          obtain ⟨q, l, a, r⟩ := M.run s c
          show cellRel M ⟨q, l, a, r⟩ (headAt M c s - headAt M c s) = a
          rw [sub_self]
          exact cellRel_zero M q l a r
        have h2 : cellAt M c' s (headAt M c' s) = (M.run s c').head := by
          simp only [cellAt]
          obtain ⟨q, l, a, r⟩ := M.run s c'
          show cellRel M ⟨q, l, a, r⟩ (headAt M c' s - headAt M c' s) = a
          rw [sub_self]
          exact cellRel_zero M q l a r
        have hb : (headAt M c s).natAbs ≤ t := by
          have := headAt_natAbs_le M c s
          omega
        calc (M.run s c).head = cellAt M c s (headAt M c s) := h1.symm
          _ = cellAt M c' s (headAt M c s) := ihcell _ hb
          _ = cellAt M c' s (headAt M c' s) := by rw [ihhead]
          _ = (M.run s c').head := h2
      have hδ : M.δ (M.run s c).state (M.run s c).head
          = M.δ (M.run s c').state (M.run s c').head := by
        rw [ihst, hheadsym]
      have hhalt := halted_congr M ihst
      refine ⟨?_, ?_, ?_⟩
      · -- 状态一致
        rw [run_succ, run_succ, step_state, step_state, ihst, hheadsym]
        by_cases h : M.halted (M.run s c)
        · rw [ite_eq_left h, ite_eq_left (hhalt.mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun hh => h (hhalt.mpr hh))]
      · -- 头位置一致
        rw [headAt_succ, headAt_succ]
        show headStep M (M.run s c) (headAt M c s)
            = headStep M (M.run s c') (headAt M c' s)
        simp only [headStep]
        by_cases h : M.halted (M.run s c)
        · rw [ite_eq_left h, ite_eq_left (hhalt.mp h), ihhead]
        · rw [ite_eq_right h, ite_eq_right (fun hh => h (hhalt.mpr hh)), ihhead, hδ]
      · -- 格子一致（窗口内）
        intro p hp
        rw [cell_local M c s p, cell_local M c' s p]
        by_cases h : M.halted (M.run s c)
        · rw [ite_eq_left h, ite_eq_left (hhalt.mp h)]
          exact ihcell p hp
        · rw [ite_eq_right h, ite_eq_right (fun hh => h (hhalt.mpr hh))]
          by_cases hhp : headAt M c s = p
          · have hhp' : headAt M c' s = p := by rw [← ihhead]; exact hhp
            rw [ite_eq_left hhp, ite_eq_left hhp']
            show (M.δ (M.run s c).state (M.run s c).head).2.1
                = (M.δ (M.run s c').state (M.run s c').head).2.1
            rw [hδ]
          · have hhp' : ¬ (headAt M c' s = p) := by
              intro e
              exact hhp (by rw [ihhead]; exact e)
            rw [ite_eq_right hhp, ite_eq_right hhp']
            exact ihcell p hp

/-- **验收 2**：有限截断——初始带 `2t+1` 格窗口决定时刻 `t` 窗口内的全部取值。 -/
theorem truncate_ok (c c' : Cfg Q Γ) (t : ℕ)
    (hst : c.state = c'.state) (hhd : c.head = c'.head)
    (hwin : ∀ k : ℤ, k.natAbs ≤ t → cellRel M c k = cellRel M c' k)
    (p : ℤ) (hp : p.natAbs ≤ t) :
    cellAt M c t p = cellAt M c' t p :=
  (cone_agree M c c' t hst hhd hwin t le_rfl).2.2 p hp

/-! ## §3 数字：`t = 3` 的窗口只有 `2·3+1 = 7` 格 -/

/-- 窗口 `[-t, t]` 的格数。 -/
def windowCount (t : ℕ) : ℕ := 2 * t + 1

#eval windowCount 3
-- 距离 5 的格，3 步后确实没动（`demoR` 上数值抽查，非证明）
#eval (cellAt SpaceTimeBand.demoR SpaceTimeBand.padA 3 5
        == cellAt SpaceTimeBand.demoR SpaceTimeBand.padA 0 5)

theorem windowCount_three : windowCount 3 = 7 := by decide
theorem seven_ne_three : (7 : ℕ) ≠ 3 := by decide
theorem nine_ne_nineteen : (9 : ℕ) ≠ 19 := by decide

end PvsNP.SpaceTimeTruncate

#print axioms PvsNP.SpaceTimeTruncate.headAt_natAbs_le
#print axioms PvsNP.SpaceTimeTruncate.beyond_reach
#print axioms PvsNP.SpaceTimeTruncate.truncate_ok
#print axioms PvsNP.SpaceTimeTruncate.windowCount_three
#print axioms PvsNP.SpaceTimeTruncate.seven_ne_three
