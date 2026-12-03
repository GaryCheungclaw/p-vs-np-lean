/-
A18 · 去掉窗口限制：用绝对坐标整带读回

## 本卡做了什么（4 行）
1. **整带读回**：`fromCells M c t nL nR` 只用 `cellAt t p`（绝对坐标，头位置 `headAt t`）
   拼回左带 / 头格 / 右带；两侧各至少读 1 格（`nL+1`、`nR+1` 格），**没有任何带长前提**。
   唯一的「状态」信息来自 `run`（`cellAt` 只给格子位置，不给状态）。
2. **核心（验收 2）**：`band_step_any`——对**任意** `nL nR`、只假设 `¬ halted c`，
   `winB (fromCells c 1 nL nR) = winB (TM.step c)`；编码版 `band_step_any_enc` 用 A12 的
   `enc` 单射落地。**唯一前提是 `¬ halted c`**，没有「带长 ≤ 1」。
   逐格版更强：`cellAt_one_any` 对**所有**整数 `p` 给出 `cellAt c 1 p` 与 `TM.step c` 的对齐。
3. **停机（验收 3）**：`halted_stuck`——停机后时空图逐格不动（`cellAt c 1 p = cellAt c 0 p`）；
   窗口版 `halted_stuck_win`。**诚实边界**：`fromCells` 的带长固定为 `nL+1`/`nR+1`，
   与 `c` 的实际列表长度无关，所以 `fromCells 1 = c` 这种**整-Cfg 等式**不成立
   （空左带时列表长度 0 ≠ nL+1）；「停机后不动」的正确载体是**逐格**与**三格窗口**，不是受限宽度的 Cfg。
4. **数字**：`#eval` 带长 3 的配置一步前后；`(9:ℕ) ≠ 19`。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SpaceTime
import PvsNP.SpaceTimeSemantics

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.SpaceTimeBand

open PvsNP
open PvsNP.DagSemantics
open PvsNP.SpaceTime
open PvsNP.SpaceTimeSemantics

/-! ## §0 整带读回：全部用绝对坐标 `cellAt` -/

/-- 时刻 `t` 的状态（`cellAt` 只管格子，状态必须从 `run` 取）。 -/
def stateAt {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) (t : ℕ) : Q :=
  (M.run t c).state

/-- 左带读回：最近格先（`left[0]` = 绝对坐标 `h-1`），共 `nL+1` 格。**至少 1 格，无需宽度前提**。 -/
def leftBand {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) (t : ℕ) (nL : ℕ) : List Γ :=
  cellAt M c t (headAt M c t - 1) ::
    (List.range nL).map (fun i => cellAt M c t (headAt M c t - 2 - (i : ℤ)))

/-- 右带读回：最近格先（`right[0]` = 绝对坐标 `h+1`），共 `nR+1` 格。 -/
def rightBand {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) (t : ℕ) (nR : ℕ) : List Γ :=
  cellAt M c t (headAt M c t + 1) ::
    (List.range nR).map (fun i => cellAt M c t (headAt M c t + 2 + (i : ℤ)))

/-- **验收 1：整带读回**。左带 / 头格 / 右带全部由 `cellAt` 在绝对坐标上取值拼出。 -/
def fromCells {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) (t nL nR : ℕ) : Cfg Q Γ :=
  ⟨stateAt M c t, leftBand M c t nL, cellAt M c t (headAt M c t), rightBand M c t nR⟩

@[simp] theorem leftBand_length {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ)
    (t nL : ℕ) : (leftBand M c t nL).length = nL + 1 := by simp [leftBand]

@[simp] theorem rightBand_length {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ)
    (t nR : ℕ) : (rightBand M c t nR).length = nR + 1 := by simp [rightBand]

/-- 读回的第一格就是头左邻格（`getD 0`）。 -/
theorem leftBand_zero {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) (t nL : ℕ) :
    (leftBand M c t nL).getD 0 M.blank = cellAt M c t (headAt M c t - 1) := rfl

/-- 读回的第一格就是头右邻格。 -/
theorem rightBand_zero {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) (t nR : ℕ) :
    (rightBand M c t nR).getD 0 M.blank = cellAt M c t (headAt M c t + 1) := rfl

/-! ## §1 一步逐格对齐（覆盖整条带，无半径） -/

/-- `cellAt` 在 `t = 1` 就是把 `TM.step` 的配置按绝对坐标读回来（定义层面相等）。 -/
theorem cellAt_one_any {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) (p : ℤ) :
    cellAt M c 1 p = cellRel M (M.step c) (p - headStep M c 0) := rfl

/-- `t = 1` 的头坐标就是 `headStep c 0`（定义层面相等）。 -/
theorem headAt_one {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    headAt M c 1 = headStep M c 0 := rfl

/-- **整条带（所有整数 `p`）**：时刻 1 的格子只由「是否停机 / 头是否在此 / 写符号」决定。
`p` 取遍 ℤ，**没有半径、没有窗口**。 -/
theorem cellAt_one_local {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) (p : ℤ) :
    cellAt M c 1 p
      = if M.halted c then cellRel M c p
        else if p = 0 then writeSym M c else cellRel M c p := by
  rw [cellAt_one_any]
  have := cellAbs_step M c 0 p
  simpa [cellAbs] using this

/-! ## §2 核心：任意带长的整带读回（唯一前提 `¬ halted`） -/

/-- 三格窗口（默认值用 `M.blank`，与 `cellRel` 一致）。 -/
def winB (M : TM Bool Bool) (c : Cfg Bool Bool) : WCfg :=
  ⟨c.state, c.left.getD 0 M.blank, c.head, c.right.getD 0 M.blank⟩

/-- **验收 2**：`fromCells c 1 nL nR` 读回的三格窗口 = `TM.step c` 的三格窗口。
对**任意** `nL nR` 成立；唯一前提是 `¬ halted c`（无任何带长 / 宽度上界）。 -/
theorem band_step_any (M : TM Bool Bool) (c : Cfg Bool Bool)
    (h : ¬ M.halted c) (nL nR : ℕ) :
    winB M (fromCells M c 1 nL nR) = winB M (M.step c) := by
  simp only [winB, fromCells, stateAt, WCfg.mk.injEq]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · -- 左邻格：读回第 0 格 ↔ `step` 的左带第 0 格
    rw [leftBand_zero, cellAt_one_any, headAt_one]
    have hk : (headStep M c 0 - 1) - headStep M c 0 = (-1 : ℤ) := by omega
    rw [hk]
    exact (cellRel_neg M (M.step c).state (M.step c).left (M.step c).head (M.step c).right 0).symm
  · -- 头格
    rw [cellAt_one_any, headAt_one]
    have hk : headStep M c 0 - headStep M c 0 = (0 : ℤ) := by omega
    rw [hk, cellRel_zero]
  · -- 右邻格
    rw [rightBand_zero, cellAt_one_any, headAt_one]
    have hk : (headStep M c 0 + 1) - headStep M c 0 = (1 : ℤ) := by omega
    rw [hk]
    exact (cellRel_pos M (M.step c).state (M.step c).left (M.step c).head (M.step c).right 0).symm

/-- **验收 2（编码版）**：用 A12 的 `enc` 单射落地到窗口相等。 -/
theorem band_step_any_enc (M : TM Bool Bool) (c : Cfg Bool Bool)
    (h : ¬ M.halted c) (nL nR : ℕ) :
    enc (winB M (fromCells M c 1 nL nR)) = enc (winB M (M.step c)) := by
  rw [band_step_any M c h nL nR]

/-- 编码相等 ⇒ 窗口相等（`enc` 单射，A12 的 `enc_injective`）。 -/
theorem band_step_any_conv (M : TM Bool Bool) (c : Cfg Bool Bool)
    (h : ¬ M.halted c) (nL nR : ℕ) :
    winB M (fromCells M c 1 nL nR) = winB M (M.step c) :=
  (enc_eq_iff _ _).mp (band_step_any_enc M c h nL nR)

/-! ## §3 停机：时空图冻结 -/

/-- **验收 3**：停机后时空图逐格不动（所有整数 `p`）。 -/
theorem halted_stuck {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ)
    (h : M.halted c) (p : ℤ) : cellAt M c 1 p = cellAt M c 0 p := by
  rw [cell_local M c 0 p]
  rw [ite_eq_left (show M.halted (M.run 0 c) from h)]

/-- 停机后头不动：`headAt 1 = 0`。 -/
theorem headAt_one_halted {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ)
    (h : M.halted c) : headAt M c 1 = 0 := by
  show headStep M (M.run 0 c) (headAt M c 0) = 0
  rw [show M.run 0 c = c from rfl]
  simp [headStep, h, headAt]

/-- 停机后的三格窗口也不动（`fromCells` 读回 = 原配置的三格窗口）。
`fromCells 1 = c` 的整-Cfg 等式不成立：读回带长固定为 `nL+1`/`nR+1`，
与 `c` 的列表长度无关（空左带 0 ≠ nL+1），故只能到窗口层。 -/
theorem halted_stuck_win (M : TM Bool Bool) (c : Cfg Bool Bool)
    (h : M.halted c) (nL nR : ℕ) :
    winB M (fromCells M c 1 nL nR) = winB M c := by
  simp only [winB, fromCells, stateAt, WCfg.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show M.run 1 c = c from TM.run_of_halted M h 1]
  · rw [leftBand_zero, headAt_one_halted M c h, show (0 : ℤ) - 1 = -1 from by norm_num,
        halted_stuck M c h (-1)]
    exact (cellRel_neg M c.state c.left c.head c.right 0).symm
  · rw [headAt_one_halted M c h, halted_stuck M c h 0]
    exact (cellRel_zero M c.state c.left c.head c.right).symm
  · rw [rightBand_zero, headAt_one_halted M c h, show (0 : ℤ) + 1 = 1 from by norm_num,
        halted_stuck M c h 1]
    exact (cellRel_pos M c.state c.left c.head c.right 0).symm

/-! ## §4 门数与数字 -/

theorem gates_still_nine : stepGate.gates.length = 9 := stepGate_size

theorem nine_ne_nineteen : (9 : ℕ) ≠ 19 := by decide

/-- 带长 3 的配置：左 `true`、头 `true`、右 `false`。 -/
def cfg3 : Cfg Bool Bool := ⟨false, [true], true, [false]⟩

-- 读回长度：左 3 格（1+2），右 3 格
#eval ((leftBand demo cfg3 0 2).length, (rightBand demo cfg3 0 2).length)
-- 时刻 0：坐标 -1 / 0 / +1
#eval (cellAt demo cfg3 0 (-1), cellAt demo cfg3 0 0, cellAt demo cfg3 0 1)
-- 时刻 1：坐标 -2 .. +1
#eval (cellAt demo cfg3 1 (-2), cellAt demo cfg3 1 (-1), cellAt demo cfg3 1 0, cellAt demo cfg3 1 1)
-- 读回三格窗口 == step 的三格窗口（true），以及两侧编码
#eval winB demo (fromCells demo cfg3 1 2 2) == winB demo (demo.step cfg3)
#eval (enc (winB demo (fromCells demo cfg3 1 2 2)), enc (winB demo (demo.step cfg3)))
-- 每格 9 门 vs 19
#eval (stepGate.gates.length, (9 : ℕ) == 19)

end PvsNP.SpaceTimeBand

#print axioms PvsNP.SpaceTimeBand.band_step_any
#print axioms PvsNP.SpaceTimeBand.band_step_any_enc
#print axioms PvsNP.SpaceTimeBand.cellAt_one_local
#print axioms PvsNP.SpaceTimeBand.halted_stuck
#print axioms PvsNP.SpaceTimeBand.halted_stuck_win
#print axioms PvsNP.SpaceTimeBand.nine_ne_nineteen
