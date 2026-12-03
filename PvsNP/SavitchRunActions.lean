/-
# L10h · 真机轨迹 → 动作序列：`space ≤ 起始 + 右移数`

把「真机跑 `t` 步」的轨迹翻译成抽象的**动作序列**（`Move` 表），并给出空间账：

* `actionsOfRun M t c`：从 `c` 起、逐步取 `actionAt`，长度恰为 `t`；
* `space_step_le`：单步空间增量 ≤ 「这一步是否右移」（**需该步不是左移**，
  见 §2 的角例：本模型 `move .left` 在左带为空时会把头格挤到右带，空间 +1，
  所以卡上「left 只减不增」只对单向右伸带型成立；这里把左移角例显式排除）；
* `space_run_le`：`(M.run t c).space ≤ c.space + rightMoves (actionsOfRun M t c)`；
* `realTM11` 的 δ 表 27×5 项**没有左移**（`decide` 全枚举），于是
  `space ≤ c.space + t`；该界在 `back` 相入口一步**恰好取到**（`1 → 2`）。

零 `sorry` / `admit` / 新 `axiom`（文末 `#print axioms`）。
-/

import PvsNP.SavitchHSpaceInput
import PvsNP.SavitchSpaceUnbounded

namespace PvsNP

open TM
open SavitchStackTM SavitchSpaceCount SavitchRealTM SavitchPushExit SavitchGapBridge2 SavitchFinalLoop

variable {Q Γ : Type} [DecidableEq Q]

/-! ## §1 动作：`Dir → Move`、`actionAt`、`actionsOfRun` -/

/-- 方向到动作：`stay ↦ .stay`、`left ↦ .left`、`right ↦ .right`。 -/
def moveOfDir : Dir → Move
  | .stay => .stay
  | .left => .left
  | .right => .right

@[simp] theorem moveOfDir_stay : moveOfDir .stay = Move.stay := rfl

@[simp] theorem moveOfDir_left : moveOfDir .left = Move.left := rfl

@[simp] theorem moveOfDir_right : moveOfDir .right = Move.right := rfl

/-- `moveOfDir d = .left` 当且仅当 `d = .left`（三支枚举）。 -/
theorem moveOfDir_eq_left_iff (d : Dir) : moveOfDir d = Move.left ↔ d = Dir.left := by
  cases d <;> simp [moveOfDir]

/-- 这一步实际做了什么：已停则 `stay`，否则按 δ 给的方向。 -/
def actionAt (M : TM Q Γ) (c : Cfg Q Γ) : Move :=
  if M.halted c then Move.stay else moveOfDir (M.δ c.state c.head).2.2

/-- 从 `c` 起跑的动作序列：走一步记一个 `actionAt`，再 `M.step` 继续。 -/
def actionsOfRun (M : TM Q Γ) : ℕ → Cfg Q Γ → List Move
  | 0, _ => []
  | n + 1, c => actionAt M c :: actionsOfRun M n (M.step c)

@[simp] theorem actionsOfRun_zero (M : TM Q Γ) (c : Cfg Q Γ) :
    actionsOfRun M 0 c = [] := rfl

@[simp] theorem actionsOfRun_succ (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    actionsOfRun M (n + 1) c = actionAt M c :: actionsOfRun M n (M.step c) := rfl

/-- 动作序列长度 = 步数。 -/
theorem actionsOfRun_length (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    (actionsOfRun M t c).length = t := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
      simp [actionsOfRun_succ, ih]

/-- 序列头插一项时右移数的递推：恰加「这一项是不是右移」。 -/
theorem rightMoves_cons (m : Move) (ms : List Move) :
    rightMoves (m :: ms) = rightMoves ms + (if m = Move.right then 1 else 0) := by
  cases m <;> simp [rightMoves]

/-- 右移数不超过序列长度（每一步至多贡献 1）。 -/
theorem rightMoves_le_length (ms : List Move) : rightMoves ms ≤ ms.length := by
  induction ms with
  | nil => simp [rightMoves]
  | cons m ms ih =>
      cases m with
      | right =>
          simp only [rightMoves, List.length_cons]
          omega
      | stay =>
          simp only [rightMoves, List.length_cons]
          omega
      | write a =>
          simp only [rightMoves, List.length_cons]
          omega
      | left =>
          simp only [rightMoves, List.length_cons]
          omega

/-! ## §2 单步空间增量：≤ 1 当且仅当右移（左移角例显式排除） -/

/-- **`space_step_le`**：若这一步不是左移，则单步后带面至多多一格，且只在右移时可能多。
`hno` 不可省：本模型 `move .left` 在左带为空时把头格挤进右带（`⟨q,[],a,[b]⟩`
带面 `2 → 3`），故「left 只减不增」只对单向右伸带型成立。 -/
theorem space_step_le (M : TM Q Γ) (c : Cfg Q Γ) (hno : actionAt M c ≠ Move.left) :
    (M.step c).space ≤ c.space + (if actionAt M c = Move.right then 1 else 0) := by
  by_cases h : M.halted c
  · have ha : actionAt M c = Move.stay := by simp [actionAt, h]
    rw [TM.step_of_halted M h, ha]
    simp
  · rcases hd : M.δ c.state c.head with ⟨s, a, d⟩
    have hstep : M.step c = M.move s c.left a c.right d := by simp [TM.step, h, hd]
    have ha : actionAt M c = moveOfDir d := by simp [actionAt, h, hd]
    rw [ha] at hno
    rw [hstep, ha]
    cases d with
    | stay =>
        simp [TM.move, Cfg.space]
    | left =>
        exact absurd rfl hno
    | right =>
        cases hr : c.right with
        | nil =>
            simp [TM.move, Cfg.space, hr]
        | cons b r' =>
            simp [TM.move, Cfg.space, hr]
            omega

/-! ## §3 整段轨迹的空间账：`space ≤ 起始 + 右移数` -/

/-- **`space_run_le`**：真机跑 `t` 步后的带面 ≤ 起始带面 + 动作序列里的右移数
（前提：这 `t` 步里没有左移；`realTM11` 由 §4 自动满足）。 -/
theorem space_run_le (M : TM Q Γ) (c : Cfg Q Γ) (t : ℕ)
    (hno : ∀ i < t, actionAt M (M.run i c) ≠ Move.left) :
    (M.run t c).space ≤ c.space + rightMoves (actionsOfRun M t c) := by
  induction t generalizing c with
  | zero => simp [TM.run, rightMoves]
  | succ t ih =>
      have h0 : actionAt M c ≠ Move.left := hno 0 (by omega)
      have hstep := space_step_le M c h0
      have hrest : ∀ i < t, actionAt M (M.run i (M.step c)) ≠ Move.left := by
        intro i hi
        exact hno (i + 1) (by omega)
      have hih := ih (M.step c) hrest
      rw [actionsOfRun_succ, rightMoves_cons]
      have hrun : M.run (t + 1) c = M.run t (M.step c) := rfl
      rw [hrun]
      omega

/-- 全 δ 无左移 ⇒ 逐步都不是左移（停步是 `.stay`）。 -/
theorem actionAt_ne_left_of_no_left (M : TM Q Γ)
    (hM : ∀ (q : Q) (g : Γ), (M.δ q g).2.2 ≠ Dir.left) (c : Cfg Q Γ) :
    actionAt M c ≠ Move.left := by
  unfold actionAt
  by_cases h : M.halted c
  · simp [h]
  · simp only [h, ite_false]
    intro he
    exact hM c.state c.head ((moveOfDir_eq_left_iff _).1 he)

/-! ## §4 `realTM11`：δ 表 27×5 无左移 ⇒ `space ≤ 起始 + t`，且界可达 -/

/-- **`delta11_no_left`**：`Fin 100 × Fin 5` 全枚举，δ 的方向从不是 `Dir.left`。 -/
theorem delta11_no_left_all : ∀ (q : Fin 100) (g : Alph), (delta11 q g).2.2 ≠ Dir.left := by
  decide

theorem delta11_no_left (q : Fin 100) (g : Alph) : (delta11 q g).2.2 ≠ Dir.left :=
  delta11_no_left_all q g

/-- `realTM11` 从任意格局起，每一步都不是左移。 -/
theorem realTM11_actionAt_ne_left (c : Cfg (Fin 100) Alph) (i : ℕ) :
    actionAt realTM11 (realTM11.run i c) ≠ Move.left :=
  actionAt_ne_left_of_no_left realTM11 (fun q g => delta11_no_left q g) _

/-- **`space_realTM11_run_le`**：`realTM11` 跑 `t` 步，带面 ≤ 起始 + `t`。 -/
theorem space_realTM11_run_le (t : ℕ) (c : Cfg (Fin 100) Alph) :
    (realTM11.run t c).space ≤ c.space + t := by
  have h := space_run_le realTM11 c t (fun i _ => realTM11_actionAt_ne_left c i)
  have hlen := actionsOfRun_length realTM11 t c
  have hrl := rightMoves_le_length (actionsOfRun realTM11 t c)
  omega

/-- **界可达（`≠` 证据）**：`back` 相入口 `c.space = 1`，`t = 1` 时
`space_realTM11_run_le` 的右端 `1 + 1 = 2`，而实跑一步后带面**恰为 2**——界不松。 -/
theorem space_realTM11_run_le_attained :
    let c : Cfg (Fin 100) Alph := ⟨st11 (.p10 .back) .bl, [], blankA, []⟩
    (realTM11.run 1 c).space = 2 ∧ c.space + 1 = 2 := by
  refine ⟨?_, ?_⟩
  · have h := realTM11_back_grows.1
    show (realTM11.step ⟨st11 (.p10 .back) .bl, [], blankA, []⟩).space = 2
    exact h
  · have h := realTM11_back_grows.2
    omega

/-! ## §5 数值自检（`back` 入口：1 步 1 → 2） -/

example : (realTM11.step (⟨st11 (.p10 .back) .bl, [], blankA, []⟩ : Cfg (Fin 100) Alph)).space
    = 1 + 1 := realTM11_back_grows.1

example : rightMoves [Move.stay, Move.right, Move.left, Move.right] = 2 := by decide

#print axioms space_step_le
#print axioms space_run_le
#print axioms rightMoves_le_length
#print axioms delta11_no_left
#print axioms space_realTM11_run_le
#print axioms space_realTM11_run_le_attained

end PvsNP
