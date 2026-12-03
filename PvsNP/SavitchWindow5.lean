/-
A14 · 5 格窗口：左右各留两格，A13 的反例**仍然在**（差在第三格）

## 三行摘要
1. 5 格窗口 `proj5` =（状态, 左二, 左一, 头, 右一, 右二）。
2. **5 格不够**：`proj5_step_determines_false` 给显式反例（右带第三格看不见）；
   更一般地 `no_fixed_window`：对**任意**半径 `h`，半径 `h` 的窗口都决定不了下一步的半径 `h` 窗口
   —— 移动一格会把窗口外的第 `h+1` 格拉进来。精确答案是「要 `h+1` 格」，没有固定 `k` 够用。
3. 门数：5 格单步 DAG = 2+3+9+8+9+4 = **35** 门（A12 的 3 格是 **19** 门，`35 ≠ 19`）。

## 诚实边界
- 左移：新左二 = 旧左**第三**格 → 对齐需假设 `cell3 left = blank`；右移镜像（第三格在右）。
- `Mwin` 只有 `state = false` 非停机（`accept = reject = true`），故左向对齐只在 `state = false`；
  右向对齐改用永右移、`state = false` 时非停机的 `Mbad`。

零 `sorry` / `admit` / 新 `axiom`。
-/
import PvsNP.SavitchWindowLemma
import PvsNP.DagSemantics
import PvsNP.TuringMachine

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.SavitchWindow5

open PvsNP PvsNP.SavitchWindow PvsNP.DagSemantics PvsNP.DagModel

/-! ## §0 取第三格 + 5 格投影 -/

/-- 第三格（距离头 3 格），越界读空白。 -/
def cell3 (d : Bool) (l : List Bool) : Bool := cell d (l.drop 2)

/-- 5 格窗口配置：状态 + 左二 + 左一 + 头 + 右一 + 右二。 -/
structure W5Cfg where
  q : Bool
  bL2 : Bool
  bL1 : Bool
  bH : Bool
  bR1 : Bool
  bR2 : Bool
  deriving DecidableEq, Repr

/-- 投影到 5 格窗口。 -/
def proj5 (M : TM Bool Bool) (c : Cfg Bool Bool) : W5Cfg :=
  ⟨c.state, cell2 M.blank c.left, cell M.blank c.left, c.head,
   cell M.blank c.right, cell2 M.blank c.right⟩

@[simp] theorem proj5_q (M : TM Bool Bool) (c : Cfg Bool Bool) : (proj5 M c).q = c.state := rfl
@[simp] theorem proj5_L2 (M : TM Bool Bool) (c : Cfg Bool Bool) :
    (proj5 M c).bL2 = cell2 M.blank c.left := rfl
@[simp] theorem proj5_L1 (M : TM Bool Bool) (c : Cfg Bool Bool) :
    (proj5 M c).bL1 = cell M.blank c.left := rfl
@[simp] theorem proj5_H (M : TM Bool Bool) (c : Cfg Bool Bool) : (proj5 M c).bH = c.head := rfl
@[simp] theorem proj5_R1 (M : TM Bool Bool) (c : Cfg Bool Bool) :
    (proj5 M c).bR1 = cell M.blank c.right := rfl
@[simp] theorem proj5_R2 (M : TM Bool Bool) (c : Cfg Bool Bool) :
    (proj5 M c).bR2 = cell2 M.blank c.right := rfl

/-! ## §1 一步之后 5 格怎么变（三种方向，暴露第三格） -/

variable (M : TM Bool Bool)

/-- 原地：无新格。 -/
theorem proj5_step_stay (c : Cfg Bool Bool) (h : ¬ M.halted c) (s' w : Bool)
    (hd : M.δ c.state c.head = (s', w, Dir.stay)) :
    proj5 M (M.step c) =
      ⟨s', cell2 M.blank c.left, cell M.blank c.left, w, cell M.blank c.right,
       cell2 M.blank c.right⟩ := by
  simp [proj5, TM.step, h, hd, TM.move]

/-- 右移：新右二 = 旧右带**第三格**（5 格看不见，A13 的缺口只是往后挪了一格）。 -/
theorem proj5_step_right (c : Cfg Bool Bool) (h : ¬ M.halted c) (s' w : Bool)
    (hd : M.δ c.state c.head = (s', w, Dir.right)) :
    proj5 M (M.step c) =
      ⟨s', cell M.blank c.left, w, cell M.blank c.right, cell2 M.blank c.right,
       cell3 M.blank c.right⟩ := by
  cases hr : c.right with
  | nil => simp [proj5, TM.step, h, hd, TM.move, hr, cell2, cell3]
  | cons b r' =>
      cases hr2 : r' with
      | nil => simp [proj5, TM.step, h, hd, TM.move, hr, hr2, cell2, cell3]
      | cons b2 r'' => simp [proj5, TM.step, h, hd, TM.move, hr, hr2, cell2, cell3]

/-- 左移：新左二 = 旧左带**第三格**（镜像）。 -/
theorem proj5_step_left (c : Cfg Bool Bool) (h : ¬ M.halted c) (s' w : Bool)
    (hd : M.δ c.state c.head = (s', w, Dir.left)) :
    proj5 M (M.step c) =
      ⟨s', cell3 M.blank c.left, cell2 M.blank c.left, cell M.blank c.left, w,
       cell M.blank c.right⟩ := by
  cases hl : c.left with
  | nil => simp [proj5, TM.step, h, hd, TM.move, hl, cell2, cell3]
  | cons b l' =>
      cases hl2 : l' with
      | nil => simp [proj5, TM.step, h, hd, TM.move, hl, hl2, cell2, cell3]
      | cons b2 l'' => simp [proj5, TM.step, h, hd, TM.move, hl, hl2, cell2, cell3]

/-! ## §2 验收 1：5 格仍然挡不住（显式反例） -/

/-- 反例 1：右带三格 `[true,true,false]`。 -/
def c5₁ : Cfg Bool Bool := ⟨false, [], true, [true, true, false]⟩

/-- 反例 2：右带三格 `[true,true,true]`（第三格不同，前两格相同）。 -/
def c5₂ : Cfg Bool Bool := ⟨false, [], true, [true, true, true]⟩

theorem proj5_eq_bad : proj5 Mbad c5₁ = proj5 Mbad c5₂ := by decide

/-- 一步之后右二（= 旧右带第三格）不同。 -/
theorem proj5_step_ne_bad :
    proj5 Mbad (Mbad.step c5₁) ≠ proj5 Mbad (Mbad.step c5₂) := by decide

/-- **验收 1（反例）**：5 格窗口也不是一步决定的。 -/
theorem proj5_step_determines_false :
    ¬ ∀ c₁ c₂ : Cfg Bool Bool, proj5 Mbad c₁ = proj5 Mbad c₂ →
        proj5 Mbad (Mbad.step c₁) = proj5 Mbad (Mbad.step c₂) := by
  intro hall
  exact proj5_step_ne_bad (hall c5₁ c5₂ proj5_eq_bad)

/-! ## §3 一般结论：**没有**固定 `k` 格够用 -/

/-- 半径 `h` 的窗口（左 `h` 格 + 头 + 右 `h` 格；用 `take` 表示前缀）。 -/
structure WNCfg where
  q : Bool
  left : List Bool
  head : Bool
  right : List Bool
  deriving DecidableEq

def projN (h : ℕ) (c : Cfg Bool Bool) : WNCfg :=
  ⟨c.state, c.left.take h, c.head, c.right.take h⟩

/-- 反例族 1：右带 `h` 个 `false`。 -/
def cgen1 (h : ℕ) : Cfg Bool Bool := ⟨false, [], true, List.replicate h false⟩

/-- 反例族 2：右带 `h` 个 `false` 再接一个 `true`（第 `h+1` 格不同）。 -/
def cgen2 (h : ℕ) : Cfg Bool Bool := ⟨false, [], true, List.replicate h false ++ [true]⟩

theorem projN_gen_eq (h : ℕ) : projN h (cgen1 h) = projN h (cgen2 h) := by
  simp [projN, cgen1, cgen2, List.take_replicate]

/-- `Mbad` 一步的精确形状：写 `true`、右移、状态 `true`。 -/
theorem Mbad_step (c : Cfg Bool Bool) (hs : c.state = false) :
    Mbad.step c = ⟨true, true :: c.left, cell false c.right, c.right.tail⟩ := by
  obtain ⟨s, L, a, R⟩ := c
  simp only at hs
  subst hs
  cases R with
  | nil => simp [Mbad, TM.step, TM.halted, TM.move, cell]
  | cons b r' => simp [Mbad, TM.step, TM.halted, TM.move, cell]

/-- **一般结论**：对任意半径 `h`，半径 `h` 的窗口都决定不了下一步的半径 `h` 窗口。
移动一格把旧带第 `h+1` 格拉进窗口，而它不在旧窗口里 —— 故要 `h+1` 格才够，无固定 `k`。 -/
theorem no_fixed_window (h : ℕ) :
    ¬ ∀ c₁ c₂ : Cfg Bool Bool, projN h c₁ = projN h c₂ →
        projN h (Mbad.step c₁) = projN h (Mbad.step c₂) := by
  intro hall
  have heq := hall (cgen1 h) (cgen2 h) (projN_gen_eq h)
  cases h with
  | zero =>
      have hhead := congrArg WNCfg.head heq
      simp only [projN] at hhead
      rw [Mbad_step (cgen1 0) (by rfl), Mbad_step (cgen2 0) (by rfl)] at hhead
      simp [cgen1, cgen2, cell] at hhead
  | succ k =>
      have hright := congrArg WNCfg.right heq
      simp only [projN] at hright
      rw [Mbad_step (cgen1 (k + 1)) (by rfl), Mbad_step (cgen2 (k + 1)) (by rfl)] at hright
      simp only [cgen1, cgen2] at hright
      have hlen := congrArg List.length hright
      simp [List.length_take, List.length_append] at hlen

/-! ## §4 验收 2：与 5 格窗口机对齐（边界写清） -/

/-- 5 格窗口的 δ 落成一步；`left` 分支新左二取空白（真实值在第三格，靠假设补）。 -/
def wstep5of (δ : Bool → Bool → Bool × Bool × PvsNP.Dir) (c : W5Cfg) : W5Cfg :=
  let (s', w, d) := δ c.q c.bH
  match d with
  | .left => ⟨s', false, c.bL2, c.bL1, w, c.bR1⟩
  | .right => ⟨s', c.bL1, w, c.bR1, c.bR2, false⟩
  | .stay => ⟨s', c.bL2, c.bL1, w, c.bR1, c.bR2⟩

/-- 左向对齐（`Mwin`, `state = false`）：需旧左带**第三格**为空白。 -/
theorem proj5_Mwin_step_eq (c : Cfg Bool Bool) (hs : c.state = false)
    (h3 : cell3 false c.left = false) :
    proj5 Mwin (Mwin.step c) = wstep5of Mwin.δ (proj5 Mwin c) := by
  have hnh : ¬ Mwin.halted c := by simp [Mwin, TM.halted, hs]
  have hd : Mwin.δ c.state c.head = (true, !c.head, Dir.left) := by
    simp [Mwin, delta, hs]
  rw [proj5_step_left Mwin c hnh true (!c.head) hd]
  simp [wstep5of, Mwin, proj5, delta, hs, h3]

/-- 右向对齐（`Mbad`, `state = false` 时非停机）：需旧右带**第三格**为空白。 -/
theorem proj5_Mbad_step_eq (c : Cfg Bool Bool) (hs : c.state = false)
    (h3 : cell3 false c.right = false) :
    proj5 Mbad (Mbad.step c) = wstep5of Mbad.δ (proj5 Mbad c) := by
  have hnh : ¬ Mbad.halted c := by simp [Mbad, TM.halted, hs]
  have hd : Mbad.δ c.state c.head = (true, true, Dir.right) := by simp [Mbad, hs]
  rw [proj5_step_right Mbad c hnh true true hd]
  simp [wstep5of, Mbad, proj5, hs, h3]

/-! ## §5 验收 3：5 格窗口的 DAG 门数（对照 19） -/

/-- 新状态 `!q`：2 门。 -/
def w5sDag : Dag := Dag.not (Dag.var 0)

/-- 新左二 `q ∧ 左一`：3 门（左向时取空白，故只剩 `q ∧ l1`）。 -/
def w5l2Dag : Dag := Dag.and (Dag.var 0) (Dag.var 2)

/-- 新左一 `q ? !h : l2`：8 门。 -/
def w5l1Dag : Dag :=
  Dag.or (Dag.and (Dag.var 0) (Dag.not (Dag.var 3))) (Dag.and (Dag.not (Dag.var 0)) (Dag.var 1))

/-- 新头 `q ? r1 : l1`：8 门。 -/
def w5hDag : Dag :=
  Dag.or (Dag.and (Dag.var 0) (Dag.var 4)) (Dag.and (Dag.not (Dag.var 0)) (Dag.var 2))

/-- 新右一 `q ? r2 : !h`：8 门。 -/
def w5r1Dag : Dag :=
  Dag.or (Dag.and (Dag.var 0) (Dag.var 5)) (Dag.and (Dag.not (Dag.var 0)) (Dag.not (Dag.var 3)))

/-- 新右二 `¬q ∧ r1`：4 门（右向时取空白）。 -/
def w5r2Dag : Dag := Dag.and (Dag.not (Dag.var 0)) (Dag.var 4)

def stepDag5 : List Dag := [w5sDag, w5l2Dag, w5l1Dag, w5hDag, w5r1Dag, w5r2Dag]

/-- 6 位编码：状态 + 五格。 -/
def enc5 (c : W5Cfg) : List Bool := [c.q, c.bL2, c.bL1, c.bH, c.bR1, c.bR2]

def encFun5 (c : W5Cfg) (i : ℕ) : Bool := (enc5 c).getD i false

theorem eval_w5sDag (x : ℕ → Bool) : w5sDag.eval x = some (!x 0) :=
  Dag.eval_not (Dag.var 0) x (Dag.eval_var 0 x)

theorem eval_w5l2Dag (x : ℕ → Bool) : w5l2Dag.eval x = some (x 0 && x 2) :=
  Dag.eval_and (Dag.var 0) (Dag.var 2) x (Dag.eval_var 0 x) (Dag.eval_var 2 x)

theorem eval_w5l1Dag (x : ℕ → Bool) :
    w5l1Dag.eval x = some ((x 0 && !x 3) || (!x 0 && x 1)) :=
  Dag.eval_or _ _ x
    (Dag.eval_and (Dag.var 0) (Dag.not (Dag.var 3)) x (Dag.eval_var 0 x)
      (Dag.eval_not (Dag.var 3) x (Dag.eval_var 3 x)))
    (Dag.eval_and (Dag.not (Dag.var 0)) (Dag.var 1) x
      (Dag.eval_not (Dag.var 0) x (Dag.eval_var 0 x)) (Dag.eval_var 1 x))

theorem eval_w5hDag (x : ℕ → Bool) :
    w5hDag.eval x = some ((x 0 && x 4) || (!x 0 && x 2)) :=
  Dag.eval_or _ _ x
    (Dag.eval_and (Dag.var 0) (Dag.var 4) x (Dag.eval_var 0 x) (Dag.eval_var 4 x))
    (Dag.eval_and (Dag.not (Dag.var 0)) (Dag.var 2) x
      (Dag.eval_not (Dag.var 0) x (Dag.eval_var 0 x)) (Dag.eval_var 2 x))

theorem eval_w5r1Dag (x : ℕ → Bool) :
    w5r1Dag.eval x = some ((x 0 && x 5) || (!x 0 && !x 3)) :=
  Dag.eval_or _ _ x
    (Dag.eval_and (Dag.var 0) (Dag.var 5) x (Dag.eval_var 0 x) (Dag.eval_var 5 x))
    (Dag.eval_and (Dag.not (Dag.var 0)) (Dag.not (Dag.var 3)) x
      (Dag.eval_not (Dag.var 0) x (Dag.eval_var 0 x))
      (Dag.eval_not (Dag.var 3) x (Dag.eval_var 3 x)))

theorem eval_w5r2Dag (x : ℕ → Bool) : w5r2Dag.eval x = some (!x 0 && x 4) :=
  Dag.eval_and (Dag.not (Dag.var 0)) (Dag.var 4) x
    (Dag.eval_not (Dag.var 0) x (Dag.eval_var 0 x)) (Dag.eval_var 4 x)

/-- **5 格 DAG 一步 = `wstep5of delta` 一步**（编码进、编码出）。 -/
theorem dag5_agrees (c : W5Cfg) :
    evalDag stepDag5 (encFun5 c) = some (enc5 (wstep5of delta c)) := by
  obtain ⟨q, L2, L1, H, R1, R2⟩ := c
  cases q <;>
    simp [evalDag, stepDag5, encFun5, enc5, wstep5of, delta,
      eval_w5sDag, eval_w5l2Dag, eval_w5l1Dag, eval_w5hDag, eval_w5r1Dag, eval_w5r2Dag]

/-- 门数：2 + 3 + 9 + 8 + 9 + 4 = 35（mux 各带一个 `not`，故 9/8/9）。 -/
theorem stepDag5_size_total : ((stepDag5.map (fun D => D.size)).sum : ℕ) = 35 := by
  simp [stepDag5, w5sDag, w5l2Dag, w5l1Dag, w5hDag, w5r1Dag, w5r2Dag,
    Dag.size_not, Dag.size_and, Dag.size_or, Dag.size_var]

/-- **35 ≠ 19**：5 格窗口每步 35 门，3 格（A12）每步 19 门。 -/
theorem thirtyfive_ne_nineteen : (35 : ℕ) ≠ 19 := by norm_num

/-! ## §6 数字落地 -/

def cnum5 : Cfg Bool Bool := ⟨false, [true, false], true, [false, true]⟩

-- 5 格投影：状态 false ｜ 左二 true 左一 false ｜ 头 true ｜ 右一 false 右二 true
#eval proj5 Mwin cnum5
-- 5 格 DAG 每位门数、总门数
#eval stepDag5.map (fun D => D.size)
#eval ((stepDag5.map (fun D => D.size)).sum : ℕ)

/-! ## §7 公理审计 -/

#print axioms PvsNP.SavitchWindow5.proj5_step_stay
#print axioms PvsNP.SavitchWindow5.proj5_step_right
#print axioms PvsNP.SavitchWindow5.proj5_step_left
#print axioms PvsNP.SavitchWindow5.proj5_step_determines_false
#print axioms PvsNP.SavitchWindow5.no_fixed_window
#print axioms PvsNP.SavitchWindow5.proj5_Mwin_step_eq
#print axioms PvsNP.SavitchWindow5.proj5_Mbad_step_eq
#print axioms PvsNP.SavitchWindow5.dag5_agrees
#print axioms PvsNP.SavitchWindow5.stepDag5_size_total
#print axioms PvsNP.SavitchWindow5.thirtyfive_ne_nineteen

end PvsNP.SavitchWindow5
