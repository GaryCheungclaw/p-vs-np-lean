/-
# L7p · 格局归一化引理

`TM.Cfg` 的真实字段名：`state / left / head / right`
（`left` 最近格在前，即 `left[0]` 是读头左邻）。

`TM.run` 是「按 δ 走 n 步」，无法直接谈「往左搬 n 格」；所以我们把
「纯左移 n 格」抽成一个与 δ 无关的走带函数 `walkLeft`（右移同理
`walkRight`），证它把 `left` 清空、并把被吃掉的格按正确顺序堆到
`right` 上；再给一条「δ 恒为 left 且不 halt ⇒ run = walkLeft」的桥。
这样 `stepV0` 的九段串接不必逐段手搬 home，只要说明相位确实在搬。

无新公理、无 sorry、无 native_decide。
-/
import PvsNP.TuringMachine

namespace PvsNP

open TM

variable {Q Γ : Type}

/-- 整条带子的内容（读头左侧按原序展开）。 -/
def tape (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

namespace TM

variable (M : TM Q Γ)

/-- 连续左移 `n` 格（只动带子与读头位置，不改状态）。 -/
def walkLeft : ℕ → Cfg Q Γ → Cfg Q Γ
  | 0, c => c
  | n + 1, c => walkLeft n (M.move c.state c.left c.head c.right Dir.left)

/-- 连续右移 `n` 格。 -/
def walkRight : ℕ → Cfg Q Γ → Cfg Q Γ
  | 0, c => c
  | n + 1, c => walkRight n (M.move c.state c.left c.head c.right Dir.right)

@[simp] theorem walkLeft_zero (c : Cfg Q Γ) : M.walkLeft 0 c = c := rfl

@[simp] theorem walkRight_zero (c : Cfg Q Γ) : M.walkRight 0 c = c := rfl

theorem walkLeft_succ (n : ℕ) (c : Cfg Q Γ) :
    M.walkLeft (n + 1) c = M.walkLeft n (M.move c.state c.left c.head c.right Dir.left) :=
  rfl

theorem walkRight_succ (n : ℕ) (c : Cfg Q Γ) :
    M.walkRight (n + 1) c = M.walkRight n (M.move c.state c.left c.head c.right Dir.right) :=
  rfl

/-! ### 左移的形态 -/

theorem walkLeft_spec (n : ℕ) (c : Cfg Q Γ) (h : n ≤ c.left.length) :
    (M.walkLeft n c).state = c.state ∧
    (M.walkLeft n c).left = c.left.drop n ∧
    (M.walkLeft n c).head :: (M.walkLeft n c).right
      = (c.left.take n).reverse ++ c.head :: c.right := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [walkLeft_succ]
    -- `h : n + 1 ≤ c.left.length`，故 `left = b :: l'` 且 `n ≤ l'.length`
    cases hl : c.left with
    | nil => simp [hl] at h
    | cons b l' =>
      have hlen : n ≤ l'.length := by
        rw [hl] at h; simpa using h
      have hstep : M.move c.state (b :: l') c.head c.right Dir.left
          = ⟨c.state, l', b, c.head :: c.right⟩ := rfl
      rw [hstep]
      obtain ⟨hs, hleft, hrest⟩ := ih ⟨c.state, l', b, c.head :: c.right⟩ hlen
      refine ⟨hs, ?_, ?_⟩
      · rw [hleft]; simp
      · rw [hrest]; simp [List.reverse_cons, List.append_assoc]

/-- 归一化：读头左侧 `n` 格全搬到右边，`left` 清空，带面守恒（`n ≤ left.length`）。 -/
theorem cfg_normalize (c : Cfg Q Γ) :
    (M.walkLeft c.left.length c).left = [] ∧
    (M.walkLeft c.left.length c).state = c.state ∧
    (M.walkLeft c.left.length c).head :: (M.walkLeft c.left.length c).right
      = c.left.reverse ++ c.head :: c.right := by
  obtain ⟨hs, hleft, hrest⟩ :=
    M.walkLeft_spec c.left.length c (Nat.le_refl _)
  exact ⟨by rw [hleft]; simp, hs, by rw [hrest]; simp⟩

/-- 核心副引理：`(drop n).reverse ++ (take n).reverse = l.reverse`。 -/
theorem reverse_take_drop {α : Type} (l : List α) (n : ℕ) :
    (l.drop n).reverse ++ (l.take n).reverse = l.reverse := by
  calc (l.drop n).reverse ++ (l.take n).reverse
      = (l.take n ++ l.drop n).reverse := by rw [List.reverse_append]
    _ = l.reverse := by rw [List.take_append_drop]

/-- 左移不改变带子内容（`n ≤ left.length`）。 -/
theorem walkLeft_tape (n : ℕ) (c : Cfg Q Γ) (h : n ≤ c.left.length) :
    tape (M.walkLeft n c) = tape c := by
  obtain ⟨-, hleft, hrest⟩ := M.walkLeft_spec n c h
  simp only [tape, hleft, hrest]
  rw [← List.append_assoc, reverse_take_drop]

/-! ### 右移（对称） -/

theorem walkRight_spec (n : ℕ) (c : Cfg Q Γ) (h : n ≤ c.right.length) :
    (M.walkRight n c).state = c.state ∧
    (M.walkRight n c).right = c.right.drop n ∧
    (M.walkRight n c).head :: (M.walkRight n c).left
      = (c.right.take n).reverse ++ c.head :: c.left := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [walkRight_succ]
    cases hr : c.right with
    | nil => simp [hr] at h
    | cons b r' =>
      have hlen : n ≤ r'.length := by
        rw [hr] at h; simpa using h
      have hstep : M.move c.state c.left c.head (b :: r') Dir.right
          = ⟨c.state, c.head :: c.left, b, r'⟩ := rfl
      rw [hstep]
      obtain ⟨hs, hright, hrest⟩ := ih ⟨c.state, c.head :: c.left, b, r'⟩ hlen
      refine ⟨hs, ?_, ?_⟩
      · rw [hright]; simp
      · rw [hrest]; simp [List.reverse_cons, List.append_assoc]

theorem cfg_normalize_right (c : Cfg Q Γ) :
    (M.walkRight c.right.length c).right = [] ∧
    (M.walkRight c.right.length c).state = c.state ∧
    (M.walkRight c.right.length c).head :: (M.walkRight c.right.length c).left
      = c.right.reverse ++ c.head :: c.left := by
  obtain ⟨hs, hright, hrest⟩ :=
    M.walkRight_spec c.right.length c (Nat.le_refl _)
  exact ⟨by rw [hright]; simp, hs, by rw [hrest]; simp⟩

theorem walkRight_tape (n : ℕ) (c : Cfg Q Γ) (h : n ≤ c.right.length) :
    tape (M.walkRight n c) = tape c := by
  obtain ⟨-, hright, hrest⟩ := M.walkRight_spec n c h
  -- `tape c = (c.head :: c.left).reverse ++ c.right`
  have htape : ∀ d : Cfg Q Γ, tape d = (d.head :: d.left).reverse ++ d.right := by
    intro d; simp [tape, List.reverse_cons, List.append_assoc]
  rw [htape (M.walkRight n c), htape c, hrest, hright]
  rw [List.reverse_append, List.reverse_reverse, List.append_assoc]
  congr 1
  exact List.take_append_drop n c.right

/-! ### 与 `run` 的桥：δ 恒左且不停机 ⇒ `run = walkLeft` -/

theorem step_eq_walkLeft_one [DecidableEq Q]
    (hδ : ∀ s a, M.δ s a = (s, a, Dir.left))
    (hhalt : ∀ s, s ≠ M.accept ∧ s ≠ M.reject) (c : Cfg Q Γ) :
    M.step c = M.walkLeft 1 c := by
  have hnot : ¬ M.halted c := by
    rcases hhalt c.state with ⟨h1, h2⟩
    simp [TM.halted, h1, h2]
  simp [TM.step, TM.walkLeft, hnot, hδ c.state c.head]

theorem run_eq_walkLeft [DecidableEq Q] (n : ℕ)
    (hδ : ∀ s a, M.δ s a = (s, a, Dir.left))
    (hhalt : ∀ s, s ≠ M.accept ∧ s ≠ M.reject) (c : Cfg Q Γ) :
    M.run n c = M.walkLeft n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [show M.run (n + 1) c = M.run n (M.step c) from rfl, ih (M.step c),
      M.step_eq_walkLeft_one hδ hhalt c,
      show M.walkLeft 1 c = M.move c.state c.left c.head c.right Dir.left from rfl,
      walkLeft_succ]

end TM

/-! ### decide 小测 -/

/-- 演示机：全体状态不 halt、δ 恒 stay（走带函数不依赖 δ，只借 `blank`/类型）。 -/
private def demoM : TM Bool Bool :=
  { start := false, accept := false, reject := true
    blank := false, inp := id, δ := fun s a => (s, a, Dir.stay) }

-- 左 2 格后 `left` 清空、读头落到原最左格 `false`、右邻按序堆好
example : (demoM.walkLeft 2 ⟨false, [true, false], true, []⟩).left = [] := by decide
example : (demoM.walkLeft 2 ⟨false, [true, false], true, []⟩).head = false := by decide
example : (demoM.walkLeft 2 ⟨false, [true, false], true, []⟩).right = [true, true] := by decide
-- 对称：右 2 格
example : (demoM.walkRight 2 ⟨false, [], true, [false, true]⟩).right = [] := by decide
example : (demoM.walkRight 2 ⟨false, [], true, [false, true]⟩).head = true := by decide
example : (demoM.walkRight 2 ⟨false, [], true, [false, true]⟩).left = [false, true] := by decide

end PvsNP
