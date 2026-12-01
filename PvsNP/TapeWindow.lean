import PvsNP.CircuitSim

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

/-!
# S2-N13 · 头不出窗：TM 带子局部性不变量

时间转电路要把带子截成 `2T+1` 格的窗口（`PvsNP/CircuitSim.lean` 的行布局 `RowBits`）。
这个截断只有在「跑 `T` 步之内头永远出不了窗」成立时才是无损的：一旦头越界，
读写就落在窗口外，`stepHead` 的夹取会悄悄改变机器语义。

本文件单独交这条不变量（只依赖 `TuringMachine` / `CircuitSim` 的既有定义，不改任何文件）：

* §1 `stepHead_le` / `head_step_le` / `size_step_le`：一步之内头最多挪一格。
* §2 `headTraj_bounds` / `head_in_window` / `headTraj_interior`：从窗中心 `T` 出发，
  `t ≤ T` 步后头仍在 `[0, 2T]`；且 `t < T` 时严格在内部，`stepHead` 的夹取从不触发。
  `left_len_run_le` / `right_len_run_le` / `size_run_le`：zipper 版头界。
* §3 `right_suffix_stable` / `left_suffix_stable` / `out_of_window_stable`：
  离起点超过 `t` 格的带子内容，`t` 步内一格都不变（用「后缀」表述，位置与值都保住）。
* §4 `window_sufficient` / `window_sufficient_tape`：把上面几条拼成「`2T+1` 格足够」一句。

约定：`Cfg` 的带子是 zipper（`left` 最近端在前 / `head` / `right`），写区外一律 `blank`。
「离起点第 `k` 格」在 zipper 里用 `left` / `right` 列表的 `drop` 表示，不做绝对整型坐标。
-/

namespace PvsNP
namespace TapeWindow

open PvsNP.CircuitSim

/-! ## §1 一步之内头最多移动一格 -/

/-- `stepHead` 左移分支的两个方向界（夹取时不动，否则减一）。 -/
theorem stepHead_left_val (W : ℕ) (hp : Fin W) :
    (stepHead W hp .left).val ≤ hp.val ∧ hp.val - 1 ≤ (stepHead W hp .left).val := by
  simp only [stepHead]
  split_ifs with h
  · exact ⟨le_rfl, by omega⟩
  · exact ⟨Nat.sub_le _ _, le_rfl⟩

/-- `stepHead` 右移分支的两个方向界（夹取时不动，否则加一）。 -/
theorem stepHead_right_val (W : ℕ) (hp : Fin W) :
    (stepHead W hp .right).val ≤ hp.val + 1 ∧ hp.val ≤ (stepHead W hp .right).val := by
  simp only [stepHead]
  split_ifs with h
  · exact ⟨le_rfl, show hp.val ≤ hp.val + 1 by omega⟩
  · exact ⟨show hp.val ≤ hp.val + 1 by omega, le_rfl⟩

/-- **窗口版**：`stepHead` 一步之内头最多挪一格（夹取只会让它挪得更少）。 -/
theorem stepHead_le (W : ℕ) (hp : Fin W) (d : Dir) :
    (stepHead W hp d).val ≤ hp.val + 1 ∧ hp.val ≤ (stepHead W hp d).val + 1 := by
  cases d with
  | left =>
    obtain ⟨h1, h2⟩ := stepHead_left_val W hp
    constructor <;> omega
  | right =>
    obtain ⟨h1, h2⟩ := stepHead_right_val W hp
    constructor <;> omega
  | stay => simp [stepHead]

/-- 非停机时 `M.step c` 就是「读出 `δ` 的三元组然后 `move`」。 -/
theorem step_eq_move {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ)
    (h : ¬ M.halted c) (s : Q) (a : Γ) (d : Dir)
    (hd : M.δ c.state c.head = (s, a, d)) :
    M.step c = M.move s c.left a c.right d := by
  rw [TM.step, ite_eq_right h, hd]

/-- **zipper 版**：一步之内，头「左边 / 右边各有多少格」都最多变化一格。 -/
theorem head_step_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    (M.step c).left.length ≤ c.left.length + 1 ∧
    c.left.length ≤ (M.step c).left.length + 1 ∧
    (M.step c).right.length ≤ c.right.length + 1 ∧
    c.right.length ≤ (M.step c).right.length + 1 := by
  by_cases h : M.halted c
  · rw [TM.step_of_halted M h]; omega
  · rcases hd : M.δ c.state c.head with ⟨s, a, d⟩
    rw [step_eq_move M c h s a d hd]
    cases d with
    | stay => simp [TM.move] <;> omega
    | left =>
      cases c.left with
      | nil => simp [TM.move] <;> omega
      | cons b l' => simp [TM.move] <;> omega
    | right =>
      cases c.right with
      | nil => simp [TM.move] <;> omega
      | cons b r' => simp [TM.move] <;> omega

/-- **一步之内写区最多长一格**：`|left| + |right|` 一步至多加 1。 -/
theorem size_step_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    (M.step c).left.length + (M.step c).right.length ≤ c.left.length + c.right.length + 1 := by
  by_cases h : M.halted c
  · rw [TM.step_of_halted M h]; omega
  · rcases hd : M.δ c.state c.head with ⟨s, a, d⟩
    rw [step_eq_move M c h s a d hd]
    cases d with
    | stay => simp [TM.move] <;> omega
    | left =>
      cases c.left with
      | nil => simp [TM.move] <;> omega
      | cons b l' => simp [TM.move] <;> omega
    | right =>
      cases c.right with
      | nil => simp [TM.move] <;> omega
      | cons b r' => simp [TM.move] <;> omega

/-! ## §2 `T` 步之后头仍在窗内 -/

/-- 窗口上的头轨迹：第 `n` 步用方向 `d n`。 -/
def headTraj (W : ℕ) (d : ℕ → Dir) (hp : Fin W) : ℕ → Fin W
  | 0 => hp
  | n + 1 => stepHead W (headTraj W d hp n) (d n)

/-- 从窗中心 `T` 出发，`t` 步后头的位置落在 `[T - t, T + t]`。 -/
theorem headTraj_bounds (T : ℕ) (d : ℕ → Dir) (t : ℕ) :
    (headTraj (2*T+1) d ⟨T, by omega⟩ t).val ≤ T + t ∧
    T ≤ (headTraj (2*T+1) d ⟨T, by omega⟩ t).val + t := by
  induction t with
  | zero => simp [headTraj]
  | succ n ih =>
    show (stepHead (2*T+1) (headTraj (2*T+1) d ⟨T, by omega⟩ n) (d n)).val ≤ T + (n + 1) ∧
      T ≤ (stepHead (2*T+1) (headTraj (2*T+1) d ⟨T, by omega⟩ n) (d n)).val + (n + 1)
    have h := stepHead_le (2*T+1) (headTraj (2*T+1) d ⟨T, by omega⟩ n) (d n)
    omega

/-- **头不出窗**：`t ≤ T` 步后头的位置 ≤ `2T`（起点在 `T`，左墙 `0`、右墙 `2T`）。 -/
theorem head_in_window (T : ℕ) (d : ℕ → Dir) {t : ℕ} (ht : t ≤ T) :
    (headTraj (2*T+1) d ⟨T, by omega⟩ t).val ≤ 2*T := by
  have := (headTraj_bounds T d t).1
  omega

/-- `t < T` 时头严格在窗口内部（既不贴左墙也不贴右墙）。 -/
theorem headTraj_interior (T : ℕ) (d : ℕ → Dir) {t : ℕ} (ht : t < T) :
    (headTraj (2*T+1) d ⟨T, by omega⟩ t).val ≠ 0 ∧
    (headTraj (2*T+1) d ⟨T, by omega⟩ t).val + 1 < 2*T+1 := by
  have hb := headTraj_bounds T d t
  constructor <;> omega

/-- 头在严格内部时，`stepHead` 的夹取从不触发：它就是真实的左/右/不动。 -/
theorem stepHead_interior (W : ℕ) (hp : Fin W) (h0 : hp.val ≠ 0) (hW : hp.val + 1 < W) :
    (stepHead W hp .left).val = hp.val - 1 ∧
    (stepHead W hp .right).val = hp.val + 1 ∧
    (stepHead W hp .stay).val = hp.val := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [stepHead]; rw [dite_eq_right h0]
  · simp only [stepHead]; rw [dite_eq_left hW]
  · rfl

/-- `M.run (n+1) c = M.step (M.run n c)`（`TM.run` 是「先跑再包一层」的写法）。 -/
theorem run_succ {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    M.run (n + 1) c = M.step (M.run n c) := by
  rw [TM.run_add M n 1]
  rfl

/-- **zipper 版头界**：跑 `t` 步，头右边最多多出 `t` 格写区（头最多往右走 `t` 步）。 -/
theorem left_len_run_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    (M.run t c).left.length ≤ c.left.length + t := by
  induction t with
  | zero => simp [TM.run]
  | succ n ih =>
    rw [run_succ]
    have h := (head_step_le M (M.run n c)).1
    omega

/-- 对称地，头左边最多多出 `t` 格写区。 -/
theorem right_len_run_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    (M.run t c).right.length ≤ c.right.length + t := by
  induction t with
  | zero => simp [TM.run]
  | succ n ih =>
    rw [run_succ]
    have h := (head_step_le M (M.run n c)).2.2.1
    omega

/-- 写区总长 `t` 步内最多长 `t` 格。 -/
theorem size_run_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    (M.run t c).left.length + (M.run t c).right.length ≤
      c.left.length + c.right.length + t := by
  induction t with
  | zero => simp [TM.run]
  | succ n ih =>
    rw [run_succ]
    have h := size_step_le M (M.run n c)
    omega

/-! ## §3 窗外格子不被改写

zipper 里「离起点超过 `t` 格」的自然说法是 `right.drop t` / `left.drop t`：
它们必须作为后缀完完整整留在跑完之后的列表里。后缀保住 ⇒ 这些格子的**顺序和值都不变**，
只是前面多插了至多 `t` 格（头挪过去的那几格）。 -/

/-- 一步对两侧列表的影响只能是三种之一：不动 / 前插一格 / 去掉头部一格。 -/
theorem step_lists_shape {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    ((M.step c).right = c.right ∨
      (∃ x, (M.step c).right = x :: c.right) ∨
      (M.step c).right = c.right.drop 1) ∧
    ((M.step c).left = c.left ∨
      (∃ x, (M.step c).left = x :: c.left) ∨
      (M.step c).left = c.left.drop 1) := by
  by_cases h : M.halted c
  · rw [TM.step_of_halted M h]; exact ⟨Or.inl rfl, Or.inl rfl⟩
  · rcases hd : M.δ c.state c.head with ⟨s, a, d⟩
    rw [step_eq_move M c h s a d hd]
    cases d with
    | stay => exact ⟨Or.inl rfl, Or.inl rfl⟩
    | left =>
      cases hl : c.left with
      | nil =>
        refine ⟨Or.inr (Or.inl ⟨a, ?_⟩), Or.inr (Or.inr ?_)⟩
        · simp [TM.move]
        · simp [TM.move, hl]
      | cons b l' =>
        refine ⟨Or.inr (Or.inl ⟨a, ?_⟩), Or.inr (Or.inr ?_)⟩
        · simp [TM.move, hl]
        · simp [TM.move, hl]
    | right =>
      cases hr : c.right with
      | nil =>
        refine ⟨Or.inl ?_, Or.inr (Or.inl ⟨a, ?_⟩)⟩
        · simp [TM.move, hr]
        · simp [TM.move]
      | cons b r' =>
        refine ⟨Or.inr (Or.inr ?_), Or.inr (Or.inl ⟨a, ?_⟩)⟩
        · simp [TM.move, hr]
        · simp [TM.move, hr]

/-- 通用「尾段保持」一步：若 `L = s ++ X.drop t`，则由 `L` 经「不动 / 前插一个 /
去掉头部一个」得到的列表仍形如 `s' ++ X.drop (t+1)`。 -/
theorem suffix_step_generic {α : Type} (X : List α) (t : ℕ) (L : List α)
    (hL : ∃ s, L = s ++ List.drop t X) :
    (∃ s, L = s ++ List.drop (t+1) X) ∧
    (∀ x, ∃ s, x :: L = s ++ List.drop (t+1) X) ∧
    (∃ s, List.drop 1 L = s ++ List.drop (t+1) X) := by
  obtain ⟨s, hL⟩ := hL
  subst hL
  by_cases ht : t < X.length
  · obtain ⟨a, ha⟩ : ∃ a, List.drop t X = a :: List.drop (t+1) X :=
      ⟨X[t]'ht, List.drop_eq_getElem_cons ht⟩
    rw [ha]
    refine ⟨⟨s ++ [a], by simp [List.append_assoc]⟩, fun x => ⟨(x :: s) ++ [a], ?_⟩, ?_⟩
    · simp [List.append_assoc]
    · cases s with
      | nil => exact ⟨[], rfl⟩
      | cons b s' => exact ⟨s' ++ [a], by simp [List.append_assoc]⟩
  · have hnil : List.drop t X = [] := List.drop_eq_nil_of_le (by omega)
    have hnil' : List.drop (t+1) X = [] := List.drop_eq_nil_of_le (by omega)
    rw [hnil, hnil']
    refine ⟨⟨s, by simp⟩, fun x => ⟨x :: s, by simp⟩, ?_⟩
    cases s with
    | nil => exact ⟨[], by simp⟩
    | cons b s' => exact ⟨s', by simp⟩

/-- **右侧窗外不变**：跑 `t` 步后，最初离头右侧超过 `t` 格的内容 `c.right.drop t`
仍然是右侧列表的后缀（顺序、值都不变）。 -/
theorem right_suffix_stable {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    ∃ s, (M.run t c).right = s ++ c.right.drop t := by
  induction t generalizing c with
  | zero => exact ⟨[], by simp [TM.run]⟩
  | succ n ih =>
    rw [run_succ]
    obtain ⟨s, hs⟩ := ih c
    obtain ⟨h1, h2, h3⟩ := suffix_step_generic c.right n (M.run n c).right ⟨s, hs⟩
    obtain ⟨hshapeR, _⟩ := step_lists_shape M (M.run n c)
    rcases hshapeR with h | ⟨x, hx⟩ | h
    · rw [h]; exact h1
    · rw [hx]; exact h2 x
    · rw [h]; exact h3

/-- **左侧窗外不变**：对称版本。`c.left` 最近端在前，故「超过 `t` 格」= `c.left.drop t`。 -/
theorem left_suffix_stable {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    ∃ s, (M.run t c).left = s ++ c.left.drop t := by
  induction t generalizing c with
  | zero => exact ⟨[], by simp [TM.run]⟩
  | succ n ih =>
    rw [run_succ]
    obtain ⟨s, hs⟩ := ih c
    obtain ⟨h1, h2, h3⟩ := suffix_step_generic c.left n (M.run n c).left ⟨s, hs⟩
    obtain ⟨_, hshapeL⟩ := step_lists_shape M (M.run n c)
    rcases hshapeL with h | ⟨x, hx⟩ | h
    · rw [h]; exact h1
    · rw [hx]; exact h2 x
    · rw [h]; exact h3

/-- `(l.drop n).getD i` 就是 `l.getD (n+i)`。 -/
theorem getD_drop_eq {α : Type} (l : List α) (bl : α) (n i : ℕ) :
    (l.drop n).getD i bl = l.getD (n + i) bl := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- **§3 收口**：窗外那一格的值不变。存在某个「前面多插了几格」的偏移 `d`，使得
原来右侧第 `t + i` 格的内容，等于跑完之后右侧第 `d + i` 格的内容。 -/
theorem out_of_window_stable {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ)
    (i : ℕ) :
    ∃ d, (M.run t c).right.getD (d + i) M.blank = c.right.getD (t + i) M.blank := by
  obtain ⟨s, hs⟩ := right_suffix_stable M t c
  refine ⟨s.length, ?_⟩
  rw [hs, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega)]
  have hk : s.length + i - s.length = i := by omega
  rw [hk, List.getElem?_drop]

/-! ## §4 接给下一张卡用的口径 -/

/-- **`2T+1` 格足够（窗口版）**：从窗中心 `T` 出发，
`T` 步之内头始终在 `[0, 2T]`，且每一步都严格在内部（夹取从不触发）。
⇒ 把带子截成以起点为中心的 `2T+1` 格，跑 `T` 步是**无损**的。 -/
theorem window_sufficient (T : ℕ) (d : ℕ → Dir) :
    (∀ t, t ≤ T → (headTraj (2*T+1) d ⟨T, by omega⟩ t).val ≤ 2*T) ∧
    (∀ t, t < T → (headTraj (2*T+1) d ⟨T, by omega⟩ t).val ≠ 0 ∧
      (headTraj (2*T+1) d ⟨T, by omega⟩ t).val + 1 < 2*T+1) :=
  ⟨fun _ ht => head_in_window T d ht, fun _ ht => headTraj_interior T d ht⟩

/-- **`2T+1` 格足够（拼上带子内容）**：头在窗内（§2）+ 窗外内容不变（§3）一起交。 -/
theorem window_sufficient_tape {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (T : ℕ) (c : Cfg Q Γ) :
    (M.run T c).left.length ≤ c.left.length + T ∧
    (M.run T c).left.length + (M.run T c).right.length ≤
      c.left.length + c.right.length + T ∧
    (∃ s, (M.run T c).right = s ++ c.right.drop T) ∧
    (∃ s, (M.run T c).left = s ++ c.left.drop T) :=
  ⟨left_len_run_le M T c, size_run_le M T c, right_suffix_stable M T c,
    left_suffix_stable M T c⟩

end TapeWindow

/-! ## 公理检查 -/

#print axioms PvsNP.TapeWindow.head_step_le
#print axioms PvsNP.TapeWindow.size_step_le
#print axioms PvsNP.TapeWindow.headTraj_bounds
#print axioms PvsNP.TapeWindow.head_in_window
#print axioms PvsNP.TapeWindow.headTraj_interior
#print axioms PvsNP.TapeWindow.stepHead_interior
#print axioms PvsNP.TapeWindow.left_len_run_le
#print axioms PvsNP.TapeWindow.right_len_run_le
#print axioms PvsNP.TapeWindow.size_run_le
#print axioms PvsNP.TapeWindow.step_lists_shape
#print axioms PvsNP.TapeWindow.suffix_step_generic
#print axioms PvsNP.TapeWindow.right_suffix_stable
#print axioms PvsNP.TapeWindow.left_suffix_stable
#print axioms PvsNP.TapeWindow.out_of_window_stable
#print axioms PvsNP.TapeWindow.window_sufficient
#print axioms PvsNP.TapeWindow.window_sufficient_tape

end PvsNP
