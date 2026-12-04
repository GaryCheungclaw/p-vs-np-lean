import PvsNP.PrefixWindow

/-!
# 带子窗口引理（B）：`run` 层面 —— 前 `t` 位相同 ⇒ `t` 步后状态相同

`run_state_depends_prefix`：`x`、`y` 等长、前 `t` 位相同 ⇒ 任何机器跑 `t` 步后**状态相同**。
（`PvsNP/TimeHierarchy.lean` 头部把这条列为缺失。）证明：`Same t` 沿 `run` 保持（位置界 `≤ i`），
一步用 `Same_step`。零 sorry / 零 axiom。
-/

namespace PvsNP
variable {Q Γ : Type}

theorem getD_map {α β : Type} (f : α → β) (d : β) (l : List α) (k : ℕ) :
    (l.map f).getD k d = (l[k]?).elim d f := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons b bs ih => cases k with
    | zero => rfl
    | succ k => simpa using ih k

theorem cell_init (M : TM Q Γ) (x : List Bool) (j : ℕ) :
    cell M (M.init x) j = (x[j]?).elim M.blank M.inp := by
  cases x with
  | nil =>
    cases j with
    | zero => rfl
    | succ k => simp [cell, tape, TM.init, List.getD_cons_succ]
  | cons b bs =>
    cases j with
    | zero => rfl
    | succ k =>
      show (M.inp b :: bs.map M.inp).getD (k + 1) M.blank = (bs[k]?).elim M.blank M.inp
      rw [List.getD_cons_succ]
      exact getD_map M.inp M.blank bs k

theorem run_succ (M : TM Q Γ) [DecidableEq Q] (k : ℕ) (c : Cfg Q Γ) :
    M.run (k + 1) c = M.step (M.run k c) := by
  rw [TM.run_add (M := M) k 1 c]
  rfl

theorem step_left_le (M : TM Q Γ) [DecidableEq Q] (c : Cfg Q Γ) :
    (M.step c).left.length ≤ c.left.length + 1 := by
  rw [TM.step]
  split_ifs with hc
  · simp
  · cases hd : M.δ c.state c.head with
    | mk s rest =>
     cases rest with
     | mk a dir =>
      have h := move_left_len M s c.left a c.right dir
      cases dir <;> simp_all <;> omega

/-- 头位置从 0 出发时：`i` 步后 `Same t` 保持，且位置 ≤ `i`。 -/
theorem run_Same (M : TM Q Γ) [DecidableEq Q] {t : ℕ} {c d : Cfg Q Γ} (h : Same M t c d)
    (hp : c.left.length = 0) :
    ∀ i, i ≤ t → Same M t (M.run i c) (M.run i d) ∧ (M.run i c).left.length ≤ i := by
  intro i
  induction i with
  | zero => intro _; refine ⟨?_, ?_⟩ <;> simp [TM.run, hp, h]
  | succ k ih =>
    intro hk
    obtain ⟨hs, hpos⟩ := ih (by omega)
    have hklt : k < t := by omega
    refine ⟨?_, ?_⟩
    · rw [run_succ, run_succ]; exact Same_step M hs (by omega)
    · rw [run_succ]
      calc (M.step (M.run k c)).left.length ≤ (M.run k c).left.length + 1 := step_left_le M _
        _ ≤ k + 1 := by omega

/-- **窗口引理**：`x`、`y` 等长且前 `t` 位相同 ⇒ `t` 步后状态相同。 -/
theorem run_state_depends_prefix (M : TM Q Γ) [DecidableEq Q] {t : ℕ} {x y : List Bool}
    (hlen : x.length = y.length) (hpre : ∀ j, j < t → x[j]? = y[j]?) :
    (M.run t (M.init x)).state = (M.run t (M.init y)).state := by
  have hinit : Same M t (M.init x) (M.init y) := by
    refine ⟨?_, ?_, ?_⟩
    · cases x <;> cases y <;> rfl
    · cases x <;> cases y <;> rfl
    · intro j hj
      rw [cell_init, cell_init, hpre j hj]
  have hp0 : (M.init x).left.length = 0 := by cases x <;> rfl
  exact (run_Same M hinit hp0 t le_rfl).1.1

end PvsNP
