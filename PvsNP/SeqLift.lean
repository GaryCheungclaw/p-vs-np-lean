import PvsNP.Seq
import PvsNP.ReachRun

/-!
# 串接搬运（brick 7c）：任意起始格局版

`PvsNP/Seq.lean` 里的 `seq_run_accept` 只从 `init x` 起跑，串三段（log → 改写 → 幂打印）
不够用：第二段的起点是第一段的终点格局。这里补上「任意起始格局」的三条：

* `seq_run_inl_cfg`：`M` 沿途不停机 → 复合机的 `run` 就是 `M` 的 `run`，状态包 `inl`
* `seq_step_bridge_cfg`：`M` 停在接受态 → 下一步原地换状态进 `N.start`
* `seq_run_inr_cfg`：`N` 沿途不停机 → 复合机按 `N` 跑，状态包 `inr`
* `seq_run_append_cfg`：三段拼（`k` 步 + 交接 1 步 + `n` 步）

配 `TM.exists_run_of_reaches` 用：可达链给出最小步数与「沿途不停机」，正好供货。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

namespace TM

variable {Q₁ Q₂ Γ : Type} [DecidableEq Q₁] [DecidableEq Q₂]

/-- 前段整段搬运（任意起始格局，沿途不停机）。 -/
theorem seq_run_inl_cfg (M : TM Q₁ Γ) (N : TM Q₂ Γ) (c : Cfg Q₁ Γ) (k : ℕ)
    (h : ∀ j, j < k → ¬ M.halted (M.run j c)) :
    (M.seq N).run k ⟨Sum.inl c.state, c.left, c.head, c.right⟩ =
      ⟨Sum.inl (M.run k c).state, (M.run k c).left, (M.run k c).head, (M.run k c).right⟩ := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    have h0 := h 0 (by omega)
    have h0' : ¬ M.halted c := h0
    have hacc : c.state ≠ M.accept := fun hc => h0' (Or.inl hc)
    have hrej : c.state ≠ M.reject := fun hc => h0' (Or.inr hc)
    have hsh : ∀ j, j < k → ¬ M.halted (M.run j (M.step c)) := by
      intro j hj
      exact h (j + 1) (by omega)
    show (M.seq N).run k ((M.seq N).step ⟨Sum.inl c.state, c.left, c.head, c.right⟩) = _
    rw [show (M.seq N).step ⟨Sum.inl c.state, c.left, c.head, c.right⟩ =
        ⟨Sum.inl (M.step c).state, (M.step c).left, (M.step c).head, (M.step c).right⟩ from
      seq_step_inl M N hacc hrej c.left c.head c.right]
    rw [ih (M.step c) hsh]
    rfl

/-- 交接一步（`M` 停在接受态）。 -/
theorem seq_step_bridge_cfg (M : TM Q₁ Γ) (N : TM Q₂ Γ) (c : Cfg Q₁ Γ)
    (hacc : c.state = M.accept) :
    (M.seq N).step ⟨Sum.inl c.state, c.left, c.head, c.right⟩ =
      ⟨Sum.inr N.start, c.left, c.head, c.right⟩ := by
  rw [hacc]
  exact seq_step_accept M N c.left c.head c.right

/-- 后段整段搬运（任意起始格局，沿途不停机，需空白一致）。 -/
theorem seq_run_inr_cfg (M : TM Q₁ Γ) (N : TM Q₂ Γ) (hbl : M.blank = N.blank)
    (c : Cfg Q₂ Γ) (s : ℕ) (h : ∀ i, i < s → ¬ N.halted (N.run i c)) :
    (M.seq N).run s ⟨Sum.inr c.state, c.left, c.head, c.right⟩ =
      ⟨Sum.inr (N.run s c).state, (N.run s c).left, (N.run s c).head, (N.run s c).right⟩ := by
  induction s generalizing c with
  | zero => rfl
  | succ s ih =>
    have h0 := h 0 (by omega)
    have h0' : ¬ N.halted c := h0
    have hacc : c.state ≠ N.accept := fun hc => h0' (Or.inl hc)
    have hrej : c.state ≠ N.reject := fun hc => h0' (Or.inr hc)
    have hsh : ∀ i, i < s → ¬ N.halted (N.run i (N.step c)) := by
      intro i hi
      exact h (i + 1) (by omega)
    show (M.seq N).run s ((M.seq N).step ⟨Sum.inr c.state, c.left, c.head, c.right⟩) = _
    rw [show (M.seq N).step ⟨Sum.inr c.state, c.left, c.head, c.right⟩ =
        ⟨Sum.inr (N.step c).state, (N.step c).left, (N.step c).head, (N.step c).right⟩ from
      seq_step_inr M N hacc hrej hbl c.left c.head c.right]
    rw [ih (N.step c) hsh]
    rfl

/-- **三段拼**：`M` 跑 `k` 步停在接受态，交接 1 步，`N` 再跑 `n` 步。 -/
theorem seq_run_append_cfg (M : TM Q₁ Γ) (N : TM Q₂ Γ) (hbl : M.blank = N.blank)
    (c0 : Cfg Q₁ Γ) (k n : ℕ)
    (h1 : ∀ j, j < k → ¬ M.halted (M.run j c0))
    (hacc : (M.run k c0).state = M.accept)
    (h2 : ∀ j, j < n → ¬ N.halted (N.run j
      ⟨N.start, (M.run k c0).left, (M.run k c0).head, (M.run k c0).right⟩)) :
    (M.seq N).run (k + 1 + n) ⟨Sum.inl c0.state, c0.left, c0.head, c0.right⟩ =
      ⟨Sum.inr (N.run n ⟨N.start, (M.run k c0).left, (M.run k c0).head,
          (M.run k c0).right⟩).state,
        (N.run n ⟨N.start, (M.run k c0).left, (M.run k c0).head, (M.run k c0).right⟩).left,
        (N.run n ⟨N.start, (M.run k c0).left, (M.run k c0).head, (M.run k c0).right⟩).head,
        (N.run n ⟨N.start, (M.run k c0).left, (M.run k c0).head,
          (M.run k c0).right⟩).right⟩ := by
  have hpart := seq_run_inl_cfg M N c0 k h1
  rw [show k + 1 + n = k + (1 + n) from by omega, TM.run_add, hpart]
  rw [TM.run_add (m := 1) (n := n)]
  have hbridge : (M.seq N).step
      ⟨Sum.inl (M.run k c0).state, (M.run k c0).left, (M.run k c0).head, (M.run k c0).right⟩ =
      ⟨Sum.inr N.start, (M.run k c0).left, (M.run k c0).head, (M.run k c0).right⟩ :=
    seq_step_bridge_cfg M N _ hacc
  rw [show (M.seq N).run 1
      ⟨Sum.inl (M.run k c0).state, (M.run k c0).left, (M.run k c0).head, (M.run k c0).right⟩ =
      (M.seq N).step
      ⟨Sum.inl (M.run k c0).state, (M.run k c0).left, (M.run k c0).head, (M.run k c0).right⟩ from rfl]
  rw [hbridge]
  exact seq_run_inr_cfg M N hbl _ n h2

/-- 后段单步（无条件）：`N` 停不停机，复合机在 `inr` 半边都与 `N` 一致。 -/
theorem seq_step_inr_free (M : TM Q₁ Γ) (N : TM Q₂ Γ) (hbl : M.blank = N.blank)
    (q₂ : Q₂) (l : List Γ) (a : Γ) (r : List Γ) :
    (M.seq N).step ⟨Sum.inr q₂, l, a, r⟩ =
      ⟨Sum.inr (N.step ⟨q₂, l, a, r⟩).state, (N.step ⟨q₂, l, a, r⟩).left,
        (N.step ⟨q₂, l, a, r⟩).head, (N.step ⟨q₂, l, a, r⟩).right⟩ := by
  by_cases hacc : q₂ = N.accept
  · subst hacc
    have h1 : (M.seq N).halted ⟨Sum.inr N.accept, l, a, r⟩ := Or.inl rfl
    have h2 : N.halted ⟨N.accept, l, a, r⟩ := Or.inl rfl
    rw [TM.step, if_pos h1, TM.step, if_pos h2]
  · by_cases hrej : q₂ = N.reject
    · subst hrej
      have h1 : (M.seq N).halted ⟨Sum.inr N.reject, l, a, r⟩ := Or.inr rfl
      have h2 : N.halted ⟨N.reject, l, a, r⟩ := Or.inr rfl
      rw [TM.step, if_pos h1, TM.step, if_pos h2]
    · exact seq_step_inr M N hacc hrej hbl l a r

/-- 后段整段搬运（无条件）。 -/
theorem seq_run_inr_cfg_free (M : TM Q₁ Γ) (N : TM Q₂ Γ) (hbl : M.blank = N.blank)
    (c : Cfg Q₂ Γ) (s : ℕ) :
    (M.seq N).run s ⟨Sum.inr c.state, c.left, c.head, c.right⟩ =
      ⟨Sum.inr (N.run s c).state, (N.run s c).left, (N.run s c).head, (N.run s c).right⟩ := by
  induction s generalizing c with
  | zero => rfl
  | succ s ih =>
    show (M.seq N).run s ((M.seq N).step ⟨Sum.inr c.state, c.left, c.head, c.right⟩) = _
    rw [seq_step_inr_free M N hbl]
    rw [ih (N.step c)]
    rfl

/-- **三段拼（后段无条件）**：`M` 跑到接受、交接 1 步，`N` 再跑 `n` 步。 -/
theorem seq_run_append_cfg_free (M : TM Q₁ Γ) (N : TM Q₂ Γ) (hbl : M.blank = N.blank)
    (c0 : Cfg Q₁ Γ) (k n : ℕ)
    (h1 : ∀ j, j < k → ¬ M.halted (M.run j c0))
    (hacc : (M.run k c0).state = M.accept) :
    (M.seq N).run (k + 1 + n) ⟨Sum.inl c0.state, c0.left, c0.head, c0.right⟩ =
      ⟨Sum.inr (N.run n ⟨N.start, (M.run k c0).left, (M.run k c0).head,
          (M.run k c0).right⟩).state,
        (N.run n ⟨N.start, (M.run k c0).left, (M.run k c0).head, (M.run k c0).right⟩).left,
        (N.run n ⟨N.start, (M.run k c0).left, (M.run k c0).head, (M.run k c0).right⟩).head,
        (N.run n ⟨N.start, (M.run k c0).left, (M.run k c0).head,
          (M.run k c0).right⟩).right⟩ := by
  have hpart := seq_run_inl_cfg M N c0 k h1
  rw [show k + 1 + n = k + (1 + n) from by omega, TM.run_add, hpart]
  rw [TM.run_add (m := 1) (n := n)]
  rw [show (M.seq N).run 1
      ⟨Sum.inl (M.run k c0).state, (M.run k c0).left, (M.run k c0).head, (M.run k c0).right⟩ =
      (M.seq N).step
      ⟨Sum.inl (M.run k c0).state, (M.run k c0).left, (M.run k c0).head, (M.run k c0).right⟩ from rfl]
  rw [seq_step_bridge_cfg M N _ hacc]
  exact seq_run_inr_cfg_free M N hbl
    ⟨N.start, (M.run k c0).left, (M.run k c0).head, (M.run k c0).right⟩ n

end TM

end PvsNP
