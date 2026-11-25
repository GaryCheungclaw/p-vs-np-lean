import PvsNP.Seq

/-!
# 分支组合子：`M` 接受 → `Nok`，`M` 拒绝 → `Nno`

`TM.seq` 只能**顺序**接（`M` 接受了就一路往下走）；查表需要「比较相等走一条、不等走另一条」，
所以这里做一个二选一的组合子：

* 整体状态集 = `Q₁ ⊕ (Q₂ ⊕ Q₃)`（`inl` = `M` 的状态，`inr (inl _)` = `Nok` 的，`inr (inr _)` = `Nno` 的）；
* `M` 进接受态 → 同带交给 `Nok.start`（一步 `Dir.stay`）；
* `M` 进拒绝态 → 同带交给 `Nno.start`；
* 整体接受 = `Nok.accept`，整体拒绝 = `Nno.reject`；
  （`Nok` 自己的拒绝态也被接进整体拒绝态，否则它在那儿空转不停机。）

另外给一个**循环版** `TM.branchLoop`：`Nno` 一进接受态就跳回 `M` 里指定的状态 `loopTo`
（这正是「不等 → 推进到下一项 → 回到本项开头」那一步；见设计 note §5）。

引理照 `Seq.lean` 的模式：
`branch_run_inl`（`M` 没停时与 `M` 同步）、`branch_step_accept/reject`、
`branch_run_ok`/`branch_run_no`（`t + 1 + s`）。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP

variable {Q₁ Q₂ Q₃ Γ : Type}

namespace TM

variable [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq Q₃]

/-- 二选一复合：`M` 接受 → `Nok`；`M` 拒绝 → `Nno`（同一条带）。 -/
def branch (M : TM Q₁ Γ) (Nok : TM Q₂ Γ) (Nno : TM Q₃ Γ) : TM (Q₁ ⊕ (Q₂ ⊕ Q₃)) Γ where
  start := Sum.inl M.start
  accept := Sum.inr (Sum.inl Nok.accept)
  reject := Sum.inr (Sum.inr Nno.reject)
  blank := M.blank
  inp := M.inp
  δ := fun q g =>
    match q with
    | Sum.inl q₁ =>
        if q₁ = M.accept then (Sum.inr (Sum.inl Nok.start), g, Dir.stay)
        else if q₁ = M.reject then (Sum.inr (Sum.inr Nno.start), g, Dir.stay)
        else
          let t := M.δ q₁ g
          (Sum.inl t.1, t.2.1, t.2.2)
    | Sum.inr q' =>
      match q' with
      | Sum.inl q₂ =>
          if q₂ = Nok.accept then (Sum.inr (Sum.inl Nok.accept), g, Dir.stay)
          else if q₂ = Nok.reject then (Sum.inr (Sum.inr Nno.reject), g, Dir.stay)
          else
            let t := Nok.δ q₂ g
            (Sum.inr (Sum.inl t.1), t.2.1, t.2.2)
      | Sum.inr q₃ =>
          if q₃ = Nno.accept then (Sum.inr (Sum.inr Nno.accept), g, Dir.stay)
          else if q₃ = Nno.reject then (Sum.inr (Sum.inr Nno.reject), g, Dir.stay)
          else
            let t := Nno.δ q₃ g
            (Sum.inr (Sum.inr t.1), t.2.1, t.2.2)

variable (M : TM Q₁ Γ) (Nok : TM Q₂ Γ) (Nno : TM Q₃ Γ)

theorem branch_init (x : List Bool) :
    (M.branch Nok Nno).init x =
      ⟨Sum.inl M.start, (M.init x).left, (M.init x).head, (M.init x).right⟩ := by
  cases x <;> simp [TM.init, TM.branch]

/-- `M` 那半边永远不是停机态（停机态都在 `inr` 半边）。 -/
theorem branch_not_halted_inl (q₁ : Q₁) (l : List Γ) (a : Γ) (r : List Γ) :
    ¬(M.branch Nok Nno).halted ⟨Sum.inl q₁, l, a, r⟩ := by
  rintro (h | h) <;> exact Sum.inl_ne_inr h

theorem branch_delta_inl {q₁ : Q₁} (hacc : q₁ ≠ M.accept) (hrej : q₁ ≠ M.reject) (a : Γ) :
    (M.branch Nok Nno).δ (Sum.inl q₁) a =
      (Sum.inl (M.δ q₁ a).1, (M.δ q₁ a).2.1, (M.δ q₁ a).2.2) := by
  simp only [TM.branch]
  rw [if_neg hacc, if_neg hrej]

theorem branch_delta_accept (a : Γ) :
    (M.branch Nok Nno).δ (Sum.inl M.accept) a = (Sum.inr (Sum.inl Nok.start), a, Dir.stay) := by
  simp [TM.branch]

theorem branch_delta_reject (hne : M.accept ≠ M.reject) (a : Γ) :
    (M.branch Nok Nno).δ (Sum.inl M.reject) a = (Sum.inr (Sum.inr Nno.start), a, Dir.stay) := by
  simp [TM.branch, hne.symm]

theorem branch_delta_inr_ok {q₂ : Q₂} (hacc : q₂ ≠ Nok.accept) (hrej : q₂ ≠ Nok.reject) (a : Γ) :
    (M.branch Nok Nno).δ (Sum.inr (Sum.inl q₂)) a =
      (Sum.inr (Sum.inl (Nok.δ q₂ a).1), (Nok.δ q₂ a).2.1, (Nok.δ q₂ a).2.2) := by
  rcases h : Nok.δ q₂ a with ⟨q', g', d'⟩
  simp [TM.branch, hacc, hrej, h]

theorem branch_delta_inr_no {q₃ : Q₃} (hacc : q₃ ≠ Nno.accept) (hrej : q₃ ≠ Nno.reject) (a : Γ) :
    (M.branch Nok Nno).δ (Sum.inr (Sum.inr q₃)) a =
      (Sum.inr (Sum.inr (Nno.δ q₃ a).1), (Nno.δ q₃ a).2.1, (Nno.δ q₃ a).2.2) := by
  rcases h : Nno.δ q₃ a with ⟨q', g', d'⟩
  simp [TM.branch, hacc, hrej, h]

/-- `M` 没停时的单步：与 `M` 完全同步。 -/
theorem branch_step_inl {q₁ : Q₁} (hacc : q₁ ≠ M.accept) (hrej : q₁ ≠ M.reject)
    (l : List Γ) (a : Γ) (r : List Γ) :
    (M.branch Nok Nno).step ⟨Sum.inl q₁, l, a, r⟩ =
      ⟨Sum.inl (M.step ⟨q₁, l, a, r⟩).state, (M.step ⟨q₁, l, a, r⟩).left,
        (M.step ⟨q₁, l, a, r⟩).head, (M.step ⟨q₁, l, a, r⟩).right⟩ := by
  have hnh : ¬M.halted ⟨q₁, l, a, r⟩ := by
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  rw [TM.step, if_neg (branch_not_halted_inl M Nok Nno q₁ l a r), TM.step, if_neg hnh]
  rcases hδ : M.δ q₁ a with ⟨q', g', d'⟩
  cases d' <;> cases l <;> cases r <;> simp [TM.move, TM.branch, hacc, hrej, hδ]

/-- `M` 接受：交接给 `Nok.start`。 -/
theorem branch_step_accept (l : List Γ) (a : Γ) (r : List Γ) :
    (M.branch Nok Nno).step ⟨Sum.inl M.accept, l, a, r⟩ = ⟨Sum.inr (Sum.inl Nok.start), l, a, r⟩ := by
  rw [TM.step, if_neg (branch_not_halted_inl M Nok Nno M.accept l a r), branch_delta_accept M Nok Nno a]
  simp [TM.move]

/-- `M` 拒绝：交给 `Nno.start`。 -/
theorem branch_step_reject (hne : M.accept ≠ M.reject) (l : List Γ) (a : Γ) (r : List Γ) :
    (M.branch Nok Nno).step ⟨Sum.inl M.reject, l, a, r⟩ = ⟨Sum.inr (Sum.inr Nno.start), l, a, r⟩ := by
  rw [TM.step, if_neg (branch_not_halted_inl M Nok Nno M.reject l a r),
    branch_delta_reject M Nok Nno hne a]
  simp [TM.move]

/-- `Nok` 没停时的单步。 -/
theorem branch_step_inr_ok {q₂ : Q₂} (hacc : q₂ ≠ Nok.accept) (hrej : q₂ ≠ Nok.reject)
    (hbl : M.blank = Nok.blank) (l : List Γ) (a : Γ) (r : List Γ) :
    (M.branch Nok Nno).step ⟨Sum.inr (Sum.inl q₂), l, a, r⟩ =
      ⟨Sum.inr (Sum.inl (Nok.step ⟨q₂, l, a, r⟩).state),
        (Nok.step ⟨q₂, l, a, r⟩).left, (Nok.step ⟨q₂, l, a, r⟩).head,
        (Nok.step ⟨q₂, l, a, r⟩).right⟩ := by
  have hnh : ¬Nok.halted ⟨q₂, l, a, r⟩ := by
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  have hnh' : ¬(M.branch Nok Nno).halted ⟨Sum.inr (Sum.inl q₂), l, a, r⟩ := by
    rintro (h | h)
    · exact hacc (Sum.inl.inj (Sum.inr.inj h))
    · exact Sum.inl_ne_inr (Sum.inr.inj h)
  rw [TM.step, if_neg hnh', TM.step, if_neg hnh]
  rcases hδ : Nok.δ q₂ a with ⟨q', g', d'⟩
  cases d' <;> cases l <;> cases r <;> simp [TM.move, TM.branch, hacc, hrej, hδ, hbl]

/-- `Nno` 没停时的单步。 -/
theorem branch_step_inr_no {q₃ : Q₃} (hacc : q₃ ≠ Nno.accept) (hrej : q₃ ≠ Nno.reject)
    (hbl : M.blank = Nno.blank) (l : List Γ) (a : Γ) (r : List Γ) :
    (M.branch Nok Nno).step ⟨Sum.inr (Sum.inr q₃), l, a, r⟩ =
      ⟨Sum.inr (Sum.inr (Nno.step ⟨q₃, l, a, r⟩).state),
        (Nno.step ⟨q₃, l, a, r⟩).left, (Nno.step ⟨q₃, l, a, r⟩).head,
        (Nno.step ⟨q₃, l, a, r⟩).right⟩ := by
  have hnh : ¬Nno.halted ⟨q₃, l, a, r⟩ := by
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  have hnh' : ¬(M.branch Nok Nno).halted ⟨Sum.inr (Sum.inr q₃), l, a, r⟩ := by
    rintro (h | h)
    · exact Sum.inr_ne_inl (Sum.inr.inj h)
    · exact hrej (Sum.inr.inj (Sum.inr.inj h))
  rw [TM.step, if_neg hnh', TM.step, if_neg hnh]
  rcases hδ : Nno.δ q₃ a with ⟨q', g', d'⟩
  cases d' <;> cases l <;> cases r <;> simp [TM.move, TM.branch, hacc, hrej, hδ, hbl]

/-! ## 跑：`M` 段同步 -/

theorem branch_run_inl (c : Cfg Q₁ Γ) :
    ∀ (t : ℕ),
      (∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject) →
      (M.branch Nok Nno).run t ⟨Sum.inl c.state, c.left, c.head, c.right⟩
        = ⟨Sum.inl (M.run t c).state, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩
  | 0, _ => rfl
  | t + 1, h => by
    have hprev : (M.branch Nok Nno).run t ⟨Sum.inl c.state, c.left, c.head, c.right⟩
        = ⟨Sum.inl (M.run t c).state, (M.run t c).left, (M.run t c).head,
            (M.run t c).right⟩ :=
      branch_run_inl c t (fun i hi => h i (by omega))
    have ht := h t (by omega)
    rw [TM.run_succ (M := M.branch Nok Nno) t, hprev, branch_step_inl M Nok Nno ht.1 ht.2]
    rw [TM.run_succ M t]

/-! ## 跑：`Nok` / `Nno` 段 -/

theorem branch_run_ok (hbl : M.blank = Nok.blank) (l : List Γ) (a : Γ) (r : List Γ) :
    ∀ (s : ℕ),
      (∀ i < s, (Nok.run i ⟨Nok.start, l, a, r⟩).state ≠ Nok.accept ∧
        (Nok.run i ⟨Nok.start, l, a, r⟩).state ≠ Nok.reject) →
      (M.branch Nok Nno).run s ⟨Sum.inr (Sum.inl Nok.start), l, a, r⟩
        = ⟨Sum.inr (Sum.inl (Nok.run s ⟨Nok.start, l, a, r⟩).state),
            (Nok.run s ⟨Nok.start, l, a, r⟩).left, (Nok.run s ⟨Nok.start, l, a, r⟩).head,
            (Nok.run s ⟨Nok.start, l, a, r⟩).right⟩
  | 0, _ => rfl
  | s + 1, h => by
    have hprev := branch_run_ok hbl l a r s (fun i hi => h i (by omega))
    have hs := h s (by omega)
    rw [TM.run_succ (M := M.branch Nok Nno) s, hprev,
      branch_step_inr_ok M Nok Nno hs.1 hs.2 hbl]
    simp only [TM.run_succ Nok s]

theorem branch_run_no (hbl : M.blank = Nno.blank) (l : List Γ) (a : Γ) (r : List Γ) :
    ∀ (s : ℕ),
      (∀ i < s, (Nno.run i ⟨Nno.start, l, a, r⟩).state ≠ Nno.accept ∧
        (Nno.run i ⟨Nno.start, l, a, r⟩).state ≠ Nno.reject) →
      (M.branch Nok Nno).run s ⟨Sum.inr (Sum.inr Nno.start), l, a, r⟩
        = ⟨Sum.inr (Sum.inr (Nno.run s ⟨Nno.start, l, a, r⟩).state),
            (Nno.run s ⟨Nno.start, l, a, r⟩).left, (Nno.run s ⟨Nno.start, l, a, r⟩).head,
            (Nno.run s ⟨Nno.start, l, a, r⟩).right⟩
  | 0, _ => rfl
  | s + 1, h => by
    have hprev := branch_run_no hbl l a r s (fun i hi => h i (by omega))
    have hs := h s (by omega)
    rw [TM.run_succ (M := M.branch Nok Nno) s, hprev,
      branch_step_inr_no M Nok Nno hs.1 hs.2 hbl]
    simp only [TM.run_succ Nno s]

/-! ## 拼起来 -/

/-- **命中路径**：`M` 用 `t` 步接受，再让 `Nok` 用 `s` 步（`t + 1 + s`）。 -/
theorem branch_run_ok_from (hbl : M.blank = Nok.blank) (c : Cfg Q₁ Γ) {t : ℕ}
    (hM : ∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject)
    (hacc : (M.run t c).state = M.accept) (s : ℕ)
    (hN : ∀ i < s,
      (Nok.run i ⟨Nok.start, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩).state
        ≠ Nok.accept
      ∧ (Nok.run i ⟨Nok.start, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩).state
        ≠ Nok.reject) :
    (M.branch Nok Nno).run (t + 1 + s) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr (Sum.inl (Nok.run s ⟨Nok.start, (M.run t c).left, (M.run t c).head,
            (M.run t c).right⟩).state),
          (Nok.run s ⟨Nok.start, (M.run t c).left, (M.run t c).head,
            (M.run t c).right⟩).left,
          (Nok.run s ⟨Nok.start, (M.run t c).left, (M.run t c).head,
            (M.run t c).right⟩).head,
          (Nok.run s ⟨Nok.start, (M.run t c).left, (M.run t c).head,
            (M.run t c).right⟩).right⟩ := by
  have h1 : (M.branch Nok Nno).run (t + 1) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr (Sum.inl Nok.start), (M.run t c).left, (M.run t c).head,
          (M.run t c).right⟩ := by
    rw [TM.run_succ (M := M.branch Nok Nno) t, branch_run_inl M Nok Nno c t hM, hacc]
    rw [branch_step_accept]
  rw [show t + 1 + s = (t + 1) + s by omega, TM.run_add, h1]
  exact branch_run_ok M Nok Nno hbl _ _ _ s hN

/-- **不命中路径**：`M` 用 `t` 步拒绝，再让 `Nno` 用 `s` 步。 -/
theorem branch_run_no_from (hne : M.accept ≠ M.reject) (hbl : M.blank = Nno.blank) (c : Cfg Q₁ Γ)
    {t : ℕ}
    (hM : ∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject)
    (hrej : (M.run t c).state = M.reject) (s : ℕ)
    (hN : ∀ i < s,
      (Nno.run i ⟨Nno.start, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩).state
        ≠ Nno.accept
      ∧ (Nno.run i ⟨Nno.start, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩).state
        ≠ Nno.reject) :
    (M.branch Nok Nno).run (t + 1 + s) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr (Sum.inr (Nno.run s ⟨Nno.start, (M.run t c).left, (M.run t c).head,
            (M.run t c).right⟩).state),
          (Nno.run s ⟨Nno.start, (M.run t c).left, (M.run t c).head,
            (M.run t c).right⟩).left,
          (Nno.run s ⟨Nno.start, (M.run t c).left, (M.run t c).head,
            (M.run t c).right⟩).head,
          (Nno.run s ⟨Nno.start, (M.run t c).left, (M.run t c).head,
            (M.run t c).right⟩).right⟩ := by
  have h1 : (M.branch Nok Nno).run (t + 1) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr (Sum.inr Nno.start), (M.run t c).left, (M.run t c).head,
          (M.run t c).right⟩ := by
    rw [TM.run_succ (M := M.branch Nok Nno) t, branch_run_inl M Nok Nno c t hM, hrej]
    rw [branch_step_reject M Nok Nno hne]
  rw [show t + 1 + s = (t + 1) + s by omega, TM.run_add, h1]
  exact branch_run_no M Nok Nno hbl _ _ _ s hN

/-- 「好用的版本」：直接把 `M` 跑完的格局 `c'` 给进来。 -/
theorem branch_run_ok_from' (hbl : M.blank = Nok.blank) (c c' : Cfg Q₁ Γ) {t : ℕ}
    (hrun : M.run t c = c')
    (hM : ∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject)
    (hacc : c'.state = M.accept) (s : ℕ)
    (hN : ∀ i < s,
      (Nok.run i ⟨Nok.start, c'.left, c'.head, c'.right⟩).state ≠ Nok.accept
      ∧ (Nok.run i ⟨Nok.start, c'.left, c'.head, c'.right⟩).state ≠ Nok.reject) :
    (M.branch Nok Nno).run (t + 1 + s) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr (Sum.inl (Nok.run s ⟨Nok.start, c'.left, c'.head, c'.right⟩).state),
          (Nok.run s ⟨Nok.start, c'.left, c'.head, c'.right⟩).left,
          (Nok.run s ⟨Nok.start, c'.left, c'.head, c'.right⟩).head,
          (Nok.run s ⟨Nok.start, c'.left, c'.head, c'.right⟩).right⟩ := by
  subst hrun
  exact branch_run_ok_from M Nok Nno hbl c hM hacc s hN

/-- **好用的版本（不命中）**。 -/
theorem branch_run_no_from' (hne : M.accept ≠ M.reject) (hbl : M.blank = Nno.blank)
    (c c' : Cfg Q₁ Γ) {t : ℕ}
    (hrun : M.run t c = c')
    (hM : ∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject)
    (hrej : c'.state = M.reject) (s : ℕ)
    (hN : ∀ i < s,
      (Nno.run i ⟨Nno.start, c'.left, c'.head, c'.right⟩).state ≠ Nno.accept
      ∧ (Nno.run i ⟨Nno.start, c'.left, c'.head, c'.right⟩).state ≠ Nno.reject) :
    (M.branch Nok Nno).run (t + 1 + s) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr (Sum.inr (Nno.run s ⟨Nno.start, c'.left, c'.head, c'.right⟩).state),
          (Nno.run s ⟨Nno.start, c'.left, c'.head, c'.right⟩).left,
          (Nno.run s ⟨Nno.start, c'.left, c'.head, c'.right⟩).head,
          (Nno.run s ⟨Nno.start, c'.left, c'.head, c'.right⟩).right⟩ := by
  subst hrun
  exact branch_run_no_from M Nok Nno hne hbl c hM hrej s hN

/-! ## 循环版：`Nno` 接受后跳回 `M` 的 `loopTo` -/

/-- 循环分支：`M` 接受 → `Nok`；`M` 拒绝 → `Nno`，而 `Nno` **一接受就跳回 `M` 的 `loopTo`**。
（整体拒绝 = `Nno.reject`；整体接受 = `Nok.accept`。） -/
def branchLoop (M : TM Q₁ Γ) (Nok : TM Q₂ Γ) (Nno : TM Q₃ Γ) (loopTo : Q₁) :
    TM (Q₁ ⊕ (Q₂ ⊕ Q₃)) Γ where
  start := Sum.inl M.start
  accept := Sum.inr (Sum.inl Nok.accept)
  reject := Sum.inr (Sum.inr Nno.reject)
  blank := M.blank
  inp := M.inp
  δ := fun q g =>
    match q with
    | Sum.inl q₁ =>
        if q₁ = M.accept then (Sum.inr (Sum.inl Nok.start), g, Dir.stay)
        else if q₁ = M.reject then (Sum.inr (Sum.inr Nno.start), g, Dir.stay)
        else
          let t := M.δ q₁ g
          (Sum.inl t.1, t.2.1, t.2.2)
    | Sum.inr q' =>
      match q' with
      | Sum.inl q₂ =>
          if q₂ = Nok.accept then (Sum.inr (Sum.inl Nok.accept), g, Dir.stay)
          else if q₂ = Nok.reject then (Sum.inr (Sum.inr Nno.reject), g, Dir.stay)
          else
            let t := Nok.δ q₂ g
            (Sum.inr (Sum.inl t.1), t.2.1, t.2.2)
      | Sum.inr q₃ =>
          if q₃ = Nno.accept then (Sum.inl loopTo, g, Dir.stay)
          else if q₃ = Nno.reject then (Sum.inr (Sum.inr Nno.reject), g, Dir.stay)
          else
            let t := Nno.δ q₃ g
            (Sum.inr (Sum.inr t.1), t.2.1, t.2.2)

/-- `Nno` 正好停在接受态时，下一步落回 `⟨Sum.inl loopTo, 同带子⟩`。
（需要 `Nno.accept ≠ Nno.reject`，否则它不算「未停机」。） -/
theorem branchLoop_step_loop (hne : Nno.accept ≠ Nno.reject) (loopTo : Q₁)
    (l : List Γ) (a : Γ) (r : List Γ) :
    (M.branchLoop Nok Nno loopTo).step ⟨Sum.inr (Sum.inr Nno.accept), l, a, r⟩ =
      ⟨Sum.inl loopTo, l, a, r⟩ := by
  have hnh : ¬(M.branchLoop Nok Nno loopTo).halted ⟨Sum.inr (Sum.inr Nno.accept), l, a, r⟩ := by
    rintro (h | h)
    · exact Sum.inr_ne_inl (Sum.inr.inj h)
    · exact hne (Sum.inr.inj (Sum.inr.inj h))
  rw [TM.step, if_neg hnh]
  simp [TM.branchLoop, TM.move]

/-- `Nno` 没停时的单步（`branchLoop` 版）。 -/
theorem branchLoop_step_inr_no (loopTo : Q₁) {q₃ : Q₃} (hacc : q₃ ≠ Nno.accept)
    (hrej : q₃ ≠ Nno.reject) (hbl : M.blank = Nno.blank) (l : List Γ) (a : Γ) (r : List Γ) :
    (M.branchLoop Nok Nno loopTo).step ⟨Sum.inr (Sum.inr q₃), l, a, r⟩ =
      ⟨Sum.inr (Sum.inr (Nno.step ⟨q₃, l, a, r⟩).state),
        (Nno.step ⟨q₃, l, a, r⟩).left, (Nno.step ⟨q₃, l, a, r⟩).head,
        (Nno.step ⟨q₃, l, a, r⟩).right⟩ := by
  have hnh : ¬Nno.halted ⟨q₃, l, a, r⟩ := by
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  have hnh' : ¬(M.branchLoop Nok Nno loopTo).halted ⟨Sum.inr (Sum.inr q₃), l, a, r⟩ := by
    rintro (h | h)
    · exact Sum.inr_ne_inl (Sum.inr.inj h)
    · exact hrej (Sum.inr.inj (Sum.inr.inj h))
  rw [TM.step, if_neg hnh']
  rcases hδ : Nno.δ q₃ a with ⟨q', g', d'⟩
  cases d' <;> cases l <;> cases r <;>
    simp [TM.move, TM.branchLoop, hacc, hrej, hδ, hbl, TM.step, hnh]

/-- 循环分支的「不命中」段与 `branch` 完全一致（`Nno` 没停的时候）。 -/
theorem branchLoop_run_no (loopTo : Q₁) (hbl : M.blank = Nno.blank) (l : List Γ) (a : Γ)
    (r : List Γ) :
    ∀ (s : ℕ),
      (∀ i < s, (Nno.run i ⟨Nno.start, l, a, r⟩).state ≠ Nno.accept ∧
        (Nno.run i ⟨Nno.start, l, a, r⟩).state ≠ Nno.reject) →
      (M.branchLoop Nok Nno loopTo).run s ⟨Sum.inr (Sum.inr Nno.start), l, a, r⟩
        = ⟨Sum.inr (Sum.inr (Nno.run s ⟨Nno.start, l, a, r⟩).state),
            (Nno.run s ⟨Nno.start, l, a, r⟩).left, (Nno.run s ⟨Nno.start, l, a, r⟩).head,
            (Nno.run s ⟨Nno.start, l, a, r⟩).right⟩
  | 0, _ => rfl
  | s + 1, h => by
    have hprev := branchLoop_run_no loopTo hbl l a r s (fun i hi => h i (by omega))
    have hs := h s (by omega)
    rw [TM.run_succ (M := M.branchLoop Nok Nno loopTo) s, hprev,
      branchLoop_step_inr_no M Nok Nno loopTo hs.1 hs.2 hbl]
    simp only [TM.run_succ Nno s]

end TM

end PvsNP

#print axioms PvsNP.TM.branch_run_inl
#print axioms PvsNP.TM.branch_run_ok_from
#print axioms PvsNP.TM.branch_run_no_from
#print axioms PvsNP.TM.branch_run_ok_from'
#print axioms PvsNP.TM.branch_run_no_from'
#print axioms PvsNP.TM.branchLoop_step_loop
#print axioms PvsNP.TM.branchLoop_run_no
