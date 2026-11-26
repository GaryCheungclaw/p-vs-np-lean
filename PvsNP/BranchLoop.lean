import PvsNP.Branch
import PvsNP.SkipFin

/-!
# `TM.branchLoop` 的 `run` 引理（把 `Branch.lean` 的 `branch` 那套搬到循环版）

`TM.branchLoop M Nok Nno loopTo` = `branch`，但 `Nno` 一进接受态就**跳回 `M` 的 `loopTo`**
（「不等 → 推进到下一项 → 回到项首」那一步）。`Branch.lean` 只给了 `branchLoop_step_loop`
和 `branchLoop_run_no`；本文件补齐 `branch` 那套引理的循环版：

* `branchLoop_step_inl` / `_accept` / `_reject` / `_inr_ok`（单步，与 `branch` 完全同）
* `branchLoop_run_inl`（`M` 段同步）、`branchLoop_run_ok`（`Nok` 段）
* `branchLoop_run_ok_from'`（命中：`M` 接受 → `Nok` 跑 `s` 步）
* `branchLoop_run_no_from'`（不等：`M` 拒绝 → `Nno` 跑到**它自己的接受态**为止）
* `branchLoop_close_miss`（不等 + 跳回：`M` 拒绝 → `Nno` 跑 `s` 步接受 → 1 步跳回 `loopTo`）
* `branchLoop_safe_close_miss`（同上，但全程不停机 —— `advance_loop` 的副条件）

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace TM

variable {Q₁ Q₂ Q₃ Γ : Type}
variable [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq Q₃]
variable (M : TM Q₁ Γ) (Nok : TM Q₂ Γ) (Nno : TM Q₃ Γ) (loopTo : Q₁)

/-! ## 1. 单步 -/

theorem bl_not_halted_inl (q₁ : Q₁) (l : List Γ) (a : Γ) (r : List Γ) :
    ¬(M.branchLoop Nok Nno loopTo).halted ⟨Sum.inl q₁, l, a, r⟩ := by
  rintro (h | h) <;> exact Sum.inl_ne_inr h

theorem bl_delta_inl {q₁ : Q₁} (hacc : q₁ ≠ M.accept) (hrej : q₁ ≠ M.reject) (a : Γ) :
    (M.branchLoop Nok Nno loopTo).δ (Sum.inl q₁) a =
      (Sum.inl (M.δ q₁ a).1, (M.δ q₁ a).2.1, (M.δ q₁ a).2.2) := by
  simp only [TM.branchLoop]
  rw [if_neg hacc, if_neg hrej]

theorem bl_delta_accept (a : Γ) :
    (M.branchLoop Nok Nno loopTo).δ (Sum.inl M.accept) a =
      (Sum.inr (Sum.inl Nok.start), a, Dir.stay) := by
  simp [TM.branchLoop]

theorem bl_delta_reject (hne : M.accept ≠ M.reject) (a : Γ) :
    (M.branchLoop Nok Nno loopTo).δ (Sum.inl M.reject) a =
      (Sum.inr (Sum.inr Nno.start), a, Dir.stay) := by
  simp [TM.branchLoop, hne.symm]

theorem bl_delta_inr_ok {q₂ : Q₂} (hacc : q₂ ≠ Nok.accept) (hrej : q₂ ≠ Nok.reject) (a : Γ) :
    (M.branchLoop Nok Nno loopTo).δ (Sum.inr (Sum.inl q₂)) a =
      (Sum.inr (Sum.inl (Nok.δ q₂ a).1), (Nok.δ q₂ a).2.1, (Nok.δ q₂ a).2.2) := by
  rcases h : Nok.δ q₂ a with ⟨q', g', d'⟩
  simp [TM.branchLoop, hacc, hrej, h]

theorem bl_step_inl {q₁ : Q₁} (hacc : q₁ ≠ M.accept) (hrej : q₁ ≠ M.reject)
    (l : List Γ) (a : Γ) (r : List Γ) :
    (M.branchLoop Nok Nno loopTo).step ⟨Sum.inl q₁, l, a, r⟩ =
      ⟨Sum.inl (M.step ⟨q₁, l, a, r⟩).state, (M.step ⟨q₁, l, a, r⟩).left,
        (M.step ⟨q₁, l, a, r⟩).head, (M.step ⟨q₁, l, a, r⟩).right⟩ := by
  have hnh : ¬M.halted ⟨q₁, l, a, r⟩ := by
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  rw [TM.step, if_neg (bl_not_halted_inl M Nok Nno loopTo q₁ l a r), TM.step, if_neg hnh]
  rcases hδ : M.δ q₁ a with ⟨q', g', d'⟩
  cases d' <;> cases l <;> cases r <;> simp [TM.move, TM.branchLoop, hacc, hrej, hδ]

theorem bl_step_accept (l : List Γ) (a : Γ) (r : List Γ) :
    (M.branchLoop Nok Nno loopTo).step ⟨Sum.inl M.accept, l, a, r⟩ =
      ⟨Sum.inr (Sum.inl Nok.start), l, a, r⟩ := by
  rw [TM.step, if_neg (bl_not_halted_inl M Nok Nno loopTo M.accept l a r),
    bl_delta_accept M Nok Nno loopTo a]
  simp [TM.move]

theorem bl_step_reject (hne : M.accept ≠ M.reject) (l : List Γ) (a : Γ) (r : List Γ) :
    (M.branchLoop Nok Nno loopTo).step ⟨Sum.inl M.reject, l, a, r⟩ =
      ⟨Sum.inr (Sum.inr Nno.start), l, a, r⟩ := by
  rw [TM.step, if_neg (bl_not_halted_inl M Nok Nno loopTo M.reject l a r),
    bl_delta_reject M Nok Nno loopTo hne a]
  simp [TM.move]

theorem bl_step_inr_ok {q₂ : Q₂} (hacc : q₂ ≠ Nok.accept) (hrej : q₂ ≠ Nok.reject)
    (hbl : M.blank = Nok.blank) (l : List Γ) (a : Γ) (r : List Γ) :
    (M.branchLoop Nok Nno loopTo).step ⟨Sum.inr (Sum.inl q₂), l, a, r⟩ =
      ⟨Sum.inr (Sum.inl (Nok.step ⟨q₂, l, a, r⟩).state),
        (Nok.step ⟨q₂, l, a, r⟩).left, (Nok.step ⟨q₂, l, a, r⟩).head,
        (Nok.step ⟨q₂, l, a, r⟩).right⟩ := by
  have hnh : ¬Nok.halted ⟨q₂, l, a, r⟩ := by
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  have hnh' : ¬(M.branchLoop Nok Nno loopTo).halted ⟨Sum.inr (Sum.inl q₂), l, a, r⟩ := by
    rintro (h | h)
    · exact hacc (Sum.inl.inj (Sum.inr.inj h))
    · exact Sum.inl_ne_inr (Sum.inr.inj h)
  rw [TM.step, if_neg hnh', TM.step, if_neg hnh]
  rcases hδ : Nok.δ q₂ a with ⟨q', g', d'⟩
  cases d' <;> cases l <;> cases r <;> simp [TM.move, TM.branchLoop, hacc, hrej, hδ, hbl]

/-! ## 2. `run` -/

theorem bl_run_inl (c : Cfg Q₁ Γ) :
    ∀ (t : ℕ),
      (∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject) →
      (M.branchLoop Nok Nno loopTo).run t ⟨Sum.inl c.state, c.left, c.head, c.right⟩
        = ⟨Sum.inl (M.run t c).state, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩
  | 0, _ => rfl
  | t + 1, h => by
    have hprev : (M.branchLoop Nok Nno loopTo).run t
        ⟨Sum.inl c.state, c.left, c.head, c.right⟩
        = ⟨Sum.inl (M.run t c).state, (M.run t c).left, (M.run t c).head,
            (M.run t c).right⟩ :=
      bl_run_inl c t (fun i hi => h i (by omega))
    have ht := h t (by omega)
    rw [TM.run_succ (M := M.branchLoop Nok Nno loopTo) t, hprev,
      bl_step_inl M Nok Nno loopTo ht.1 ht.2]
    rw [TM.run_succ M t]

theorem bl_run_ok (hbl : M.blank = Nok.blank) (l : List Γ) (a : Γ) (r : List Γ) :
    ∀ (s : ℕ),
      (∀ i < s, (Nok.run i ⟨Nok.start, l, a, r⟩).state ≠ Nok.accept ∧
        (Nok.run i ⟨Nok.start, l, a, r⟩).state ≠ Nok.reject) →
      (M.branchLoop Nok Nno loopTo).run s ⟨Sum.inr (Sum.inl Nok.start), l, a, r⟩
        = ⟨Sum.inr (Sum.inl (Nok.run s ⟨Nok.start, l, a, r⟩).state),
            (Nok.run s ⟨Nok.start, l, a, r⟩).left, (Nok.run s ⟨Nok.start, l, a, r⟩).head,
            (Nok.run s ⟨Nok.start, l, a, r⟩).right⟩
  | 0, _ => rfl
  | s + 1, h => by
    have hprev := bl_run_ok hbl l a r s (fun i hi => h i (by omega))
    have hs := h s (by omega)
    rw [TM.run_succ (M := M.branchLoop Nok Nno loopTo) s, hprev,
      bl_step_inr_ok M Nok Nno loopTo hs.1 hs.2 hbl]
    simp only [TM.run_succ Nok s]

/-- **命中路径**：`M` 跑 `t` 步接受（落点 `c'`），`Nok` 再跑 `s` 步。 -/
theorem bl_run_ok_from' (hbl : M.blank = Nok.blank) (c c' : Cfg Q₁ Γ) {t : ℕ}
    (hrun : M.run t c = c')
    (hM : ∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject)
    (hacc : c'.state = M.accept) (s : ℕ)
    (hN : ∀ i < s,
      (Nok.run i ⟨Nok.start, c'.left, c'.head, c'.right⟩).state ≠ Nok.accept
      ∧ (Nok.run i ⟨Nok.start, c'.left, c'.head, c'.right⟩).state ≠ Nok.reject) :
    (M.branchLoop Nok Nno loopTo).run (t + 1 + s) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr (Sum.inl (Nok.run s ⟨Nok.start, c'.left, c'.head, c'.right⟩).state),
          (Nok.run s ⟨Nok.start, c'.left, c'.head, c'.right⟩).left,
          (Nok.run s ⟨Nok.start, c'.left, c'.head, c'.right⟩).head,
          (Nok.run s ⟨Nok.start, c'.left, c'.head, c'.right⟩).right⟩ := by
  have h1 : (M.branchLoop Nok Nno loopTo).run (t + 1)
      ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr (Sum.inl Nok.start), c'.left, c'.head, c'.right⟩ := by
    rw [TM.run_succ (M := M.branchLoop Nok Nno loopTo) t,
      bl_run_inl M Nok Nno loopTo c t hM, hrun, hacc, bl_step_accept]
  rw [show t + 1 + s = (t + 1) + s by omega, TM.run_add, h1]
  exact bl_run_ok M Nok Nno loopTo hbl _ _ _ s hN

/-- **不等路径走到 `Nno` 自己的接受态**（`branchLoop` 版 `branch_run_no_from'`）。 -/
theorem bl_run_no_from' (hne : M.accept ≠ M.reject) (hbl : M.blank = Nno.blank)
    (c c' : Cfg Q₁ Γ) {t : ℕ}
    (hrun : M.run t c = c')
    (hM : ∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject)
    (hrej : c'.state = M.reject) (s : ℕ)
    (hN : ∀ i < s,
      (Nno.run i ⟨Nno.start, c'.left, c'.head, c'.right⟩).state ≠ Nno.accept
      ∧ (Nno.run i ⟨Nno.start, c'.left, c'.head, c'.right⟩).state ≠ Nno.reject) :
    (M.branchLoop Nok Nno loopTo).run (t + 1 + s) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr (Sum.inr (Nno.run s ⟨Nno.start, c'.left, c'.head, c'.right⟩).state),
          (Nno.run s ⟨Nno.start, c'.left, c'.head, c'.right⟩).left,
          (Nno.run s ⟨Nno.start, c'.left, c'.head, c'.right⟩).head,
          (Nno.run s ⟨Nno.start, c'.left, c'.head, c'.right⟩).right⟩ := by
  have h1 : (M.branchLoop Nok Nno loopTo).run (t + 1)
      ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr (Sum.inr Nno.start), c'.left, c'.head, c'.right⟩ := by
    rw [TM.run_succ (M := M.branchLoop Nok Nno loopTo) t,
      bl_run_inl M Nok Nno loopTo c t hM, hrun, hrej,
      bl_step_reject M Nok Nno loopTo hne]
  rw [show t + 1 + s = (t + 1) + s by omega, TM.run_add, h1]
  exact branchLoop_run_no M Nok Nno loopTo hbl _ _ _ s hN

/-- **不等 + 跳回项首**：`M` 拒绝（`t` 步）→ `Nno` 跑 `s` 步到接受态 → 1 步跳回 `loopTo`。
总步数 `t + 1 + s + 1`；出口状态**就是** `Sum.inl loopTo`（入口同形）。 -/
theorem bl_run_miss (hne : M.accept ≠ M.reject) (hbl : M.blank = Nno.blank)
    (hneN : Nno.accept ≠ Nno.reject)
    (c c' : Cfg Q₁ Γ) {t : ℕ}
    (hrun : M.run t c = c')
    (hM : ∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject)
    (hrej : c'.state = M.reject) (s : ℕ) (c'' : Cfg Q₃ Γ)
    (hrunN : Nno.run s ⟨Nno.start, c'.left, c'.head, c'.right⟩ = c'')
    (hN : ∀ i < s, (Nno.run i ⟨Nno.start, c'.left, c'.head, c'.right⟩).state ≠ Nno.accept
      ∧ (Nno.run i ⟨Nno.start, c'.left, c'.head, c'.right⟩).state ≠ Nno.reject)
    (hacc : c''.state = Nno.accept) :
    (M.branchLoop Nok Nno loopTo).run (t + 1 + s + 1)
        ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inl loopTo, c''.left, c''.head, c''.right⟩ := by
  have hmid := bl_run_no_from' M Nok Nno loopTo hne hbl c c' hrun hM hrej s hN
  rw [show t + 1 + s + 1 = (t + 1 + s) + 1 by omega, TM.run_add, hmid, hrunN, hacc]
  exact branchLoop_step_loop M Nok Nno hneN loopTo _ _ _

/-- 不等路径的前缀安全：`M` 拒绝（`t` 步）→ `Nno` 跑 `s` 步；`M` 段 / `Nno` 段都不停机。 -/
theorem bl_safe_miss (hne : M.accept ≠ M.reject) (hbl : M.blank = Nno.blank)
    (hneN : Nno.accept ≠ Nno.reject)
    (c c' : Cfg Q₁ Γ) {t : ℕ}
    (hrun : M.run t c = c')
    (hM : ∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject)
    (hrej : c'.state = M.reject) (s : ℕ) (c'' : Cfg Q₃ Γ)
    (hrunN : Nno.run s ⟨Nno.start, c'.left, c'.head, c'.right⟩ = c'')
    (hN : ∀ i < s, (Nno.run i ⟨Nno.start, c'.left, c'.head, c'.right⟩).state ≠ Nno.accept
      ∧ (Nno.run i ⟨Nno.start, c'.left, c'.head, c'.right⟩).state ≠ Nno.reject)
    (hacc : c''.state = Nno.accept) :
    ∀ i < t + 1 + s + 1,
      ((M.branchLoop Nok Nno loopTo).run i
        ⟨Sum.inl c.state, c.left, c.head, c.right⟩).state
          ≠ (M.branchLoop Nok Nno loopTo).accept
      ∧ ((M.branchLoop Nok Nno loopTo).run i
        ⟨Sum.inl c.state, c.left, c.head, c.right⟩).state
          ≠ (M.branchLoop Nok Nno loopTo).reject := by
  intro i hi
  rcases Nat.lt_or_ge i (t + 1) with h1 | h1
  · -- M 段（含一步交接）
    rcases Nat.lt_or_ge i t with h2 | h2
    · have hr := bl_run_inl M Nok Nno loopTo c i (fun j hj => hM j (by omega))
      rw [hr]
      exact ⟨fun h => Sum.inl_ne_inr h, fun h => Sum.inl_ne_inr h⟩
    · have hie : i = t := by omega
      have hstep : (M.branchLoop Nok Nno loopTo).run t
          ⟨Sum.inl c.state, c.left, c.head, c.right⟩
          = ⟨Sum.inl M.reject, c'.left, c'.head, c'.right⟩ := by
        rw [bl_run_inl M Nok Nno loopTo c t hM, hrun, hrej]
      rw [hie, hstep]
      exact ⟨fun h => Sum.inl_ne_inr h, fun h => Sum.inl_ne_inr h⟩
  · rcases Nat.lt_or_ge i (t + 1 + s) with h2 | h2
    · obtain ⟨j, hj⟩ : ∃ j, i = (t + 1) + j := ⟨i - (t + 1), by omega⟩
      subst hj
      have hmid : (M.branchLoop Nok Nno loopTo).run (t + 1)
          ⟨Sum.inl c.state, c.left, c.head, c.right⟩
          = ⟨Sum.inr (Sum.inr Nno.start), c'.left, c'.head, c'.right⟩ := by
        rw [TM.run_succ (M := M.branchLoop Nok Nno loopTo) t,
          bl_run_inl M Nok Nno loopTo c t hM, hrun, hrej,
          bl_step_reject M Nok Nno loopTo hne]
      rw [TM.run_add, hmid,
        branchLoop_run_no M Nok Nno loopTo hbl c'.left c'.head c'.right j
          (fun k hk => hN k (by omega))]
      have hk := hN j (by omega)
      exact ⟨fun h => Sum.inr_ne_inl (Sum.inr.inj h),
        fun h => hk.2 (Sum.inr.inj (Sum.inr.inj h))⟩
    · have hie : i = t + 1 + s := by omega
      subst hie
      have hmid1 : (M.branchLoop Nok Nno loopTo).run (t + 1)
          ⟨Sum.inl c.state, c.left, c.head, c.right⟩
          = ⟨Sum.inr (Sum.inr Nno.start), c'.left, c'.head, c'.right⟩ := by
        rw [TM.run_succ (M := M.branchLoop Nok Nno loopTo) t,
          bl_run_inl M Nok Nno loopTo c t hM, hrun, hrej,
          bl_step_reject M Nok Nno loopTo hne]
      have hno := branchLoop_run_no M Nok Nno loopTo hbl c'.left c'.head c'.right s hN
      rw [show t + 1 + s = (t + 1) + s by omega, TM.run_add, hmid1, hno, hrunN, hacc]
      exact ⟨fun h => Sum.inr_ne_inl (Sum.inr.inj h),
        fun h => hneN (Sum.inr.inj (Sum.inr.inj h))⟩

end TM
end PvsNP

#print axioms PvsNP.TM.bl_run_inl
#print axioms PvsNP.TM.bl_run_ok_from'
#print axioms PvsNP.TM.bl_run_no_from'
#print axioms PvsNP.TM.bl_run_miss
#print axioms PvsNP.TM.bl_safe_miss
