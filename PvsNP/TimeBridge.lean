import PvsNP.Pigeonhole
import PvsNP.SpaceSim

/-!
# 时间桥（鸽笼 → 停机时间 ≤ configCount）

链条：

1. `exists_repeat_of_space`：空间压在 `S` 内、跑超过 `configCount` 步 ⇒ 轨迹必重复
2. `run_shift_eq` / `run_periodic_of_repeat`：一旦 `run i = run (i+p)`，轨迹从 `i` 起以 `p` 为周期
3. `halts_within_budget`：若某步停机，则 `configCount` 步之内停在同一个格局
4. `acceptsInSpaceBound_true_of_halts`：接上 `acceptsInSpaceBound`（它取 `tmax = configCount`）

判据：零报错、无 sorryAx。
-/

namespace PvsNP

open Polynomial

variable {Q Γ : Type} [DecidableEq Q]

/-- **鸽笼**：空间压在 `S` 内、步数超过 `configCount` ⇒ 轨迹出现重复格局。 -/
theorem exists_repeat_of_space {k m S : ℕ} (M : TM (Fin k) (Fin m)) (c0 : Cfg (Fin k) (Fin m))
    (hspace : ∀ i, i ≤ configCount k m S → (M.run i c0).space ≤ S) :
    ∃ i j, i < j ∧ j ≤ configCount k m S ∧ M.run i c0 = M.run j c0 := by
  let f : Fin (configCount k m S + 1) → {c : Cfg (Fin k) (Fin m) // c.space ≤ S} :=
    fun i => ⟨M.run i.val c0, hspace i.val (by omega)⟩
  have hlt : Fintype.card {c : Cfg (Fin k) (Fin m) // c.space ≤ S} <
      Fintype.card (Fin (configCount k m S + 1)) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le card_cfg_le
  obtain ⟨a, b, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
  have hval : M.run a.val c0 = M.run b.val c0 := congrArg Subtype.val heq
  rcases Nat.lt_or_gt_of_ne hne' with h | h
  · exact ⟨a.val, b.val, h, by have := b.isLt; omega, hval⟩
  · exact ⟨b.val, a.val, h, by have := a.isLt; omega, hval.symm⟩

/-- 单步推进：`run (n+1) c = step (run n c)`。 -/
theorem run_succ_step (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    M.run (n + 1) c = M.step (M.run n c) := by
  rw [TM.run_add]
  rfl

/-- 重复格局往后平移：`run i = run (i+p)` ⇒ `run (i+u) = run (i+p+u)`。 -/
theorem run_shift_eq (M : TM Q Γ) {c0 : Cfg Q Γ} {i p : ℕ}
    (h : M.run i c0 = M.run (i + p) c0) :
    ∀ u, M.run (i + u) c0 = M.run (i + p + u) c0 := by
  intro u
  induction u with
  | zero => simpa [Nat.add_assoc] using h
  | succ u ih =>
    rw [Nat.add_succ, Nat.add_succ, run_succ_step, run_succ_step, ih]

/-- **周期化**：`run i = run (i+p)`（`p > 0`）⇒ `run (i+t)` 只取决于 `t mod p`。 -/
theorem run_periodic_of_repeat (M : TM Q Γ) {c0 : Cfg Q Γ} {i p : ℕ} (hp : 0 < p)
    (h : M.run i c0 = M.run (i + p) c0) :
    ∀ t, M.run (i + t) c0 = M.run (i + (t % p)) c0 := by
  have hshift := run_shift_eq M h
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < p
    · rw [Nat.mod_eq_of_lt ht]
    · obtain ⟨u, hu⟩ : ∃ u, t = u + p := ⟨t - p, by omega⟩
      subst hu
      rw [Nat.add_mod_right]
      have he : i + (u + p) = i + p + u := by omega
      rw [he, ← hshift u]
      exact ih u (by omega)

/-- **时间桥**：若某步停机，则 `configCount` 步内停在同一个格局。 -/
theorem halts_within_budget (M : TM Q Γ) {c0 : Cfg Q Γ} {i p N : ℕ} (hp : 0 < p)
    (hjN : i + p ≤ N) (hrep : M.run i c0 = M.run (i + p) c0) {t : ℕ}
    (h : M.halted (M.run t c0)) :
    ∃ t', t' ≤ N ∧ M.halted (M.run t' c0) ∧ M.run t' c0 = M.run t c0 := by
  by_cases hti : t < i + p
  · exact ⟨t, by omega, h, rfl⟩
  · have hit : i ≤ t := by omega
    obtain ⟨u, rfl⟩ : ∃ u, t = i + u := ⟨t - i, by omega⟩
    have hper := run_periodic_of_repeat M hp hrep u
    refine ⟨i + (u % p), ?_, ?_, hper.symm⟩
    · have : u % p < p := Nat.mod_lt _ hp
      omega
    · rw [← hper]; exact h

/-- **接上 `acceptsInSpaceBound`**：空间压在 `S` 内、且某步接受 ⇒ 预算内就接受。 -/
theorem acceptsInSpaceBound_true_of_halts {k m S : ℕ} (M : TM (Fin k) (Fin m))
    (x : List Bool) {t : ℕ}
    (hspace : ∀ i, i ≤ configCount k m S → (M.run i (M.init x)).space ≤ S)
    (hacc : (M.run t (M.init x)).state = M.accept) :
    M.acceptsInSpaceBound x S (configCount k m S) = true := by
  obtain ⟨i, j, hij, hj, hrep⟩ := exists_repeat_of_space M (M.init x) hspace
  have hone : i + (j - i) = j := Nat.add_sub_cancel' (le_of_lt hij)
  have hp : 0 < j - i := by omega
  have hrep' : M.run i (M.init x) = M.run (i + (j - i)) (M.init x) := by rw [hone]; exact hrep
  obtain ⟨t', ht', hhalt, heq⟩ :=
    halts_within_budget M hp (by omega : i + (j - i) ≤ configCount k m S) hrep'
      (t := t) (h := Or.inl hacc)
  have hrun : M.runInSpace S (configCount k m S) (M.init x) =
      some (M.run (configCount k m S) (M.init x)) :=
    TM.runInSpace_eq_run M S _ _ hspace
  have hst : M.run (configCount k m S) (M.init x) = M.run t' (M.init x) :=
    TM.run_stable M hhalt ht'
  simp only [TM.acceptsInSpaceBound, hrun, hst, heq]
  exact decide_eq_true hacc

end PvsNP

#print axioms PvsNP.exists_repeat_of_space
#print axioms PvsNP.run_periodic_of_repeat
#print axioms PvsNP.halts_within_budget
#print axioms PvsNP.acceptsInSpaceBound_true_of_halts
