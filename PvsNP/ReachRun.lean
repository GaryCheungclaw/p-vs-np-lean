import PvsNP.RenameCycle

/-!
# 桥（brick 7b）：可达链 → 最小步数的 `run`

前面所有砖（`DupCycle*`、`LogCycled`、`PowCycle`、`RenameCycle`）证的都是
**可达链** `Reaches (c) (c')`，而 `TM.seq` 的搬运引理（`seq_run_append_cfg`）需要的是
**具体步数** `k`，外加「这 `k` 步里没停机」。

这一层就是那条桥：

* `run_eq_iterate`：`run k c = step^[k] c`
* `exists_run_of_reaches`：可达链 → 「最小」步数 `k`，跑到终点，且 `k` 之前每一步都没停机

关键观察：`step` 在停机格局上是恒等，所以一旦某步停在接受/拒绝态，
后面全等于它。于是「跑到终点」的步数取最小，就自动保证之前没停机。

有了这条桥，把 `K` 段可达链抬到 `seq` 上就是机械的：
`seq_run_append_cfg` 三段条件（`h1`、`hacc`、`h2`）正好由它供货。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

namespace TM

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

/-- `run` 就是 `step` 的迭代。 -/
theorem run_eq_iterate (M : TM Q Γ) (k : ℕ) (c : Cfg Q Γ) : M.run k c = M.step^[k] c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    show M.run k (M.step c) = M.step^[k + 1] c
    rw [ih (M.step c), Function.iterate_succ_apply]

/-- 可达链 → 最小步数跑到终点，且此前每一步都没停机。 -/
theorem exists_run_of_reaches (M : TM Q Γ) {c c' : Cfg Q Γ}
    (h : Relation.ReflTransGen (fun x y => M.step x = y) c c') :
    ∃ k, M.run k c = c' ∧ ∀ j, j < k → ¬ M.halted (M.run j c) := by
  have hex : ∃ k, M.run k c = c' := by
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, by rw [run_eq_iterate, Function.iterate_succ_apply',
        ← run_eq_iterate, hk, hstep]⟩
  obtain ⟨k0, hk0⟩ := hex
  have hH : ∃ k, M.run k c = c' := ⟨k0, hk0⟩
  refine ⟨Nat.find hH, Nat.find_spec hH, ?_⟩
  intro j hj hhalt
  have hfix : M.step (M.run j c) = M.run j c := M.step_of_halted hhalt
  have hkj : M.run (Nat.find hH) c = M.run j c := by
    have h1 : M.run (j + (Nat.find hH - j)) c = M.run (Nat.find hH - j) (M.run j c) :=
      M.run_add j (Nat.find hH - j) c
    rw [Nat.add_sub_of_le (le_of_lt hj)] at h1
    rw [M.run_of_halted hhalt] at h1
    exact h1
  have hcontra : M.run j c = c' := by
    rw [← hkj]
    exact Nat.find_spec hH
  exact Nat.find_min hH hj hcontra

end TM

end PvsNP
