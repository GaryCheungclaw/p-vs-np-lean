import PvsNP.SpaceMono

/-!
# 两台“哑机”：把 `acceptsInSpace` 的证明套路钉下来

后续真机（`exists_slice_space_decider`）的证明，每一次都要走同一个流程：
把 `runInSpace` 拆成「超空间 → `none`」和「未超 → 看状态」两支。
本文件用两台平凡的机器把这个模板固定住，同时给出 `PSPACE` 的最小成员。

* `rejectAllTM`：起始状态就是 reject，决定空语言
* `acceptAllTM`：起始状态就是 accept，决定全集（预算取 `n^2 + 2`，刚好容下输入）

判据：`lake env lean PvsNP/SpaceBasics.lean` 零报错、无 sorryAx。
-/

namespace PvsNP

/-- 全拒机（`start = reject`，一上来就停机）。 -/
def rejectAllTM : TM (Fin 2) (Fin 2) where
  start := 0
  accept := 1
  reject := 0
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun _ _ => (0, 0, Dir.stay)

/-- 全收机（`start = accept`，一上来就停机）。 -/
def acceptAllTM : TM (Fin 2) (Fin 2) where
  start := 1
  accept := 1
  reject := 0
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun _ _ => (0, 0, Dir.stay)

/-- 核心模板：初始格局已停机、且一开始不在 accept 状态时，`runInSpace` 要么超空间给
`none`，要么原地不动给 `some c`；两种情况下 `acceptsInSpaceBound` 都是 `false`。 -/
theorem acceptsInSpaceBound_false_of_halted {k m : ℕ} (M : TM (Fin k) (Fin m))
    (x : List Bool) (hh : M.halted (M.init x)) (hne : (M.init x).state ≠ M.accept)
    (S t : ℕ) : M.acceptsInSpaceBound x S t = false := by
  have key : ∀ t : ℕ, M.runInSpace S t (M.init x) = none ∨
      M.runInSpace S t (M.init x) = some (M.init x) := by
    intro t
    induction t with
    | zero =>
      by_cases hs : (M.init x).space ≤ S
      · right; simp [TM.runInSpace, hs]
      · left; simp [TM.runInSpace, hs]
    | succ t ih =>
      by_cases hs : (M.init x).space ≤ S
      · right; simp [TM.runInSpace, hs, hh]
      · left; simp [TM.runInSpace, hs]
  unfold TM.acceptsInSpaceBound
  rcases key t with h | h
  · rw [h]
  · rw [h]
    simp [hne]

/-- 对偶模板：初始格局就在 accept、停机、而且装得进预算 → 永远 `true`。 -/
theorem acceptsInSpaceBound_true_of_halted_accept {k m : ℕ} (M : TM (Fin k) (Fin m))
    (x : List Bool) (S : ℕ) (hh : M.halted (M.init x)) (hacc : (M.init x).state = M.accept)
    (hs : (M.init x).space ≤ S) (t : ℕ) : M.acceptsInSpaceBound x S t = true := by
  have key : ∀ t : ℕ, M.runInSpace S t (M.init x) = some (M.init x) := by
    intro t
    induction t with
    | zero => simp [TM.runInSpace, hs]
    | succ t ih => simp [TM.runInSpace, hs, hh]
  unfold TM.acceptsInSpaceBound
  rw [key t]
  simp [hacc]

/-- 全拒机在任何预算下都答 `false`。 -/
theorem rejectsAll (x : List Bool) (S : ℕ) :
    acceptsInSpace rejectAllTM x S = false := by
  unfold acceptsInSpace
  refine acceptsInSpaceBound_false_of_halted rejectAllTM x ?_ ?_ S (configCount 2 2 S)
  · cases x with
    | nil => simp [TM.halted, rejectAllTM, TM.init]
    | cons b bs => simp [TM.halted, rejectAllTM, TM.init]
  · cases x with
    | nil => simp [rejectAllTM, TM.init]
    | cons b bs => simp [rejectAllTM, TM.init]

/-- 初始格局的空间不超过 `|x| + 1`。 -/
theorem init_space_le {Q Γ : Type} (M : TM Q Γ) (x : List Bool) :
    (M.init x).space ≤ x.length + 1 := by
  cases x with
  | nil => simp [TM.init, Cfg.space]
  | cons b bs => simp [TM.init, Cfg.space, List.length_map]; omega

/-- 全收机在预算 `n^2 + 2` 下答 `true`。 -/
theorem acceptsAll (x : List Bool) :
    acceptsInSpace acceptAllTM x (x.length ^ 2 + 2) = true := by
  unfold acceptsInSpace
  have hsq : x.length ≤ x.length ^ 2 := by
    cases x.length with
    | zero => simp
    | succ k =>
      have h : (k + 1) * 1 ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_left _ (by omega)
      simp [pow_two]
  refine acceptsInSpaceBound_true_of_halted_accept acceptAllTM x _ ?_ ?_ ?_ (configCount 2 2 _)
  · cases x with
    | nil => simp [TM.halted, acceptAllTM, TM.init]
    | cons b bs => simp [TM.halted, acceptAllTM, TM.init]
  · cases x with
    | nil => simp [acceptAllTM, TM.init]
    | cons b bs => simp [acceptAllTM, TM.init]
  · have := init_space_le acceptAllTM x
    omega

/-- 空语言属于 PSPACE（常数预算就够）。 -/
theorem empty_mem_PSPACE : (∅ : Language) ∈ PSPACE := by
  refine ⟨⟨2, 2, rejectAllTM, 0⟩, ?_⟩
  intro x
  simp [rejectsAll]

/-- 全集属于 PSPACE。 -/
theorem univ_mem_PSPACE : (Set.univ : Language) ∈ PSPACE := by
  refine ⟨⟨2, 2, acceptAllTM, 2⟩, ?_⟩
  intro x
  simp only [Set.mem_univ, true_iff]
  exact acceptsAll x

end PvsNP

#print axioms PvsNP.acceptsInSpaceBound_false_of_halted
#print axioms PvsNP.acceptsInSpaceBound_true_of_halted_accept
#print axioms PvsNP.rejectsAll
#print axioms PvsNP.acceptsAll
#print axioms PvsNP.empty_mem_PSPACE
#print axioms PvsNP.univ_mem_PSPACE
