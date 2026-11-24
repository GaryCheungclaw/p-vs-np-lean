import PvsNP.SpaceSim
import PvsNP.Seq

/-!
# 状态集重命名：`Fin k` ↔ 任意有限状态集

`TM.seq` 造出来的复合机器状态集是 `Q₁ ⊕ Q₂`，但 `SpaceDecider` 要求 `TM (Fin k) (Fin m)`。
本文件把「换一套状态名字，行为完全不变」证干净：用状态集的等价 `e : Q ≃ Q'` 重新贴标签，
`run` / `runInSpace` / `acceptsInSpace` / `Cfg.space` 全部原样不变。

这样 `Fin k₁ ⊕ Fin k₂ → Fin (k₁+k₂)`（`Equiv.sumEquivFin`）就能把 `seq` 的结果装回
`SpaceDecider` 的形状里。

判据：`lake env lean PvsNP/Reindex.lean` 零报错、无 sorryAx。
-/

namespace PvsNP

variable {Q Q' Γ : Type}

/-- 配置随状态等价换名字（带子原样不动）。 -/
def Cfg.reindex (e : Q ≃ Q') (c : Cfg Q Γ) : Cfg Q' Γ :=
  ⟨e c.state, c.left, c.head, c.right⟩

@[simp]
theorem Cfg.reindex_state (e : Q ≃ Q') (c : Cfg Q Γ) :
    (c.reindex e).state = e c.state := rfl

theorem Cfg.reindex_space (e : Q ≃ Q') (c : Cfg Q Γ) : (c.reindex e).space = c.space := rfl

theorem Cfg.reindex_reindex (e : Q ≃ Q') (e' : Q' ≃ Q'') (c : Cfg Q Γ) :
    (c.reindex e).reindex e' = c.reindex (e.trans e') := rfl

/-- 换名字后的机器：δ 先换回来、跑原来的 δ、再换过去。 -/
def TM.reindex [DecidableEq Q] [DecidableEq Q'] (e : Q ≃ Q') (M : TM Q Γ) : TM Q' Γ where
  start := e M.start
  accept := e M.accept
  reject := e M.reject
  blank := M.blank
  inp := M.inp
  δ := fun q' g =>
    let t := M.δ (e.symm q') g
    (e t.1, t.2.1, t.2.2)

namespace TM

variable [DecidableEq Q] [DecidableEq Q'] (e : Q ≃ Q') (M : TM Q Γ)

theorem reindex_halted_iff (c : Cfg Q Γ) :
    (M.reindex e).halted (c.reindex e) ↔ M.halted c := by
  show (e c.state = e M.accept ∨ e c.state = e M.reject) ↔
    (c.state = M.accept ∨ c.state = M.reject)
  constructor
  · rintro (h | h)
    · exact Or.inl (e.injective h)
    · exact Or.inr (e.injective h)
  · rintro (h | h)
    · exact Or.inl (congrArg e h)
    · exact Or.inr (congrArg e h)

/-- 单步交换图。 -/
theorem reindex_step (c : Cfg Q Γ) :
    (M.reindex e).step (c.reindex e) = (M.step c).reindex e := by
  by_cases hh : M.halted c
  · have hh' : (M.reindex e).halted (c.reindex e) := (reindex_halted_iff e M c).2 hh
    rw [TM.step, if_pos hh', TM.step, if_pos hh]
  · have hh' : ¬(M.reindex e).halted (c.reindex e) :=
      fun h => hh ((reindex_halted_iff e M c).1 h)
    rcases hδ : M.δ c.state c.head with ⟨q, g, d⟩
    rw [TM.step, if_neg hh', TM.step, if_neg hh]
    simp only [TM.reindex, Cfg.reindex, Equiv.symm_apply_apply, hδ]
    cases d <;> cases hL : c.left <;> cases hR : c.right <;> rfl

theorem reindex_run (n : ℕ) (c : Cfg Q Γ) :
    (M.reindex e).run n (c.reindex e) = (M.run n c).reindex e := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [TM.run_succ (M := M.reindex e), ih, reindex_step e M, ← TM.run_succ (M := M)]

theorem reindex_init (x : List Bool) : (M.reindex e).init x = (M.init x).reindex e := by
  cases x <;> rfl

/-- 空间受限的运行也完全同步。 -/
theorem reindex_runInSpace (S n : ℕ) (c : Cfg Q Γ) :
    (M.reindex e).runInSpace S n (c.reindex e) =
      (M.runInSpace S n c).map (fun c' => c'.reindex e) := by
  induction n generalizing c with
  | zero =>
    rw [runInSpace_zero, runInSpace_zero]
    by_cases h : c.space ≤ S
    · have h' : (c.reindex e).space ≤ S := by simpa [Cfg.reindex_space] using h
      simp [h, h']
    · have h' : ¬(c.reindex e).space ≤ S := by simpa [Cfg.reindex_space] using h
      simp [h, h']
  | succ n ih =>
    rw [runInSpace_succ, runInSpace_succ]
    by_cases h : c.space ≤ S
    · have h' : (c.reindex e).space ≤ S := by simpa [Cfg.reindex_space] using h
      rw [if_pos h, if_pos h']
      by_cases hh : M.halted c
      · have hh' : (M.reindex e).halted (c.reindex e) := (reindex_halted_iff e M c).2 hh
        rw [if_pos hh, if_pos hh']
        simp
      · have hh' : ¬(M.reindex e).halted (c.reindex e) :=
          fun h' => hh ((reindex_halted_iff e M c).1 h')
        rw [if_neg hh, if_neg hh', reindex_step e M, ih (M.step c)]
    · have h' : ¬(c.reindex e).space ≤ S := by simpa [Cfg.reindex_space] using h
      rw [if_neg h, if_neg h']
      rfl

/-- 判定器层面：换名字不影响判定结果。 -/
theorem acceptsInSpaceBound_reindex (x : List Bool) (S t : ℕ) :
    (M.reindex e).acceptsInSpaceBound x S t = M.acceptsInSpaceBound x S t := by
  unfold TM.acceptsInSpaceBound
  rw [reindex_init e M x, reindex_runInSpace e M S t (M.init x)]
  cases hrun : M.runInSpace S t (M.init x) with
  | none => rfl
  | some c =>
    simp only [Option.map_some]
    show decide (e c.state = e M.accept) = decide (c.state = M.accept)
    exact decide_eq_decide.2 (e.injective.eq_iff)

/-- **给最终组装用的形式**：状态集随便是什么，最后用等价贴上 `Fin K` 的标签，
判定结果与「原状态集上的判定」完全一致，步数上限还是 `configCount K m S`。 -/
theorem acceptsInSpace_reindex [Fintype Q] {K m : ℕ} (e : Q ≃ Fin K)
    (M : TM Q (Fin m)) (x : List Bool) (S : ℕ) :
    acceptsInSpace (M.reindex e) x S = M.acceptsInSpaceBound x S (configCount K m S) := by
  unfold acceptsInSpace
  exact acceptsInSpaceBound_reindex e M x S (configCount K m S)

end TM
end PvsNP

#print axioms PvsNP.TM.reindex_run
#print axioms PvsNP.TM.reindex_runInSpace
#print axioms PvsNP.TM.acceptsInSpaceBound_reindex
#print axioms PvsNP.TM.acceptsInSpace_reindex
