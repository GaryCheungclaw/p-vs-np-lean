import PvsNP.Reindex

/-!
# 字母表 transport：把机器从一种字母表搬到另一种

`TM.reindex` 只换**状态名**，字母表不动。但 `SpaceDecider` 要 `Γ = Fin m`，
而计数器机器用的是 `Option Bool`。这个文件把「换字母表」补齐：

* `Cfg.mapSym e`：每个格子过一遍 `e`，状态不动
* `TM.mapSym e M`：δ 先把新符号解回旧符号（`Function.invFun e`），跑原 δ，再把写回的符号映射过去
* `mapSym_step`：单步交换图（需要 `e` 单射）
* `mapSym_run` / `mapSym_runInSpace` / `mapSym_acceptsInSpaceBound`：整条轨迹同步，
  **空间一格不差**（`List.map` 不改长度），判定结果完全相同

落地用法：`Option Bool`（3 符号）→ `Fin 3` → `Fin m`（`m ≥ 3`）。

判据：`lake env lean PvsNP/SymMap.lean` 零报错、无 sorryAx。
-/

namespace PvsNP

variable {Q : Type} [DecidableEq Q] {Γ Γ' : Type} [Nonempty Γ] [Nonempty Γ']

/-- 配置换字母表：格子全部过 `e`，状态不动。 -/
def Cfg.mapSym (e : Γ → Γ') (c : Cfg Q Γ) : Cfg Q Γ' where
  state := c.state
  left := c.left.map e
  head := e c.head
  right := c.right.map e

/-- 机器换字母表：δ 先解回旧符号，跑原 δ，再把写回的符号映射过去。 -/
noncomputable def TM.mapSym (e : Γ → Γ') (M : TM Q Γ) : TM Q Γ' where
  start := M.start
  accept := M.accept
  reject := M.reject
  blank := e M.blank
  inp := fun b => e (M.inp b)
  δ := fun q g =>
    let r := M.δ q (Function.invFun e g)
    (r.1, e r.2.1, r.2.2)

/-- 换字母表不改停机与否。 -/
theorem mapSym_halted_iff (e : Γ → Γ') (M : TM Q Γ) (c : Cfg Q Γ) :
    (M.mapSym e).halted (c.mapSym e) ↔ M.halted c := by
  simp only [TM.halted, Cfg.mapSym, TM.mapSym]

/-- 换字母表不涨不缩空间：长度一个不差。 -/
theorem mapSym_space (e : Γ → Γ') (c : Cfg Q Γ) :
    (c.mapSym e).space = c.space := by
  simp [Cfg.mapSym, Cfg.space]

/-- `move` 与字母表映射交换。 -/
theorem mapSym_move (e : Γ → Γ') (M : TM Q Γ) (q : Q) (l : List Γ) (a : Γ)
    (r : List Γ) (d : Dir) :
    TM.move (M.mapSym e) q (l.map e) (e a) (r.map e) d =
      (TM.move M q l a r d).mapSym e := by
  cases d with
  | stay => rfl
  | right => cases r <;> rfl
  | left => cases l <;> rfl

/-- **单步交换图**（`e` 单射）。 -/
theorem mapSym_step (e : Γ → Γ') (he : Function.Injective e) (M : TM Q Γ) (c : Cfg Q Γ) :
    (M.mapSym e).step (c.mapSym e) = (M.step c).mapSym e := by
  have hinv : ∀ g : Γ, Function.invFun e (e g) = g := Function.leftInverse_invFun he
  by_cases hh : M.halted c
  · have hh' : (M.mapSym e).halted (c.mapSym e) := (mapSym_halted_iff e M c).2 hh
    rw [TM.step, if_pos hh', TM.step, if_pos hh]
  · have hh' : ¬(M.mapSym e).halted (c.mapSym e) := fun h => hh ((mapSym_halted_iff e M c).1 h)
    rw [TM.step, if_neg hh', TM.step, if_neg hh]
    simp only [TM.mapSym, Cfg.mapSym, hinv]
    exact mapSym_move e M _ _ _ _ _

/-- 整条轨迹同步。 -/
theorem mapSym_run (e : Γ → Γ') (he : Function.Injective e) (M : TM Q Γ) :
    ∀ (t : ℕ) (c : Cfg Q Γ), (M.mapSym e).run t (c.mapSym e) = (M.run t c).mapSym e
  | 0, c => rfl
  | t + 1, c => by
    rw [TM.run, TM.run, mapSym_step e he, mapSym_run e he M t]

/-- 初始配置也同步。 -/
theorem mapSym_init (e : Γ → Γ') (M : TM Q Γ) (x : List Bool) :
    (M.mapSym e).init x = (M.init x).mapSym e := by
  cases x with
  | nil => rfl
  | cons b bs => simp [TM.init, Cfg.mapSym, TM.mapSym]

/-- 带空间上限的轨迹同步。 -/
theorem mapSym_runInSpace (e : Γ → Γ') (he : Function.Injective e) (M : TM Q Γ) (S : ℕ) :
    ∀ (t : ℕ) (c : Cfg Q Γ),
      (M.mapSym e).runInSpace S t (c.mapSym e) =
        Option.map (fun c' => c'.mapSym e) (M.runInSpace S t c) := by
  intro t
  induction t with
  | zero =>
    intro c
    rw [runInSpace_zero, runInSpace_zero, mapSym_space]
    by_cases hc : c.space ≤ S <;> simp [hc]
  | succ t ih =>
    intro c
    rw [runInSpace_succ, runInSpace_succ, mapSym_space]
    by_cases hc : c.space ≤ S
    · by_cases hh : M.halted c
      · have hh' : (M.mapSym e).halted (c.mapSym e) := (mapSym_halted_iff e M c).2 hh
        simp [hc, hh, hh']
      · have hh' : ¬(M.mapSym e).halted (c.mapSym e) :=
          fun h => hh ((mapSym_halted_iff e M c).1 h)
        rw [if_pos hc, if_neg hh, if_neg hh', mapSym_step e he, if_pos hc]
        exact ih (M.step c)
    · simp [hc]

/-- **判定结果一模一样**（同样的空间上限和步数上限）。 -/
theorem mapSym_acceptsInSpaceBound (e : Γ → Γ') (he : Function.Injective e) (M : TM Q Γ)
    (x : List Bool) (S t : ℕ) :
    (M.mapSym e).acceptsInSpaceBound x S t = M.acceptsInSpaceBound x S t := by
  unfold TM.acceptsInSpaceBound
  rw [mapSym_init e M x, mapSym_runInSpace e he M S t (M.init x)]
  cases h : M.runInSpace S t (M.init x) with
  | none => rfl
  | some c => rfl

end PvsNP

#print axioms PvsNP.mapSym_run
#print axioms PvsNP.mapSym_runInSpace
#print axioms PvsNP.mapSym_acceptsInSpaceBound
