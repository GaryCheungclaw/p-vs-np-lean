import PvsNP.Seq
import PvsNP.BackSegGt

/-!
# 状态嵌入组合子 `TM.emap`

把一台小状态机 `M : TM σ Γ` 按嵌入 `f : σ → τ`（`g` 是左逆）搬到状态类型 `τ` 上：
单步、多步运行、前缀安全全部按 `f` 搬运。`Sum.inl` 型（`emapInl`）与 `Equiv` 型
（`emapEquiv`）是它的两个实例，前者正是 `TM.seq` / `TM.branch` 两个槽位的写法。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace TM

variable {σ τ ρ Γ : Type} [DecidableEq σ] [DecidableEq τ] [DecidableEq ρ]

/-- 状态嵌入：`f` 把 `M` 的状态搬过去，`g` 是 `f` 的左逆（`g ∘ f = id`）。
非像上的状态 `q` 的转移按 `g q` 算，永远不会被走到。 -/
def emap (M : TM σ Γ) (f : σ → τ) (g : τ → σ) (h : ∀ x, g (f x) = x) : TM τ Γ where
  start := f M.start
  accept := f M.accept
  reject := f M.reject
  blank := M.blank
  inp := M.inp
  δ := fun q a =>
    let t := M.δ (g q) a
    (f t.1, t.2.1, t.2.2)

variable (M : TM σ Γ) (f : σ → τ) (g : τ → σ) (h : ∀ x, g (f x) = x)

theorem emap_start : (M.emap f g h).start = f M.start := rfl
theorem emap_accept : (M.emap f g h).accept = f M.accept := rfl
theorem emap_reject : (M.emap f g h).reject = f M.reject := rfl
theorem emap_blank : (M.emap f g h).blank = M.blank := rfl

theorem emap_delta (x : σ) (a : Γ) :
    (M.emap f g h).δ (f x) a = (f (M.δ x a).1, (M.δ x a).2.1, (M.δ x a).2.2) := by
  simp only [emap, h x]

theorem emap_not_halted {x : σ} (hacc : x ≠ M.accept) (hrej : x ≠ M.reject)
    (l : List Γ) (a : Γ) (r : List Γ) :
    ¬(M.emap f g h).halted ⟨f x, l, a, r⟩ := by
  rintro (hq | hq)
  · have hq' : f x = f M.accept := hq
    refine hacc ?_
    have hh := congrArg g hq'
    rwa [h x, h M.accept] at hh
  · have hq' : f x = f M.reject := hq
    refine hrej ?_
    have hh := congrArg g hq'
    rwa [h x, h M.reject] at hh

/-- 单步搬运：`M` 没停时，嵌入机与 `M` 同步。 -/
theorem emap_step {x : σ} (hacc : x ≠ M.accept) (hrej : x ≠ M.reject)
    (l : List Γ) (a : Γ) (r : List Γ) :
    (M.emap f g h).step ⟨f x, l, a, r⟩ =
      ⟨f (M.step ⟨x, l, a, r⟩).state, (M.step ⟨x, l, a, r⟩).left,
        (M.step ⟨x, l, a, r⟩).head, (M.step ⟨x, l, a, r⟩).right⟩ := by
  have hnh : ¬M.halted ⟨x, l, a, r⟩ := by
    rintro (hh | hh)
    · exact hacc hh
    · exact hrej hh
  rw [TM.step, if_neg (emap_not_halted M f g h hacc hrej l a r), TM.step, if_neg hnh]
  rcases hδ : M.δ x a with ⟨q', g', d'⟩
  cases d' <;> cases l <;> cases r <;> simp [TM.move, emap, h x, hδ]

/-- 多步搬运：`M` 前 `n` 步不停机。 -/
theorem emap_run (c : Cfg σ Γ) :
    ∀ (n : ℕ),
      (∀ i < n, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject) →
      (M.emap f g h).run n ⟨f c.state, c.left, c.head, c.right⟩
        = ⟨f (M.run n c).state, (M.run n c).left, (M.run n c).head, (M.run n c).right⟩
  | 0, _ => rfl
  | n + 1, hh => by
    have hprev : (M.emap f g h).run n ⟨f c.state, c.left, c.head, c.right⟩
        = ⟨f (M.run n c).state, (M.run n c).left, (M.run n c).head, (M.run n c).right⟩ :=
      emap_run c n (fun i hi => hh i (by omega))
    have hn := hh n (by omega)
    rw [TM.run_succ (M := M.emap f g h) n, hprev,
      emap_step M f g h hn.1 hn.2]
    rw [TM.run_succ M n]

/-- 前缀安全搬运：`M` 前 `n` 步不停机 ⇒ 嵌入机前 `n` 步不停机。 -/
theorem emap_safe (c : Cfg σ Γ) (n i : ℕ) (hi : i < n)
    (hM : ∀ j < n, (M.run j c).state ≠ M.accept ∧ (M.run j c).state ≠ M.reject) :
    ((M.emap f g h).run i ⟨f c.state, c.left, c.head, c.right⟩).state
        ≠ (M.emap f g h).accept ∧
      ((M.emap f g h).run i ⟨f c.state, c.left, c.head, c.right⟩).state
        ≠ (M.emap f g h).reject := by
  have hrun := emap_run M f g h c i (fun j hj => hM j (by omega))
  rw [hrun]
  constructor
  · intro hq
    have hq' : f (M.run i c).state = f M.accept := hq
    have hh := congrArg g hq'
    rw [h (M.run i c).state, h M.accept] at hh
    exact (hM i hi).1 hh
  · intro hq
    have hq' : f (M.run i c).state = f M.reject := hq
    have hh := congrArg g hq'
    rw [h (M.run i c).state, h M.reject] at hh
    exact (hM i hi).2 hh

/-! ## 两个实例 -/

/-- `Sum.inl` 的“左逆”（右边给默认值 `d`）。 -/
def sumInlInv (d : σ) : σ ⊕ ρ → σ
  | Sum.inl x => x
  | Sum.inr _ => d

/-- `Sum.inl` 型嵌入（`seq` / `branch` 两个槽位的写法）。右边非像上的状态随便取 `d`。 -/
def emapInl (M : TM σ Γ) (d : σ) : TM (σ ⊕ ρ) Γ :=
  M.emap (σ := σ) (τ := σ ⊕ ρ) Sum.inl (sumInlInv d) (fun _ => rfl)

theorem emapInl_run (d : σ) (c : Cfg σ Γ) (n : ℕ)
    (hM : ∀ i < n, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject) :
    (M.emapInl (ρ := ρ) d).run n ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inl (M.run n c).state, (M.run n c).left, (M.run n c).head, (M.run n c).right⟩ := by
  have hh := emap_run (σ := σ) (τ := σ ⊕ ρ) M Sum.inl (sumInlInv d)
    (fun _ => rfl) c n hM
  simpa only [emapInl] using hh

/-- `Equiv` 型嵌入（重编号状态）。 -/
def emapEquiv (M : TM σ Γ) (φ : σ ≃ τ) : TM τ Γ :=
  M.emap φ φ.symm (fun x => φ.symm_apply_apply x)

theorem emapEquiv_run (φ : σ ≃ τ) (c : Cfg σ Γ) (n : ℕ)
    (hM : ∀ i < n, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject) :
    (M.emapEquiv φ).run n ⟨φ c.state, c.left, c.head, c.right⟩
      = ⟨φ (M.run n c).state, (M.run n c).left, (M.run n c).head, (M.run n c).right⟩ :=
  emap_run M φ φ.symm (fun x => φ.symm_apply_apply x) c n hM

/-! ## 验算 -/

/-- `backSegGt` 塞进 `Fin 3 ⊕ Unit` 再跑 3 步，结果与原来一样。 -/
example : (BackSegGt.backSegGt.emapInl (ρ := Unit) 0).run 3
    ⟨Sum.inl (0 : Fin 3), [Lookup.o, Lookup.o], Lookup.o,
      [Lookup.o, Lookup.z, Lookup.o, Lookup.o, Lookup.z]⟩
    = ⟨Sum.inl (1 : Fin 3), [Lookup.z, Lookup.o, Lookup.o, Lookup.o, Lookup.o], Lookup.o,
        [Lookup.o, Lookup.z]⟩ := by decide

/-- 再按 `Equiv.sumComm` 重编号到 `Unit ⊕ Fin 3` 跑 3 步。 -/
example : ((BackSegGt.backSegGt.emapInl (ρ := Unit) 0).emapEquiv
      (Equiv.sumComm (Fin 3) Unit)).run 3
    ⟨Sum.inr (0 : Fin 3), [Lookup.o, Lookup.o], Lookup.o,
      [Lookup.o, Lookup.z, Lookup.o, Lookup.o, Lookup.z]⟩
    = ⟨Sum.inr (1 : Fin 3), [Lookup.z, Lookup.o, Lookup.o, Lookup.o, Lookup.o], Lookup.o,
        [Lookup.o, Lookup.z]⟩ := by decide

end TM
end PvsNP

#print axioms PvsNP.TM.emap_step
#print axioms PvsNP.TM.emap_run
#print axioms PvsNP.TM.emap_safe
#print axioms PvsNP.TM.emapInl_run
#print axioms PvsNP.TM.emapEquiv_run
