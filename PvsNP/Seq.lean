import PvsNP.SpaceSim
import PvsNP.Budget

/-!
# 顺序复合：`M` 接受后把带子交给 `N` 接着跑

后面整台机器都是「初始化 → 试一个候选 → 清干净 → 下一个」这种串联，所以第一块微码
不是计数器，而是**复合**：先跑 `M`，`M` 一进接受态就把同一条带子交给 `N`；`M` 一进
拒绝态就整体拒绝。

关键性质（本文件证明）：
* `seq_run_inl`：`M` 还没停的时候，复合机器的带子与 `M` 自己跑的一模一样；
* `seq_run_inr`：交接之后，复合机器按 `N` 的规则跑；
* `seq_run_accept`：把两段拼起来（`M` 跑 `t` 步接受，`N` 再跑 `s` 步）；
* `seq_space_run_inl` / `seq_space_run_inr`：**复合不额外花空间**。

判据：`lake env lean PvsNP/Seq.lean` 零报错、无 sorryAx。
-/

namespace PvsNP

/-- `run (n+1) = step ∘ run n`：`run` 的定义是从前往后剥的，用起来得换成这个说法。 -/
theorem TM.run_succ {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    M.run (n + 1) c = M.step (M.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    show M.run (n + 1) (M.step c) = M.step (M.run (n + 1) c)
    rw [ih (M.step c)]
    simp [TM.run]

variable {Q₁ Q₂ Γ : Type}

/-- 顺序复合 `M ▸ N`：`M` 接受 → 交带给 `N`（同一条带）；`M` 拒绝 → 整体拒绝。 -/
def TM.seq [DecidableEq Q₁] [DecidableEq Q₂] (M : TM Q₁ Γ) (N : TM Q₂ Γ) :
    TM (Q₁ ⊕ Q₂) Γ where
  start := Sum.inl M.start
  accept := Sum.inr N.accept
  reject := Sum.inr N.reject
  blank := M.blank
  inp := M.inp
  δ := fun q g =>
    match q with
    | Sum.inl q₁ =>
        if q₁ = M.accept then (Sum.inr N.start, g, Dir.stay)
        else if q₁ = M.reject then (Sum.inr N.reject, g, Dir.stay)
        else
          let t := M.δ q₁ g
          (Sum.inl t.1, t.2.1, t.2.2)
    | Sum.inr q₂ =>
        if q₂ = N.accept then (Sum.inr N.accept, g, Dir.stay)
        else if q₂ = N.reject then (Sum.inr N.reject, g, Dir.stay)
        else
          let t := N.δ q₂ g
          (Sum.inr t.1, t.2.1, t.2.2)

namespace TM

variable [DecidableEq Q₁] [DecidableEq Q₂] (M : TM Q₁ Γ) (N : TM Q₂ Γ)

theorem seq_init (x : List Bool) :
    (M.seq N).init x =
      ⟨Sum.inl M.start, (M.init x).left, (M.init x).head, (M.init x).right⟩ := by
  cases x <;> simp [TM.init, TM.seq]

/-- 复合机器在 `M` 那半边永远不会「停机」（停机态都在 `N` 那半边）。 -/
theorem seq_not_halted_inl (q₁ : Q₁) (l : List Γ) (a : Γ) (r : List Γ) :
    ¬(M.seq N).halted ⟨Sum.inl q₁, l, a, r⟩ := by
  rintro (h | h) <;> exact Sum.inl_ne_inr h

/-- 复合机器的 δ 在 `M` 那半边就是 `M` 的 δ，状态包一层 `inl`。 -/
theorem seq_delta_inl {q₁ : Q₁} (hacc : q₁ ≠ M.accept) (hrej : q₁ ≠ M.reject) (a : Γ) :
    (M.seq N).δ (Sum.inl q₁) a =
      (Sum.inl (M.δ q₁ a).1, (M.δ q₁ a).2.1, (M.δ q₁ a).2.2) := by
  rcases h : M.δ q₁ a with ⟨q', g', d'⟩
  simp [TM.seq, hacc, hrej, h]

/-- δ 在接受态：交接给 `N.start`。 -/
theorem seq_delta_accept (a : Γ) :
    (M.seq N).δ (Sum.inl M.accept) a = (Sum.inr N.start, a, Dir.stay) := by
  simp [TM.seq]

/-- 复合机器的 δ 在 `N` 那半边就是 `N` 的 δ，状态包一层 `inr`。 -/
theorem seq_delta_inr {q₂ : Q₂} (hacc : q₂ ≠ N.accept) (hrej : q₂ ≠ N.reject) (a : Γ) :
    (M.seq N).δ (Sum.inr q₂) a =
      (Sum.inr (N.δ q₂ a).1, (N.δ q₂ a).2.1, (N.δ q₂ a).2.2) := by
  rcases h : N.δ q₂ a with ⟨q', g', d'⟩
  simp [TM.seq, hacc, hrej, h]

/-- `M` 没停时的单步：带子演化与 `M` 自己完全一致，只是状态被包了一层 `inl`。 -/
theorem seq_step_inl {q₁ : Q₁} (hacc : q₁ ≠ M.accept) (hrej : q₁ ≠ M.reject)
    (l : List Γ) (a : Γ) (r : List Γ) :
    (M.seq N).step ⟨Sum.inl q₁, l, a, r⟩ =
      ⟨Sum.inl (M.step ⟨q₁, l, a, r⟩).state, (M.step ⟨q₁, l, a, r⟩).left,
        (M.step ⟨q₁, l, a, r⟩).head, (M.step ⟨q₁, l, a, r⟩).right⟩ := by
  have hnh : ¬M.halted ⟨q₁, l, a, r⟩ := by
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  rw [TM.step, if_neg (seq_not_halted_inl M N q₁ l a r), TM.step, if_neg hnh]
  rcases hδ : M.δ q₁ a with ⟨q', g', d'⟩
  cases d' <;> cases l <;> cases r <;> simp [TM.move, TM.seq, hacc, hrej, hδ]

/-- 接受后的交接：`M` 停在接受态时，复合机器下一步把同一条带子交给 `N.start`。 -/
theorem seq_step_accept (l : List Γ) (a : Γ) (r : List Γ) :
    (M.seq N).step ⟨Sum.inl M.accept, l, a, r⟩ = ⟨Sum.inr N.start, l, a, r⟩ := by
  rw [TM.step, if_neg (seq_not_halted_inl M N M.accept l a r), seq_delta_accept M N a]
  simp [TM.move]

/-- `N` 没停时的单步。 -/
theorem seq_step_inr {q₂ : Q₂} (hacc : q₂ ≠ N.accept) (hrej : q₂ ≠ N.reject)
    (hbl : M.blank = N.blank) (l : List Γ) (a : Γ) (r : List Γ) :
    (M.seq N).step ⟨Sum.inr q₂, l, a, r⟩ =
      ⟨Sum.inr (N.step ⟨q₂, l, a, r⟩).state, (N.step ⟨q₂, l, a, r⟩).left,
        (N.step ⟨q₂, l, a, r⟩).head, (N.step ⟨q₂, l, a, r⟩).right⟩ := by
  have hnh : ¬N.halted ⟨q₂, l, a, r⟩ := by
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  have hnh' : ¬(M.seq N).halted ⟨Sum.inr q₂, l, a, r⟩ := by
    rintro (h | h)
    · exact hacc (Sum.inr.inj h)
    · exact hrej (Sum.inr.inj h)
  rw [TM.step, if_neg hnh', TM.step, if_neg hnh]
  rcases hδ : N.δ q₂ a with ⟨q', g', d'⟩
  cases d' <;> cases l <;> cases r <;> simp [TM.move, TM.seq, hacc, hrej, hδ, hbl]

/-- **第一阶段**：`M` 还没进接受/拒绝态的那些步里，复合机器的带子与 `M` 完全同步。 -/
theorem seq_run_inl (x : List Bool) :
    ∀ (t : ℕ), (∀ i < t, (M.run i (M.init x)).state ≠ M.accept ∧
        (M.run i (M.init x)).state ≠ M.reject) →
      (M.seq N).run t ((M.seq N).init x) =
        ⟨Sum.inl (M.run t (M.init x)).state, (M.run t (M.init x)).left,
          (M.run t (M.init x)).head, (M.run t (M.init x)).right⟩
  | 0, _ => by
    cases x <;> simp [TM.init, TM.run, TM.seq]
  | t + 1, h => by
    have hprev := seq_run_inl x t (fun i hi => h i (by omega))
    have ht := h t (by omega)
    rw [TM.run_succ (M := M.seq N) t, hprev, seq_step_inl M N ht.1 ht.2]
    simp only [TM.run_succ M t]

/-- **第二阶段**：交接之后，复合机器按 `N` 的规则跑（`N` 自己还没停时）。 -/
theorem seq_run_inr (hbl : M.blank = N.blank) (l : List Γ) (a : Γ) (r : List Γ) :
    ∀ (s : ℕ), (∀ i < s, (N.run i ⟨N.start, l, a, r⟩).state ≠ N.accept ∧
        (N.run i ⟨N.start, l, a, r⟩).state ≠ N.reject) →
      (M.seq N).run s ⟨Sum.inr N.start, l, a, r⟩ =
        ⟨Sum.inr (N.run s ⟨N.start, l, a, r⟩).state, (N.run s ⟨N.start, l, a, r⟩).left,
          (N.run s ⟨N.start, l, a, r⟩).head, (N.run s ⟨N.start, l, a, r⟩).right⟩
  | 0, _ => rfl
  | s + 1, h => by
    have hprev := seq_run_inr hbl l a r s (fun i hi => h i (by omega))
    have hs := h s (by omega)
    rw [TM.run_succ (M := M.seq N) s, hprev, seq_step_inr M N hs.1 hs.2 hbl]
    simp only [TM.run_succ N s]

/-- **拼起来**：`M` 跑 `t` 步接受（之前的每一步都没停），再让 `N` 跑 `s` 步。 -/
theorem seq_run_accept (hbl : M.blank = N.blank) (x : List Bool) {t : ℕ}
    (hM : ∀ i < t, (M.run i (M.init x)).state ≠ M.accept ∧
      (M.run i (M.init x)).state ≠ M.reject)
    (hacc : (M.run t (M.init x)).state = M.accept)
    (s : ℕ)
    (hN : ∀ i < s, (N.run i ⟨N.start, (M.run t (M.init x)).left,
        (M.run t (M.init x)).head, (M.run t (M.init x)).right⟩).state ≠ N.accept ∧
      (N.run i ⟨N.start, (M.run t (M.init x)).left,
        (M.run t (M.init x)).head, (M.run t (M.init x)).right⟩).state ≠ N.reject) :
    (M.seq N).run (t + 1 + s) ((M.seq N).init x) =
      ⟨Sum.inr (N.run s ⟨N.start, (M.run t (M.init x)).left,
          (M.run t (M.init x)).head, (M.run t (M.init x)).right⟩).state,
        (N.run s ⟨N.start, (M.run t (M.init x)).left,
          (M.run t (M.init x)).head, (M.run t (M.init x)).right⟩).left,
        (N.run s ⟨N.start, (M.run t (M.init x)).left,
          (M.run t (M.init x)).head, (M.run t (M.init x)).right⟩).head,
        (N.run s ⟨N.start, (M.run t (M.init x)).left,
          (M.run t (M.init x)).head, (M.run t (M.init x)).right⟩).right⟩ := by
  have h1 : (M.seq N).run (t + 1) ((M.seq N).init x) =
      ⟨Sum.inr N.start, (M.run t (M.init x)).left, (M.run t (M.init x)).head,
        (M.run t (M.init x)).right⟩ := by
    rw [TM.run_succ (M := M.seq N) t, seq_run_inl M N x t hM, hacc]
    rw [seq_step_accept]
  rw [show t + 1 + s = (t + 1) + s by omega, TM.run_add, h1]
  exact seq_run_inr M N hbl _ _ _ s hN

/-- **复合不额外花空间**（带子共享，空间账原样继承）。 -/
theorem seq_space_run_inl (x : List Bool) (t : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ M.accept ∧
      (M.run i (M.init x)).state ≠ M.reject) :
    ((M.seq N).run t ((M.seq N).init x)).space = (M.run t (M.init x)).space := by
  rw [seq_run_inl M N x t h]
  rfl

/-- 第二阶段同样不额外花空间。 -/
theorem seq_space_run_inr (hbl : M.blank = N.blank) (l : List Γ) (a : Γ) (r : List Γ)
    (s : ℕ)
    (h : ∀ i < s, (N.run i ⟨N.start, l, a, r⟩).state ≠ N.accept ∧
      (N.run i ⟨N.start, l, a, r⟩).state ≠ N.reject) :
    ((M.seq N).run s ⟨Sum.inr N.start, l, a, r⟩).space = (N.run s ⟨N.start, l, a, r⟩).space := by
  rw [seq_run_inr M N hbl l a r s h]
  rfl

/-! ## 任意起始格局的版本（T3 串机用）

`seq_run_inl` / `seq_run_accept` 都是给「从输入串 `x` 起步」的机器写的。
T3 的各阶段是**从任意带子格局起步**的，所以这里补两个同构的版本。 -/

/-- **第一阶段（任意起始格局）**：`M` 还没停的那些步里，复合机器与 `M` 完全同步。 -/
theorem seq_run_inl_from (c : Cfg Q₁ Γ) :
    ∀ (t : ℕ),
      (∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject) →
      (M.seq N).run t ⟨Sum.inl c.state, c.left, c.head, c.right⟩
        = ⟨Sum.inl (M.run t c).state, (M.run t c).left, (M.run t c).head,
            (M.run t c).right⟩
  | 0, _ => rfl
  | t + 1, h => by
    have hprev : (M.seq N).run t ⟨Sum.inl c.state, c.left, c.head, c.right⟩
        = ⟨Sum.inl (M.run t c).state, (M.run t c).left, (M.run t c).head,
            (M.run t c).right⟩ :=
      seq_run_inl_from c t (fun i hi => h i (by omega))
    have ht := h t (by omega)
    rw [TM.run_succ (M := M.seq N) t, hprev,
      seq_step_inl M N ht.1 ht.2]
    rw [TM.run_succ M t]

/-- **拼起来（任意起始格局）**：`M` 用 `t` 步接受，之后 `N` 用 `s` 步。
前提是 `M` 在这 `t` 步里没停、`N` 在自己的 `s` 步里没停。 -/
theorem seq_run_accept_from (hbl : M.blank = N.blank) (c : Cfg Q₁ Γ) {t : ℕ}
    (hM : ∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject)
    (hacc : (M.run t c).state = M.accept) (s : ℕ)
    (hN : ∀ i < s,
      (N.run i ⟨N.start, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩).state
        ≠ N.accept
      ∧ (N.run i ⟨N.start, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩).state
        ≠ N.reject) :
    (M.seq N).run (t + 1 + s) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr (N.run s ⟨N.start, (M.run t c).left, (M.run t c).head,
            (M.run t c).right⟩).state,
          (N.run s ⟨N.start, (M.run t c).left, (M.run t c).head,
            (M.run t c).right⟩).left,
          (N.run s ⟨N.start, (M.run t c).left, (M.run t c).head,
            (M.run t c).right⟩).head,
          (N.run s ⟨N.start, (M.run t c).left, (M.run t c).head,
            (M.run t c).right⟩).right⟩ := by
  have h1 : (M.seq N).run (t + 1) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr N.start, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩ := by
    rw [TM.run_succ (M := M.seq N) t, seq_run_inl_from M N c t hM, hacc]
    rw [seq_step_accept]
  rw [show t + 1 + s = (t + 1) + s by omega, TM.run_add, h1]
  exact seq_run_inr M N hbl _ _ _ s hN

/-- **拼起来（好用的版本）**：把「`M` 跑完落在哪儿」直接给成格局 `c'`。
`seq_run_accept_from` 的副条件里写的是 `(M.run t c).left` 这种投影项，喂起来很别扭；
这一版让调用方直接给 `c'` 和 `M.run t c = c'`。 -/
theorem seq_run_accept_from' (hbl : M.blank = N.blank) (c c' : Cfg Q₁ Γ) {t : ℕ}
    (hrun : M.run t c = c')
    (hM : ∀ i < t, (M.run i c).state ≠ M.accept ∧ (M.run i c).state ≠ M.reject)
    (hacc : c'.state = M.accept) (s : ℕ)
    (hN : ∀ i < s,
      (N.run i ⟨N.start, c'.left, c'.head, c'.right⟩).state ≠ N.accept
      ∧ (N.run i ⟨N.start, c'.left, c'.head, c'.right⟩).state ≠ N.reject) :
    (M.seq N).run (t + 1 + s) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr (N.run s ⟨N.start, c'.left, c'.head, c'.right⟩).state,
          (N.run s ⟨N.start, c'.left, c'.head, c'.right⟩).left,
          (N.run s ⟨N.start, c'.left, c'.head, c'.right⟩).head,
          (N.run s ⟨N.start, c'.left, c'.head, c'.right⟩).right⟩ := by
  subst hrun
  exact seq_run_accept_from M N hbl c hM hacc s hN

end TM

end PvsNP

#print axioms PvsNP.TM.run_succ
#print axioms PvsNP.TM.seq_run_inl
#print axioms PvsNP.TM.seq_run_inr
#print axioms PvsNP.TM.seq_run_accept
#print axioms PvsNP.TM.seq_space_run_inl
#print axioms PvsNP.TM.seq_space_run_inr
