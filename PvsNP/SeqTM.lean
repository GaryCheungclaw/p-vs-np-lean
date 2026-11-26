/-!
# ⚠️ 死代码警告（2026-11-26）

**本文件没有被任何模块 import，是历史遗留。**
活的 `TM.seq` API 在 `PvsNP/Seq.lean`（`seq_run_inl` / `seq_step_accept` / `seq_step_inr` 等），
本文件里的同名定义与它**签名不同**，误用会导致「看着像能接、其实接不上」。

新代码请一律 `import PvsNP.Seq`。保留本文件只为历史追溯，不要往里加东西。
-/

import PvsNP.LogCycle

/-!
# 机器串接（brick 5）：`M1` 接受后交给 `M2`

前面四块砖都是**单独一台**机器（加倍、幂打印、对数）。要把它们拼成一台真机器
（`1^n ↦ 1^{n^d}`），需要一个能「跑完这段、接着跑那段」的构造。

这里给出的构造尽量**不重复证明**：

* 状态空间取和类型 `Q1 ⊕ Q2`；
* 在 `Sum.inl q` 上（`q` 不是 `M1` 的接受态）走 `M1` 的转移，**带子语义完全一致**；
* 到了 `M1` 的接受态，下一步**原地不动、只换状态**（`Dir.stay`）进入 `M2.start`；
* 之后在 `Sum.inr q` 上走 `M2` 的转移。

于是已有的 `run` 级引理可以**整段搬运**：只要沿途没碰到停机态，
`seqM.run k (inl c) = inl (run_M1 k c)`。这样每块砖的循环证明不用重写。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

/-- 配置换状态（带子不动）。 -/
def Cfg.mapState {Q Q' Γ : Type} (f : Q → Q') (c : Cfg Q Γ) : Cfg Q' Γ :=
  ⟨f c.state, c.left, c.head, c.right⟩

@[simp] theorem Cfg.mapState_state {Q Q' Γ : Type} (f : Q → Q') (c : Cfg Q Γ) :
    (c.mapState f).state = f c.state := rfl

@[simp] theorem Cfg.mapState_left {Q Q' Γ : Type} (f : Q → Q') (c : Cfg Q Γ) :
    (c.mapState f).left = c.left := rfl

@[simp] theorem Cfg.mapState_head {Q Q' Γ : Type} (f : Q → Q') (c : Cfg Q Γ) :
    (c.mapState f).head = c.head := rfl

@[simp] theorem Cfg.mapState_right {Q Q' Γ : Type} (f : Q → Q') (c : Cfg Q Γ) :
    (c.mapState f).right = c.right := rfl

namespace TM

variable {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2]

/-- 串接机：先跑 `M1` 到接受，然后原地不动交给 `M2.start`，再跑 `M2`。 -/
def seq (M1 : TM Q1 Γ) (M2 : TM Q2 Γ) : TM (Q1 ⊕ Q2) Γ where
  start := Sum.inl M1.start
  accept := Sum.inr M2.accept
  reject := Sum.inr M2.reject
  blank := M1.blank
  inp := M1.inp
  δ := fun q g =>
    match q with
    | Sum.inl q1 =>
      if q1 = M1.accept then (Sum.inr M2.start, g, Dir.stay)
      else
        match M1.δ q1 g with
        | (q', g', d) => (Sum.inl q', g', d)
    | Sum.inr q2 =>
      match M2.δ q2 g with
      | (q', g', d) => (Sum.inr q', g', d)

section Lift

variable (M1 : TM Q1 Γ) (M2 : TM Q2 Γ)

/-- 移动与换状态可交换（前段）。 -/
theorem seq_move_comm (s : Q1) (l : List Γ) (a : Γ) (r : List Γ) (d : Dir) :
    (M1.move s l a r d).mapState Sum.inl = (seq M1 M2).move (Sum.inl s) l a r d := by
  cases d <;> (cases r <;> cases l <;> rfl)

/-- 移动与换状态可交换（后段，需空白一致）。 -/
theorem seq_move_comm_inr (hblank : M1.blank = M2.blank) (s : Q2) (l : List Γ) (a : Γ)
    (r : List Γ) (d : Dir) :
    (M2.move s l a r d).mapState Sum.inr = (seq M1 M2).move (Sum.inr s) l a r d := by
  cases d <;> (cases r <;> cases l <;> simp [TM.move, Cfg.mapState, seq, hblank])

/-- `M1` 没停机时，串接机的转移就是 `M1` 的转移。 -/
theorem seq_step_inl {q1 : Q1} (ha : q1 ≠ M1.accept) (hb : q1 ≠ M1.reject)
    (l : List Γ) (g : Γ) (r : List Γ) :
    (seq M1 M2).step (Cfg.mk (Sum.inl q1) l g r) =
      (M1.step (Cfg.mk q1 l g r)).mapState Sum.inl := by
  have hnh : ¬ (seq M1 M2).halted (Cfg.mk (Sum.inl q1) l g r) := by
    simp [TM.halted, seq]
  have hnh1 : ¬ M1.halted (Cfg.mk q1 l g r) := by
    intro hh
    rcases hh with hh | hh
    · exact ha hh
    · exact hb hh
  rw [TM.step, if_neg hnh, TM.step, if_neg hnh1]
  generalize hδ : M1.δ q1 g = δq
  obtain ⟨s, a, d⟩ := δq
  simp only [hδ, seq, ha, if_false, Cfg.mapState]
  exact (seq_move_comm M1 M2 s l a r d).symm

/-- `M1` 跑到接受态后的那一步：原地换状态进 `M2`。 -/
theorem seq_step_bridge (l : List Γ) (g : Γ) (r : List Γ) :
    (seq M1 M2).step (Cfg.mk (Sum.inl M1.accept) l g r) =
      Cfg.mk (Sum.inr M2.start) l g r := by
  have hnh : ¬ (seq M1 M2).halted (Cfg.mk (Sum.inl M1.accept) l g r) := by
    simp [TM.halted, seq]
  rw [TM.step, if_neg hnh]
  simp [seq, TM.move]

/-- `M2` 没停机时，串接机的转移就是 `M2` 的转移（需要空白符号一致）。 -/
theorem seq_step_inr (hblank : M1.blank = M2.blank) {q2 : Q2} (ha : q2 ≠ M2.accept)
    (hb : q2 ≠ M2.reject) (l : List Γ) (g : Γ) (r : List Γ) :
    (seq M1 M2).step (Cfg.mk (Sum.inr q2) l g r) =
      (M2.step (Cfg.mk q2 l g r)).mapState Sum.inr := by
  have hnh : ¬ (seq M1 M2).halted (Cfg.mk (Sum.inr q2) l g r) := by
    simp [TM.halted, seq, ha, hb]
  have hnh2 : ¬ M2.halted (Cfg.mk q2 l g r) := by
    intro hh
    rcases hh with hh | hh
    · exact ha hh
    · exact hb hh
  rw [TM.step, if_neg hnh, TM.step, if_neg hnh2]
  generalize hδ : M2.δ q2 g = δq
  obtain ⟨s, a, d⟩ := δq
  simp only [hδ, seq, Cfg.mapState]
  exact (seq_move_comm_inr M1 M2 hblank s l a r d).symm

/-- 前段整段搬运：`M1` 沿途不停机，则串接机的 `run` 就是 `M1` 的 `run`。 -/
theorem seq_run_inl (c : Cfg Q1 Γ) (k : ℕ)
    (h : ∀ j, j < k → (M1.run j c).state ≠ M1.accept ∧ (M1.run j c).state ≠ M1.reject) :
    (seq M1 M2).run k (c.mapState Sum.inl) = (M1.run k c).mapState Sum.inl := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    have hk := h 0 (by omega)
    have hshift : ∀ j, j < k →
        (M1.run j (M1.step c)).state ≠ M1.accept ∧ (M1.run j (M1.step c)).state ≠ M1.reject := by
      intro j hj
      have := h (j + 1) (by omega)
      simpa [TM.run] using this
    show (seq M1 M2).run k ((seq M1 M2).step (c.mapState Sum.inl)) = _
    rw [show (seq M1 M2).step (c.mapState Sum.inl) = (M1.step c).mapState Sum.inl from
      seq_step_inl M1 M2 hk.1 hk.2 c.left c.head c.right]
    show (seq M1 M2).run k ((M1.step c).mapState Sum.inl) = _
    rw [ih (M1.step c) hshift]
    rfl

/-- 后段整段搬运。 -/
theorem seq_run_inr (hblank : M1.blank = M2.blank) (c : Cfg Q2 Γ) (k : ℕ)
    (h : ∀ j, j < k → (M2.run j c).state ≠ M2.accept ∧ (M2.run j c).state ≠ M2.reject) :
    (seq M1 M2).run k (c.mapState Sum.inr) = (M2.run k c).mapState Sum.inr := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    have hk := h 0 (by omega)
    have hshift : ∀ j, j < k →
        (M2.run j (M2.step c)).state ≠ M2.accept ∧ (M2.run j (M2.step c)).state ≠ M2.reject := by
      intro j hj
      have := h (j + 1) (by omega)
      simpa [TM.run] using this
    show (seq M1 M2).run k ((seq M1 M2).step (c.mapState Sum.inr)) = _
    rw [show (seq M1 M2).step (c.mapState Sum.inr) = (M2.step c).mapState Sum.inr from
      seq_step_inr M1 M2 hblank hk.1 hk.2 c.left c.head c.right]
    show (seq M1 M2).run k ((M2.step c).mapState Sum.inr) = _
    rw [ih (M2.step c) hshift]
    rfl

/-- 两段合成：`M1` 跑 `k` 步停在接受态，然后用 `k+1+n` 步把 `M2` 的 `n` 步跑完。 -/
theorem seq_run_append (hblank : M1.blank = M2.blank) (c0 : Cfg Q1 Γ) (k n : ℕ)
    (h1 : ∀ j, j < k → (M1.run j c0).state ≠ M1.accept ∧ (M1.run j c0).state ≠ M1.reject)
    (hacc : (M1.run k c0).state = M1.accept)
    (h2 : ∀ j, j < n →
      (M2.run j (Cfg.mk M2.start (M1.run k c0).left (M1.run k c0).head (M1.run k c0).right)).state ≠
        M2.accept ∧
      (M2.run j (Cfg.mk M2.start (M1.run k c0).left (M1.run k c0).head (M1.run k c0).right)).state ≠
        M2.reject) :
    (seq M1 M2).run (k + 1 + n) (c0.mapState Sum.inl) =
      (M2.run n (Cfg.mk M2.start (M1.run k c0).left (M1.run k c0).head (M1.run k c0).right)).mapState
        Sum.inr := by
  have hk := seq_run_inl M1 M2 c0 k h1
  have hbridge : (seq M1 M2).step ((M1.run k c0).mapState Sum.inl) =
      Cfg.mk (Sum.inr M2.start) (M1.run k c0).left (M1.run k c0).head (M1.run k c0).right := by
    rw [show (M1.run k c0).mapState Sum.inl =
      Cfg.mk (Sum.inl M1.accept) (M1.run k c0).left (M1.run k c0).head (M1.run k c0).right from by
        simp only [Cfg.mapState]
        rw [hacc]]
    exact seq_step_bridge M1 M2 _ _ _
  have h2' := seq_run_inr M1 M2 hblank
    (Cfg.mk M2.start (M1.run k c0).left (M1.run k c0).head (M1.run k c0).right) n h2
  rw [show k + 1 + n = k + (1 + n) from by omega, TM.run_add (m := k), hk]
  rw [TM.run_add (m := 1) (n := n)]
  show (seq M1 M2).run n ((seq M1 M2).step ((M1.run k c0).mapState Sum.inl)) = _
  rw [hbridge]
  simpa [Cfg.mapState] using h2'

end Lift

end TM

end PvsNP
