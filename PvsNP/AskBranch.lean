import PvsNP.AskLoop

/-!
# F11 · 分流写回：按子机结论写**不同**符号（答案依赖查询结论）

F10 的硬否定（`NOTES_F10_ORACLE.md` §3）：`askLoopNDecider` 每轮注入**固定**符号 `ans`，
诱导 `constOracle ans` —— 答案不依赖查询。本文件把「按子机结论写不同符号」做成真机：

1. `writeAnsB tru fal blank`：**双入口**写回机 —— 从 `WB.entryT` 进 ⇒ 头格写 `tru`；
   从 `WB.entryF` 进 ⇒ 写 `fal`；都停在 `WB.done`（本轮终点）。
2. `seqBranch M1 M2 eA eR`：**分流**串接 —— `M1` 接受 ⇒ 从 `eA` 进 `M2`；`M1` 拒绝 ⇒ 从 `eR` 进 `M2`。
   （`TM.seq` 只有「接受 ⇒ 启动 M2」一条路，`M1` 拒绝就整机停机；这一半是本文件新增的。）
3. `askRoundB = seqBranch (hangHalt M ask S) (writeAnsB tru fal M.blank) entryT entryF`。
4. `askRoundB_run_accept` / `askRoundB_run_reject`：子机接受 ⇒ 出口写 `tru`；拒绝 ⇒ 写 `fal`。
5. `askRoundB_depends`：同一台 `askRoundB`、同一条输入，两种子机结论给出**不同**符号。

零 sorry / 零 admit；公理 ⊆ propext / Quot.sound / Classical.choice（未用 Classical）。
-/

namespace PvsNP

namespace AskBranch

open TM
open AskSingle

/-! ## 1. 双入口写回机 -/

/-- 写回机的四个态：`entryT`（写 TRUE 的入口）、`entryF`（写 FALSE 的入口）、
`done`（本轮终点、接受态）、`bad`（拒绝态，不用）。 -/
inductive WB where
  | entryT
  | entryF
  | done
  | bad
  deriving DecidableEq

/-- 双入口写回机：`entryT ⇒ 写 tru`、`entryF ⇒ 写 fal`，都停在 `done`；带子只改头格一格。 -/
def writeAnsB {Γ : Type} (tru fal blank : Γ) : TM WB Γ where
  start := WB.entryT
  accept := WB.done
  reject := WB.bad
  blank := blank
  inp := fun b => if b then tru else blank
  δ q c :=
    match q with
    | WB.entryT => (WB.done, tru, Dir.stay)
    | WB.entryF => (WB.done, fal, Dir.stay)
    | WB.done   => (WB.done, c, Dir.stay)
    | WB.bad    => (WB.bad, c, Dir.stay)

section WriteAnsB

variable {Γ : Type} (tru fal blank : Γ)

theorem writeAnsB_step_true (l : List Γ) (a : Γ) (r : List Γ) :
    (writeAnsB tru fal blank).step ⟨WB.entryT, l, a, r⟩ = ⟨WB.done, l, tru, r⟩ := by
  have hnh : ¬ (writeAnsB tru fal blank).halted ⟨WB.entryT, l, a, r⟩ := by
    simp only [TM.halted, writeAnsB]
    decide
  rw [TM.step, if_neg hnh]
  simp [writeAnsB, TM.move]

theorem writeAnsB_step_false (l : List Γ) (a : Γ) (r : List Γ) :
    (writeAnsB tru fal blank).step ⟨WB.entryF, l, a, r⟩ = ⟨WB.done, l, fal, r⟩ := by
  have hnh : ¬ (writeAnsB tru fal blank).halted ⟨WB.entryF, l, a, r⟩ := by
    simp only [TM.halted, writeAnsB]
    decide
  rw [TM.step, if_neg hnh]
  simp [writeAnsB, TM.move]

/-- 两个入口一步内都不停机。 -/
theorem writeAnsB_noHalt_true (l : List Γ) (a : Γ) (r : List Γ) :
    ¬ (writeAnsB tru fal blank).halted ((writeAnsB tru fal blank).run 0 ⟨WB.entryT, l, a, r⟩) := by
  simp only [TM.run, TM.halted, writeAnsB]
  decide

theorem writeAnsB_noHalt_false (l : List Γ) (a : Γ) (r : List Γ) :
    ¬ (writeAnsB tru fal blank).halted ((writeAnsB tru fal blank).run 0 ⟨WB.entryF, l, a, r⟩) := by
  simp only [TM.run, TM.halted, writeAnsB]
  decide

/-- 一步后的出口形（两入口各一条）。 -/
theorem writeAnsB_run_one_true (l : List Γ) (a : Γ) (r : List Γ) :
    (writeAnsB tru fal blank).run 1 ⟨WB.entryT, l, a, r⟩ = ⟨WB.done, l, tru, r⟩ := by
  show (writeAnsB tru fal blank).step ⟨WB.entryT, l, a, r⟩ = ⟨WB.done, l, tru, r⟩
  exact writeAnsB_step_true tru fal blank l a r

theorem writeAnsB_run_one_false (l : List Γ) (a : Γ) (r : List Γ) :
    (writeAnsB tru fal blank).run 1 ⟨WB.entryF, l, a, r⟩ = ⟨WB.done, l, fal, r⟩ := by
  show (writeAnsB tru fal blank).step ⟨WB.entryF, l, a, r⟩ = ⟨WB.done, l, fal, r⟩
  exact writeAnsB_step_false tru fal blank l a r

/-- `decide` 小例：从 `entryF` 进，一步后头格就是 `fal`。 -/
example : ((writeAnsB true false false).run 1 ⟨WB.entryF, [], false, []⟩).head = false := by
  decide

end WriteAnsB

/-! ## 2. 分流串接：`M1` 接受 ⇒ `eA`，`M1` 拒绝 ⇒ `eR` -/

/-- 分流串接机。`M1` 的 `accept` / `reject` 在本机里**都不停机**，而是分别被送到 `M2` 的
两个入口 `eA` / `eR`；本机的停机态是 `M2` 的 `accept` / `reject`。 -/
def seqBranch {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2]
    (M1 : TM Q1 Γ) (M2 : TM Q2 Γ) (eA eR : Q2) : TM (Q1 ⊕ Q2) Γ where
  start := Sum.inl M1.start
  accept := Sum.inr M2.accept
  reject := Sum.inr M2.reject
  blank := M1.blank
  inp := M1.inp
  δ q g :=
    match q with
    | Sum.inl q1 =>
      if q1 = M1.accept then (Sum.inr eA, g, Dir.stay)
      else if q1 = M1.reject then (Sum.inr eR, g, Dir.stay)
      else
        match M1.δ q1 g with
        | (q', g', d) => (Sum.inl q', g', d)
    | Sum.inr q2 =>
      match M2.δ q2 g with
      | (q', g', d) => (Sum.inr q', g', d)

/-- 配置换状态（带子不动）。 -/
def mapSt {Q Q' Γ : Type} (f : Q → Q') (c : Cfg Q Γ) : Cfg Q' Γ :=
  ⟨f c.state, c.left, c.head, c.right⟩

@[simp] theorem mapSt_state {Q Q' Γ : Type} (f : Q → Q') (c : Cfg Q Γ) :
    (mapSt f c).state = f c.state := rfl

@[simp] theorem mapSt_left {Q Q' Γ : Type} (f : Q → Q') (c : Cfg Q Γ) :
    (mapSt f c).left = c.left := rfl

@[simp] theorem mapSt_head {Q Q' Γ : Type} (f : Q → Q') (c : Cfg Q Γ) :
    (mapSt f c).head = c.head := rfl

@[simp] theorem mapSt_right {Q Q' Γ : Type} (f : Q → Q') (c : Cfg Q Γ) :
    (mapSt f c).right = c.right := rfl

section Branch

variable {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2]
variable (M1 : TM Q1 Γ) (M2 : TM Q2 Γ) (eA eR : Q2)

/-- 移动与换状态可交换（前段）。 -/
theorem seqBranch_move_comm (s : Q1) (l : List Γ) (a : Γ) (r : List Γ) (d : Dir) :
    mapSt Sum.inl (M1.move s l a r d) = (seqBranch M1 M2 eA eR).move (Sum.inl s) l a r d := by
  cases d <;> (cases r <;> cases l <;> rfl)

/-- 移动与换状态可交换（后段，需空白一致）。 -/
theorem seqBranch_move_comm_inr (hblank : M1.blank = M2.blank) (s : Q2) (l : List Γ) (a : Γ)
    (r : List Γ) (d : Dir) :
    mapSt Sum.inr (M2.move s l a r d) = (seqBranch M1 M2 eA eR).move (Sum.inr s) l a r d := by
  cases d <;> (cases r <;> cases l <;> simp [TM.move, mapSt, seqBranch, hblank])

/-- `M1` 不在自己的接受/拒绝态时，分流机的转移就是 `M1` 的转移。 -/
theorem seqBranch_step_inl {q1 : Q1} (ha : q1 ≠ M1.accept) (hr : q1 ≠ M1.reject)
    (l : List Γ) (g : Γ) (r : List Γ) :
    (seqBranch M1 M2 eA eR).step (Cfg.mk (Sum.inl q1) l g r) =
      mapSt Sum.inl (M1.step (Cfg.mk q1 l g r)) := by
  have hnh : ¬ (seqBranch M1 M2 eA eR).halted (Cfg.mk (Sum.inl q1) l g r) := by
    simp [TM.halted, seqBranch]
  have hnh1 : ¬ M1.halted (Cfg.mk q1 l g r) := by
    intro hh
    rcases hh with hh | hh
    · exact ha hh
    · exact hr hh
  rw [TM.step, if_neg hnh, TM.step, if_neg hnh1]
  generalize hδ : M1.δ q1 g = δq
  obtain ⟨s, a, d⟩ := δq
  simp only [hδ, seqBranch, ha, if_false, hr, mapSt]
  exact (seqBranch_move_comm M1 M2 eA eR s l a r d).symm

/-- `M1` 接受 ⇒ 交给 `M2` 的入口 `eA`（原地换状态，带子不动）。 -/
theorem seqBranch_step_bridgeA (l : List Γ) (g : Γ) (r : List Γ) :
    (seqBranch M1 M2 eA eR).step (Cfg.mk (Sum.inl M1.accept) l g r) =
      Cfg.mk (Sum.inr eA) l g r := by
  have hnh : ¬ (seqBranch M1 M2 eA eR).halted (Cfg.mk (Sum.inl M1.accept) l g r) := by
    simp [TM.halted, seqBranch]
  rw [TM.step, if_neg hnh]
  simp [seqBranch, TM.move]

/-- `M1` 拒绝 ⇒ 交给 `M2` 的入口 `eR`。 -/
theorem seqBranch_step_bridgeR (hne : M1.accept ≠ M1.reject) (l : List Γ) (g : Γ)
    (r : List Γ) :
    (seqBranch M1 M2 eA eR).step (Cfg.mk (Sum.inl M1.reject) l g r) =
      Cfg.mk (Sum.inr eR) l g r := by
  have hnh : ¬ (seqBranch M1 M2 eA eR).halted (Cfg.mk (Sum.inl M1.reject) l g r) := by
    simp [TM.halted, seqBranch]
  rw [TM.step, if_neg hnh]
  simp [seqBranch, hne, Ne.symm hne, TM.move]

/-- `M2` 没停机时，分流机的转移就是 `M2` 的转移（需要空白符号一致）。 -/
theorem seqBranch_step_inr (hblank : M1.blank = M2.blank) {q2 : Q2} (ha : q2 ≠ M2.accept)
    (hb : q2 ≠ M2.reject) (l : List Γ) (g : Γ) (r : List Γ) :
    (seqBranch M1 M2 eA eR).step (Cfg.mk (Sum.inr q2) l g r) =
      mapSt Sum.inr (M2.step (Cfg.mk q2 l g r)) := by
  have hnh : ¬ (seqBranch M1 M2 eA eR).halted (Cfg.mk (Sum.inr q2) l g r) := by
    simp [TM.halted, seqBranch, ha, hb]
  have hnh2 : ¬ M2.halted (Cfg.mk q2 l g r) := by
    intro hh
    rcases hh with hh | hh
    · exact ha hh
    · exact hb hh
  rw [TM.step, if_neg hnh, TM.step, if_neg hnh2]
  generalize hδ : M2.δ q2 g = δq
  obtain ⟨s, a, d⟩ := δq
  simp only [hδ, seqBranch]
  exact (seqBranch_move_comm_inr M1 M2 eA eR hblank s l a r d).symm

end Branch

/-! ## 3. 分流机的整段 run -/

section RunBranch

variable {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2]
variable (M1 : TM Q1 Γ) (M2 : TM Q2 Γ) (eA eR : Q2)

/-- 前段整段搬运：`M1` 沿途不进自己的接受/拒绝态，分流机就是 `M1` 的镜像。 -/
theorem seqBranch_run_inl (c : Cfg Q1 Γ) (k : ℕ)
    (h : ∀ j, j < k → (M1.run j c).state ≠ M1.accept ∧ (M1.run j c).state ≠ M1.reject) :
    (seqBranch M1 M2 eA eR).run k (mapSt Sum.inl c) = mapSt Sum.inl (M1.run k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    have hk := h 0 (by omega)
    have hshift : ∀ j, j < k →
        (M1.run j (M1.step c)).state ≠ M1.accept ∧
          (M1.run j (M1.step c)).state ≠ M1.reject := by
      intro j hj
      have := h (j + 1) (by omega)
      simpa [TM.run] using this
    show (seqBranch M1 M2 eA eR).run k ((seqBranch M1 M2 eA eR).step (mapSt Sum.inl c)) = _
    rw [show (seqBranch M1 M2 eA eR).step (mapSt Sum.inl c) = mapSt Sum.inl (M1.step c) from
      seqBranch_step_inl M1 M2 eA eR hk.1 hk.2 c.left c.head c.right]
    rw [ih (M1.step c) hshift]
    rfl

/-- `M1` 跑到接受态后：一步进 `eA`，再一步跑 `M2`，共 `k+1+1` 步。 -/
theorem seqBranch_run_bridgeA (hblank : M1.blank = M2.blank) (c0 : Cfg Q1 Γ) (k : ℕ)
    (h1 : ∀ j, j < k → (M1.run j c0).state ≠ M1.accept ∧ (M1.run j c0).state ≠ M1.reject)
    (hacc : (M1.run k c0).state = M1.accept)
    (heA1 : eA ≠ M2.accept) (heA2 : eA ≠ M2.reject) :
    (seqBranch M1 M2 eA eR).run (k + 1 + 1) (mapSt Sum.inl c0) =
      mapSt Sum.inr (M2.run 1 ⟨eA, (M1.run k c0).left, (M1.run k c0).head,
        (M1.run k c0).right⟩) := by
  have hk := seqBranch_run_inl M1 M2 eA eR c0 k h1
  have hbridge : (seqBranch M1 M2 eA eR).step (mapSt Sum.inl (M1.run k c0)) =
      Cfg.mk (Sum.inr eA) (M1.run k c0).left (M1.run k c0).head (M1.run k c0).right := by
    rw [show mapSt Sum.inl (M1.run k c0) =
      Cfg.mk (Sum.inl M1.accept) (M1.run k c0).left (M1.run k c0).head
        (M1.run k c0).right from by
        simp only [mapSt]
        rw [hacc]]
    exact seqBranch_step_bridgeA M1 M2 eA eR _ _ _
  rw [show k + 1 + 1 = (k + 1) + 1 from by omega, TM.run_add (m := k + 1) (n := 1)]
  rw [show k + 1 = k + 1 from rfl, TM.run_add (m := k) (n := 1), hk]
  rw [show (seqBranch M1 M2 eA eR).run 1 (mapSt Sum.inl (M1.run k c0)) =
      Cfg.mk (Sum.inr eA) (M1.run k c0).left (M1.run k c0).head (M1.run k c0).right from hbridge]
  show (seqBranch M1 M2 eA eR).step
      ⟨Sum.inr eA, (M1.run k c0).left, (M1.run k c0).head, (M1.run k c0).right⟩ = _
  rw [seqBranch_step_inr M1 M2 eA eR hblank heA1 heA2]
  rfl

/-- `M1` 跑到拒绝态后：一步进 `eR`，再一步跑 `M2`，共 `k+1+1` 步。 -/
theorem seqBranch_run_bridgeR (hne : M1.accept ≠ M1.reject) (hblank : M1.blank = M2.blank)
    (c0 : Cfg Q1 Γ) (k : ℕ)
    (h1 : ∀ j, j < k → (M1.run j c0).state ≠ M1.accept ∧ (M1.run j c0).state ≠ M1.reject)
    (hrej : (M1.run k c0).state = M1.reject)
    (heR1 : eR ≠ M2.accept) (heR2 : eR ≠ M2.reject) :
    (seqBranch M1 M2 eA eR).run (k + 1 + 1) (mapSt Sum.inl c0) =
      mapSt Sum.inr (M2.run 1 ⟨eR, (M1.run k c0).left, (M1.run k c0).head,
        (M1.run k c0).right⟩) := by
  have hk := seqBranch_run_inl M1 M2 eA eR c0 k h1
  have hbridge : (seqBranch M1 M2 eA eR).step (mapSt Sum.inl (M1.run k c0)) =
      Cfg.mk (Sum.inr eR) (M1.run k c0).left (M1.run k c0).head (M1.run k c0).right := by
    rw [show mapSt Sum.inl (M1.run k c0) =
      Cfg.mk (Sum.inl M1.reject) (M1.run k c0).left (M1.run k c0).head
        (M1.run k c0).right from by
        simp only [mapSt]
        rw [hrej]]
    exact seqBranch_step_bridgeR M1 M2 eA eR hne _ _ _
  rw [show k + 1 + 1 = (k + 1) + 1 from by omega, TM.run_add (m := k + 1) (n := 1)]
  rw [show k + 1 = k + 1 from rfl, TM.run_add (m := k) (n := 1), hk]
  rw [show (seqBranch M1 M2 eA eR).run 1 (mapSt Sum.inl (M1.run k c0)) =
      Cfg.mk (Sum.inr eR) (M1.run k c0).left (M1.run k c0).head (M1.run k c0).right from hbridge]
  show (seqBranch M1 M2 eA eR).step
      ⟨Sum.inr eR, (M1.run k c0).left, (M1.run k c0).head, (M1.run k c0).right⟩ = _
  rw [seqBranch_step_inr M1 M2 eA eR hblank heR1 heR2]
  rfl

end RunBranch

/-! ## 4. 拒绝侧的 `hangHalt` 终点（`AskSingle` 只交了接受侧） -/

/-- `hangHalt_run` 的拒绝版：子机 `b` 步后停在**拒绝**态 ⇒ `hangHalt` 落进自己的 `Ctl.rej`。
（`AskSingle` 只有接受版；本文件补上拒绝版，分流写回要用。） -/
theorem hangHalt_run_rej {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
    (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (hbl : M.blank = S.blank) (x : List Bool)
    (t k b : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hne : S.accept ≠ S.reject)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hbrej : ∀ r' : List Γ, (S.run b ⟨S.start, [], M.blank, r'⟩).state = S.reject) :
    ∃ r' : List Γ,
      (hangHalt M ask S).run (t + 1 + (k + 2) + (1 + b + 1)) ((hangHalt M ask S).init x)
        = ⟨Sum.inr Ctl.rej, (S.run b ⟨S.start, [], M.blank, r'⟩).left,
            (S.run b ⟨S.start, [], M.blank, r'⟩).head,
            (S.run b ⟨S.start, [], M.blank, r'⟩).right⟩ := by
  obtain ⟨r', hpre⟩ := hangHalt_pre_run M ask S hbl x t k h hask hacc hrej hbuf hlen hhead
  refine ⟨r', ?_⟩
  rw [show t + 1 + (k + 2) + (1 + b + 1) = (t + 1 + (k + 2)) + (1 + b + 1) by omega,
    TM.run_add, hpre]
  rw [show 1 + b + 1 = (1 + b) + 1 by omega,
    AskHang.run_succ (M := hangHalt M ask S) (1 + b),
    run_dispatch_sub M ask S hbl r' b (hb r'), hbrej r', step_reject M ask S hne]

/-! ## 5. 一问（分流版）：`askRoundB = seqBranch hangHalt writeAnsB` -/

/-- **分流一问**：子机接受 ⇒ 从 `WB.entryT` 写回；子机拒绝 ⇒ 从 `WB.entryF` 写回。 -/
def askRoundB {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
    (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (tru fal : Γ) : TM ((Q ⊕ Ctl Qs) ⊕ WB) Γ :=
  seqBranch (hangHalt M ask S) (writeAnsB tru fal M.blank) WB.entryT WB.entryF

theorem askRoundB_init {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
    (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (tru fal : Γ) (x : List Bool) :
    (askRoundB M ask S tru fal).init x = mapSt Sum.inl ((hangHalt M ask S).init x) := by
  cases x <;> rfl

/-- **接受 ⇒ 写 `tru`**：子机 `b` 步后接受，则 `askRoundB` 一步写回头格为 `tru`。 -/
theorem askRoundB_run_accept {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
    (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (tru fal : Γ)
    (hbl : M.blank = S.blank) (x : List Bool) (t k b : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hbacc : ∀ r' : List Γ, (S.run b ⟨S.start, [], M.blank, r'⟩).state = S.accept) :
    ∃ r' : List Γ,
      (askRoundB M ask S tru fal).run (t + 1 + (k + 2) + (1 + b + 1) + 1 + 1)
          ((askRoundB M ask S tru fal).init x)
        = ⟨Sum.inr WB.done, (S.run b ⟨S.start, [], M.blank, r'⟩).left, tru,
            (S.run b ⟨S.start, [], M.blank, r'⟩).right⟩ := by
  obtain ⟨r', hrun⟩ := hangHalt_run M ask S hbl x t k b h hask hacc hrej hbuf hlen hhead hb hbacc
  refine ⟨r', ?_⟩
  have hnohalt := hangHalt_noHalt M ask S hbl x t k b h hask hacc hrej hbuf hlen hhead hb
  have haccrun : ((hangHalt M ask S).run (t + 1 + (k + 2) + (1 + b + 1))
      ((hangHalt M ask S).init x)).state = (hangHalt M ask S).accept := by
    show ((hangHalt M ask S).run (t + 1 + (k + 2) + (1 + b + 1))
      ((hangHalt M ask S).init x)).state = Sum.inr Ctl.acc
    show ((hangHalt M ask S).run (t + 1 + (k + 2) + (1 + b + 1))
      ((hangHalt M ask S).init x)).state = Sum.inr Ctl.acc
    simpa using congrArg Cfg.state hrun
  have h1 : ∀ j, j < t + 1 + (k + 2) + (1 + b + 1) →
      ((hangHalt M ask S).run j ((hangHalt M ask S).init x)).state ≠ (hangHalt M ask S).accept ∧
      ((hangHalt M ask S).run j ((hangHalt M ask S).init x)).state ≠ (hangHalt M ask S).reject := by
    intro j hj
    have hnh := hnohalt j (by omega)
    exact ⟨fun hh => hnh (Or.inl hh), fun hh => hnh (Or.inr hh)⟩
  have heA1 : WB.entryT ≠ (writeAnsB tru fal M.blank).accept := by
    show WB.entryT ≠ WB.done
    intro hh; cases hh
  have heA2 : WB.entryT ≠ (writeAnsB tru fal M.blank).reject := by
    show WB.entryT ≠ WB.bad
    intro hh; cases hh
  have hstep := seqBranch_run_bridgeA (hangHalt M ask S) (writeAnsB tru fal M.blank)
    WB.entryT WB.entryF rfl ((hangHalt M ask S).init x) (t + 1 + (k + 2) + (1 + b + 1)) h1 haccrun
    heA1 heA2
  rw [askRoundB_init]
  show (seqBranch (hangHalt M ask S) (writeAnsB tru fal M.blank) WB.entryT WB.entryF).run
    (t + 1 + (k + 2) + (1 + b + 1) + 1 + 1) (mapSt Sum.inl ((hangHalt M ask S).init x)) = _
  rw [hstep, hrun, writeAnsB_run_one_true]
  rfl

/-- **拒绝 ⇒ 写 `fal`**：子机 `b` 步后拒绝，则 `askRoundB` 一步写回头格为 `fal`。 -/
theorem askRoundB_run_reject {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
    (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (tru fal : Γ)
    (hbl : M.blank = S.blank) (x : List Bool) (t k b : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hne : S.accept ≠ S.reject)
    (hb : ∀ (r' : List Γ) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (hbrej : ∀ r' : List Γ, (S.run b ⟨S.start, [], M.blank, r'⟩).state = S.reject) :
    ∃ r' : List Γ,
      (askRoundB M ask S tru fal).run (t + 1 + (k + 2) + (1 + b + 1) + 1 + 1)
          ((askRoundB M ask S tru fal).init x)
        = ⟨Sum.inr WB.done, (S.run b ⟨S.start, [], M.blank, r'⟩).left, fal,
            (S.run b ⟨S.start, [], M.blank, r'⟩).right⟩ := by
  obtain ⟨r', hrun⟩ := hangHalt_run_rej M ask S hbl x t k b h hask hacc hrej hbuf hlen hhead hne hb hbrej
  refine ⟨r', ?_⟩
  have hnohalt := hangHalt_noHalt M ask S hbl x t k b h hask hacc hrej hbuf hlen hhead hb
  have hrejrun : ((hangHalt M ask S).run (t + 1 + (k + 2) + (1 + b + 1))
      ((hangHalt M ask S).init x)).state = (hangHalt M ask S).reject := by
    show ((hangHalt M ask S).run (t + 1 + (k + 2) + (1 + b + 1))
      ((hangHalt M ask S).init x)).state = Sum.inr Ctl.rej
    simpa using congrArg Cfg.state hrun
  have h1 : ∀ j, j < t + 1 + (k + 2) + (1 + b + 1) →
      ((hangHalt M ask S).run j ((hangHalt M ask S).init x)).state ≠ (hangHalt M ask S).accept ∧
      ((hangHalt M ask S).run j ((hangHalt M ask S).init x)).state ≠ (hangHalt M ask S).reject := by
    intro j hj
    have hnh := hnohalt j (by omega)
    exact ⟨fun hh => hnh (Or.inl hh), fun hh => hnh (Or.inr hh)⟩
  have hneEnds : (hangHalt M ask S).accept ≠ (hangHalt M ask S).reject := by
    show Sum.inr Ctl.acc ≠ Sum.inr Ctl.rej
    intro hh
    cases hh
  have heF1 : WB.entryF ≠ (writeAnsB tru fal M.blank).accept := by
    show WB.entryF ≠ WB.done
    intro hh; cases hh
  have heF2 : WB.entryF ≠ (writeAnsB tru fal M.blank).reject := by
    show WB.entryF ≠ WB.bad
    intro hh; cases hh
  have hstep := seqBranch_run_bridgeR (hangHalt M ask S) (writeAnsB tru fal M.blank)
    WB.entryT WB.entryF hneEnds rfl ((hangHalt M ask S).init x)
    (t + 1 + (k + 2) + (1 + b + 1)) h1 hrejrun heF1 heF2
  rw [askRoundB_init]
  show (seqBranch (hangHalt M ask S) (writeAnsB tru fal M.blank) WB.entryT WB.entryF).run
    (t + 1 + (k + 2) + (1 + b + 1) + 1 + 1) (mapSt Sum.inl ((hangHalt M ask S).init x)) = _
  rw [hstep, hrun, writeAnsB_run_one_false]
  rfl

/-! ## 6. 依赖引理：同一台 `askRoundB`、同一条输入、两种子机结论 ⇒ **不同**符号 -/

namespace Demo

/-- 三态母机：`0` 既是起点也是 ask 点（一步都不跑就问），`1` 接受、`2` 拒绝。 -/
def M₀ : TM (Fin 3) Bool where
  start := 0
  accept := 1
  reject := 2
  blank := false
  inp := fun b => b
  δ := fun _ c => (0, c, Dir.stay)

/-- 立即接受的子机（`start = accept = 0`）。 -/
def idleAcc : TM (Fin 2) Bool where
  start := 0
  accept := 0
  reject := 1
  blank := false
  inp := fun b => b
  δ := fun _ c => (0, c, Dir.stay)

/-- 立即拒绝的子机（`start = reject = 1`）。 -/
def idleRej : TM (Fin 2) Bool where
  start := 1
  accept := 0
  reject := 1
  blank := false
  inp := fun b => b
  δ := fun _ c => (0, c, Dir.stay)

/-- 子机「立即接受」⇒ 出口写 `true`（输入 `[true]`，7 步）。 -/
theorem run_accept_demo :
    ∃ r' : List Bool,
      (askRoundB M₀ 0 idleAcc true false).run 7
        ((askRoundB M₀ 0 idleAcc true false).init [true])
        = ⟨Sum.inr WB.done, [], true, r'⟩ := by
  obtain ⟨r', h⟩ := askRoundB_run_accept M₀ 0 idleAcc true false rfl [true] 0 0 0
    (fun i hi => absurd hi (Nat.not_lt_zero i))
    rfl (by decide) (by decide)
    (by intro a ha; rw [show (M₀.run 0 (M₀.init [true])).left = [] from by simp [TM.run, TM.init]] at ha; simp at ha)
    rfl (by decide)
    (fun r' i hi => absurd hi (Nat.not_lt_zero i))
    (fun _ => rfl)
  exact ⟨r', by simpa [TM.run] using h⟩

/-- 子机「立即拒绝」⇒ 出口写 `false`（同一条输入 `[true]`，同样 7 步）。 -/
theorem run_reject_demo :
    ∃ r' : List Bool,
      (askRoundB M₀ 0 idleRej true false).run 7
        ((askRoundB M₀ 0 idleRej true false).init [true])
        = ⟨Sum.inr WB.done, [], false, r'⟩ := by
  obtain ⟨r', h⟩ := askRoundB_run_reject M₀ 0 idleRej true false rfl [true] 0 0 0
    (fun i hi => absurd hi (Nat.not_lt_zero i))
    rfl (by decide) (by decide)
    (by intro a ha; rw [show (M₀.run 0 (M₀.init [true])).left = [] from by simp [TM.run, TM.init]] at ha; simp at ha)
    rfl (by decide)
    (by decide)
    (fun r' i hi => absurd hi (Nat.not_lt_zero i))
    (fun _ => rfl)
  exact ⟨r', by simpa [TM.run] using h⟩

end Demo

open Demo in
/-- **答案依赖查询结论**（F10 缺口的正面对照）：同一台 `askRoundB`、同一个母机 `M₀`、
**同一条输入** `[true]`、同一对符号 `true` / `false` ——
子机给「接受」时出口头格是 `true`，给「拒绝」时是 `false`。
也就是说出口符号**确实随子机结论变**（不是 `constOracle`）。 -/
theorem askRoundB_depends :
    (∃ r' : List Bool,
      (askRoundB M₀ 0 idleAcc true false).run 7
        ((askRoundB M₀ 0 idleAcc true false).init [true])
        = ⟨Sum.inr WB.done, [], true, r'⟩) ∧
    (∃ r' : List Bool,
      (askRoundB M₀ 0 idleRej true false).run 7
        ((askRoundB M₀ 0 idleRej true false).init [true])
        = ⟨Sum.inr WB.done, [], false, r'⟩) :=
  ⟨run_accept_demo, run_reject_demo⟩

open Demo in
/-- `decide` 小例：接受型子机 ⇒ 出口头格 `true`。 -/
example : ((askRoundB M₀ 0 idleAcc true false).run 7
    ((askRoundB M₀ 0 idleAcc true false).init [true])).head = true := by decide

open Demo in
/-- `decide` 小例：拒绝型子机 ⇒ 出口头格 `false`。 -/
example : ((askRoundB M₀ 0 idleRej true false).run 7
    ((askRoundB M₀ 0 idleRej true false).init [true])).head = false := by decide

end AskBranch

end PvsNP
