import PvsNP.AskRoundK

set_option synthInstance.maxSize 4000

/-!
# F19 · `k` 版整机「从 `init` 起跑」的两段

`AskRoundK` 给了 `hangHaltK` 的**子机段**闭式（`run_sub`，`t + 1` 步）与整机
`askRoundBK_run`（`t + 3` 步），但整机的起跑点还是手捏的
`⟨Sum.inl (Sum.inr (Ctl.sub c.state)), …⟩`。本文件补前两段 + 真 `init`：

1. **判机段**（`Sum.inl` 一侧）：`M` 跑 `t` 步到 `ask` ⇒ `hangHaltK` 第 `t+1` 步在 `scan`
   （`hangHaltK_step_inl` / `run_mirrorK` / `run_to_scanK`）。
2. **左扫段**（`scan` 左移）：左带长 `k` 且全非空白 ⇒ `k+2` 步到 `pending`，
   右带恰为 `left.reverse ++ head :: right`（`scan_state_leK` / `scan_run_exact`）。
3. **`ansLane.inp` 的真版**：`[NeZero k]` 下 `Fin k` 有 `0`，`ansLaneI` 给出真 `inp`，
   并证明从 `init` 一步写回（`ansLaneI_run_init`）。
4. **整机从 `init` 起跑**：`askRoundBK_from_init`，`t + k + b + 7` 步到出口。

零 sorry / 零 admit；公理只 `propext` / `Quot.sound`。
-/

namespace PvsNP

namespace AskRoundKStart

open TM
open PvsNP.AskBranch
open PvsNP.AskRoundK
open PvsNP.SeqBranchK
open PvsNP.SeqBranchK.OutWire

/-! ## 1. 判机段：`M` 跑 `t` 步到 `ask` ⇒ 1 步进 `scan` -/

section Judge

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
variable (k : ℕ) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (nout : Qs → Option (Fin k))

/-- **判机段一步 = `M` 的镜像**（`q0 ≠ ask`，且 `M` 没停机）。 -/
theorem hangHaltK_step_inl (q0 : Q) (hq : q0 ≠ ask) (l : List Γ) (g : Γ) (r : List Γ)
    (hc : ¬ M.halted ⟨q0, l, g, r⟩) :
    (hangHaltK k M ask S nout).step ⟨Sum.inl q0, l, g, r⟩ =
      mapSt Sum.inl (M.step ⟨q0, l, g, r⟩) := by
  have hnh : ¬ (hangHaltK k M ask S nout).halted ⟨Sum.inl q0, l, g, r⟩ := by
    rintro (h | h)
    · exact hc (Or.inl (Sum.inl.inj h))
    · exact hc (Or.inr (Sum.inl.inj h))
  rw [TM.step, if_neg hnh, TM.step, if_neg hc]
  rcases hδ : M.δ q0 g with ⟨q', g', d'⟩
  cases d' <;> cases l <;> cases r <;> simp [TM.move, hangHaltK, hq, hδ, mapSt]

/-- **逐字镜像**：内层前 `t` 步既不进 `ask` 也不停机 ⇒ 带子逐字相同。 -/
theorem run_mirrorK (t : ℕ) (c : Cfg Q Γ)
    (h : ∀ i < t, (M.run i c).state ≠ ask ∧ ¬ M.halted (M.run i c)) :
    (hangHaltK k M ask S nout).run t ⟨Sum.inl c.state, c.left, c.head, c.right⟩ =
      ⟨Sum.inl (M.run t c).state, (M.run t c).left, (M.run t c).head,
        (M.run t c).right⟩ := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    have h0 : c.state ≠ ask ∧ ¬ M.halted c := h 0 (by omega)
    have hshift : ∀ i < t,
        (M.run i (M.step c)).state ≠ ask ∧ ¬ M.halted (M.run i (M.step c)) := by
      intro i hi
      have := h (i + 1) (by omega)
      simpa only [TM.run] using this
    show (hangHaltK k M ask S nout).run t
      ((hangHaltK k M ask S nout).step ⟨Sum.inl c.state, c.left, c.head, c.right⟩) = _
    rw [hangHaltK_step_inl k M ask S nout c.state h0.1 c.left c.head c.right h0.2]
    exact ih (M.step c) hshift

/-- **判机段闭式**：`M` 恰在第 `t` 步进 `ask` ⇒ 第 `t+1` 步在 `scan`（带子不动）。 -/
theorem run_to_scanK (t : ℕ) (c : Cfg Q Γ)
    (h : ∀ i < t, (M.run i c).state ≠ ask ∧ ¬ M.halted (M.run i c))
    (hask : (M.run t c).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject) :
    (hangHaltK k M ask S nout).run (t + 1) ⟨Sum.inl c.state, c.left, c.head, c.right⟩ =
      ⟨Sum.inr Ctl.scan, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩ := by
  have hmir := run_mirrorK k M ask S nout t c h
  rw [TM.run_add (M := hangHaltK k M ask S nout) t 1, hmir]
  have hnh : ¬ (hangHaltK k M ask S nout).halted
      ⟨Sum.inl (M.run t c).state, (M.run t c).left, (M.run t c).head,
        (M.run t c).right⟩ := by
    rw [hask]
    rintro (hh | hh)
    · exact hacc (Sum.inl.inj hh)
    · exact hrej (Sum.inl.inj hh)
  have hδ : (hangHaltK k M ask S nout).δ (Sum.inl (M.run t c).state)
        (M.run t c).head = (Sum.inr Ctl.scan, (M.run t c).head, Dir.stay) := by
    simp only [hangHaltK, hask, ↓reduceIte]
  show (hangHaltK k M ask S nout).step
      ⟨Sum.inl (M.run t c).state, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩ =
    ⟨Sum.inr Ctl.scan, (M.run t c).left, (M.run t c).head, (M.run t c).right⟩
  rw [TM.step, if_neg hnh, hδ]
  rfl

/-! ## 2. 左扫段：`k+2` 步到 `pending` -/

/-- 扫描段「原地」：从 `scan` 起、`k+1` 步内状态仍是 `scan`。 -/
theorem scan_state_leK (l : List Γ) (g : Γ) (r : List Γ)
    (hl : ∀ a ∈ l, a ≠ M.blank) (hg : g ≠ M.blank) :
    ∀ j ≤ l.length + 1,
      ((hangHaltK k M ask S nout).run j ⟨Sum.inr Ctl.scan, l, g, r⟩).state
        = Sum.inr Ctl.scan := by
  induction l generalizing g r with
  | nil =>
    intro j hj
    have hj' : j ≤ 1 := by simpa using hj
    rcases Nat.eq_or_lt_of_le hj' with heq | hlt
    · subst heq
      show ((hangHaltK k M ask S nout).step ⟨Sum.inr Ctl.scan, [], g, r⟩).state
        = Sum.inr Ctl.scan
      rw [TM.step, if_neg (by simp [TM.halted, hangHaltK])]
      simp [hangHaltK, hg, TM.move]
    · have hj0 : j = 0 := by omega
      subst hj0
      rfl
  | cons b l ih =>
    intro j hj
    have hb : b ≠ M.blank := hl b (by simp)
    have hl' : ∀ a ∈ l, a ≠ M.blank := fun a ha => hl a (by simp [ha])
    cases j with
    | zero => rfl
    | succ j' =>
      have hstep : (hangHaltK k M ask S nout).step ⟨Sum.inr Ctl.scan, b :: l, g, r⟩
          = ⟨Sum.inr Ctl.scan, l, b, g :: r⟩ := by
        have hδ : (hangHaltK k M ask S nout).δ (Sum.inr Ctl.scan) g
            = (Sum.inr Ctl.scan, g, Dir.left) := by
          simp only [hangHaltK, hg, ↓reduceIte]
        rw [TM.step, if_neg (by simp [TM.halted, hangHaltK]), hδ]
        simp [TM.move]
      show ((hangHaltK k M ask S nout).run j'
          ((hangHaltK k M ask S nout).step ⟨Sum.inr Ctl.scan, b :: l, g, r⟩)).state
        = Sum.inr Ctl.scan
      rw [hstep]
      exact ih b (g :: r) hl' hb j' (by simp only [List.length_cons] at hj ⊢; omega)

/-- **左扫段闭式**：左带全非空白 ⇒ `k+2` 步后停在 `pending`，
右带恰为 `l.reverse ++ g :: r`。 -/
theorem scan_run_exact (l : List Γ) (g : Γ) (r : List Γ)
    (hl : ∀ a ∈ l, a ≠ M.blank) (hg : g ≠ M.blank) :
    (hangHaltK k M ask S nout).run (l.length + 2) ⟨Sum.inr Ctl.scan, l, g, r⟩ =
      ⟨Sum.inr Ctl.pending, [], M.blank, l.reverse ++ g :: r⟩ := by
  induction l generalizing g r with
  | nil =>
    have h1 : (hangHaltK k M ask S nout).step ⟨Sum.inr Ctl.scan, [], g, r⟩
        = ⟨Sum.inr Ctl.scan, [], M.blank, g :: r⟩ := by
      have hδ : (hangHaltK k M ask S nout).δ (Sum.inr Ctl.scan) g
          = (Sum.inr Ctl.scan, g, Dir.left) := by
        simp only [hangHaltK, hg, ↓reduceIte]
      rw [TM.step, if_neg (by simp [TM.halted, hangHaltK]), hδ]
      simp [TM.move, hangHaltK]
    have h2 : (hangHaltK k M ask S nout).step ⟨Sum.inr Ctl.scan, [], M.blank, g :: r⟩
        = ⟨Sum.inr Ctl.pending, [], M.blank, g :: r⟩ := by
      have hδ : (hangHaltK k M ask S nout).δ (Sum.inr Ctl.scan) M.blank
          = (Sum.inr Ctl.pending, M.blank, Dir.stay) := by
        simp only [hangHaltK, ↓reduceIte]
      rw [TM.step, if_neg (by simp [TM.halted, hangHaltK]), hδ]
      rfl
    show (hangHaltK k M ask S nout).run 2 ⟨Sum.inr Ctl.scan, [], g, r⟩ = _
    show (hangHaltK k M ask S nout).run 1
      ((hangHaltK k M ask S nout).step ⟨Sum.inr Ctl.scan, [], g, r⟩) = _
    rw [h1]
    show (hangHaltK k M ask S nout).step ⟨Sum.inr Ctl.scan, [], M.blank, g :: r⟩ = _
    rw [h2]
    simp
  | cons b l ih =>
    have hb : b ≠ M.blank := hl b (by simp)
    have hl' : ∀ a ∈ l, a ≠ M.blank := fun a ha => hl a (by simp [ha])
    have h1 : (hangHaltK k M ask S nout).step ⟨Sum.inr Ctl.scan, b :: l, g, r⟩
        = ⟨Sum.inr Ctl.scan, l, b, g :: r⟩ := by
      have hδ : (hangHaltK k M ask S nout).δ (Sum.inr Ctl.scan) g
          = (Sum.inr Ctl.scan, g, Dir.left) := by
        simp only [hangHaltK, hg, ↓reduceIte]
      rw [TM.step, if_neg (by simp [TM.halted, hangHaltK]), hδ]
      simp [TM.move]
    rw [show (b :: l).length + 2 = (l.length + 2) + 1 from by simp]
    rw [show (hangHaltK k M ask S nout).run ((l.length + 2) + 1)
          ⟨Sum.inr Ctl.scan, b :: l, g, r⟩
        = (hangHaltK k M ask S nout).run (l.length + 2)
            ((hangHaltK k M ask S nout).step ⟨Sum.inr Ctl.scan, b :: l, g, r⟩) from rfl]
    rw [h1, ih b (g :: r) hl' hb]
    simp [List.reverse_cons]

/-- **检测段闭式（`hangHaltK` 版）**：从 `init` 起 `t+1+(k+2)` 步停在 `pending`，
右带恰为检测前内层格局的 `left.reverse ++ head :: right`。 -/
theorem pre_run (hbl : M.blank = S.blank) (x : List Bool) (t : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank) :
    (hangHaltK k M ask S nout).run (t + 1 + (k + 2)) ((hangHaltK k M ask S nout).init x) =
      ⟨Sum.inr Ctl.pending, [], M.blank,
        (M.run t (M.init x)).left.reverse ++ (M.run t (M.init x)).head ::
          (M.run t (M.init x)).right⟩ := by
  have hinit : (hangHaltK k M ask S nout).init x =
      ⟨Sum.inl (M.init x).state, (M.init x).left, (M.init x).head, (M.init x).right⟩ := by
    cases x <;> rfl
  rw [hinit, TM.run_add (M := hangHaltK k M ask S nout) (t + 1) (k + 2),
    run_to_scanK k M ask S nout t (M.init x) h hask hacc hrej,
    show k + 2 = (M.run t (M.init x)).left.length + 2 from by omega]
  exact scan_run_exact k M ask S nout _ _ _ hbuf hhead

end Judge

/-! ## 3. `ansLane` 的真输入版（`[NeZero k]`） -/

section AnsLaneInit

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Qs]
variable {k : ℕ} (v : Fin k → Γ) (blank : Γ) (i0 : Fin k)

/-- `ansLane` 的真输入版：`inp` 给出「0 号答案」`v 0`（`NeZero k` 保证 `0 : Fin k` 存在），
其余字段逐字同 `ansLane`。 -/
def ansLaneI [NeZero k] : TM (Q ⊕ Ctl k Qs) Γ where
  start := Sum.inr (Ctl.out i0)
  accept := Sum.inr Ctl.pending
  reject := Sum.inr Ctl.scan
  blank := blank
  inp := fun _ => v ⟨0, NeZero.pos k⟩
  δ q g :=
    match q with
    | Sum.inr (Ctl.out i) => (Sum.inr Ctl.pending, v i, Dir.stay)
    | Sum.inr Ctl.pending => (Sum.inr Ctl.pending, g, Dir.stay)
    | Sum.inr Ctl.scan => (Sum.inr Ctl.scan, g, Dir.stay)
    | _ => (q, g, Dir.stay)

/-- 入口一步写回（`ansLaneI` 版）。 -/
theorem ansLaneI_step_entry [NeZero k] (i : Fin k) (l : List Γ) (g : Γ) (r : List Γ) :
    (ansLaneI (Q := Q) (Qs := Qs) v blank i0).step ⟨Sum.inr (Ctl.out i), l, g, r⟩ =
      ⟨Sum.inr (Ctl.pending : Ctl k Qs), l, v i, r⟩ := by
  have hnh : ¬ (ansLaneI (Q := Q) (Qs := Qs) v blank i0).halted
      ⟨Sum.inr (Ctl.out i), l, g, r⟩ := by
    simp [TM.halted, ansLaneI]
  rw [TM.step, if_neg hnh]
  simp [ansLaneI, TM.move]

/-- **真 `init`**：`[NeZero k]` 下从 `ansLaneI.init (b :: bs)` 起一步就写回（头格 `v i0`）。 -/
theorem ansLaneI_run_init [NeZero k] (b : Bool) (bs : List Bool) :
    (ansLaneI (Q := Q) (Qs := Qs) v blank i0).run 1
        ((ansLaneI (Q := Q) (Qs := Qs) v blank i0).init (b :: bs)) =
      ⟨Sum.inr Ctl.pending, [], v i0, bs.map (fun _ => v ⟨0, NeZero.pos k⟩)⟩ := by
  show (ansLaneI (Q := Q) (Qs := Qs) v blank i0).step
      ((ansLaneI (Q := Q) (Qs := Qs) v blank i0).init (b :: bs)) = _
  show (ansLaneI (Q := Q) (Qs := Qs) v blank i0).step
      ⟨Sum.inr (Ctl.out i0), [], v ⟨0, NeZero.pos k⟩,
        bs.map (fun _ => v ⟨0, NeZero.pos k⟩)⟩ = _
  rw [ansLaneI_step_entry]

end AnsLaneInit

/-! ## 4. 整机从 `init` 起跑 -/

section FromInit

variable {Q Γ Qs : Type} [DecidableEq Q] [DecidableEq Γ] [DecidableEq Qs]
variable (k : ℕ) (M : TM Q Γ) (ask : Q) (S : TM Qs Γ) (nout : Qs → Option (Fin k))
variable (v : Fin k → Γ) (i0 : Fin k)

/-- 交接带的子机起始格局：头在全空白格、右带 = 交接块 `z`。 -/
def c0 (z : List Γ) : Cfg Qs Γ := ⟨S.start, [], M.blank, z⟩


/-- 检测段出口的右带（由判机 `M` 在第 `t` 步的格局决定）。 -/
def zOf (x : List Bool) (t : ℕ) : List Γ :=
  (M.run t (M.init x)).left.reverse ++ (M.run t (M.init x)).head :: (M.run t (M.init x)).right

/-- `pending` 一步 = 起子机 `S.start`（带子不动）。 -/
theorem hangHaltK_step_pending (l : List Γ) (g : Γ) (r : List Γ) :
    (hangHaltK k M ask S nout).step ⟨Sum.inr Ctl.pending, l, g, r⟩ =
      ⟨Sum.inr (Ctl.sub S.start), l, g, r⟩ := by
  have hnh : ¬ (hangHaltK k M ask S nout).halted ⟨Sum.inr Ctl.pending, l, g, r⟩ := by
    simp [TM.halted, hangHaltK]
  rw [TM.step, if_neg hnh]
  simp [hangHaltK, TM.move]

/-- **整机检测段**：从 `init` 起 `t+1+(k+2)` 步到「`hangHaltK` 在 `pending`」的嵌入格局。 -/
theorem askRoundBK_pre_run (hbl : M.blank = S.blank) (x : List Bool) (t : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank) :
    (askRoundBK k M ask S nout v i0).run (t + 1 + (k + 2))
        ((askRoundBK k M ask S nout v i0).init x) =
      ⟨Sum.inl (Sum.inr Ctl.pending), [], M.blank, zOf M x t⟩ := by
  have hinit : (hangHaltK k M ask S nout).init x =
      ⟨Sum.inl (M.init x).state, (M.init x).left, (M.init x).head, (M.init x).right⟩ := by
    cases x <;> rfl
  -- 判机段（`j ≤ t`）：逐字镜像
  have hle : ∀ j, j ≤ t →
      (hangHaltK k M ask S nout).run j ((hangHaltK k M ask S nout).init x) =
        ⟨Sum.inl ((M.run j (M.init x)).state), (M.run j (M.init x)).left,
          (M.run j (M.init x)).head, (M.run j (M.init x)).right⟩ := by
    intro j hj
    rw [hinit]
    exact run_mirrorK k M ask S nout j (M.init x) (fun i hi => h i (by omega))
  -- 扫描段（`t < j < t+1+(k+2)`）：恒在 `scan`
  have hsc : ∀ j, t + 1 ≤ j → j < t + 1 + (k + 2) →
      ((hangHaltK k M ask S nout).run j ((hangHaltK k M ask S nout).init x)).state
        = Sum.inr Ctl.scan := by
    intro j hj1 hj2
    obtain ⟨j', rfl⟩ : ∃ j', j = (t + 1) + j' := ⟨j - (t + 1), by omega⟩
    rw [hinit, TM.run_add (M := hangHaltK k M ask S nout) (t + 1) j',
      run_to_scanK k M ask S nout t (M.init x) h hask hacc hrej]
    exact scan_state_leK k M ask S nout _ _ _ hbuf hhead j' (by omega)
  have hroute : ∀ j, j < t + 1 + (k + 2) →
      routeOut (Q := Q) (Qs := Qs) (k := k)
        (((hangHaltK k M ask S nout).run j
          ((hangHaltK k M ask S nout).init x)).state) = none := by
    intro j hj
    by_cases hjt : j ≤ t
    · rw [hle j hjt]
      rfl
    · have hj1 : t + 1 ≤ j := by omega
      rw [hsc j hj1 hj]
      rfl
  have hnh : ∀ j, j < t + 1 + (k + 2) →
      (((hangHaltK k M ask S nout).run j
          ((hangHaltK k M ask S nout).init x)).state ≠ (hangHaltK k M ask S nout).accept ∧
        ((hangHaltK k M ask S nout).run j
          ((hangHaltK k M ask S nout).init x)).state ≠ (hangHaltK k M ask S nout).reject) := by
    intro j hj
    by_cases hjt : j ≤ t
    · rw [hle j hjt]
      have hacc_j : (M.run j (M.init x)).state ≠ M.accept := by
        rcases Nat.lt_or_eq_of_le hjt with hlt | heq
        · exact fun hh => (h j hlt).2 (Or.inl hh)
        · subst heq; rw [hask]; exact hacc
      have hrej_j : (M.run j (M.init x)).state ≠ M.reject := by
        rcases Nat.lt_or_eq_of_le hjt with hlt | heq
        · exact fun hh => (h j hlt).2 (Or.inr hh)
        · subst heq; rw [hask]; exact hrej
      exact ⟨fun hh => hacc_j (Sum.inl.inj hh), fun hh => hrej_j (Sum.inl.inj hh)⟩
    · have hj1 : t + 1 ≤ j := by omega
      rw [hsc j hj1 hj]
      exact ⟨fun hh => Sum.inr_ne_inl hh, fun hh => Sum.inr_ne_inl hh⟩
  rw [askRoundBK_init]
  show (seqBranchK k (hangHaltK k M ask S nout)
      (fun _ => ansLane (Q := Q) (Qs := Qs) v M.blank i0)
      (routeOut (Q := Q) (Qs := Qs) (k := k))
      (fun i => Sum.inr (Ctl.out i)) i0).run (t + 1 + (k + 2))
      (mapSt Sum.inl ((hangHaltK k M ask S nout).init x)) =
    ⟨Sum.inl (Sum.inr Ctl.pending), [], M.blank, zOf M x t⟩
  rw [run_inl k (hangHaltK k M ask S nout)
      (fun _ => ansLane (Q := Q) (Qs := Qs) v M.blank i0)
      (routeOut (Q := Q) (Qs := Qs) (k := k))
      (fun i => Sum.inr (Ctl.out i)) i0
      ((hangHaltK k M ask S nout).init x) (t + 1 + (k + 2)) hroute hnh,
    pre_run k M ask S nout hbl x t h hask hacc hrej hbuf hlen hhead]
  rfl

/-- **整机挂机段**：从「`hangHaltK` 在 `pending`」起 `b + 4` 步到出口
（`pending → sub` 1 步 + 子机 `b+1` 步 + 派发 1 步 + 写回 1 步）。 -/
theorem askRoundBK_pending_run (hbl : M.blank = S.blank)
    (hnA : ∀ qs, nout qs = none → qs ≠ S.accept)
    (hnR : ∀ qs, nout qs = none → qs ≠ S.reject)
    (z : List Γ) (b : ℕ) (i : Fin k)
    (hnone : ∀ j, j < b → nout ((S.run j (c0 M S z)).state) = none)
    (hsome : nout ((S.run b (c0 M S z)).state) = some i) :
    (askRoundBK k M ask S nout v i0).run (b + 4)
        ⟨Sum.inl (Sum.inr Ctl.pending), [], M.blank, z⟩ =
      ⟨Sum.inr (i, (Sum.inr (Ctl.pending : Ctl k Qs))),
        (S.run b (c0 M S z)).left, v i,
        (S.run b (c0 M S z)).right⟩ := by
  -- ① `pending → sub S.start`
  have h1 : (askRoundBK k M ask S nout v i0).run 1
      ⟨Sum.inl (Sum.inr Ctl.pending), [], M.blank, z⟩ =
      ⟨Sum.inl (Sum.inr (Ctl.sub S.start)), [], M.blank, z⟩ := by
    show (seqBranchK k (hangHaltK k M ask S nout)
      (fun _ => ansLane (Q := Q) (Qs := Qs) v M.blank i0)
      (routeOut (Q := Q) (Qs := Qs) (k := k))
      (fun i => Sum.inr (Ctl.out i)) i0).step
      ⟨Sum.inl (Sum.inr Ctl.pending), [], M.blank, z⟩ = _
    rw [step_inl k (hangHaltK k M ask S nout)
      (fun _ => ansLane (Q := Q) (Qs := Qs) v M.blank i0)
      (routeOut (Q := Q) (Qs := Qs) (k := k))
      (fun i => Sum.inr (Ctl.out i)) i0 (q := Sum.inr Ctl.pending) rfl
      (by simp [hangHaltK]) (by simp [hangHaltK]),
      hangHaltK_step_pending]
    rfl
  -- ② 子机 `b + 1` 步（`b` 步镜像 + `1` 步打标签）
  have hsub : (askRoundBK k M ask S nout v i0).run (b + 1)
      ⟨Sum.inl (Sum.inr (Ctl.sub S.start)), [], M.blank, z⟩ =
      ⟨Sum.inl (Sum.inr (Ctl.out i)),
        (S.run b (c0 M S z)).left,
        (S.run b (c0 M S z)).head,
        (S.run b (c0 M S z)).right⟩ := by
    have hroute : ∀ j, j < b + 1 →
        routeOut (Q := Q) (Qs := Qs) (k := k)
          (((hangHaltK k M ask S nout).run j
            (⟨Sum.inr (Ctl.sub S.start), [], M.blank, z⟩ :
              Cfg (Q ⊕ Ctl k Qs) Γ)).state) = none := by
      intro j hj
      rw [show ((hangHaltK k M ask S nout).run j
            (⟨Sum.inr (Ctl.sub S.start), [], M.blank, z⟩ :
              Cfg (Q ⊕ Ctl k Qs) Γ)).state
          = Sum.inr (Ctl.sub ((S.run j (c0 M S z)).state)) from
        congrArg Cfg.state (run_sub_prefix k M ask S nout hbl hnA hnR b hnone j (by omega))]
      rfl
    have hnh : ∀ j, j < b + 1 →
        (((hangHaltK k M ask S nout).run j
            (⟨Sum.inr (Ctl.sub S.start), [], M.blank, z⟩ :
              Cfg (Q ⊕ Ctl k Qs) Γ)).state ≠ (hangHaltK k M ask S nout).accept ∧
          ((hangHaltK k M ask S nout).run j
            (⟨Sum.inr (Ctl.sub S.start), [], M.blank, z⟩ :
              Cfg (Q ⊕ Ctl k Qs) Γ)).state ≠ (hangHaltK k M ask S nout).reject) :=
      fun j hj => run_sub_not_halted k M ask S nout hbl hnA hnR b hnone j hj
    show (seqBranchK k (hangHaltK k M ask S nout)
      (fun _ => ansLane (Q := Q) (Qs := Qs) v M.blank i0)
      (routeOut (Q := Q) (Qs := Qs) (k := k))
      (fun i => Sum.inr (Ctl.out i)) i0).run (b + 1)
      (mapSt Sum.inl (⟨Sum.inr (Ctl.sub S.start), [], M.blank, z⟩ :
        Cfg (Q ⊕ Ctl k Qs) Γ)) = _
    rw [run_inl k (hangHaltK k M ask S nout)
      (fun _ => ansLane (Q := Q) (Qs := Qs) v M.blank i0)
      (routeOut (Q := Q) (Qs := Qs) (k := k))
      (fun i => Sum.inr (Ctl.out i)) i0
      (⟨Sum.inr (Ctl.sub S.start), [], M.blank, z⟩ : Cfg (Q ⊕ Ctl k Qs) Γ) (b + 1) hroute hnh]
    show mapSt Sum.inl ((hangHaltK k M ask S nout).run (b + 1)
      (⟨Sum.inr (Ctl.sub (c0 M S z).state), (c0 M S z).left, (c0 M S z).head,
        (c0 M S z).right⟩ : Cfg (Q ⊕ Ctl k Qs) Γ)) = _
    rw [run_sub k M ask S nout hbl hnA hnR b hnone hsome]
    rfl
  -- ③ 派发：`out i → 第 i 路`
  have h3 : (askRoundBK k M ask S nout v i0).run (b + 2)
      ⟨Sum.inl (Sum.inr (Ctl.sub S.start)), [], M.blank, z⟩ =
      ⟨Sum.inr (i, Sum.inr (Ctl.out i)),
        (S.run b (c0 M S z)).left,
        (S.run b (c0 M S z)).head,
        (S.run b (c0 M S z)).right⟩ := by
    rw [show b + 2 = (b + 1) + 1 by omega,
      TM.run_add (M := askRoundBK k M ask S nout v i0) (b + 1) 1, hsub]
    show (askRoundBK k M ask S nout v i0).step
      ⟨Sum.inl (Sum.inr (Ctl.out i)),
        (S.run b (c0 M S z)).left,
        (S.run b (c0 M S z)).head,
        (S.run b (c0 M S z)).right⟩ = _
    show (seqBranchK k (hangHaltK k M ask S nout)
      (fun _ => ansLane (Q := Q) (Qs := Qs) v M.blank i0)
      (routeOut (Q := Q) (Qs := Qs) (k := k))
      (fun i => Sum.inr (Ctl.out i)) i0).step
      ⟨Sum.inl (Sum.inr (Ctl.out i)),
        (S.run b (c0 M S z)).left,
        (S.run b (c0 M S z)).head,
        (S.run b (c0 M S z)).right⟩ = _
    rw [wire_out_step k M ask S nout
      (fun _ => ansLane (Q := Q) (Qs := Qs) v M.blank i0)
      (fun i => Sum.inr (Ctl.out i)) i0 i]
  -- ④ 写回 `v i`
  rw [show b + 4 = (b + 3) + 1 by omega,
    TM.run_add (M := askRoundBK k M ask S nout v i0) (b + 3) 1,
    show b + 3 = 1 + (b + 2) by omega,
    TM.run_add (M := askRoundBK k M ask S nout v i0) 1 (b + 2), h1, h3]
  show (askRoundBK k M ask S nout v i0).step
      ⟨Sum.inr (i, Sum.inr (Ctl.out i)),
        (S.run b (c0 M S z)).left,
        (S.run b (c0 M S z)).head,
        (S.run b (c0 M S z)).right⟩ = _
  show (seqBranchK k (hangHaltK k M ask S nout)
      (fun _ => ansLane (Q := Q) (Qs := Qs) v M.blank i0)
      (routeOut (Q := Q) (Qs := Qs) (k := k))
      (fun i => Sum.inr (Ctl.out i)) i0).step
      ⟨Sum.inr (i, Sum.inr (Ctl.out i)),
        (S.run b (c0 M S z)).left,
        (S.run b (c0 M S z)).head,
        (S.run b (c0 M S z)).right⟩ = _
  rw [step_lane k (hangHaltK k M ask S nout)
    (fun _ => ansLane (Q := Q) (Qs := Qs) v M.blank i0)
    (routeOut (Q := Q) (Qs := Qs) (k := k))
    (fun i => Sum.inr (Ctl.out i)) i0 i rfl
    (fun h => by cases h) (fun h => by cases h)]
  show mapSt (laneMap i) ((ansLane (Q := Q) (Qs := Qs) v M.blank i0).step
    ⟨Sum.inr (Ctl.out i),
      (S.run b (c0 M S z)).left,
      (S.run b (c0 M S z)).head,
      (S.run b (c0 M S z)).right⟩) = _
  rw [ansLane_step_entry]
  rfl

/-- **整机从 `init` 起跑**：检测段 `t+1+(k+2)` + 挂机段 `b+4` = `t + k + b + 7` 步。 -/
theorem askRoundBK_from_init (hbl : M.blank = S.blank) (x : List Bool) (t : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = k)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hnA : ∀ qs, nout qs = none → qs ≠ S.accept)
    (hnR : ∀ qs, nout qs = none → qs ≠ S.reject)
    (b : ℕ) (i : Fin k)
    (hnone : ∀ j, j < b →
      nout ((S.run j (c0 M S
        (zOf M x t))).state) = none)
    (hsome : nout ((S.run b (c0 M S
        (zOf M x t))).state) = some i) :
    (askRoundBK k M ask S nout v i0).run (t + k + b + 7)
        ((askRoundBK k M ask S nout v i0).init x) =
      ⟨Sum.inr (i, (Sum.inr (Ctl.pending : Ctl k Qs))),
        (S.run b (c0 M S
          (zOf M x t))).left, v i,
        (S.run b (c0 M S
          (zOf M x t))).right⟩ := by
  rw [show t + k + b + 7 = (t + 1 + (k + 2)) + (b + 4) by omega,
    TM.run_add (M := askRoundBK k M ask S nout v i0) (t + 1 + (k + 2)) (b + 4),
    askRoundBK_pre_run k M ask S nout v i0 hbl x t h hask hacc hrej hbuf hlen hhead]
  exact askRoundBK_pending_run k M ask S nout v i0 hbl hnA hnR _ b i hnone hsome

end FromInit

end AskRoundKStart

end PvsNP
