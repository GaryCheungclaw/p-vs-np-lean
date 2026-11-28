import PvsNP.HeadTM

/-!
# S6 骨架：`loopWrap` —— 把「回合机」和「步钟机」接成自循环

```
        ┌──────────────────────────────┐
        │                              │
   →  inl (R 起点) ──R 跑完/接受──→  inr (C 起点)
        ↑                              │
        └── C 接受（还有余额）──────────┘
                                       │
                                  C 拒绝（余额耗尽）→ 停机
```

* 状态空间 `Q ⊕ CQ`：左半边是回合机 `R`，右半边是步钟机 `C`。
* 约定：`C.accept` = 「还要继续」，`C.reject` = 「停」。
* 本文件只做**与几何无关的管线**：抬升、单步、多步、交接、以及按轮迭代的求和定理。
  具体摆带子（步钟在哪、表在哪）留给实例化文件。
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PvsNP
namespace LoopWrap

open PvsNP HeadTM

variable {Q CQ Γ : Type} [DecidableEq Q] [DecidableEq CQ] [DecidableEq Γ]

/-- `run 1 = step`（`run` 的定义从前往后剥，用起来得换成这个说法）。 -/
theorem run_one {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    M.run 1 c = M.step c := rfl

/-- `run (n+1) = step ∘ run n`。 -/
theorem run_succ' {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    M.run (n + 1) c = M.step (M.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    show M.run (n + 1) (M.step c) = M.step (M.run (n + 1) c)
    rw [ih (M.step c)]
    simp [TM.run]

/-- 循环包装机：回合机 `R` 停在 `accept` 时把控制权交给步钟 `C`；
`C` 在 `accept` 时回到 `R` 的起点（继续下一轮），在 `reject` 时整机停机。 -/
def loopWrap (R : TM Q Γ) (C : TM CQ Γ) : TM (Q ⊕ CQ) Γ where
  start := Sum.inl R.start
  accept := Sum.inr C.reject
  reject := Sum.inr C.reject
  blank := R.blank
  inp := R.inp
  δ := fun q g =>
    match q with
    | Sum.inl qr =>
      if qr = R.accept then (Sum.inr C.start, g, Dir.stay)
      else if qr = R.reject then (Sum.inr C.reject, g, Dir.stay)
      else
        let t := R.δ qr g
        (Sum.inl t.1, t.2.1, t.2.2)
    | Sum.inr qc =>
      if qc = C.accept then (Sum.inl R.start, g, Dir.stay)
      else if qc = C.reject then (Sum.inr C.reject, g, Dir.stay)
      else
        let t := C.δ qc g
        (Sum.inr t.1, t.2.1, t.2.2)

/-- 把 `R` 的格局抬进左半边。 -/
def upL (c : Cfg Q Γ) : Cfg (Q ⊕ CQ) Γ :=
  ⟨Sum.inl c.state, c.left, c.head, c.right⟩

/-- 把 `C` 的格局抬进右半边。 -/
def upR (c : Cfg CQ Γ) : Cfg (Q ⊕ CQ) Γ :=
  ⟨Sum.inr c.state, c.left, c.head, c.right⟩

@[simp] theorem loopWrap_start (R : TM Q Γ) (C : TM CQ Γ) :
    (loopWrap R C).start = Sum.inl R.start := rfl

@[simp] theorem loopWrap_accept (R : TM Q Γ) (C : TM CQ Γ) :
    (loopWrap R C).accept = Sum.inr C.reject := rfl

@[simp] theorem loopWrap_reject (R : TM Q Γ) (C : TM CQ Γ) :
    (loopWrap R C).reject = Sum.inr C.reject := rfl

/-- 左半边从不处在停机态。 -/
theorem not_halted_upL (R : TM Q Γ) (C : TM CQ Γ) (c : Cfg Q Γ) :
    ¬ (loopWrap R C).halted (upL (CQ := CQ) c) := by
  rintro (h | h) <;> simp [loopWrap, upL] at h

/-- 右半边停机 ⟺ `C` 停在 `C.reject`（整机停机态）。 -/
theorem halted_upR_iff (R : TM Q Γ) (C : TM CQ Γ) (c : Cfg CQ Γ) :
    (loopWrap R C).halted (upR (Q := Q) c) ↔ c.state = C.reject := by
  constructor
  · rintro (h | h)
    · exact Sum.inr.inj h
    · exact Sum.inr.inj h
  · intro h
    exact Or.inl (by show Sum.inr c.state = Sum.inr C.reject; rw [h])

/-- 状态确实是 `accept` 时，抬升后的格局形状固定。 -/
theorem upL_accept (R : TM Q Γ) (C : TM CQ Γ) (c : Cfg Q Γ) (h : c.state = R.accept) :
    upL (CQ := CQ) c = ⟨Sum.inl R.accept, c.left, c.head, c.right⟩ := by
  simp [upL, h]

theorem upR_accept (R : TM Q Γ) (C : TM CQ Γ) (c : Cfg CQ Γ) (h : c.state = C.accept) :
    upR (Q := Q) c = ⟨Sum.inr C.accept, c.left, c.head, c.right⟩ := by
  simp [upR, h]

/-! ## 单步 -/

/-- `R` 未停机时，包装机在左半边就照抄 `R` 的一步。 -/
theorem step_upL (R : TM Q Γ) (C : TM CQ Γ) (c : Cfg Q Γ)
    (hacc : c.state ≠ R.accept) (hrej : c.state ≠ R.reject) :
    (loopWrap R C).step (upL (CQ := CQ) c) = upL (CQ := CQ) (R.step c) := by
  have hnh : ¬ R.halted c := by
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  have hnhW : ¬ (loopWrap R C).halted (upL (CQ := CQ) c) := not_halted_upL R C c
  simp [TM.step, TM.move, TM.halted, loopWrap, upL, hacc, hrej]
  cases hd : (R.δ c.state c.head).2.2 with
  | stay => simp [TM.move]
  | left =>
    cases c.left with
    | nil => simp [TM.move]
    | cons b l' => simp [TM.move]
  | right =>
    cases c.right with
    | nil => simp [TM.move]
    | cons b r' => simp [TM.move]

/-- `R` 停在 `accept` 时，包装机一步把控制权交给步钟起点。 -/
theorem step_accept (R : TM Q Γ) (C : TM CQ Γ) (l : List Γ) (a : Γ) (r : List Γ) :
    (loopWrap R C).step ⟨Sum.inl R.accept, l, a, r⟩ = ⟨Sum.inr C.start, l, a, r⟩ := by
  have hnh : ¬ (loopWrap R C).halted
      (⟨Sum.inl R.accept, l, a, r⟩ : Cfg (Q ⊕ CQ) Γ) := by
    rintro (h | h) <;> simp [loopWrap] at h
  rw [TM.step, if_neg hnh]
  simp [loopWrap, TM.move]

/-- `R` 未停机时多步：包装机的左半边就是 `R` 本身。 -/
theorem run_upL (R : TM Q Γ) (C : TM CQ Γ) (n : ℕ) (c : Cfg Q Γ)
    (hsafe : ∀ j < n, ¬ R.halted (R.run j c)) :
    (loopWrap R C).run n (upL (CQ := CQ) c) = upL (CQ := CQ) (R.run n c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ']
    have hnh := hsafe n (Nat.lt_succ_self n)
    have hacc : (R.run n c).state ≠ R.accept := fun h => hnh (Or.inl h)
    have hrej : (R.run n c).state ≠ R.reject := fun h => hnh (Or.inr h)
    rw [ih (fun j hj => hsafe j (Nat.lt_trans hj (Nat.lt_succ_self n))),
      step_upL R C _ hacc hrej, run_succ']

/-- `C` 未停机时，包装机在右半边照抄 `C` 的一步。 -/
theorem step_upR (R : TM Q Γ) (C : TM CQ Γ) (hbl : R.blank = C.blank) (c : Cfg CQ Γ)
    (hacc : c.state ≠ C.accept) (hrej : c.state ≠ C.reject) :
    (loopWrap R C).step (upR (Q := Q) c) = upR (Q := Q) (C.step c) := by
  have hnh : ¬ C.halted c := by
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  have hnhW : ¬ (loopWrap R C).halted (upR (Q := Q) c) := by
    rw [halted_upR_iff]
    exact hrej
  simp [TM.step, TM.move, TM.halted, loopWrap, upR, hacc, hrej]
  cases hd : (C.δ c.state c.head).2.2 with
  | stay => simp [TM.move]
  | left =>
    cases c.left with
    | nil => simp [TM.move]; exact hbl
    | cons b l' => simp [TM.move]
  | right =>
    cases c.right with
    | nil => simp [TM.move]; exact hbl
    | cons b r' => simp [TM.move]

/-- `C` 接受（还有余额）：一步回到回合机起点。
需要 `C.accept ≠ C.reject`（否则整机在这一格就已停机，继续分支根本到不了）。 -/
theorem step_continue (R : TM Q Γ) (C : TM CQ Γ) (hne : C.accept ≠ C.reject)
    (l : List Γ) (a : Γ) (r : List Γ) :
    (loopWrap R C).step ⟨Sum.inr C.accept, l, a, r⟩ = ⟨Sum.inl R.start, l, a, r⟩ := by
  have hnh : ¬ (loopWrap R C).halted
      (⟨Sum.inr C.accept, l, a, r⟩ : Cfg (Q ⊕ CQ) Γ) := by
    rintro (h | h)
    · exact hne (Sum.inr.inj h)
    · exact hne (Sum.inr.inj h)
  rw [TM.step, if_neg hnh]
  simp [loopWrap, TM.move]

/-- `C` 未停机时多步。 -/
theorem run_upR (R : TM Q Γ) (C : TM CQ Γ) (hbl : R.blank = C.blank) (n : ℕ) (c : Cfg CQ Γ)
    (hsafe : ∀ j < n, ¬ C.halted (C.run j c)) :
    (loopWrap R C).run n (upR (Q := Q) c) = upR (Q := Q) (C.run n c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ']
    have hnh := hsafe n (Nat.lt_succ_self n)
    have hacc : (C.run n c).state ≠ C.accept := fun h => hnh (Or.inl h)
    have hrej : (C.run n c).state ≠ C.reject := fun h => hnh (Or.inr h)
    rw [ih (fun j hj => hsafe j (Nat.lt_trans hj (Nat.lt_succ_self n))),
      step_upR R C hbl _ hacc hrej, run_succ']

/-! ## 一轮 -/

/-- **一轮（继续）**：`R` 从 `c` 跑 `m` 步停在自己的 `accept`，交接 1 步，
步钟 `C` 从 `c'` 跑 `k` 步停在自己的 `accept`，再 1 步回到回合机起点。 -/
theorem run_round_continue (R : TM Q Γ) (C : TM CQ Γ) (hbl : R.blank = C.blank)
    (c : Cfg Q Γ) (m k : ℕ) (c' : Cfg CQ Γ)
    (hsafeR : ∀ j < m, ¬ R.halted (R.run j c))
    (haccR : (R.run m c).state = R.accept)
    (hentry : c' = ⟨C.start, (R.run m c).left, (R.run m c).head, (R.run m c).right⟩)
    (hneC : C.accept ≠ C.reject)
    (hsafeC : ∀ j < k, ¬ C.halted (C.run j c'))
    (haccC : (C.run k c').state = C.accept) :
    (loopWrap R C).run (m + 1 + k + 1) (upL (CQ := CQ) c)
      = upL (CQ := CQ) ⟨R.start, (C.run k c').left, (C.run k c').head, (C.run k c').right⟩ := by
  subst c'
  have hR := run_upL R C m c hsafeR
  have hstep : (loopWrap R C).run 1 (upL (CQ := CQ) (R.run m c))
      = upR (Q := Q) ⟨C.start, (R.run m c).left, (R.run m c).head, (R.run m c).right⟩ := by
    rw [run_one, upL_accept R C _ haccR]
    exact step_accept R C _ _ _
  have hC := run_upR R C hbl k
    (⟨C.start, (R.run m c).left, (R.run m c).head, (R.run m c).right⟩ : Cfg CQ Γ) hsafeC
  have hfin : (loopWrap R C).run 1
      (upR (Q := Q) (C.run k ⟨C.start, (R.run m c).left, (R.run m c).head, (R.run m c).right⟩))
      = upL (CQ := CQ) ⟨R.start,
          (C.run k ⟨C.start, (R.run m c).left, (R.run m c).head, (R.run m c).right⟩).left,
          (C.run k ⟨C.start, (R.run m c).left, (R.run m c).head, (R.run m c).right⟩).head,
          (C.run k ⟨C.start, (R.run m c).left, (R.run m c).head, (R.run m c).right⟩).right⟩ := by
    rw [run_one, upR_accept R C _ haccC]
    exact step_continue R C hneC _ _ _
  calc (loopWrap R C).run (m + 1 + k + 1) (upL (CQ := CQ) c)
      = (loopWrap R C).run (1 + k + 1) ((loopWrap R C).run m (upL (CQ := CQ) c)) := by
        rw [show m + 1 + k + 1 = m + (1 + k + 1) from by omega, TM.run_add]
    _ = (loopWrap R C).run (1 + k + 1) (upL (CQ := CQ) (R.run m c)) := by rw [hR]
    _ = (loopWrap R C).run (k + 1)
          ((loopWrap R C).run 1 (upL (CQ := CQ) (R.run m c))) := by
        rw [show 1 + k + 1 = 1 + (k + 1) from by omega, TM.run_add]
    _ = (loopWrap R C).run (k + 1) (upR (Q := Q)
          ⟨C.start, (R.run m c).left, (R.run m c).head, (R.run m c).right⟩) := by rw [hstep]
    _ = (loopWrap R C).run 1 ((loopWrap R C).run k (upR (Q := Q)
          ⟨C.start, (R.run m c).left, (R.run m c).head, (R.run m c).right⟩)) := by
        rw [TM.run_add]
    _ = (loopWrap R C).run 1 (upR (Q := Q)
          (C.run k ⟨C.start, (R.run m c).left, (R.run m c).head, (R.run m c).right⟩)) := by
        rw [hC]
    _ = _ := hfin

/-- **一轮（停）**：步钟跑到 `reject`（余额耗尽），整机停机在 `inr C.reject`。 -/
theorem run_round_stop (R : TM Q Γ) (C : TM CQ Γ) (hbl : R.blank = C.blank)
    (c : Cfg Q Γ) (m k : ℕ) (c' : Cfg CQ Γ)
    (hsafeR : ∀ j < m, ¬ R.halted (R.run j c))
    (haccR : (R.run m c).state = R.accept)
    (hentry : c' = ⟨C.start, (R.run m c).left, (R.run m c).head, (R.run m c).right⟩)
    (hsafeC : ∀ j < k, ¬ C.halted (C.run j c'))
    (hrejC : (C.run k c').state = C.reject) :
    (loopWrap R C).run (m + 1 + k) (upL (CQ := CQ) c) = upR (Q := Q) (C.run k c') := by
  subst c'
  have hR := run_upL R C m c hsafeR
  have hstep : (loopWrap R C).run 1 (upL (CQ := CQ) (R.run m c))
      = upR (Q := Q) ⟨C.start, (R.run m c).left, (R.run m c).head, (R.run m c).right⟩ := by
    rw [run_one, upL_accept R C _ haccR]
    exact step_accept R C _ _ _
  have hC := run_upR R C hbl k
    (⟨C.start, (R.run m c).left, (R.run m c).head, (R.run m c).right⟩ : Cfg CQ Γ) hsafeC
  calc (loopWrap R C).run (m + 1 + k) (upL (CQ := CQ) c)
      = (loopWrap R C).run (1 + k) ((loopWrap R C).run m (upL (CQ := CQ) c)) := by
        rw [show m + 1 + k = m + (1 + k) from by omega, TM.run_add]
    _ = (loopWrap R C).run (1 + k) (upL (CQ := CQ) (R.run m c)) := by rw [hR]
    _ = (loopWrap R C).run k ((loopWrap R C).run 1 (upL (CQ := CQ) (R.run m c))) := by
        rw [TM.run_add]
    _ = (loopWrap R C).run k (upR (Q := Q)
          ⟨C.start, (R.run m c).left, (R.run m c).head, (R.run m c).right⟩) := by rw [hstep]
    _ = _ := hC

/-! ## 多轮求和 -/

/-- `stepSum f T = f 0 + f 1 + ... + f (T-1)`（避开 `Finset`，归纳好用）。 -/
def stepSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | T + 1 => stepSum f T + f T

@[simp] theorem stepSum_zero (f : ℕ → ℕ) : stepSum f 0 = 0 := rfl

theorem stepSum_succ (f : ℕ → ℕ) (T : ℕ) : stepSum f (T + 1) = stepSum f T + f T := rfl

/-- **多轮迭代**：每轮 `upL (c i) → upL (c (i+1))` 用 `n i` 步，则 `T` 轮总共
`stepSum n T` 步。 -/
theorem run_iterate (R : TM Q Γ) (C : TM CQ Γ) (T : ℕ)
    (c : ℕ → Cfg Q Γ) (n : ℕ → ℕ)
    (hround : ∀ i < T, (loopWrap R C).run (n i) (upL (CQ := CQ) (c i))
      = upL (CQ := CQ) (c (i + 1))) :
    (loopWrap R C).run (stepSum n T) (upL (CQ := CQ) (c 0)) = upL (CQ := CQ) (c T) := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [stepSum_succ, TM.run_add]
    rw [ih (fun i hi => hround i (Nat.lt_trans hi (Nat.lt_succ_self T)))]
    rw [hround T (Nat.lt_succ_self T)]

/-! ## 玩具实例（`decide` 实测，确认管线不是空转） -/

/-- 玩具回合机：一步进接受态，原地不动。 -/
def toyR : TM (Fin 3) ΓH where
  start := 0
  accept := 1
  reject := 2
  blank := hz
  inp := fun _ => hx
  δ := fun q g => if q = 0 then (1, g, Dir.stay) else (q, g, Dir.stay)

/-- 玩具步钟：读到 `hw` 就消费掉并「继续」，读到非 `hw` 就「停」。 -/
def toyC : TM (Fin 4) ΓH where
  start := 0
  accept := 1
  reject := 2
  blank := hz
  inp := fun _ => hx
  δ := fun q g =>
    if q = 0 then (if g = hw then (1, hz, Dir.stay) else (2, g, Dir.stay))
    else (q, g, Dir.stay)

/-- 第一轮：回合机 1 步 + 交接 1 步 + 步钟 1 步 = 3 步到步钟的「继续」态。 -/
example : (loopWrap toyR toyC).run 3 (⟨Sum.inl 0, [], hw, []⟩ : Cfg (Fin 3 ⊕ Fin 4) ΓH)
    = ⟨Sum.inr 1, [], hz, []⟩ := by decide

/-- 两格步钟：7 步后余额耗尽，整机停在 `inr 2`（停机）。 -/
example : (loopWrap toyR toyC).run 7 (⟨Sum.inl 0, [], hw, []⟩ : Cfg (Fin 3 ⊕ Fin 4) ΓH)
    = ⟨Sum.inr 2, [], hz, []⟩ := by decide

/-- 一轮（继续）用 `run_round_continue` 也算得出来（步数 1+1+1+1 = 4）。 -/
example : (loopWrap toyR toyC).run 4 (⟨Sum.inl 0, [], hw, []⟩ : Cfg (Fin 3 ⊕ Fin 4) ΓH)
    = ⟨Sum.inl 0, [], hz, []⟩ := by decide

end LoopWrap
end PvsNP

/-! ## 公理审计 -/

#print axioms PvsNP.LoopWrap.step_upL
#print axioms PvsNP.LoopWrap.run_upL
#print axioms PvsNP.LoopWrap.run_round_continue
#print axioms PvsNP.LoopWrap.run_round_stop
#print axioms PvsNP.LoopWrap.run_iterate
