import PvsNP.TuringMachine

/-!
# L5e：图灵机顺序组合 `seqTM`（接续语义 + 步数 / 空间界）

本文件在既有的单带确定机模型（`PvsNP.TuringMachine`：`TM Q Γ`、`Cfg`、`TM.step`、
`TM.run`）上做**顺序组合**：先跑 `M₁`，一旦进入 `M₁.accept` 就把带子交给 `M₂` 从
`M₂.start` 接着跑；`M₁` 进 `M₁.reject` 则整个组合机直接停机在 reject。

## 语义细节

* 组合机的状态集是 `Q₁ ⊕ Q₂`：
  `start = inl M₁.start`、`accept = inr M₂.accept`、`reject = inl M₁.reject`。
* `δ` 的规则：
  - `inl q`（`q = M₁.accept`）：一步 `stay` 迁到 `inr M₂.start`（**交接步**，代价 1 步）；
  - `inl q`（`q ≠ M₁.accept`）：照抄 `M₁.δ q a`，状态仍包在 `inl` 里；
  - `inr q`：照抄 `M₂.δ q a`，状态包在 `inr` 里。
* 由于 `TM.step` 在停机状态上冻结，`inl M₁.reject` 是组合机的 reject，自然停机；
  `M₁.accept` 在组合机里**不再**是停机状态，而是交接点。

## 显式前提（为什么需要）

1. `hb : M₁.blank = M₂.blank`：两台机器的空符号必须一致，否则 `TM.move` 在越界时
   写回的空符号不同，带子会分叉。
2. `hinp : M₁.inp = M₂.inp`：只在 `init` 对齐时用（`seqTM_init`）。
3. `hne : M₁.accept ≠ M₁.reject`：否则 `inl M₁.accept` 同时也是组合机的 reject，
   交接步会被停机冻结截断。
4. `hwf : WF M₂`：**只对第二台**要求「停机状态的 `δ` 是 `stay` 自环」。原因是
   `M₂.reject` 在组合机里不是停机状态（组合机的 reject 是 `inl M₁.reject`），
   所以组合机会真的去查询 `M₂.δ` 在 reject 上的值；而 `M₂` 单独跑时该值被冻结
   逻辑屏蔽。`WF` 排除这种「只在组合里才暴露」的垃圾转移。第一台不需要 `WF`：
   它的 accept 被交接拦截、reject 直接停机，`δ` 在两个停机态上都不会被组合机查询。

## 与总函数 `run` 的对应

库里 `TM.run` 是总函数（停机后冻结），不是 `Option` 版本。本文件的主定理
`seqTM_run` 用总函数写：条件
`h1 : M₁.run t₁ c = c₁`、`haccept : c₁.state = M₁.accept`、
`hfirst : ∀ k < t₁, (M₁.run k c).state ≠ M₁.accept`（「首次进 accept 恰在 t₁」）蕴含

`(seqTM M₁ M₂).run (t₁ + 1 + t₂) c = mapState inr (M₂.run t₂ ⟨M₂.start, 带子 c₁⟩)`。

这与卡片里的 `= some …` 是同一件事：`run` 在停机后冻结，所以「存在 `t` 使
`run t c` 停且状态为 accept」与总函数上「某个 `t` 时刻状态为 accept」等价；
`+1` 是交接 `stay` 步的真实代价（状态必须真的变一次，不能零成本）。

## 公理

零 `sorry`、零 `native_decide`、零新 axiom。
公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace SeqTM

/-! ## 0. 通用小工具：状态映射、格子数、单步展开 -/

/-- 只换状态、不动带子。 -/
def mapState {Q Q' Γ : Type} (f : Q → Q') (c : Cfg Q Γ) : Cfg Q' Γ where
  state := f c.state
  left := c.left
  head := c.head
  right := c.right

@[simp] theorem mapState_state {Q Q' Γ : Type} (f : Q → Q') (c : Cfg Q Γ) :
    (mapState f c).state = f c.state := rfl

@[simp] theorem mapState_left {Q Q' Γ : Type} (f : Q → Q') (c : Cfg Q Γ) :
    (mapState f c).left = c.left := rfl

@[simp] theorem mapState_head {Q Q' Γ : Type} (f : Q → Q') (c : Cfg Q Γ) :
    (mapState f c).head = c.head := rfl

@[simp] theorem mapState_right {Q Q' Γ : Type} (f : Q → Q') (c : Cfg Q Γ) :
    (mapState f c).right = c.right := rfl

/-- 占用的格子数（不含读头那一格，与 `EnumTM.cells` 同口径）。 -/
def cells {Q Γ : Type} (c : Cfg Q Γ) : ℕ := c.left.length + c.right.length

@[simp] theorem cells_mapState {Q Q' Γ : Type} (f : Q → Q') (c : Cfg Q Γ) :
    cells (mapState f c) = cells c := rfl

/-- `stay` 步是恒等。 -/
@[simp] theorem move_stay {Q Γ : Type} (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ)
    (r : List Γ) : M.move s l a r Dir.stay = ⟨s, l, a, r⟩ := rfl

/-- `TM.step` 的展开式（把内部的 `let` 元组拆成投影）。 -/
theorem step_def {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    M.step c = if M.halted c then c
      else M.move (M.δ c.state c.head).1 c.left (M.δ c.state c.head).2.1 c.right
        (M.δ c.state c.head).2.2 := by
  unfold TM.step
  by_cases h : M.halted c
  · simp [h]
  · rw [ite_eq_right h]

/-- 单步 `move` 最多把格子数加 1。 -/
theorem cells_move_le {Q Γ : Type} (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ)
    (r : List Γ) (d : Dir) :
    cells (M.move s l a r d) ≤ cells (⟨s, l, a, r⟩ : Cfg Q Γ) + 1 := by
  cases d with
  | stay => simp [TM.move, cells]
  | left =>
    cases l with
    | nil => simp [TM.move, cells]
    | cons b l' => simp [TM.move, cells]; omega
  | right =>
    cases r with
    | nil => simp [TM.move, cells]
    | cons b r' => simp [TM.move, cells]; omega

/-- 单步最多把格子数加 1（停机时不变）。 -/
theorem cells_step_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    cells (M.step c) ≤ cells c + 1 := by
  rw [step_def M c]
  by_cases h : M.halted c
  · simp [h, cells]
  · rw [ite_eq_right h]
    cases hδ : M.δ c.state c.head with
    | mk q' rest =>
      cases rest with
      | mk a' d =>
        exact le_trans (cells_move_le M q' c.left a' c.right d) (by simp [cells])

/-- 跑 `t` 步最多把格子数加 `t`。 -/
theorem cells_run_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) :
    ∀ (t : ℕ) (c : Cfg Q Γ), cells (M.run t c) ≤ cells c + t
  | 0, c => by simp [TM.run, cells]
  | n + 1, c => by
    have ih := cells_run_le M n (M.step c)
    have hs := cells_step_le M c
    show cells (M.run n (M.step c)) ≤ cells c + (n + 1)
    omega

/-! ## 1. 组合机定义 -/

/-- 「停机状态上的 `δ` 是 `stay` 自环」。单机跑时 `step` 已在停机态冻结，所以该条件
不可见；但在组合机里第二台的 reject 不是停机态，必须显式排除垃圾转移。 -/
def WF {Q Γ : Type} (M : TM Q Γ) : Prop :=
  ∀ q a, (q = M.accept ∨ q = M.reject) → M.δ q a = (q, a, Dir.stay)

/-- 组合机的转移函数。 -/
def seqδ {Q₁ Q₂ Γ : Type} [DecidableEq Q₁]
    (M₁ : TM Q₁ Γ) (M₂ : TM Q₂ Γ) : Q₁ ⊕ Q₂ → Γ → (Q₁ ⊕ Q₂) × Γ × Dir
  | Sum.inl q, a =>
      if q = M₁.accept then (Sum.inr M₂.start, a, Dir.stay)
      else (Sum.inl (M₁.δ q a).1, (M₁.δ q a).2.1, (M₁.δ q a).2.2)
  | Sum.inr q, a =>
      (Sum.inr (M₂.δ q a).1, (M₂.δ q a).2.1, (M₂.δ q a).2.2)

/-- `M₁` 之后接 `M₂`。 -/
def seqTM {Q₁ Q₂ Γ : Type} [DecidableEq Q₁]
    (M₁ : TM Q₁ Γ) (M₂ : TM Q₂ Γ) : TM (Q₁ ⊕ Q₂) Γ where
  start := Sum.inl M₁.start
  accept := Sum.inr M₂.accept
  reject := Sum.inl M₁.reject
  blank := M₂.blank
  inp := M₂.inp
  δ := seqδ M₁ M₂

/-! ## 2. `seqδ` 的化简引理 -/

variable {Q₁ Q₂ Γ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
variable {M₁ : TM Q₁ Γ} {M₂ : TM Q₂ Γ}

omit [DecidableEq Q₂] in
@[simp] theorem seqTM_start : (seqTM M₁ M₂).start = Sum.inl M₁.start := rfl

omit [DecidableEq Q₂] in
@[simp] theorem seqTM_accept : (seqTM M₁ M₂).accept = Sum.inr M₂.accept := rfl

omit [DecidableEq Q₂] in
@[simp] theorem seqTM_reject_eq : (seqTM M₁ M₂).reject = Sum.inl M₁.reject := rfl

omit [DecidableEq Q₂] in
@[simp] theorem seqTM_blank : (seqTM M₁ M₂).blank = M₂.blank := rfl

omit [DecidableEq Q₂] in
@[simp] theorem seqTM_inp : (seqTM M₁ M₂).inp = M₂.inp := rfl

omit [DecidableEq Q₂] in
theorem seqTM_δ (q : Q₁ ⊕ Q₂) (a : Γ) :
    (seqTM M₁ M₂).δ q a = seqδ M₁ M₂ q a := rfl

omit [DecidableEq Q₂] in
theorem seqδ_inl_eq (a : Γ) :
    seqδ M₁ M₂ (Sum.inl M₁.accept) a = (Sum.inr M₂.start, a, Dir.stay) := by
  simp [seqδ]

omit [DecidableEq Q₂] in
theorem seqδ_inl_ne {q : Q₁} (h : q ≠ M₁.accept) (a : Γ) :
    seqδ M₁ M₂ (Sum.inl q) a
      = (Sum.inl (M₁.δ q a).1, (M₁.δ q a).2.1, (M₁.δ q a).2.2) := by
  simp [seqδ, h]

omit [DecidableEq Q₂] in
theorem seqδ_inr (q : Q₂) (a : Γ) :
    seqδ M₁ M₂ (Sum.inr q) a
      = (Sum.inr (M₂.δ q a).1, (M₂.δ q a).2.1, (M₂.δ q a).2.2) := by
  simp [seqδ]

/-! ## 3. 组合机的停机判定与单步化简 -/

omit [DecidableEq Q₂] in
theorem halted_inl (c : Cfg Q₁ Γ) :
    (seqTM M₁ M₂).halted (mapState Sum.inl c) ↔ c.state = M₁.reject := by
  unfold TM.halted
  constructor
  · rintro (h | h)
    · simp [mapState] at h
    · simpa [mapState] using h
  · intro h
    exact Or.inr (by simp [mapState, h])

omit [DecidableEq Q₂] in
theorem halted_inr (c : Cfg Q₂ Γ) :
    (seqTM M₁ M₂).halted (mapState Sum.inr c) ↔ c.state = M₂.accept := by
  unfold TM.halted
  constructor
  · rintro (h | h)
    · simpa [mapState] using h
    · simp [mapState] at h
  · intro h
    exact Or.inl (by simp [mapState, h])

omit [DecidableEq Q₂] in
/-- 组合机在 `inl q` 上的 `move` 与 `M₁.move` 一致（用 `hb` 对齐空符号）。 -/
theorem move_inl (hb : M₁.blank = M₂.blank) (q : Q₁) (l : List Γ) (a : Γ)
    (r : List Γ) (d : Dir) :
    (seqTM M₁ M₂).move (Sum.inl q) l a r d = mapState Sum.inl (M₁.move q l a r d) := by
  cases d with
  | stay => rfl
  | left =>
    cases l with
    | nil => simp [TM.move, mapState, hb]
    | cons b l' => rfl
  | right =>
    cases r with
    | nil => simp [TM.move, mapState, hb]
    | cons b r' => rfl

omit [DecidableEq Q₂] in
/-- 组合机在 `inr q` 上的 `move` 与 `M₂.move` 一致（空符号定义上就相同）。 -/
theorem move_inr (q : Q₂) (l : List Γ) (a : Γ) (r : List Γ) (d : Dir) :
    (seqTM M₁ M₂).move (Sum.inr q) l a r d = mapState Sum.inr (M₂.move q l a r d) := by
  cases d with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

/-- 第一台（非 accept 状态）的一步：组合机 = 包一层 `inl` 的 `M₁` 一步。
`c.state = M₁.reject` 时两边都冻结；其余情况两边都查 `M₁.δ` 并 `move`。 -/
theorem step_inl (hb : M₁.blank = M₂.blank) (c : Cfg Q₁ Γ)
    (hacc : c.state ≠ M₁.accept) :
    (seqTM M₁ M₂).step (mapState Sum.inl c) = mapState Sum.inl (M₁.step c) := by
  by_cases hrej : c.state = M₁.reject
  · have hS : (seqTM M₁ M₂).halted (mapState Sum.inl c) := by
      rw [halted_inl]; exact hrej
    have hM : M₁.halted c := Or.inr hrej
    rw [step_def (seqTM M₁ M₂), step_def M₁, ite_eq_left hS, ite_eq_left hM]
  · have hS : ¬ (seqTM M₁ M₂).halted (mapState Sum.inl c) := by
      rw [halted_inl]; exact hrej
    have hM : ¬ M₁.halted c := by
      rintro (h | h)
      exacts [hacc h, hrej h]
    rw [step_def (seqTM M₁ M₂), step_def M₁, ite_eq_right hS, ite_eq_right hM,
      mapState_state, mapState_head]
    have hδ : (seqTM M₁ M₂).δ (Sum.inl c.state) c.head
        = (Sum.inl (M₁.δ c.state c.head).1, (M₁.δ c.state c.head).2.1,
            (M₁.δ c.state c.head).2.2) := seqδ_inl_ne hacc c.head
    rw [hδ]
    dsimp only
    exact move_inl hb (M₁.δ c.state c.head).1 c.left (M₁.δ c.state c.head).2.1 c.right _

/-- 第二台的一步：组合机 = 包一层 `inr` 的 `M₂` 一步。`M₂.reject` 处借 `hwf`
把「组合机真的执行 `δ₂`」与「`M₂` 冻结」对齐。 -/
theorem step_inr (hwf : WF M₂) (c : Cfg Q₂ Γ) (hacc : c.state ≠ M₂.accept) :
    (seqTM M₁ M₂).step (mapState Sum.inr c) = mapState Sum.inr (M₂.step c) := by
  by_cases hrej : c.state = M₂.reject
  · have hS : ¬ (seqTM M₁ M₂).halted (mapState Sum.inr c) := by
      rw [halted_inr]; exact hacc
    have hM : M₂.halted c := Or.inr hrej
    have hδ₂ : M₂.δ c.state c.head = (c.state, c.head, Dir.stay) :=
      hwf c.state c.head (Or.inr hrej)
    rw [step_def (seqTM M₁ M₂), step_def M₂, ite_eq_right hS, ite_eq_left hM,
      mapState_state, mapState_head]
    have hδ : (seqTM M₁ M₂).δ (Sum.inr c.state) c.head
        = (Sum.inr c.state, c.head, Dir.stay) := by
      rw [seqTM_δ, seqδ_inr, hδ₂]
    rw [hδ]
    simp [TM.move, mapState]
  · have hS : ¬ (seqTM M₁ M₂).halted (mapState Sum.inr c) := by
      rw [halted_inr]; exact hacc
    have hM : ¬ M₂.halted c := by
      rintro (h | h)
      exacts [hacc h, hrej h]
    rw [step_def (seqTM M₁ M₂), step_def M₂, ite_eq_right hS, ite_eq_right hM,
      mapState_state, mapState_head]
    have hδ : (seqTM M₁ M₂).δ (Sum.inr c.state) c.head
        = (Sum.inr (M₂.δ c.state c.head).1, (M₂.δ c.state c.head).2.1,
            (M₂.δ c.state c.head).2.2) := seqδ_inr (M₁ := M₁) c.state c.head
    rw [hδ]
    dsimp only
    exact move_inr (M₂.δ c.state c.head).1 c.left (M₂.δ c.state c.head).2.1 c.right _

/-- 交接步：`inl M₁.accept` 一步 `stay` 迁到 `inr M₂.start`。 -/
theorem step_handoff (hne : M₁.accept ≠ M₁.reject) (l : List Γ) (a : Γ)
    (r : List Γ) :
    (seqTM M₁ M₂).step (mapState Sum.inl (⟨M₁.accept, l, a, r⟩ : Cfg Q₁ Γ))
      = mapState Sum.inr (⟨M₂.start, l, a, r⟩ : Cfg Q₂ Γ) := by
  have hS : ¬ (seqTM M₁ M₂).halted (mapState Sum.inl (⟨M₁.accept, l, a, r⟩ : Cfg Q₁ Γ)) := by
    rw [halted_inl]; exact hne
  rw [step_def (seqTM M₁ M₂), ite_eq_right hS, mapState_state, mapState_head]
  have hδ : (seqTM M₁ M₂).δ (Sum.inl M₁.accept) a
      = (Sum.inr M₂.start, a, Dir.stay) := seqδ_inl_eq a
  rw [hδ]
  simp [TM.move, mapState]

/-! ## 4. 两个相位的 `run` 模拟 -/

/-- `M₁` 尚未 accept 时，组合机的前 `t` 步就是 `M₁` 的 `t` 步（状态包 `inl`）。 -/
theorem run_inl (hb : M₁.blank = M₂.blank) (t : ℕ) (c : Cfg Q₁ Γ)
    (hfirst : ∀ k < t, (M₁.run k c).state ≠ M₁.accept) :
    (seqTM M₁ M₂).run t (mapState Sum.inl c) = mapState Sum.inl (M₁.run t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ n ih =>
    have h0 : c.state ≠ M₁.accept := hfirst 0 (Nat.zero_lt_succ n)
    have hstep : ∀ k < n, (M₁.run k (M₁.step c)).state ≠ M₁.accept := by
      intro k hk
      exact hfirst (k + 1) (Nat.succ_lt_succ hk)
    show (seqTM M₁ M₂).run n ((seqTM M₁ M₂).step (mapState Sum.inl c))
        = mapState Sum.inl (M₁.run n (M₁.step c))
    rw [step_inl hb c h0, ih (M₁.step c) hstep]

/-- 第二相位：`inr` 包装的 `M₂` 与组合机完全同步（`hwf` 处理 reject 冻结对齐）。 -/
theorem run_inr (hwf : WF M₂) (t : ℕ) (c : Cfg Q₂ Γ) :
    (seqTM M₁ M₂).run t (mapState Sum.inr c) = mapState Sum.inr (M₂.run t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ n ih =>
    by_cases hacc : c.state = M₂.accept
    · have hS : (seqTM M₁ M₂).halted (mapState Sum.inr c) := by
        rw [halted_inr]; exact hacc
      have hM : M₂.halted c := Or.inl hacc
      rw [TM.run_of_halted (M := seqTM M₁ M₂) hS, TM.run_of_halted (M := M₂) hM]
    · show (seqTM M₁ M₂).run n ((seqTM M₁ M₂).step (mapState Sum.inr c))
          = mapState Sum.inr (M₂.run n (M₂.step c))
      rw [step_inr hwf c hacc, ih (M₂.step c)]

/-- 交接完成：`t₁` 步到 `M₁.accept`（首次），再 1 步 `stay` 到 `inr M₂.start`。 -/
theorem run_handoff (hb : M₁.blank = M₂.blank) (hne : M₁.accept ≠ M₁.reject)
    (c : Cfg Q₁ Γ) (t₁ : ℕ) (c₁ : Cfg Q₁ Γ)
    (h1 : M₁.run t₁ c = c₁) (haccept : c₁.state = M₁.accept)
    (hfirst : ∀ k < t₁, (M₁.run k c).state ≠ M₁.accept) :
    (seqTM M₁ M₂).run (t₁ + 1) (mapState Sum.inl c)
      = mapState Sum.inr (⟨M₂.start, c₁.left, c₁.head, c₁.right⟩ : Cfg Q₂ Γ) := by
  have hrun : (seqTM M₁ M₂).run t₁ (mapState Sum.inl c) = mapState Sum.inl c₁ := by
    rw [run_inl hb t₁ c hfirst, h1]
  have hstep : (seqTM M₁ M₂).step (mapState Sum.inl c₁)
      = mapState Sum.inr (⟨M₂.start, c₁.left, c₁.head, c₁.right⟩ : Cfg Q₂ Γ) := by
    cases c₁ with
    | mk s l a r =>
      have ha : s = M₁.accept := haccept
      subst ha
      exact step_handoff hne l a r
  calc (seqTM M₁ M₂).run (t₁ + 1) (mapState Sum.inl c)
      = (seqTM M₁ M₂).run 1 ((seqTM M₁ M₂).run t₁ (mapState Sum.inl c)) := by
        rw [TM.run_add]
    _ = (seqTM M₁ M₂).run 1 (mapState Sum.inl c₁) := by rw [hrun]
    _ = mapState Sum.inr (⟨M₂.start, c₁.left, c₁.head, c₁.right⟩ : Cfg Q₂ Γ) := by
        rw [show (seqTM M₁ M₂).run 1 (mapState Sum.inl c₁)
            = (seqTM M₁ M₂).step (mapState Sum.inl c₁) from rfl, hstep]

omit [DecidableEq Q₂] in
/-- 启动配置对齐。 -/
theorem init_map (hb : M₁.blank = M₂.blank) (hinp : M₁.inp = M₂.inp)
    (x : List Bool) :
    (seqTM M₁ M₂).init x = mapState Sum.inl (M₁.init x) := by
  cases x with
  | nil => simp [TM.init, mapState, hb]
  | cons b bs => simp [TM.init, mapState, hinp]

/-! ## 5. 主定理：接续语义 -/

/-- **顺序组合主定理**。`M₁` 首次在 `t₁` 步进入 accept、`c₁` 是那个配置；
组合机在 `t₁ + 1` 步（含交接 `stay`）到达 `inr M₂.start` + `c₁` 的带子，
再 `t₂` 步与 `M₂.run t₂` 完全一致。 -/
theorem seqTM_run (hb : M₁.blank = M₂.blank) (hwf : WF M₂)
    (hne : M₁.accept ≠ M₁.reject)
    (c : Cfg Q₁ Γ) (t₁ t₂ : ℕ) (c₁ : Cfg Q₁ Γ)
    (h1 : M₁.run t₁ c = c₁) (haccept : c₁.state = M₁.accept)
    (hfirst : ∀ k < t₁, (M₁.run k c).state ≠ M₁.accept) :
    (seqTM M₁ M₂).run (t₁ + 1 + t₂) (mapState Sum.inl c)
      = mapState Sum.inr (M₂.run t₂ (⟨M₂.start, c₁.left, c₁.head, c₁.right⟩ : Cfg Q₂ Γ)) := by
  rw [TM.run_add, run_handoff hb hne c t₁ c₁ h1 haccept hfirst, run_inr hwf]

/-- **步数界**：`M₁` 在 `t₁` 步首次 accept、`M₂` 在 `t₂` 步 accept，则组合机在
`t₁ + 1 + t₂` 步内 accept（+1 为交接步）。这正是 `haltsWithin` 版本。 -/
theorem seqTM_steps_le (hb : M₁.blank = M₂.blank) (hinp : M₁.inp = M₂.inp)
    (hwf : WF M₂) (hne : M₁.accept ≠ M₁.reject)
    (x : List Bool) (t₁ t₂ : ℕ) (c₁ : Cfg Q₁ Γ)
    (h1 : M₁.run t₁ (M₁.init x) = c₁) (haccept : c₁.state = M₁.accept)
    (hfirst : ∀ k < t₁, (M₁.run k (M₁.init x)).state ≠ M₁.accept)
    (h2 : (M₂.run t₂ (⟨M₂.start, c₁.left, c₁.head, c₁.right⟩ : Cfg Q₂ Γ)).state
      = M₂.accept) :
    (seqTM M₁ M₂).haltsWithin x (t₁ + 1 + t₂) := by
  unfold TM.haltsWithin
  rw [init_map hb hinp x,
    seqTM_run hb hwf hne (M₁.init x) t₁ t₂ c₁ h1 haccept hfirst, halted_inr]
  exact h2

/-- **reject 传播**：`M₁` 在 `t` 步进入 reject（此前未 accept），组合机在同时刻停机于
reject，且带子就是 `M₁` 的带子。 -/
theorem seqTM_reject (hb : M₁.blank = M₂.blank) (c : Cfg Q₁ Γ) (t : ℕ)
    (hfirst : ∀ k < t, (M₁.run k c).state ≠ M₁.accept)
    (hrej : (M₁.run t c).state = M₁.reject) :
    (seqTM M₁ M₂).halted ((seqTM M₁ M₂).run t (mapState Sum.inl c)) ∧
      (seqTM M₁ M₂).run t (mapState Sum.inl c) = mapState Sum.inl (M₁.run t c) := by
  refine ⟨?_, run_inl hb t c hfirst⟩
  rw [run_inl hb t c hfirst, halted_inl]
  exact hrej

/-! ## 6. 空间界 -/

/-- **空间界（两段各自有界版）**。第一段 `M₁` 的轨迹格数 ≤ `B₁`，第二段 `M₂` 从交接
带子出发的轨迹格数 ≤ `B₂`，则组合机 `t₁ + 1 + t₂` 步内任一刻格数 ≤ `max B₁ B₂`。 -/
theorem seqTM_cells_le (hb : M₁.blank = M₂.blank) (hwf : WF M₂)
    (hne : M₁.accept ≠ M₁.reject)
    (c : Cfg Q₁ Γ) (t₁ t₂ : ℕ) (c₁ : Cfg Q₁ Γ)
    (h1 : M₁.run t₁ c = c₁) (haccept : c₁.state = M₁.accept)
    (hfirst : ∀ k < t₁, (M₁.run k c).state ≠ M₁.accept)
    (B₁ B₂ : ℕ) (hB₁ : ∀ k ≤ t₁, cells (M₁.run k c) ≤ B₁)
    (hB₂ : ∀ k ≤ t₂,
      cells (M₂.run k (⟨M₂.start, c₁.left, c₁.head, c₁.right⟩ : Cfg Q₂ Γ)) ≤ B₂) :
    ∀ m ≤ t₁ + 1 + t₂,
      cells ((seqTM M₁ M₂).run m (mapState Sum.inl c)) ≤ max B₁ B₂ := by
  intro m hm
  rcases lt_or_ge m (t₁ + 1) with hlt | hge
  · have hm1 : m ≤ t₁ := by omega
    have hf : ∀ k < m, (M₁.run k c).state ≠ M₁.accept := fun k hk => hfirst k (by omega)
    rw [run_inl hb m c hf]
    simp only [cells_mapState]
    exact le_trans (hB₁ m hm1) (le_max_left _ _)
  · obtain ⟨k, rfl⟩ : ∃ k, m = (t₁ + 1) + k := ⟨m - (t₁ + 1), by omega⟩
    have hk : k ≤ t₂ := by omega
    rw [TM.run_add, run_handoff hb hne c t₁ c₁ h1 haccept hfirst, run_inr hwf]
    simp only [cells_mapState]
    exact le_trans (hB₂ k hk) (le_max_right _ _)

/-- 单段版推论：两相位格数分别被 `cells c + t₁`、`cells c₁ + t₂` 界住（由
`cells_run_le` 得到），于是总空间 ≤ `cells c + t₁ + t₂ + 1`。 -/
theorem seqTM_cells_le_arith (hb : M₁.blank = M₂.blank) (hwf : WF M₂)
    (hne : M₁.accept ≠ M₁.reject)
    (c : Cfg Q₁ Γ) (t₁ t₂ : ℕ) (c₁ : Cfg Q₁ Γ)
    (h1 : M₁.run t₁ c = c₁) (haccept : c₁.state = M₁.accept)
    (hfirst : ∀ k < t₁, (M₁.run k c).state ≠ M₁.accept) :
    ∀ m ≤ t₁ + 1 + t₂,
      cells ((seqTM M₁ M₂).run m (mapState Sum.inl c)) ≤ cells c + t₁ + t₂ + 1 := by
  have hB₁ : ∀ k ≤ t₁, cells (M₁.run k c) ≤ cells c + t₁ := by
    intro k hk
    have := cells_run_le M₁ k c
    omega
  have hB₂ : ∀ k ≤ t₂,
      cells (M₂.run k (⟨M₂.start, c₁.left, c₁.head, c₁.right⟩ : Cfg Q₂ Γ))
        ≤ cells c + t₁ + t₂ := by
    intro k hk
    have h₂ := cells_run_le M₂ k (⟨M₂.start, c₁.left, c₁.head, c₁.right⟩ : Cfg Q₂ Γ)
    have hc₁ : cells (⟨M₂.start, c₁.left, c₁.head, c₁.right⟩ : Cfg Q₂ Γ) = cells c₁ := rfl
    have h1c : cells c₁ = cells (M₁.run t₁ c) := by rw [h1]
    have hb1 := cells_run_le M₁ t₁ c
    omega
  intro m hm
  have hbnd := seqTM_cells_le hb hwf hne c t₁ t₂ c₁ h1 haccept hfirst
    (cells c + t₁) (cells c + t₁ + t₂) hB₁ hB₂ m hm
  have hmax : max (cells c + t₁) (cells c + t₁ + t₂) = cells c + t₁ + t₂ := by omega
  omega

end SeqTM
end PvsNP
