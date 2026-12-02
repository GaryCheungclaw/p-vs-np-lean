import PvsNP.TuringMachine
import PvsNP.TapeL5g
import PvsNP.SeqTM

/-!
# L5j · 写带机 `writeTM`

交接卡：`CARD_L5j_写带机.md`。

在 `PvsNP.TuringMachine` 的单带确定机模型上，造一台**只有 3 个状态**的真机器：
把读头所在的那一格改写成给定符号 `a : LSym`，其余带格逐个不动，然后进入 accept。
带字母表取 `Γ = Option LSym`（`none` 为空白），与 `TapeL5g` 的布局记号兼容
（布局里 `data / mark* / st` 都是 `LSym`，可直接作为 `some ·` 写在带上）。

## 机器

* 状态 `WQ = {start, accept, reject}`；
* `δ start s = (accept, some a, stay)`：**一步**完成「写 + 交接到停机」；
* `δ q s = (q, s, stay)`（`q ≠ start`）：停机态上的恒等自环，使 `WF`（`SeqTM` 的
  良形条件）成立，可安全地接到 `seqTM` 的第二段；
* `blank = none`，`inp b = some (data (if b then 1 else 0))`。

`stay` 意味着 `TM.move` 不动带子，因此 `left / right` 原样保留，只换 `head`。

## 主定理

* `writeTM_run`：`state = start` 的任意配置，`run 1` 后 `head = some a`、`left / right` 逐字不变；
* `writeTM_cells`：`cells`（`left.length + right.length`，与 `SeqTM.cells` 同口径）不变；
* `writeTM_idempotent`：连写两次 = 一次（对**任意**配置成立，无需前提）；
* `writeTM_seq`（附加）：与 `seqTM` 拼一段，写 `a` 再写 `b`，3 步后读头是 `some b`。

判据：零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP
namespace WriteTM

open PvsNP.TapeL5g

set_option autoImplicit false

/-! ## 1. 状态集与机器定义 -/

/-- 写带机的状态：起点 / 接受 / 拒绝。 -/
inductive WQ : Type
  | start
  | accept
  | reject
  deriving DecidableEq, Repr

/-- 三个状态两两不同（`simp` 的 `reduceCtorEq` 也能处理，这里显式列出便于引用）。 -/
theorem start_ne_accept : (WQ.start : WQ) ≠ WQ.accept := by intro h; cases h

theorem start_ne_reject : (WQ.start : WQ) ≠ WQ.reject := by intro h; cases h

theorem accept_ne_reject : (WQ.accept : WQ) ≠ WQ.reject := by intro h; cases h

theorem accept_ne_start : (WQ.accept : WQ) ≠ WQ.start := fun h => start_ne_accept h.symm

theorem reject_ne_start : (WQ.reject : WQ) ≠ WQ.start := fun h => start_ne_reject h.symm

/-- 写带机：把读头格写成 `a`，一步进入 accept。

`δ` 在非起点状态上是恒等自环（写回原符号、`stay`），既不影响语义（停机态被
`TM.step` 冻结、根本不会被查询），又让 `SeqTM.WF` 成立，便于组合。 -/
def writeTM (a : LSym) : TM WQ (Option LSym) where
  start := WQ.start
  accept := WQ.accept
  reject := WQ.reject
  blank := none
  inp := fun b => some (LSym.data (if b then 1 else 0))
  δ := fun q s =>
    if q = WQ.start then (WQ.accept, some a, Dir.stay) else (q, s, Dir.stay)

/-! ## 2. 转移函数在三个状态上的取值 -/

@[simp] theorem delta_start (a : LSym) (s : Option LSym) :
    (writeTM a).δ WQ.start s = (WQ.accept, some a, Dir.stay) := by
  simp [writeTM]

@[simp] theorem delta_accept (a : LSym) (s : Option LSym) :
    (writeTM a).δ WQ.accept s = (WQ.accept, s, Dir.stay) := by
  unfold writeTM
  simp [accept_ne_start]

@[simp] theorem delta_reject (a : LSym) (s : Option LSym) :
    (writeTM a).δ WQ.reject s = (WQ.reject, s, Dir.stay) := by
  unfold writeTM
  simp [reject_ne_start]

/-! ## 3. 停机判定与单步展开 -/

/-- 停机判定只看状态（`halted` 的定义即如此）。 -/
theorem halted_iff (a : LSym) (c : Cfg WQ (Option LSym)) :
    (writeTM a).halted c ↔ c.state = WQ.accept ∨ c.state = WQ.reject :=
  Iff.rfl

/-- 起点不是停机态，`step` 会真的走一步。 -/
theorem not_halted_start (a : LSym) (c : Cfg WQ (Option LSym)) (h : c.state = WQ.start) :
    ¬ (writeTM a).halted c := by
  rw [halted_iff]
  intro hh
  rcases hh with hh | hh
  · exact start_ne_accept (h.symm.trans hh)
  · exact start_ne_reject (h.symm.trans hh)

/-- **一步写带**：从起点出发，一步后状态 accept、读头符号 `some a`、左右带原样。 -/
theorem step_start (a : LSym) (c : Cfg WQ (Option LSym)) (h : c.state = WQ.start) :
    (writeTM a).step c = ⟨WQ.accept, c.left, some a, c.right⟩ := by
  unfold TM.step
  rw [ite_eq_right (not_halted_start a c h), h]
  simp [TM.move, delta_start]

/-- 停机配置是 `step` 的不动点（引用底层引理，避免重复证明）。 -/
theorem step_of_halted (a : LSym) (c : Cfg WQ (Option LSym)) (h : (writeTM a).halted c) :
    (writeTM a).step c = c :=
  TM.step_of_halted (writeTM a) h

/-- accept 配置上 `step` 冻结。 -/
theorem step_accept (a : LSym) (l : List (Option LSym)) (s : Option LSym) (r : List (Option LSym)) :
    (writeTM a).step ⟨WQ.accept, l, s, r⟩ = ⟨WQ.accept, l, s, r⟩ :=
  step_of_halted a _ (by rw [halted_iff]; exact Or.inl rfl)

/-- reject 配置上 `step` 冻结。 -/
theorem step_reject (a : LSym) (l : List (Option LSym)) (s : Option LSym) (r : List (Option LSym)) :
    (writeTM a).step ⟨WQ.reject, l, s, r⟩ = ⟨WQ.reject, l, s, r⟩ :=
  step_of_halted a _ (by rw [halted_iff]; exact Or.inr rfl)

/-! ## 4. `run` 的一步形式与主定理 `writeTM_run` -/

@[simp] theorem run_zero (a : LSym) (c : Cfg WQ (Option LSym)) :
    (writeTM a).run 0 c = c := rfl

/-- `run 1 = step`（定义展开）。 -/
theorem run_one (a : LSym) (c : Cfg WQ (Option LSym)) :
    (writeTM a).run 1 c = (writeTM a).step c := rfl

/-- `run (n+1) c = run n (step c)`（定义展开）。 -/
theorem run_succ (a : LSym) (n : ℕ) (c : Cfg WQ (Option LSym)) :
    (writeTM a).run (n + 1) c = (writeTM a).run n ((writeTM a).step c) := rfl

/-- **主定理 1**：从起点配置出发，1 步后读头是 `some a`，`left / right` 逐字不变。 -/
theorem writeTM_run (a : LSym) (c : Cfg WQ (Option LSym)) (h : c.state = WQ.start) :
    (writeTM a).run 1 c = ⟨WQ.accept, c.left, some a, c.right⟩ := by
  rw [run_one, step_start a c h]

/-- `writeTM_run` 的三个投影形式。 -/
theorem writeTM_run_state (a : LSym) (c : Cfg WQ (Option LSym)) (h : c.state = WQ.start) :
    ((writeTM a).run 1 c).state = WQ.accept := by
  rw [writeTM_run a c h]

theorem writeTM_run_head (a : LSym) (c : Cfg WQ (Option LSym)) (h : c.state = WQ.start) :
    ((writeTM a).run 1 c).head = some a := by
  rw [writeTM_run a c h]

theorem writeTM_run_left (a : LSym) (c : Cfg WQ (Option LSym)) (h : c.state = WQ.start) :
    ((writeTM a).run 1 c).left = c.left := by
  rw [writeTM_run a c h]

theorem writeTM_run_right (a : LSym) (c : Cfg WQ (Option LSym)) (h : c.state = WQ.start) :
    ((writeTM a).run 1 c).right = c.right := by
  rw [writeTM_run a c h]

/-- 停机后不再变化：`run 1` 之后任意多步都停在原配置。 -/
theorem writeTM_run_stable (a : LSym) (c : Cfg WQ (Option LSym)) (h : c.state = WQ.start)
    (n : ℕ) :
    (writeTM a).run (1 + n) c = (writeTM a).run 1 c := by
  rw [TM.run_add]
  exact TM.run_of_halted (writeTM a) (by
    rw [writeTM_run a c h, halted_iff]; exact Or.inl rfl) n

/-! ## 5. 占用格子数 `cells` 与 `writeTM_cells` -/

/-- 占用格子数（不含读头那一格），与 `SeqTM.cells` 同口径。 -/
def cells {Q Γ : Type} (c : Cfg Q Γ) : ℕ := c.left.length + c.right.length

@[simp] theorem cells_mk {Q Γ : Type} (q : Q) (l : List Γ) (s : Γ) (r : List Γ) :
    cells (⟨q, l, s, r⟩ : Cfg Q Γ) = l.length + r.length := rfl

/-- **主定理 2**：写一步后 `cells` 不变。 -/
theorem writeTM_cells (a : LSym) (c : Cfg WQ (Option LSym)) (h : c.state = WQ.start) :
    cells ((writeTM a).run 1 c) = cells c := by
  rw [writeTM_run a c h]
  rfl

/-- 一般形式：写一步后 `cells` 不变（`n ≥ 1` 停在 `run 1`）。 -/
theorem writeTM_cells_run (a : LSym) (c : Cfg WQ (Option LSym)) (h : c.state = WQ.start)
    (n : ℕ) :
    cells ((writeTM a).run (1 + n) c) = cells c := by
  rw [writeTM_run_stable a c h n, writeTM_cells a c h]

/-! ## 6. 幂等：连写两次 = 一次 -/

/-- 单步幂等：`step` 连续两次等于一次（对任意配置）。

分类讨论状态：起点一步后到 accept（停机）；accept / reject 上 `step` 直接冻结。 -/
theorem step_idem (a : LSym) (c : Cfg WQ (Option LSym)) :
    (writeTM a).step ((writeTM a).step c) = (writeTM a).step c := by
  by_cases h : c.state = WQ.start
  · rw [step_start a c h]
    exact step_of_halted a _ (by rw [halted_iff]; exact Or.inl rfl)
  · cases hq : c.state with
    | start => exact absurd hq h
    | accept =>
      have hc : (writeTM a).step c = c := step_of_halted a c (by rw [halted_iff]; exact Or.inl hq)
      rw [hc, hc]
    | reject =>
      have hc : (writeTM a).step c = c := step_of_halted a c (by rw [halted_iff]; exact Or.inr hq)
      rw [hc, hc]

/-- `run 2 = step ∘ step`（定义展开）。 -/
theorem run_two (a : LSym) (c : Cfg WQ (Option LSym)) :
    (writeTM a).run 2 c = (writeTM a).step ((writeTM a).step c) := rfl

/-- **主定理 3**：连写两次 = 一次，且**不需要任何前提**（任意配置）。 -/
theorem writeTM_idempotent (a : LSym) (c : Cfg WQ (Option LSym)) :
    (writeTM a).run 2 c = (writeTM a).run 1 c := by
  rw [run_two, run_one, step_idem]

/-- 加强版：`n ≥ 1` 时 `run (1+n)` 都等于 `run 1`。 -/
theorem writeTM_run_idem (a : LSym) (c : Cfg WQ (Option LSym)) (n : ℕ) :
    (writeTM a).run (1 + n) c = (writeTM a).run 1 c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [show 1 + (n + 1) = (1 + n) + 1 from by omega, run_succ, ih, run_one, run_one]
    exact step_idem a c

/-! ## 7. 良形（`WF`）与 `seqTM` 拼接演示 -/

/-- 写带机满足 `SeqTM.WF`：停机态上的 `δ` 是恒等自环。 -/
theorem writeTM_wf (a : LSym) : SeqTM.WF (writeTM a) := by
  intro q s hq
  rcases hq with hq | hq
  · subst hq; simp [writeTM, accept_ne_start]
  · subst hq; simp [writeTM, reject_ne_start]

/-- **附加**：写 `a` 再写 `b`（经 `seqTM` 拼接），3 步后读头是 `some b`，
左右带原样。1 步写 `a`、1 步交接、1 步写 `b`。 -/
theorem writeTM_seq (a b : LSym) (c : Cfg WQ (Option LSym)) (h : c.state = WQ.start) :
    (SeqTM.seqTM (writeTM a) (writeTM b)).run 3 (SeqTM.mapState Sum.inl c)
      = SeqTM.mapState Sum.inr ⟨WQ.accept, c.left, some b, c.right⟩ := by
  have hb : (writeTM a).blank = (writeTM b).blank := rfl
  have h1 : (writeTM a).run 1 c = ⟨WQ.accept, c.left, some a, c.right⟩ := writeTM_run a c h
  have hfirst : ∀ k < 1, ((writeTM a).run k c).state ≠ (writeTM a).accept := by
    intro k hk
    interval_cases k
    rw [run_zero, h]
    exact start_ne_accept
  have hmain := SeqTM.seqTM_run hb (writeTM_wf b) accept_ne_reject c 1 1
      ⟨WQ.accept, c.left, some a, c.right⟩ h1 rfl hfirst
  rw [show 3 = 1 + 1 + 1 from rfl, hmain]
  exact congrArg (SeqTM.mapState Sum.inr)
    (writeTM_run b ⟨WQ.start, c.left, some a, c.right⟩ rfl)

end WriteTM
end PvsNP
