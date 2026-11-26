import PvsNP.StepBFree
import PvsNP.BranchMirror
import PvsNP.ChainJoin

/-!
# T3 · `dirStep`：按方向分叉的写状态机（`tail3` / `tail3L` 两支）

`dir = 1`（向右）那支的写状态链是 `StepB.tail3`（`StepBFree.tail3_run`），
`dir = 0`（向左）那支是 `BranchMirror.tail3L`（`BranchMirror.tail3L_run`）。
两支各自都证好了，但**没人把它们接成一台机**：谁都知道「按 `hitDir` 的结果选一支」，
可仓库里没有那台「选」的机器，也没有「两支汇合到同一个接受态」的定理。

本文件补的正是这一层：

```
orAcc M₁ M₂ : 状态 = Fin 2 ⊕ (Q₁ ⊕ Q₂)
              @accept = Sum.inl 0   （两支共用）
              @reject = Sum.inl 1
              Sum.inr (Sum.inl q) → M₁ 的转移；q = M₁.accept 时原地一步跳到 Sum.inl 0
              Sum.inr (Sum.inr q) → M₂ 的转移；q = M₂.accept 时原地一步跳到 Sum.inl 0
```

即把 `seq` 那套「到接受态就原地换状态」的机制，用在**两条不同的后段链**上，
让它们汇合到**同一个**接受态。代价是每支末尾多 1 步。

于是：

```
dirStep d : TM QD ΓL        -- d 只决定 start 落在哪一支的入口
dirStep true  → 入口 Sum.inr (Sum.inl tail3.start)   （向右，格区在光标右）
dirStep false → 入口 Sum.inr (Sum.inr tail3L.start)  （向左，格区在光标左）
```

## 为什么「分叉」只能体现在 start 上（不是偷懒）

`dir` 在 `hitDir`（`Step1Dir`）里是**状态**（接受 = 向右、拒绝 = 向左），不是带子上的符号；
TM 不能「读状态再跳」。所以分叉的唯一合法写法就是「同一台机、两个入口态」，
由证明那边按 `dir` 挑一条——`hitDir_run_right` / `hitDir_run_left` 已经是这个形状。

## 两支的入口带子**本来就不同**（实测）

`#eval`（`scratch/probe_assemble.lean`）：

```
tail3  入口：L=<空>           <x>  R=wooozwwwsoz
tail3L 入口：L=oowzooos       <x>  R=…
```

`tail3` 是「格区在光标右边」（`dir = 1`），`tail3L` 是「格区在光标左边」（`dir = 0`）。

判据：零 sorry、零新 axiom（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace StepBAssemble

open PvsNP Lookup

/-! ## 1. 两支的状态类型 -/

/-- `tail3`（`StepBFree`）的状态类型。 -/
abbrev Q3 : Type := (Fin 4 ⊕ Fin 10) ⊕ Fin 3

/-- `tail3L`（`BranchMirror`）的状态类型。 -/
abbrev Q3L : Type := (((Fin 4 ⊕ (Fin 5 ⊕ Fin 6)) ⊕ Fin 8) ⊕ Fin 10) ⊕ Fin 3

/-! ⚠️ 实例要在 `set_option synthInstance.maxSize 64` **之前**声明：实测那一行会让
`inferInstance` 在这两个 5 层嵌套 `Sum` 上失败（`scratch/t_dec3.lean` 逐项 bisect），
默认预算反而能过。 -/
instance : DecidableEq Q3 := inferInstance
instance : DecidableEq Q3L := inferInstance

/-- `dirStep` 的状态类型：`Fin 2`（0 = 共用接受、1 = 共用拒绝）⊕（右支 ⊕ 左支）。 -/
abbrev QD : Type := Fin 2 ⊕ (Q3 ⊕ Q3L)

instance : DecidableEq QD := inferInstance

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 64

/-! ## 2. 换状态（带子不动）的小工具：`mq` -/

/-- 配置换状态，带子三格原样。 -/
def mq {Q Q' : Type} (f : Q → Q') (c : Cfg Q ΓL) : Cfg Q' ΓL :=
  ⟨f c.state, c.left, c.head, c.right⟩

@[simp] theorem mq_state {Q Q' : Type} (f : Q → Q') (c : Cfg Q ΓL) :
    (mq f c).state = f c.state := rfl
@[simp] theorem mq_left {Q Q' : Type} (f : Q → Q') (c : Cfg Q ΓL) : (mq f c).left = c.left := rfl
@[simp] theorem mq_head {Q Q' : Type} (f : Q → Q') (c : Cfg Q ΓL) : (mq f c).head = c.head := rfl
@[simp] theorem mq_right {Q Q' : Type} (f : Q → Q') (c : Cfg Q ΓL) : (mq f c).right = c.right := rfl

/-! ## 3. 骨架 `orAcc`：两支汇合到同一个接受态 -/

section OrAcc

variable {Q1 Q2 : Type} [DecidableEq Q1] [DecidableEq Q2]

/-- 两支并联、共用接受/拒绝态。到某支的接受态就**原地一步**跳到 `Sum.inl 0`。 -/
def orAcc (M1 : TM Q1 ΓL) (M2 : TM Q2 ΓL) : TM (Fin 2 ⊕ (Q1 ⊕ Q2)) ΓL where
  start := Sum.inr (Sum.inl M1.start)
  accept := Sum.inl 0
  reject := Sum.inl 1
  blank := M1.blank
  inp := M1.inp
  δ := fun q g =>
    match q with
    | Sum.inl _ => (Sum.inl 1, g, Dir.stay)
    | Sum.inr (Sum.inl q1) =>
      if q1 = M1.accept then (Sum.inl 0, g, Dir.stay)
      else if q1 = M1.reject then (Sum.inl 1, g, Dir.stay)
      else (match M1.δ q1 g with
        | (q', g', d) => (Sum.inr (Sum.inl q'), g', d))
    | Sum.inr (Sum.inr q2) =>
      if q2 = M2.accept then (Sum.inl 0, g, Dir.stay)
      else if q2 = M2.reject then (Sum.inl 1, g, Dir.stay)
      else (match M2.δ q2 g with
        | (q', g', d) => (Sum.inr (Sum.inr q'), g', d))

variable (M1 : TM Q1 ΓL) (M2 : TM Q2 ΓL)

theorem orAcc_start : (orAcc M1 M2).start = Sum.inr (Sum.inl M1.start) := rfl
theorem orAcc_accept : (orAcc M1 M2).accept = (Sum.inl 0 : Fin 2 ⊕ (Q1 ⊕ Q2)) := rfl
theorem orAcc_reject : (orAcc M1 M2).reject = (Sum.inl 1 : Fin 2 ⊕ (Q1 ⊕ Q2)) := rfl
theorem orAcc_blank : (orAcc M1 M2).blank = M1.blank := rfl

/-- 移动与状态注入可交换（右支）。 -/
theorem orAcc_move_inl (s : Q1) (l : List ΓL) (a : ΓL) (r : List ΓL) (d : Dir) :
    mq (fun q => Sum.inr (Sum.inl q)) (M1.move s l a r d) =
      (orAcc M1 M2).move (Sum.inr (Sum.inl s)) l a r d := by
  cases d <;> (cases r <;> cases l <;> rfl)

/-- 移动与状态注入可交换（左支，需空白一致）。 -/
theorem orAcc_move_inr (hblank : M1.blank = M2.blank) (s : Q2) (l : List ΓL) (a : ΓL)
    (r : List ΓL) (d : Dir) :
    mq (fun q => Sum.inr (Sum.inr q)) (M2.move s l a r d) =
      (orAcc M1 M2).move (Sum.inr (Sum.inr s)) l a r d := by
  cases d <;> (cases r <;> cases l <;> simp [TM.move, mq, orAcc, hblank])

/-- 右支没停机时，并联机的转移就是右支的转移。 -/
theorem orAcc_step_inl {q1 : Q1} (ha : q1 ≠ M1.accept) (hb : q1 ≠ M1.reject)
    (l : List ΓL) (g : ΓL) (r : List ΓL) :
    (orAcc M1 M2).step (Cfg.mk (Sum.inr (Sum.inl q1)) l g r) =
      mq (fun q => Sum.inr (Sum.inl q)) (M1.step (Cfg.mk q1 l g r)) := by
  have hnh : ¬ (orAcc M1 M2).halted (Cfg.mk (Sum.inr (Sum.inl q1)) l g r) := by
    simp [TM.halted, orAcc]
  have hnh1 : ¬ M1.halted (Cfg.mk q1 l g r) := by
    intro hh
    rcases hh with hh | hh
    · exact ha hh
    · exact hb hh
  rw [TM.step, if_neg hnh, TM.step, if_neg hnh1]
  generalize hδ : M1.δ q1 g = δq
  obtain ⟨s, a, d⟩ := δq
  simp only [hδ, orAcc, ha, if_false, hb, mq]
  exact (orAcc_move_inl M1 M2 s l a r d).symm

/-- 左支没停机时，并联机的转移就是左支的转移（需空白一致）。 -/
theorem orAcc_step_inr (hblank : M1.blank = M2.blank) {q2 : Q2} (ha : q2 ≠ M2.accept)
    (hb : q2 ≠ M2.reject) (l : List ΓL) (g : ΓL) (r : List ΓL) :
    (orAcc M1 M2).step (Cfg.mk (Sum.inr (Sum.inr q2)) l g r) =
      mq (fun q => Sum.inr (Sum.inr q)) (M2.step (Cfg.mk q2 l g r)) := by
  have hnh : ¬ (orAcc M1 M2).halted (Cfg.mk (Sum.inr (Sum.inr q2)) l g r) := by
    simp [TM.halted, orAcc]
  have hnh2 : ¬ M2.halted (Cfg.mk q2 l g r) := by
    intro hh
    rcases hh with hh | hh
    · exact ha hh
    · exact hb hh
  rw [TM.step, if_neg hnh, TM.step, if_neg hnh2]
  generalize hδ : M2.δ q2 g = δq
  obtain ⟨s, a, d⟩ := δq
  simp only [hδ, orAcc, ha, if_false, hb, mq]
  exact (orAcc_move_inr M1 M2 hblank s l a r d).symm

/-- 右支到了接受态的那一步：原地换状态到共用接受态。 -/
theorem orAcc_step_acc_inl (l : List ΓL) (g : ΓL) (r : List ΓL) :
    (orAcc M1 M2).step (Cfg.mk (Sum.inr (Sum.inl M1.accept)) l g r) =
      Cfg.mk (Sum.inl 0) l g r := by
  have hnh : ¬ (orAcc M1 M2).halted (Cfg.mk (Sum.inr (Sum.inl M1.accept)) l g r) := by
    simp [TM.halted, orAcc]
  rw [TM.step, if_neg hnh]
  simp [orAcc, TM.move]

/-- 左支到了接受态的那一步。 -/
theorem orAcc_step_acc_inr (l : List ΓL) (g : ΓL) (r : List ΓL) :
    (orAcc M1 M2).step (Cfg.mk (Sum.inr (Sum.inr M2.accept)) l g r) =
      Cfg.mk (Sum.inl 0) l g r := by
  have hnh : ¬ (orAcc M1 M2).halted (Cfg.mk (Sum.inr (Sum.inr M2.accept)) l g r) := by
    simp [TM.halted, orAcc]
  rw [TM.step, if_neg hnh]
  simp [orAcc, TM.move]

/-- 右支整段搬运。 -/
theorem orAcc_run_inl (c : Cfg Q1 ΓL) (k : ℕ)
    (h : ∀ j, j < k → (M1.run j c).state ≠ M1.accept ∧ (M1.run j c).state ≠ M1.reject) :
    (orAcc M1 M2).run k (mq (fun q => Sum.inr (Sum.inl q)) c) =
      mq (fun q => Sum.inr (Sum.inl q)) (M1.run k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    have hk := h 0 (by omega)
    have hshift : ∀ j, j < k →
        (M1.run j (M1.step c)).state ≠ M1.accept ∧ (M1.run j (M1.step c)).state ≠ M1.reject := by
      intro j hj
      have := h (j + 1) (by omega)
      simpa [TM.run] using this
    show (orAcc M1 M2).run k ((orAcc M1 M2).step (mq (fun q => Sum.inr (Sum.inl q)) c)) = _
    rw [show (orAcc M1 M2).step (mq (fun q => Sum.inr (Sum.inl q)) c) =
      mq (fun q => Sum.inr (Sum.inl q)) (M1.step c) from
      orAcc_step_inl M1 M2 hk.1 hk.2 c.left c.head c.right]
    show (orAcc M1 M2).run k (mq (fun q => Sum.inr (Sum.inl q)) (M1.step c)) = _
    rw [ih (M1.step c) hshift]
    rfl

/-- 左支整段搬运。 -/
theorem orAcc_run_inr (hblank : M1.blank = M2.blank) (c : Cfg Q2 ΓL) (k : ℕ)
    (h : ∀ j, j < k → (M2.run j c).state ≠ M2.accept ∧ (M2.run j c).state ≠ M2.reject) :
    (orAcc M1 M2).run k (mq (fun q => Sum.inr (Sum.inr q)) c) =
      mq (fun q => Sum.inr (Sum.inr q)) (M2.run k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    have hk := h 0 (by omega)
    have hshift : ∀ j, j < k →
        (M2.run j (M2.step c)).state ≠ M2.accept ∧ (M2.run j (M2.step c)).state ≠ M2.reject := by
      intro j hj
      have := h (j + 1) (by omega)
      simpa [TM.run] using this
    show (orAcc M1 M2).run k ((orAcc M1 M2).step (mq (fun q => Sum.inr (Sum.inr q)) c)) = _
    rw [show (orAcc M1 M2).step (mq (fun q => Sum.inr (Sum.inr q)) c) =
      mq (fun q => Sum.inr (Sum.inr q)) (M2.step c) from
      orAcc_step_inr M1 M2 hblank hk.1 hk.2 c.left c.head c.right]
    show (orAcc M1 M2).run k (mq (fun q => Sum.inr (Sum.inr q)) (M2.step c)) = _
    rw [ih (M2.step c) hshift]
    rfl

/-- **右支：整趟 + 汇合**。跑 `k` 步到 `M₁` 的接受态，再接 1 步到共用接受态。 -/
theorem orAcc_run_right (c : Cfg Q1 ΓL) (k : ℕ)
    (h1 : ∀ j, j < k → (M1.run j c).state ≠ M1.accept ∧ (M1.run j c).state ≠ M1.reject)
    (hacc : (M1.run k c).state = M1.accept) :
    (orAcc M1 M2).run (k + 1) (mq (fun q => Sum.inr (Sum.inl q)) c) =
      Cfg.mk (Sum.inl 0) (M1.run k c).left (M1.run k c).head (M1.run k c).right := by
  rw [TM.run_add, orAcc_run_inl M1 M2 c k h1]
  show (orAcc M1 M2).run 1 (mq (fun q => Sum.inr (Sum.inl q)) (M1.run k c)) = _
  rw [show mq (fun q => Sum.inr (Sum.inl q)) (M1.run k c) =
    Cfg.mk (Sum.inr (Sum.inl M1.accept)) (M1.run k c).left (M1.run k c).head
      (M1.run k c).right from by
    simp only [mq]; rw [hacc]]
  show (orAcc M1 M2).run 1 (Cfg.mk (Sum.inr (Sum.inl M1.accept)) (M1.run k c).left
      (M1.run k c).head (M1.run k c).right) = _
  rw [show (orAcc M1 M2).run 1 (Cfg.mk (Sum.inr (Sum.inl M1.accept)) (M1.run k c).left
      (M1.run k c).head (M1.run k c).right)
      = (orAcc M1 M2).step (Cfg.mk (Sum.inr (Sum.inl M1.accept)) (M1.run k c).left
        (M1.run k c).head (M1.run k c).right) from rfl,
    orAcc_step_acc_inl]

/-- **左支：整趟 + 汇合**。 -/
theorem orAcc_run_left (hblank : M1.blank = M2.blank) (c : Cfg Q2 ΓL) (k : ℕ)
    (h1 : ∀ j, j < k → (M2.run j c).state ≠ M2.accept ∧ (M2.run j c).state ≠ M2.reject)
    (hacc : (M2.run k c).state = M2.accept) :
    (orAcc M1 M2).run (k + 1) (mq (fun q => Sum.inr (Sum.inr q)) c) =
      Cfg.mk (Sum.inl 0) (M2.run k c).left (M2.run k c).head (M2.run k c).right := by
  rw [TM.run_add, orAcc_run_inr M1 M2 hblank c k h1]
  show (orAcc M1 M2).run 1 (mq (fun q => Sum.inr (Sum.inr q)) (M2.run k c)) = _
  rw [show mq (fun q => Sum.inr (Sum.inr q)) (M2.run k c) =
    Cfg.mk (Sum.inr (Sum.inr M2.accept)) (M2.run k c).left (M2.run k c).head
      (M2.run k c).right from by
    simp only [mq]; rw [hacc]]
  show (orAcc M1 M2).run 1 (Cfg.mk (Sum.inr (Sum.inr M2.accept)) (M2.run k c).left
      (M2.run k c).head (M2.run k c).right) = _
  rw [show (orAcc M1 M2).run 1 (Cfg.mk (Sum.inr (Sum.inr M2.accept)) (M2.run k c).left
      (M2.run k c).head (M2.run k c).right)
      = (orAcc M1 M2).step (Cfg.mk (Sum.inr (Sum.inr M2.accept)) (M2.run k c).left
        (M2.run k c).head (M2.run k c).right) from rfl,
    orAcc_step_acc_inr]

/-- 右支：`k+1` 步之内状态既不是共用接受、也不是共用拒绝。 -/
theorem orAcc_nohalt_inl (c : Cfg Q1 ΓL) (k : ℕ)
    (h1 : ∀ j, j < k → (M1.run j c).state ≠ M1.accept ∧ (M1.run j c).state ≠ M1.reject)
    (i : ℕ) (hi : i < k + 1) :
    ((orAcc M1 M2).run i (mq (fun q => Sum.inr (Sum.inl q)) c)).state
        ≠ (Sum.inl 0 : Fin 2 ⊕ (Q1 ⊕ Q2))
      ∧ ((orAcc M1 M2).run i (mq (fun q => Sum.inr (Sum.inl q)) c)).state
        ≠ (Sum.inl 1 : Fin 2 ⊕ (Q1 ⊕ Q2)) := by
  have hle : i ≤ k := by omega
  rw [orAcc_run_inl M1 M2 c i (fun j hj => h1 j (by omega))]
  simp only [mq]
  exact ⟨fun h => Sum.inr_ne_inl h, fun h => Sum.inr_ne_inl h⟩

/-- 左支：同上。 -/
theorem orAcc_nohalt_inr (hblank : M1.blank = M2.blank) (c : Cfg Q2 ΓL) (k : ℕ)
    (h1 : ∀ j, j < k → (M2.run j c).state ≠ M2.accept ∧ (M2.run j c).state ≠ M2.reject)
    (i : ℕ) (hi : i < k + 1) :
    ((orAcc M1 M2).run i (mq (fun q => Sum.inr (Sum.inr q)) c)).state
        ≠ (Sum.inl 0 : Fin 2 ⊕ (Q1 ⊕ Q2))
      ∧ ((orAcc M1 M2).run i (mq (fun q => Sum.inr (Sum.inr q)) c)).state
        ≠ (Sum.inl 1 : Fin 2 ⊕ (Q1 ⊕ Q2)) := by
  have hle : i ≤ k := by omega
  rw [orAcc_run_inr M1 M2 hblank c i (fun j hj => h1 j (by omega))]
  simp only [mq]
  exact ⟨fun h => Sum.inr_ne_inl h, fun h => Sum.inr_ne_inl h⟩

end OrAcc

/-! ## 4. `dirStep`：按方向选入口的分支机 -/

/-- 改 `start` 不动 `run`（`start` 不出现在 `step` 的判定里）。 -/
theorem run_start_irrel {Q : Type} [DecidableEq Q] (M : TM Q ΓL) (s : Q) (n : ℕ)
    (c : Cfg Q ΓL) :
    ({ M with start := s } : TM Q ΓL).run n c = M.run n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have hstep : ({ M with start := s } : TM Q ΓL).step c = M.step c := rfl
    show ({ M with start := s } : TM Q ΓL).run n
        (({ M with start := s } : TM Q ΓL).step c) = M.run n (M.step c)
    rw [hstep, ih]

/-- **`dirStep`**：两支并联的写状态机。`d` 只决定 `start` 落在哪一支的入口。 -/
def dirStep (d : Bool) : TM QD ΓL :=
  if d then orAcc StepB.tail3 BranchMirror.tail3L
  else { orAcc StepB.tail3 BranchMirror.tail3L with
    start := Sum.inr (Sum.inr BranchMirror.tail3L.start) }

theorem dirStep_start_true :
    (dirStep true).start = Sum.inr (Sum.inl StepB.tail3.start) := rfl

theorem dirStep_start_false :
    (dirStep false).start = Sum.inr (Sum.inr BranchMirror.tail3L.start) := rfl

theorem dirStep_accept (d : Bool) : (dirStep d).accept = (Sum.inl 0 : QD) := by
  cases d with
  | true => rfl
  | false => rfl

theorem dirStep_reject (d : Bool) : (dirStep d).reject = (Sum.inl 1 : QD) := by
  cases d with
  | true => rfl
  | false => rfl

/-- 两支的空白符号一致（`seq` / `orAcc` 的交接条件）。 -/
theorem tail3_blank_eq : StepB.tail3.blank = BranchMirror.tail3L.blank := rfl

theorem dirStep_blank (d : Bool) : (dirStep d).blank = StepB.tail3.blank := by
  cases d with
  | true => rfl
  | false => rfl

/-- `dirStep d` 与 `orAcc tail3 tail3L` 只差 `start`，所以 `run` 逐字相同。 -/
theorem dirStep_run_eq (d : Bool) (n : ℕ) (c : Cfg QD ΓL) :
    (dirStep d).run n c = (orAcc StepB.tail3 BranchMirror.tail3L).run n c := by
  cases d with
  | true => rfl
  | false => exact run_start_irrel _ _ n c

/-! ### 4a. 右支（`dir = 1`，格区在光标右） -/

/-- 右支入口（逐字 = `StepB.tail3` 的入口，状态注入进 `QD`）。 -/
def dirStepInR (npad u pad2 kk : ℕ) (L0 R : List ΓL) : Cfg QD ΓL :=
  mq (fun q => Sum.inr (Sum.inl q))
    ⟨Sum.inl (Sum.inl (0 : Fin 4)), L0, x,
      List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
        (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))⟩

/-- `dirStepInR` 那个内层配置（`orAcc_run_*` 要的 `c`）。 -/
def coreR (npad u pad2 kk : ℕ) (L0 R : List ΓL) : Cfg Q3 ΓL :=
  ⟨Sum.inl (Sum.inl (0 : Fin 4)), L0, x,
    List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
      (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))⟩

theorem dirStepInR_eq (npad u pad2 kk : ℕ) (L0 R : List ΓL) :
    dirStepInR npad u pad2 kk L0 R = mq (fun q => Sum.inr (Sum.inl q)) (coreR npad u pad2 kk L0 R) :=
  rfl

theorem dirStepInR_state (npad u pad2 kk : ℕ) (L0 R : List ΓL) :
    (dirStepInR npad u pad2 kk L0 R).state = (dirStep true).start := rfl

/-- 右支出口（逐字 = `StepBFree.tail3_run` 的出口，状态 = 共用接受 `Sum.inl 0`）。 -/
def dirStepOutR (npad u pad2 kk : ℕ) (L0 R : List ΓL) : Cfg QD ΓL :=
  ⟨Sum.inl 0,
    s :: (List.replicate (pad2 - (kk + 1)) w ++
      (x :: (List.replicate (kk + 1) o ++
        ((List.replicate npad w ++ List.replicate (u + 1) o).reverse ++ z :: L0)))),
    o, List.replicate kk o ++ z :: R⟩

/-- **`dirStep_run_right`**：向右那支整趟 + 汇合到共用接受态（多 1 步）。 -/
theorem dirStep_run_right (npad u pad2 kk : ℕ) (L0 R : List ΓL) (h4 : kk + 2 ≤ pad2) :
    (dirStep true).run (StepB.tail3steps npad u pad2 kk + 1) (dirStepInR npad u pad2 kk L0 R)
      = dirStepOutR npad u pad2 kk L0 R := by
  have h3 := StepB.tail3_run npad u pad2 kk L0 R h4
  have hcoreR : coreR npad u pad2 kk L0 R =
      ⟨Sum.inl (Sum.inl (0 : Fin 4)), L0, x,
        List.replicate npad w ++ List.replicate (u + 1) o ++ z ::
          (List.replicate pad2 w ++ s :: (Lookup.encU kk ++ R))⟩ := rfl
  have hacc : (StepB.tail3.run (StepB.tail3steps npad u pad2 kk) (coreR npad u pad2 kk L0 R)).state
      = StepB.tail3.accept := by
    rw [hcoreR, h3.1]; rfl
  have hmain := orAcc_run_right StepB.tail3 BranchMirror.tail3L
    (coreR npad u pad2 kk L0 R) (StepB.tail3steps npad u pad2 kk) h3.2 hacc
  rw [hcoreR, h3.1] at hmain
  rw [dirStep_run_eq, dirStepInR_eq]
  simpa [dirStepOutR, coreR, List.append_assoc] using hmain

/-- **`dirStep_nohalt_right`**：右支全程不停机（两条半句）。 -/
theorem dirStep_nohalt_right (npad u pad2 kk : ℕ) (L0 R : List ΓL) (h4 : kk + 2 ≤ pad2)
    (i : ℕ) (hi : i < StepB.tail3steps npad u pad2 kk + 1) :
    ((dirStep true).run i (dirStepInR npad u pad2 kk L0 R)).state ≠ (dirStep true).accept
      ∧ ((dirStep true).run i (dirStepInR npad u pad2 kk L0 R)).state
        ≠ (dirStep true).reject := by
  have h3 := StepB.tail3_run npad u pad2 kk L0 R h4
  have hmain := orAcc_nohalt_inl StepB.tail3 BranchMirror.tail3L
    (coreR npad u pad2 kk L0 R) (StepB.tail3steps npad u pad2 kk) h3.2 i hi
  rw [dirStep_run_eq, dirStepInR_eq]
  exact hmain

/-! ### 4b. 左支（`dir = 0`，格区在光标左） -/

/-- 左支入口（逐字 = `BranchMirror.tail3LIn`，状态注入进 `QD`）。 -/
def dirStepInL (npad u v : ℕ) (L0 R : List ΓL) : Cfg QD ΓL :=
  mq (fun q => Sum.inr (Sum.inr q)) (BranchMirror.tail3LIn npad u v L0 R)

theorem dirStepInL_state (npad u v : ℕ) (L0 R : List ΓL) :
    (dirStepInL npad u v L0 R).state = (dirStep false).start := rfl

/-- 左支出口（逐字 = `BranchMirror.tail3LOut` 的带子，状态 = 共用接受 `Sum.inl 0`）。 -/
def dirStepOutL (npad u v : ℕ) (L0 R : List ΓL) : Cfg QD ΓL :=
  ⟨Sum.inl 0,
    s :: (List.replicate (v + npad - (u + 1)) w ++
      (x :: (List.replicate (u + 1) o ++ s :: L0))),
    o, List.replicate u o ++ z :: R⟩

/-- **`dirStep_run_left`**：向左那支整趟 + 汇合到共用接受态（多 1 步）。 -/
theorem dirStep_run_left (npad u v : ℕ) (L0 R : List ΓL) (hpad : u + 2 ≤ v + npad) :
    (dirStep false).run (BranchMirror.tail3Lsteps npad u v + 1)
        (dirStepInL npad u v L0 R)
      = dirStepOutL npad u v L0 R := by
  have h3 := BranchMirror.tail3L_run npad u v L0 R hpad
  have hacc : (BranchMirror.tail3L.run (BranchMirror.tail3Lsteps npad u v)
      (BranchMirror.tail3LIn npad u v L0 R)).state = BranchMirror.tail3L.accept := by
    rw [h3.1]; rfl
  have hmain := orAcc_run_left StepB.tail3 BranchMirror.tail3L tail3_blank_eq
    (BranchMirror.tail3LIn npad u v L0 R) (BranchMirror.tail3Lsteps npad u v) h3.2 hacc
  rw [h3.1] at hmain
  rw [dirStep_run_eq]
  have hIn : dirStepInL npad u v L0 R
      = mq (fun q => Sum.inr (Sum.inr q)) (BranchMirror.tail3LIn npad u v L0 R) := rfl
  rw [hIn]
  simpa [dirStepOutL, BranchMirror.tail3LOut, BranchMirror.tail3LOut3] using hmain

/-- **`dirStep_nohalt_left`**：左支全程不停机（两条半句）。 -/
theorem dirStep_nohalt_left (npad u v : ℕ) (L0 R : List ΓL) (hpad : u + 2 ≤ v + npad)
    (i : ℕ) (hi : i < BranchMirror.tail3Lsteps npad u v + 1) :
    ((dirStep false).run i (dirStepInL npad u v L0 R)).state ≠ (dirStep false).accept
      ∧ ((dirStep false).run i (dirStepInL npad u v L0 R)).state
        ≠ (dirStep false).reject := by
  have h3 := BranchMirror.tail3L_run npad u v L0 R hpad
  have hmain := orAcc_nohalt_inr StepB.tail3 BranchMirror.tail3L tail3_blank_eq
    (BranchMirror.tail3LIn npad u v L0 R) (BranchMirror.tail3Lsteps npad u v) h3.2 i hi
  rw [dirStep_run_eq]
  have hIn : dirStepInL npad u v L0 R
      = mq (fun q => Sum.inr (Sum.inr q)) (BranchMirror.tail3LIn npad u v L0 R) := rfl
  rw [hIn]
  exact hmain

/-! ## 5. 真跑核对（`decide` 核内真算，不是 `#eval` 打印） -/

-- 右支步数：`tail3steps 1 0 3 0 + 1 = 35`（尾机 34 步 + 汇合 1 步）
example : StepB.tail3steps 1 0 3 0 + 1 = 35 := by decide

-- **右支真跑**（`npad=1, u=0, pad2=3, kk=0`）：落点逐字 = `dirStepOutL` 那一侧的形状
example : (dirStep true).run 35 (dirStepInR 1 0 3 0 [] []) = dirStepOutR 1 0 3 0 [] [] := by
  decide

-- 左支步数：`tail3Lsteps 1 0 1 + 1 = 61`
example : BranchMirror.tail3Lsteps 1 0 1 + 1 = 61 := by decide

-- **左支真跑**（`npad=1, u=0, v=1`、`L0=[z,o]`）
example : (dirStep false).run 61 (dirStepInL 1 0 1 [z, o] []) = dirStepOutL 1 0 1 [z, o] [] := by
  decide


/-! ## 6. `stepB` 串机：`sB3 ▸ dirStep`（阶段 7 ▸ 8 ▸ 分叉的 9/10/11）

**实测接缝**（本文件开头那个探针）：`StepB.sB3_run` 的出口配置

```
⟨Sum.inr 1, slotOut k₃ (slotOut k₂ (slotOut k₁ (L1 k L))), x, tail9 npad u pad2 kk R⟩
```

与 `dirStepInR` 的入口**逐字相同**（左文 = `slotOut` 三摞、头 `x`、右文 = `tail9`）。
`#eval` 实测（`scratch/probe_assemble.lean`）两边都打印 `L=soooxwsooxwsooxwso <x> R=wooozwwwsoz`。
所以 `stepB` 的真正装配是

```
stepB2 d := sB3 ▸ dirStep d      （= restore ▸ markX ▸ carry3 ▸ markX ▸ 分支尾机）
```

而 `StepB.stepB`（阶段 7→11 的老串机）恰好就是 `sB3 ▸ tail3` —— 即 `dirStep true` 那一支
（`stepB2Out_tape_eq_stepBOut` 逐字段核对）。**`bridge3` 与 `restoreBack` 不在本链上**
（实测：`bridge3` 出口头在 `x`、右文是表残余；`restoreBack` 入口头在 `y`、左文 `s :: L`——
两者都与 `sB3` 的入口/出口不符；`bridge3` 是 `carry3` 的另一种做法，`restoreBack` 是
`sB3` 的退化前缀，都是**内部**件，不是前驱）。 -/

/-- `stepB` 的分支串机：`sB3 ▸ dirStep d`。 -/
def stepB2 (d : Bool) : TM (StepB.QB3 ⊕ QD) ΓL := StepB.sB3.seq (dirStep d)

/-- 步数：`sB3` 的 + 交接 1 步 + 尾机（含汇合）的。 -/
def stepB2steps (k pad1 k1 k2 k3 npad u pad2 kk : ℕ) : ℕ :=
  StepB.sB3steps k pad1 k1 k2 k3 + 1 + (StepB.tail3steps npad u pad2 kk + 1)

/-- `sB3` 出口的左文（`slotOut` 三摞）。 -/
def stepBLeft3 (k pad1 k1 k2 k3 : ℕ) (L : List ΓL) : List ΓL :=
  Carry.slotOut k3 pad1 (Carry.slotOut k2 pad1 (Carry.slotOut k1 pad1 (StepB.L1 k L)))

/-- `sB3` 的入口配置（内层，`seq_round` 的 `c`）。 -/
def sB3Core (k pad1 k1 k2 k3 npad u pad2 kk : ℕ) (L R : List ΓL) :
    Cfg StepB.QB3 ΓL :=
  ⟨Sum.inl (Sum.inl (Sum.inl (0 : Fin 3))), s :: L, y,
    List.replicate k y ++ z :: StepB.tail8 pad1 k1 k2 k3 (StepB.tail9 npad u pad2 kk R)⟩

/-- `stepB2` 入口。 -/
def stepB2In (k pad1 k1 k2 k3 npad u pad2 kk : ℕ) (L R : List ΓL) :
    Cfg (StepB.QB3 ⊕ QD) ΓL :=
  mq Sum.inl (sB3Core k pad1 k1 k2 k3 npad u pad2 kk L R)

/-- `stepB2` 出口：状态 = 分支机的共用接受态，带子 = `sB3` 的 `slotOut` 三摞 + 新状态格。 -/
def stepB2Out (k pad1 k1 k2 k3 npad u pad2 kk : ℕ) (L R : List ΓL) :
    Cfg (StepB.QB3 ⊕ QD) ΓL :=
  mq Sum.inr (dirStepOutR npad u pad2 kk (stepBLeft3 k pad1 k1 k2 k3 L) R)

theorem sB3_blank_eq : StepB.sB3.blank = (dirStep true).blank := by
  rw [dirStep_blank]; rfl

/-- **`stepB2_run`**：`sB3 ▸ dirStep true` 整趟（阶段 7 ▸ 8 ▸ 7 的右支 9/10/11）+ 全程不停机。 -/
theorem stepB2_run (k pad1 k1 k2 k3 npad u pad2 kk : ℕ) (L R : List ΓL)
    (h1 : k1 + 2 ≤ pad1) (h2 : k2 + 2 ≤ pad1) (h3 : k3 + 2 ≤ pad1)
    (h4 : kk + 2 ≤ pad2) :
    (stepB2 true).run (stepB2steps k pad1 k1 k2 k3 npad u pad2 kk)
        (stepB2In k pad1 k1 k2 k3 npad u pad2 kk L R)
      = stepB2Out k pad1 k1 k2 k3 npad u pad2 kk L R
    ∧ ∀ i < stepB2steps k pad1 k1 k2 k3 npad u pad2 kk,
        ((stepB2 true).run i
            (stepB2In k pad1 k1 k2 k3 npad u pad2 kk L R)).state
            ≠ (stepB2 true).accept
        ∧ ((stepB2 true).run i
            (stepB2In k pad1 k1 k2 k3 npad u pad2 kk L R)).state
            ≠ (stepB2 true).reject := by
  have h3r := StepB.sB3_run k pad1 k1 k2 k3 npad u pad2 kk L R h1 h2 h3
  have hleft : stepBLeft3 k pad1 k1 k2 k3 L =
      Carry.slotOut k3 pad1 (Carry.slotOut k2 pad1
        (Carry.slotOut k1 pad1 (StepB.L1 k L))) := rfl
  -- 尾机的入口 = `dirStepInR`（逐字）
  have hN : (dirStep true).run (StepB.tail3steps npad u pad2 kk + 1)
      ⟨(dirStep true).start, stepBLeft3 k pad1 k1 k2 k3 L, x,
        StepB.tail9 npad u pad2 kk R⟩
      = dirStepOutR npad u pad2 kk (stepBLeft3 k pad1 k1 k2 k3 L) R := by
    rw [← dirStepInR_state npad u pad2 kk (stepBLeft3 k pad1 k1 k2 k3 L) R]
    simpa [dirStepInR, mq, StepB.tail9] using
      dirStep_run_right npad u pad2 kk (stepBLeft3 k pad1 k1 k2 k3 L) R h4
  have hNs : ∀ i < StepB.tail3steps npad u pad2 kk + 1,
      ((dirStep true).run i ⟨(dirStep true).start, stepBLeft3 k pad1 k1 k2 k3 L, x,
          StepB.tail9 npad u pad2 kk R⟩).state ≠ (dirStep true).accept
      ∧ ((dirStep true).run i ⟨(dirStep true).start, stepBLeft3 k pad1 k1 k2 k3 L, x,
          StepB.tail9 npad u pad2 kk R⟩).state ≠ (dirStep true).reject := by
    intro i hi
    rw [← dirStepInR_state npad u pad2 kk (stepBLeft3 k pad1 k1 k2 k3 L) R]
    simpa [dirStepInR, mq, StepB.tail9] using
      dirStep_nohalt_right npad u pad2 kk (stepBLeft3 k pad1 k1 k2 k3 L) R h4 i hi
  have hmain := Search5Run.seq_round StepB.sB3 (dirStep true) sB3_blank_eq
    (sB3Core k pad1 k1 k2 k3 npad u pad2 kk L R)
    (StepB.sB3steps k pad1 k1 k2 k3)
    ⟨Sum.inr (1 : Fin 3), stepBLeft3 k pad1 k1 k2 k3 L, x,
      StepB.tail9 npad u pad2 kk R⟩
    h3r.1 h3r.2 rfl (StepB.tail3steps npad u pad2 kk + 1)
    (dirStepOutR npad u pad2 kk (stepBLeft3 k pad1 k1 k2 k3 L) R) hN hNs
  refine ⟨?_, ?_⟩
  · simpa [stepB2, stepB2steps, stepB2In, stepB2Out, sB3Core, mq] using hmain.1
  · intro i hi
    exact hmain.2 i (by simpa [stepB2steps] using hi)

/-- **核对**：`stepB2 true` 的出口带子逐字段 = 老串机 `StepB.stepB` 的出口 `stepBOut`
（同一台机、同一个出口；只是状态层从 `Fin 3` 换成了分支机的共用接受态）。 -/
theorem stepB2Out_tape_eq_stepBOut (k pad1 k1 k2 k3 npad u pad2 kk : ℕ) (L R : List ΓL) :
    (stepB2Out k pad1 k1 k2 k3 npad u pad2 kk L R).left
        = (StepB.stepBOut k pad1 k1 k2 k3 npad u pad2 kk L R).left
      ∧ (stepB2Out k pad1 k1 k2 k3 npad u pad2 kk L R).head
        = (StepB.stepBOut k pad1 k1 k2 k3 npad u pad2 kk L R).head
      ∧ (stepB2Out k pad1 k1 k2 k3 npad u pad2 kk L R).right
        = (StepB.stepBOut k pad1 k1 k2 k3 npad u pad2 kk L R).right := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [stepB2Out, dirStepOutR, stepBLeft3, StepB.stepBOut, StepB.L1, mq]

/-- 步数账（与老 `stepBsteps` 的差）：`stepB2steps - stepBsteps` 恰好等于
「汇合 1 步 + 分支机骨架 0 步」——即本装配相对老串机**只多 1 步**。 -/
theorem stepB2steps_eq (k pad1 k1 k2 k3 npad u pad2 kk : ℕ) :
    stepB2steps k pad1 k1 k2 k3 npad u pad2 kk
      = StepB.sB3steps k pad1 k1 k2 k3 + 2 + StepB.tail3steps npad u pad2 kk := by
  simp only [stepB2steps]
  omega

-- 步数实例（`decide` 真算）：`sB3 79 + 交接 1 + 尾机 35 = 115`
example : stepB2steps 0 2 0 0 0 1 0 3 0 = 115 := by decide
-- 同参数下老串机 `StepB.stepBsteps` = 114 ⇒ 本装配相对老串机**只多 1 步**（汇合那一步）
example : StepB.stepBsteps 0 2 0 0 0 1 0 3 0 = 114 := by decide
example : StepB.sB3steps 0 2 0 0 0 = 79 := by decide
example : StepB.tail3steps 1 0 3 0 + 1 = 35 := by decide

set_option maxRecDepth 400000 in
-- **整趟真跑**（`decide` 核内真算 115 步）：落点逐字 = `stepB2Out`
example : (stepB2 true).run 115 (stepB2In 0 2 0 0 0 1 0 3 0 [] []) =
    stepB2Out 0 2 0 0 0 1 0 3 0 [] [] := by decide

/-! ## 7. `stepTM`：走一趟 = 一次查表模拟步

`stepB2 true` 的出口**带子**就是 `StepChain12.phase12_run_cfg` 的入口：

```
stepB2 出口：⟨_, s :: (w^(pad2-kk-1) ++ (x :: …)), o, o^kk z :: R⟩
phase12 入口：⟨_, L,                              o, (encCfgW W kk vs).tail ++ R₀⟩
             (encCfgW W kk vs).tail = o^kk z :: w^(W-(kk+2)) ++ s :: encCellsW W vs
```

差别只在状态层（`Sum.inl 0` vs `Sum.inr …`），由 `TM.seq` 的交接处理。所以

```
stepTM := stepB2 true ▸ phase12
```

是「阶段 7 ▸ 8 ▸ 分支的 9/10/11 ▸ 查下一格」：**走一趟 = 把新状态写回配置、再起步查下一格**，
即一次查表模拟步的形状。

⚠️ **口径（别哄）**：`stepA ▸ stepB` **接不上**，实测：`StepA.stepAOut` 的头在 `z`、
左文以 `o^(k+1)` 起；而 `stepB2In` 的头在 `y`、左文是 `s :: L`。两条设计平行：
固定槽设计那边 `StepOneStep.oneStep`（= `stepA ▸ toMark3 ▸ rearm ▸ slotWriteS ▸ slotNavX ▸ toSlot0`）
才是 `stepA ▸ 阶段7–11` 的那条真正的串机（`ChainJoin.oneStepThenPhase12` 已把它接到 `phase12`）。
本文件这条是 `sB3`/`sB3Run` 那条设计（阶段 7 ▸ 8 的独立实现）的收口。 -/

/-- `phase12` 的步数（`phase12_run_cfg` 那个显式式子）。 -/
def phase12Cost (W v n : ℕ) : ℕ := (W + 1) + 1 + (n * W + v + 3) + 1 + (n * W + v + 3)

/-- 整趟串机：`stepB2 true ▸ phase12`。 -/
def stepTM : TM ((StepB.QB3 ⊕ QD) ⊕ ChainJoin.Q12) ΓL := (stepB2 true).seq StepChain12.phase12

/-- 整趟步数。 -/
def stepTMsteps (k pad1 k1 k2 k3 npad u pad2 kk W v : ℕ) (A : List (ℕ × Bool)) : ℕ :=
  stepB2steps k pad1 k1 k2 k3 npad u pad2 kk + 1 + phase12Cost W v A.length

/-- 整趟入口：`stepB2In` 的那条带子，右文的 `R` 取「下一格 + 格区尾部」
（就是 `phase12` 入口要的 `(encCfgW W kk vs).tail` 之后的形态）。 -/
def stepTMIn (k pad1 k1 k2 k3 npad u pad2 kk W v : ℕ) (A B : List (ℕ × Bool))
    (L R0 : List ΓL) : Cfg ((StepB.QB3 ⊕ QD) ⊕ ChainJoin.Q12) ΓL :=
  mq Sum.inl (stepB2In k pad1 k1 k2 k3 npad u pad2 kk L
    (List.replicate (W - (kk + 2)) w ++ s ::
      (Lookup.CfgCodec.encCellsW W (A ++ (v, true) :: B) ++ R0)))

/-- 整趟出口（逐字 = `phase12_run_cfg` 的出口，状态注入进外层）。 -/
def stepTMOut (k pad1 k1 k2 k3 npad u pad2 kk W v : ℕ) (A B : List (ℕ × Bool))
    (L R0 : List ΓL) : Cfg ((StepB.QB3 ⊕ QD) ⊕ ChainJoin.Q12) ΓL :=
  ⟨Sum.inr (Sum.inr (Sum.inr (1 : Fin 3))),
    s :: (List.replicate (W - (kk + 2)) w ++
      (z :: (List.replicate (kk + 1) x ++
        (stepB2Out k pad1 k1 k2 k3 npad u pad2 kk L
          (List.replicate (W - (kk + 2)) w ++ s ::
            (Lookup.CfgCodec.encCellsW W (A ++ (v, true) :: B) ++ R0))).left))),
    o,
    (Lookup.CfgCodec.encCellsW W A ++ List.replicate (v + 1) o).tail ++
      x :: (List.replicate (W - (v + 2)) w ++ (Lookup.CfgCodec.encCellsW W B ++ R0))⟩

set_option maxHeartbeats 3000000 in
/-- **`stepTM_run`**：整趟 `7 ▸ 8 ▸ (9/10/11) ▸ 查下一格` + 全程不停机。

`kk`（写进去的状态值）在下一步就是「头格子的值」⇒ `q := kk`；步数
`stepB2steps + 1 + phase12Cost W v |A|`。 -/
theorem stepTM_run (k pad1 k1 k2 k3 npad u pad2 kk W v : ℕ) (A B : List (ℕ × Bool))
    (L R0 : List ΓL)
    (h1 : k1 + 2 ≤ pad1) (h2 : k2 + 2 ≤ pad1) (h3 : k3 + 2 ≤ pad1)
    (h4 : kk + 2 ≤ pad2) (hq : kk + 2 ≤ W) (hv : v + 2 ≤ W)
    (hA : ∀ p ∈ A, p.2 = false) (hAW : ∀ p ∈ A, p.1 + 2 ≤ W)
    (hBW : ∀ p ∈ B, p.1 + 2 ≤ W) :
    (stepTM).run (stepTMsteps k pad1 k1 k2 k3 npad u pad2 kk W v A)
        (stepTMIn k pad1 k1 k2 k3 npad u pad2 kk W v A B L R0)
      = stepTMOut k pad1 k1 k2 k3 npad u pad2 kk W v A B L R0
    ∧ ∀ i < stepTMsteps k pad1 k1 k2 k3 npad u pad2 kk W v A,
        ((stepTM).run i
            (stepTMIn k pad1 k1 k2 k3 npad u pad2 kk W v A B L R0)).state
            ≠ (stepTM).accept
        ∧ ((stepTM).run i
            (stepTMIn k pad1 k1 k2 k3 npad u pad2 kk W v A B L R0)).state
            ≠ (stepTM).reject := by
  have hB2 := stepB2_run k pad1 k1 k2 k3 npad u pad2 kk L
    (List.replicate (W - (kk + 2)) w ++ s ::
      (Lookup.CfgCodec.encCellsW W (A ++ (v, true) :: B) ++ R0)) h1 h2 h3 h4
  -- `phase12` 的入口：把 `stepB2Out` 的右文重写成 `(encCfgW …).tail ++ R₀`
  have hright : (stepB2Out k pad1 k1 k2 k3 npad u pad2 kk L
        (List.replicate (W - (kk + 2)) w ++ s ::
          (Lookup.CfgCodec.encCellsW W (A ++ (v, true) :: B) ++ R0))).right
      = (Lookup.CfgCodec.encCfgW W kk (A ++ (v, true) :: B)).tail ++ R0 := by
    rw [StepChain12.encCfgW_tail_eq]
    simp [stepB2Out, dirStepOutR, mq, List.append_assoc, List.cons_append]
  have hleft : (stepB2Out k pad1 k1 k2 k3 npad u pad2 kk L
        (List.replicate (W - (kk + 2)) w ++ s ::
          (Lookup.CfgCodec.encCellsW W (A ++ (v, true) :: B) ++ R0))).left
      = s :: (List.replicate (pad2 - (kk + 1)) w ++
        (x :: (List.replicate (kk + 1) o ++
          ((List.replicate npad w ++ List.replicate (u + 1) o).reverse ++ z ::
            stepBLeft3 k pad1 k1 k2 k3 L)))) := rfl
  have hstart : (StepChain12.phase12).start = (Sum.inl 0 : Fin 4 ⊕ (Fin 3 ⊕ Fin 3)) := rfl
  have hN := ChainJoin.phase12_run_cfg_safe W kk v hq hv A B hA hAW hBW
    (stepB2Out k pad1 k1 k2 k3 npad u pad2 kk L
      (List.replicate (W - (kk + 2)) w ++ s ::
        (Lookup.CfgCodec.encCellsW W (A ++ (v, true) :: B) ++ R0))).left R0
  -- 把入口右文的两种写法对齐
  have hNrun : (StepChain12.phase12).run (phase12Cost W v A.length)
      ⟨(StepChain12.phase12).start,
        (stepB2Out k pad1 k1 k2 k3 npad u pad2 kk L
          (List.replicate (W - (kk + 2)) w ++ s ::
            (Lookup.CfgCodec.encCellsW W (A ++ (v, true) :: B) ++ R0))).left, o,
        (stepB2Out k pad1 k1 k2 k3 npad u pad2 kk L
          (List.replicate (W - (kk + 2)) w ++ s ::
            (Lookup.CfgCodec.encCellsW W (A ++ (v, true) :: B) ++ R0))).right⟩
      = ⟨Sum.inr (Sum.inr (1 : Fin 3)),
          s :: (List.replicate (W - (kk + 2)) w ++
            (z :: (List.replicate (kk + 1) x ++
              (stepB2Out k pad1 k1 k2 k3 npad u pad2 kk L
                (List.replicate (W - (kk + 2)) w ++ s ::
                  (Lookup.CfgCodec.encCellsW W (A ++ (v, true) :: B) ++ R0))).left))),
          o,
          (Lookup.CfgCodec.encCellsW W A ++ List.replicate (v + 1) o).tail ++
            x :: (List.replicate (W - (v + 2)) w ++
              (Lookup.CfgCodec.encCellsW W B ++ R0))⟩ := by
    simpa [phase12Cost, List.append_assoc, hright, hleft, hstart] using hN.1
  have hNsafe : ∀ i < phase12Cost W v A.length,
      ((StepChain12.phase12).run i
        ⟨(StepChain12.phase12).start,
          (stepB2Out k pad1 k1 k2 k3 npad u pad2 kk L
            (List.replicate (W - (kk + 2)) w ++ s ::
              (Lookup.CfgCodec.encCellsW W (A ++ (v, true) :: B) ++ R0))).left, o,
          (stepB2Out k pad1 k1 k2 k3 npad u pad2 kk L
            (List.replicate (W - (kk + 2)) w ++ s ::
              (Lookup.CfgCodec.encCellsW W (A ++ (v, true) :: B) ++ R0))).right⟩).state
          ≠ (StepChain12.phase12).accept
      ∧ ((StepChain12.phase12).run i
        ⟨(StepChain12.phase12).start,
          (stepB2Out k pad1 k1 k2 k3 npad u pad2 kk L
            (List.replicate (W - (kk + 2)) w ++ s ::
              (Lookup.CfgCodec.encCellsW W (A ++ (v, true) :: B) ++ R0))).left, o,
          (stepB2Out k pad1 k1 k2 k3 npad u pad2 kk L
            (List.replicate (W - (kk + 2)) w ++ s ::
              (Lookup.CfgCodec.encCellsW W (A ++ (v, true) :: B) ++ R0))).right⟩).state
          ≠ (StepChain12.phase12).reject := by
    intro i hi
    have hentry :
        (⟨(StepChain12.phase12).start,
          (stepB2Out k pad1 k1 k2 k3 npad u pad2 kk L
            (List.replicate (W - (kk + 2)) w ++ s ::
              (Lookup.CfgCodec.encCellsW W (A ++ (v, true) :: B) ++ R0))).left, o,
          (stepB2Out k pad1 k1 k2 k3 npad u pad2 kk L
            (List.replicate (W - (kk + 2)) w ++ s ::
              (Lookup.CfgCodec.encCellsW W (A ++ (v, true) :: B) ++ R0))).right⟩ : Cfg ChainJoin.Q12 ΓL)
        = ⟨(StepChain12.phase12).start,
          (stepB2Out k pad1 k1 k2 k3 npad u pad2 kk L
            (List.replicate (W - (kk + 2)) w ++ s ::
              (Lookup.CfgCodec.encCellsW W (A ++ (v, true) :: B) ++ R0))).left, o,
          (Lookup.CfgCodec.encCfgW W kk (A ++ (v, true) :: B)).tail ++ R0⟩ := by
      rw [hright]
    rw [hentry]
    exact hN.2 i hi
  have hbl : (stepB2 true).blank = StepChain12.phase12.blank := by decide
  have hmain := Search5Run.seq_round (stepB2 true) StepChain12.phase12 hbl
    (stepB2In k pad1 k1 k2 k3 npad u pad2 kk L
      (List.replicate (W - (kk + 2)) w ++ s ::
        (Lookup.CfgCodec.encCellsW W (A ++ (v, true) :: B) ++ R0)))
    (stepB2steps k pad1 k1 k2 k3 npad u pad2 kk)
    (stepB2Out k pad1 k1 k2 k3 npad u pad2 kk L
      (List.replicate (W - (kk + 2)) w ++ s ::
        (Lookup.CfgCodec.encCellsW W (A ++ (v, true) :: B) ++ R0)))
    hB2.1 hB2.2 rfl
    (phase12Cost W v A.length)
    ⟨Sum.inr (Sum.inr (1 : Fin 3)),
      s :: (List.replicate (W - (kk + 2)) w ++
        (z :: (List.replicate (kk + 1) x ++
          (stepB2Out k pad1 k1 k2 k3 npad u pad2 kk L
            (List.replicate (W - (kk + 2)) w ++ s ::
              (Lookup.CfgCodec.encCellsW W (A ++ (v, true) :: B) ++ R0))).left))),
      o,
      (Lookup.CfgCodec.encCellsW W A ++ List.replicate (v + 1) o).tail ++
        x :: (List.replicate (W - (v + 2)) w ++ (Lookup.CfgCodec.encCellsW W B ++ R0))⟩
    hNrun hNsafe
  refine ⟨?_, ?_⟩
  · simpa [stepTM, stepTMsteps, stepTMIn, stepTMOut, sB3Core, mq] using hmain.1
  · intro i hi
    exact hmain.2 i (by simpa [stepTMsteps] using hi)


/-! ## 8. 真跑核对 -/

-- 步数：`115 + 1 + 11 = 127`
example : stepTMsteps 0 2 0 0 0 1 0 3 0 2 0 ([] : List (ℕ × Bool)) = 127 := by decide
example : phase12Cost 2 0 0 = 11 := by decide

set_option maxRecDepth 400000 in
/-- **整趟真跑**（`decide` 核内真算 127 步）：`7 ▸ 8 ▸ 尾机 ▸ 查下一格` 的落点逐字 = `stepTMOut`。 -/
example : (stepTM).run 127
    (stepTMIn 0 2 0 0 0 1 0 3 0 2 0 [] [] [] []) =
    stepTMOut 0 2 0 0 0 1 0 3 0 2 0 [] [] [] [] := by decide

end StepBAssemble
end PvsNP

#print axioms PvsNP.StepBAssemble.orAcc_run_right
#print axioms PvsNP.StepBAssemble.orAcc_run_left
#print axioms PvsNP.StepBAssemble.dirStep_run_right
#print axioms PvsNP.StepBAssemble.dirStep_run_left
#print axioms PvsNP.StepBAssemble.dirStep_nohalt_right
#print axioms PvsNP.StepBAssemble.dirStep_nohalt_left
#print axioms PvsNP.StepBAssemble.stepB2_run
#print axioms PvsNP.StepBAssemble.stepB2Out_tape_eq_stepBOut
#print axioms PvsNP.StepBAssemble.stepTM_run
