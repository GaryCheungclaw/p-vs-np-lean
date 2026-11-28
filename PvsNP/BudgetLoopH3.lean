import PvsNP.BudgetLoopH2

/-!
# P8d 多格预算罐 `shellTM6`：`g` 个只读回合真的扣掉 `g` 格

`BudgetLoopH2.shellTM3` 的预算罐只能扣一格：扣法是「涂 `hz` + 右移」，一个回合后预算块
**近端就是** `hz`，重启退一格必撞它 ⇒ 对任意 `g ≥ 1` 只允许 1 个继续回合。本轮把外壳从
`Fin 4` 扩到 `Fin 6`，加两个走位状态：

```
   inr 1: 盲左退一格 → inr 4
   inr 4: 「左走跳过已消耗段」  读到 hz → 左移，留在 4
                                读到 hw → 扣一格（涂 hz）、右移、转 5
                                其它（左墙 ho）→ inr 3（拒绝）
   inr 5: 「右走回预算块末端」  读到 hz → 右移，留在 5
                                读到 ho → 交回 inl R.start
                                其它 → inr 3（拒绝）
   inr 0: 预算格调度（与 `shellTM3` 同义，本机里不可达，只为 δ 全定义）
   inr 2 / inr 3: 停机固定点
```

带子几何（预算块在状态段左侧，左墙是 `ho`，近端是分隔符 `ho`）：

```
   ... L0  ho  hz^c  hw^n  ho | ho^q hz t
            ↑左墙 └─已消耗─┘└剩─┘ ↑分隔符（读头）
```

入口 `E(c,n) = ⟨inl R.start, hz^c ++ hw^n ++ ho :: L0, ho, ho^q ++ hz :: t⟩`。

* 一个继续回合（第 `c` 格）：判 `4q+8` + 出口 1 + 退格 1 + 跳过 `c` 个 `hz` + 扣格 1
  + 右回 `c` 个 `hz` + 交接 1 = **`4q + 2c + 12`**；
* `g` 个回合：`Σ_{c<g}(4q+2c+12) = g(4q+12) + g(g−1)` 步，`hw^g ↦ hz^g`；
* 预算耗尽：再判一趟 + 退格穿过 `hz^g` 撞左墙 `ho` ⇒ `inr 3`，`4q + g + 11` 步。

零 sorry。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace PvsNP
namespace BudgetLoopH3

open PvsNP
open PvsNP.HeadTM3 (ΓH hz ho hx hw hs)
open PvsNP.ChkStateH
open PvsNP.BudgetLoopH2

variable {a r : ℕ}

/-- 本文件用到的字母表事实（`HeadTM3` 的定理没 `open` 进来）。 -/
theorem hz_ne_ho' : hz ≠ ho := by decide
theorem hw_ne_hz' : hw ≠ hz := by decide

/-! ## 1. 六态外壳 `shellTM6` -/

def shellTM6 {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) : TM (Q ⊕ Fin 6) ΓH where
  start := Sum.inl R.start
  accept := Sum.inr 2
  reject := Sum.inr 3
  blank := R.blank
  inp := R.inp
  δ := fun q g =>
    match q with
    | Sum.inl qr =>
        if qr = R.accept then (Sum.inr 2, g, Dir.stay)
        else if qr = R.reject then (Sum.inr 3, g, Dir.stay)
        else if qr = cont then (Sum.inr 1, g, Dir.stay)
        else
          let t := R.δ qr g
          (Sum.inl t.1, t.2.1, t.2.2)
    | Sum.inr qc =>
        if qc = 0 then
          (if g = hw then (Sum.inr 5, hz, Dir.right)
           else if g = ho then (Sum.inl R.start, ho, Dir.stay)
           else (Sum.inr 3, g, Dir.stay))
        else if qc = 1 then (Sum.inr 4, g, Dir.left)
        else if qc = 4 then
          (if g = hz then (Sum.inr 4, hz, Dir.left)
           else if g = hw then (Sum.inr 5, hz, Dir.right)
           else (Sum.inr 3, g, Dir.stay))
        else if qc = 5 then
          (if g = hz then (Sum.inr 5, hz, Dir.right)
           else if g = ho then (Sum.inl R.start, ho, Dir.stay)
           else (Sum.inr 3, g, Dir.stay))
        else (Sum.inr qc, g, Dir.stay)

theorem shell6_start {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) :
    (shellTM6 R cont).start = Sum.inl R.start := rfl
theorem shell6_accept {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) :
    (shellTM6 R cont).accept = (Sum.inr 2 : Q ⊕ Fin 6) := rfl
theorem shell6_reject {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) :
    (shellTM6 R cont).reject = (Sum.inr 3 : Q ⊕ Fin 6) := rfl
theorem shell6_blank {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) :
    (shellTM6 R cont).blank = R.blank := rfl

theorem shell6_accept_ne_reject {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) :
    (shellTM6 R cont).accept ≠ (shellTM6 R cont).reject := by
  rw [shell6_accept, shell6_reject]
  exact fun h => absurd (Sum.inr.inj h) (by decide)

theorem shell6_move {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) (s : Q)
    (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    (shellTM6 R cont).move (Sum.inl s) l a r d
      = ⟨Sum.inl (R.move s l a r d).state, (R.move s l a r d).left,
          (R.move s l a r d).head, (R.move s l a r d).right⟩ := by
  cases d <;> cases l <;> cases r <;> rfl

theorem shell6_not_halted_inl {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) (q : Q)
    (l : List ΓH) (a : ΓH) (r : List ΓH) :
    ¬ (shellTM6 R cont).halted ⟨Sum.inl q, l, a, r⟩ := by
  show ¬ (Sum.inl q = (Sum.inr 2 : Q ⊕ Fin 6) ∨ Sum.inl q = Sum.inr 3)
  simp

theorem shell6_not_halted_inr {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (qc : Fin 6) (l : List ΓH) (a : ΓH) (r : List ΓH) (h2 : qc ≠ 2) (h3 : qc ≠ 3) :
    ¬ (shellTM6 R cont).halted ⟨Sum.inr qc, l, a, r⟩ := by
  show ¬ (Sum.inr qc = (Sum.inr 2 : Q ⊕ Fin 6) ∨ Sum.inr qc = Sum.inr 3)
  simp [h2, h3]

theorem shell6_δ_inl {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) (q : Q) (g : ΓH)
    (hacc : q ≠ R.accept) (hrej : q ≠ R.reject) (hcont : q ≠ cont) :
    (shellTM6 R cont).δ (Sum.inl q) g
      = (Sum.inl (R.δ q g).1, (R.δ q g).2.1, (R.δ q g).2.2) := by
  simp [shellTM6, hacc, hrej, hcont]

theorem shell6_δ_accept {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (hne : R.accept ≠ R.reject) (hne2 : R.accept ≠ cont) (g : ΓH) :
    (shellTM6 R cont).δ (Sum.inl R.accept) g = (Sum.inr 2, g, Dir.stay) := by
  simp [shellTM6, hne, hne2]

theorem shell6_δ_reject {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (hne : R.reject ≠ R.accept) (hne2 : R.reject ≠ cont) (g : ΓH) :
    (shellTM6 R cont).δ (Sum.inl R.reject) g = (Sum.inr 3, g, Dir.stay) := by
  simp [shellTM6, hne, hne2]

theorem shell6_δ_cont {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (hacc : cont ≠ R.accept) (hrej : cont ≠ R.reject) (g : ΓH) :
    (shellTM6 R cont).δ (Sum.inl cont) g = (Sum.inr 1, g, Dir.stay) := by
  simp [shellTM6, hacc, hrej]

theorem shell6_δ_restart {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) (g : ΓH) :
    (shellTM6 R cont).δ (Sum.inr 1) g = (Sum.inr 4, g, Dir.left) := by
  simp [shellTM6]

theorem shell6_δ_seek_hz {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) :
    (shellTM6 R cont).δ (Sum.inr 4) hz = (Sum.inr 4, hz, Dir.left) := by
  simp [shellTM6]

theorem shell6_δ_seek_hw {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) :
    (shellTM6 R cont).δ (Sum.inr 4) hw = (Sum.inr 5, hz, Dir.right) := by
  simp [shellTM6, hw_ne_hz']

theorem shell6_δ_seek_other {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) (x : ΓH)
    (hx : x ≠ hz) (hxw : x ≠ hw) :
    (shellTM6 R cont).δ (Sum.inr 4) x = (Sum.inr 3, x, Dir.stay) := by
  simp [shellTM6, hx, hxw]

theorem shell6_δ_back_hz {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) :
    (shellTM6 R cont).δ (Sum.inr 5) hz = (Sum.inr 5, hz, Dir.right) := by
  simp [shellTM6]

theorem shell6_δ_back_ho {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) :
    (shellTM6 R cont).δ (Sum.inr 5) ho = (Sum.inl R.start, ho, Dir.stay) := by
  simp [shellTM6]

theorem shell6_δ_budget_hw {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) :
    (shellTM6 R cont).δ (Sum.inr 0) hw = (Sum.inr 5, hz, Dir.right) := by
  simp [shellTM6]

theorem shell6_δ_budget_ho {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) :
    (shellTM6 R cont).δ (Sum.inr 0) ho = (Sum.inl R.start, ho, Dir.stay) := by
  simp [shellTM6, ho, hw]

theorem shell6_δ_budget_other {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) (x : ΓH)
    (hx : x ≠ hw) (hxo : x ≠ ho) :
    (shellTM6 R cont).δ (Sum.inr 0) x = (Sum.inr 3, x, Dir.stay) := by
  simp [shellTM6, hx, hxo]

/-! ### 单步件 -/

theorem shell6_step_inl {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) (c : Cfg Q ΓH)
    (hacc : c.state ≠ R.accept) (hrej : c.state ≠ R.reject) (hcont : c.state ≠ cont) :
    (shellTM6 R cont).step ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inl (R.step c).state, (R.step c).left, (R.step c).head, (R.step c).right⟩ := by
  rcases hδ : R.δ c.state c.head with ⟨s, aa, d⟩
  have hnh : ¬ R.halted c := by
    rintro (h | h)
    · exact hacc h
    · exact hrej h
  have hR : R.step c = R.move s c.left aa c.right d := by
    unfold TM.step
    rw [if_neg hnh, hδ]
  have hS : (shellTM6 R cont).step ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = (shellTM6 R cont).move (Sum.inl s) c.left aa c.right d := by
    unfold TM.step
    rw [if_neg (shell6_not_halted_inl R cont c.state c.left c.head c.right),
      shell6_δ_inl R cont c.state c.head hacc hrej hcont, hδ]
  rw [hR, hS, shell6_move]

theorem shell6_step_accept {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (hne : R.accept ≠ R.reject) (hne2 : R.accept ≠ cont) (l : List ΓH) (a : ΓH)
    (r : List ΓH) :
    (shellTM6 R cont).step ⟨Sum.inl R.accept, l, a, r⟩ = ⟨Sum.inr 2, l, a, r⟩ := by
  unfold TM.step
  rw [if_neg (shell6_not_halted_inl R cont R.accept l a r),
    shell6_δ_accept R cont hne hne2 a]
  simp [TM.move]

theorem shell6_step_reject {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (hne : R.reject ≠ R.accept) (hne2 : R.reject ≠ cont) (l : List ΓH) (a : ΓH)
    (r : List ΓH) :
    (shellTM6 R cont).step ⟨Sum.inl R.reject, l, a, r⟩ = ⟨Sum.inr 3, l, a, r⟩ := by
  unfold TM.step
  rw [if_neg (shell6_not_halted_inl R cont R.reject l a r),
    shell6_δ_reject R cont hne hne2 a]
  simp [TM.move]

theorem shell6_step_cont {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (hacc : cont ≠ R.accept) (hrej : cont ≠ R.reject) (l : List ΓH) (a : ΓH)
    (r : List ΓH) :
    (shellTM6 R cont).step ⟨Sum.inl cont, l, a, r⟩ = ⟨Sum.inr 1, l, a, r⟩ := by
  unfold TM.step
  rw [if_neg (shell6_not_halted_inl R cont cont l a r),
    shell6_δ_cont R cont hacc hrej a]
  simp [TM.move]

/-- 重启：盲左退一格（源格 `b` 进右表）。 -/
theorem shell6_step_restart_cons {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (b : ΓH) (l' : List ΓH) (a : ΓH) (r : List ΓH) :
    (shellTM6 R cont).step ⟨Sum.inr 1, b :: l', a, r⟩ = ⟨Sum.inr 4, l', b, a :: r⟩ := by
  unfold TM.step
  rw [if_neg (shell6_not_halted_inr R cont 1 (b :: l') a r (by decide) (by decide)),
    shell6_δ_restart R cont a]
  rfl

/-- 左走跳过已消耗格（`hz`）：头落到更左一格。 -/
theorem shell6_step_seek_hz_cons {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (b : ΓH) (l' : List ΓH) (a : ΓH) (r : List ΓH) :
    (shellTM6 R cont).step ⟨Sum.inr 4, b :: l', hz, r⟩ = ⟨Sum.inr 4, l', b, hz :: r⟩ := by
  unfold TM.step
  rw [if_neg (shell6_not_halted_inr R cont 4 (b :: l') hz r (by decide) (by decide)),
    shell6_δ_seek_hz R cont]
  rfl

/-- 扣一格：读到 `hw` ⇒ 涂 `hz`、右移、转右走态 5。 -/
theorem shell6_step_seek_hw_cons {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (l : List ΓH) (b : ΓH) (r : List ΓH) :
    (shellTM6 R cont).step ⟨Sum.inr 4, l, hw, b :: r⟩ = ⟨Sum.inr 5, hz :: l, b, r⟩ := by
  unfold TM.step
  rw [if_neg (shell6_not_halted_inr R cont 4 l hw (b :: r) (by decide) (by decide)),
    shell6_δ_seek_hw R cont]
  rfl

/-- 撞左墙（非 `hz`、非 `hw`）：拒绝。 -/
theorem shell6_step_seek_other {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (l : List ΓH) (x : ΓH) (r : List ΓH) (hx : x ≠ hz) (hxw : x ≠ hw) :
    (shellTM6 R cont).step ⟨Sum.inr 4, l, x, r⟩ = ⟨Sum.inr 3, l, x, r⟩ := by
  unfold TM.step
  rw [if_neg (shell6_not_halted_inr R cont 4 l x r (by decide) (by decide)),
    shell6_δ_seek_other R cont x hx hxw]
  simp [TM.move]

/-- 右走回：跳过已消耗格（`hz`）。 -/
theorem shell6_step_back_hz_cons {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (b : ΓH) (l' : List ΓH) (a : ΓH) (r : List ΓH) :
    (shellTM6 R cont).step ⟨Sum.inr 5, b :: l', hz, a :: r⟩
      = ⟨Sum.inr 5, hz :: b :: l', a, r⟩ := by
  unfold TM.step
  rw [if_neg (shell6_not_halted_inr R cont 5 (b :: l') hz (a :: r) (by decide) (by decide)),
    shell6_δ_back_hz R cont]
  rfl

/-- 回到分隔符 `ho`：交回 `R.start`（带子不动）。 -/
theorem shell6_step_back_ho {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q)
    (l : List ΓH) (r : List ΓH) :
    (shellTM6 R cont).step ⟨Sum.inr 5, l, ho, r⟩ = ⟨Sum.inl R.start, l, ho, r⟩ := by
  unfold TM.step
  rw [if_neg (shell6_not_halted_inr R cont 5 l ho r (by decide) (by decide)),
    shell6_δ_back_ho R cont]
  simp [TM.move]

/-- **左半边 n 步 = `R` 的 n 步**（要求 `R` 途中不停机、控制态不是 `cont`）。 -/
theorem shell6_run_inl {Q : Type} [DecidableEq Q] (R : TM Q ΓH) (cont : Q) :
    ∀ (n : ℕ) (c : Cfg Q ΓH),
      (∀ i < n, ¬ R.halted (R.run i c) ∧ (R.run i c).state ≠ cont) →
      (shellTM6 R cont).run n ⟨Sum.inl c.state, c.left, c.head, c.right⟩
        = ⟨Sum.inl (R.run n c).state, (R.run n c).left, (R.run n c).head,
            (R.run n c).right⟩ := by
  intro n
  induction n with
  | zero => intro c _; rfl
  | succ n ih =>
    intro c hc
    show (shellTM6 R cont).run n ((shellTM6 R cont).step
      ⟨Sum.inl c.state, c.left, c.head, c.right⟩) = _
    rw [shell6_step_inl R cont c
      (hacc := fun h => (hc 0 (by omega)).1 (Or.inl h))
      (hrej := fun h => (hc 0 (by omega)).1 (Or.inr h))
      (hcont := fun h => (hc 0 (by omega)).2 h)]
    exact ih (R.step c) (fun i hi => ⟨fun h => (hc (i + 1) (by omega)).1 h,
      fun h => (hc (i + 1) (by omega)).2 h⟩)

/-! ## 2. `budgetLoopH3 = shellTM6 (chkStateTM a r)` -/

def budgetLoopH3 (a r : ℕ) : TM (QCS a r ⊕ Fin 6) ΓH :=
  shellTM6 (chkStateTM a r) (QCS.ex 1)

theorem blh3_start (a r : ℕ) :
    (budgetLoopH3 a r).start = (Sum.inl (QCS.p1 ⟨0, by omega⟩) : QCS a r ⊕ Fin 6) := rfl
theorem blh3_accept (a r : ℕ) :
    (budgetLoopH3 a r).accept = (Sum.inr 2 : QCS a r ⊕ Fin 6) := rfl
theorem blh3_reject (a r : ℕ) :
    (budgetLoopH3 a r).reject = (Sum.inr 3 : QCS a r ⊕ Fin 6) := rfl
theorem blh3_blank (a r : ℕ) : (budgetLoopH3 a r).blank = hz := rfl

/-- 判决机一趟过外壳（接受路，`2q+4` 步）。 -/
theorem blh3_run_chk_accept (q : ℕ) (L t : List ΓH) (hqa : q = a) :
    (budgetLoopH3 a r).run (2 * q + 4)
      ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), L, ho, List.replicate q ho ++ hz :: t⟩
      = ⟨Sum.inl (QCS.ex 2), L, ho, List.replicate q ho ++ hz :: t⟩ := by
  have hfin := chkState_run_accept (a := a) (r := r) q L t hqa
  have htr : ∀ i < 2 * q + 4,
      ((chkStateTM a r).run i ⟨QCS.p1 ⟨0, by omega⟩, L, ho,
        List.replicate q ho ++ hz :: t⟩).state ≠ QCS.ex 1 :=
    chk_trace_ne_ex1 hfin (qcs_ex_ne (by decide))
  show (shellTM6 (chkStateTM a r) (QCS.ex 1)).run (2 * q + 4)
      ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), L, ho, List.replicate q ho ++ hz :: t⟩ = _
  rw [shell6_run_inl (chkStateTM a r) (QCS.ex 1) (2 * q + 4) _
    (fun i hi => ⟨chkState_noHalt_accept q L t hqa i hi, htr i hi⟩), hfin]

/-- 判决机一趟过外壳（拒绝路，`4q+8` 步）。 -/
theorem blh3_run_chk_reject (q : ℕ) (L t : List ΓH) (hne : q ≠ a) (hqr : q = r) :
    (budgetLoopH3 a r).run (4 * q + 8)
      ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), L, ho, List.replicate q ho ++ hz :: t⟩
      = ⟨Sum.inl (QCS.ex 3), L, ho, List.replicate q ho ++ hz :: t⟩ := by
  have hfin := chkState_run_reject (a := a) (r := r) q L t hne hqr
  have htr : ∀ i < 4 * q + 8,
      ((chkStateTM a r).run i ⟨QCS.p1 ⟨0, by omega⟩, L, ho,
        List.replicate q ho ++ hz :: t⟩).state ≠ QCS.ex 1 :=
    chk_trace_ne_ex1 hfin (qcs_ex_ne (by decide))
  show (shellTM6 (chkStateTM a r) (QCS.ex 1)).run (4 * q + 8)
      ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), L, ho, List.replicate q ho ++ hz :: t⟩ = _
  rw [shell6_run_inl (chkStateTM a r) (QCS.ex 1) (4 * q + 8) _
    (fun i hi => ⟨chkState_noHalt_reject q L t hne hqr i hi, htr i hi⟩), hfin]

/-- 判决机一趟过外壳（继续路前缀，`4q+7` 步，终点 `b2c`）。 -/
theorem blh3_run_chk_cont_pre (q : ℕ) (L t : List ΓH) (hne : q ≠ a) (hne2 : q ≠ r) :
    (budgetLoopH3 a r).run (4 * q + 7)
      ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), L, ho, List.replicate q ho ++ hz :: t⟩
      = ⟨Sum.inl QCS.b2c, L, hx, List.replicate q ho ++ hz :: t⟩ := by
  have hfin := chkState_run_cont_pre (a := a) (r := r) q L t hne hne2
  have htr : ∀ i < 4 * q + 7,
      ((chkStateTM a r).run i ⟨QCS.p1 ⟨0, by omega⟩, L, ho,
        List.replicate q ho ++ hz :: t⟩).state ≠ QCS.ex 1 :=
    chk_trace_ne_ex1 hfin qcs_b2c_ne_ex1
  show (shellTM6 (chkStateTM a r) (QCS.ex 1)).run (4 * q + 7)
      ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), L, ho, List.replicate q ho ++ hz :: t⟩ = _
  rw [shell6_run_inl (chkStateTM a r) (QCS.ex 1) (4 * q + 7) _
    (fun i hi => ⟨chkState_noHalt_cont q L t hne hne2 i (by omega), htr i hi⟩), hfin]

/-- 判决机一趟过外壳（继续路，`4q+8` 步，终点 `inl ex 1`）。 -/
theorem blh3_run_chk_cont (q : ℕ) (L t : List ΓH) (hne : q ≠ a) (hne2 : q ≠ r) :
    (budgetLoopH3 a r).run (4 * q + 8)
      ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), L, ho, List.replicate q ho ++ hz :: t⟩
      = ⟨Sum.inl (QCS.ex 1), L, ho, List.replicate q ho ++ hz :: t⟩ := by
  have hpre := blh3_run_chk_cont_pre (a := a) (r := r) q L t hne hne2
  have hstep : (chkStateTM a r).step ⟨QCS.b2c, L, hx, List.replicate q ho ++ hz :: t⟩
      = ⟨QCS.ex 1, L, ho, List.replicate q ho ++ hz :: t⟩ :=
    step_back_hx QCS.b2c (QCS.ex 1) not_halted_b2c δ_b2c_hx L
      (List.replicate q ho ++ hz :: t)
  rw [show 4 * q + 8 = (4 * q + 7) + 1 from by ring, TM.run_add, hpre]
  show (shellTM6 (chkStateTM a r) (QCS.ex 1)).step
      ⟨Sum.inl QCS.b2c, L, hx, List.replicate q ho ++ hz :: t⟩
    = ⟨Sum.inl (QCS.ex 1), L, ho, List.replicate q ho ++ hz :: t⟩
  rw [shell6_step_inl (chkStateTM a r) (QCS.ex 1)
      ⟨QCS.b2c, L, hx, List.replicate q ho ++ hz :: t⟩
      (fun h => qcs_b2c_ne_ex2 h) (fun h => qcs_b2c_ne_ex3 h)
      (fun h => qcs_b2c_ne_ex1 h), hstep]

end BudgetLoopH3
end PvsNP

namespace PvsNP
namespace BudgetLoopH3

open PvsNP
open PvsNP.HeadTM3 (ΓH hz ho hx hw hs)
open PvsNP.ChkStateH
open PvsNP.BudgetLoopH2

variable {a r : ℕ}

/-! ## 3. 走位单步 + 走位闭式（`budgetLoopH3` 的具体实例） -/

/-- `replicate m hz ++ hz :: rr = replicate (m+1) hz ++ rr`（补一格）。 -/
theorem replicate_append_hz (m : ℕ) (rr : List ΓH) :
    List.replicate m hz ++ hz :: rr = List.replicate (m + 1) hz ++ rr := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show hz :: (List.replicate m hz ++ hz :: rr) = hz :: (List.replicate (m + 1) hz ++ rr)
    rw [ih]

/-- 继续出口 → 回合重启 `inr 1`。 -/
theorem blh3_step_ex1_cont (l : List ΓH) (x : ΓH) (rr : List ΓH) :
    (budgetLoopH3 a r).step ⟨Sum.inl (QCS.ex 1), l, x, rr⟩ = ⟨Sum.inr 1, l, x, rr⟩ :=
  shell6_step_cont (chkStateTM a r) (QCS.ex 1) (qcs_ex_ne (by decide)) (qcs_ex_ne (by decide))
    l x rr

/-- 重启：盲左退一格。 -/
theorem blh3_step_restart_cons (b : ΓH) (l' : List ΓH) (x : ΓH) (rr : List ΓH) :
    (budgetLoopH3 a r).step ⟨Sum.inr 1, b :: l', x, rr⟩ = ⟨Sum.inr 4, l', b, x :: rr⟩ :=
  shell6_step_restart_cons (chkStateTM a r) (QCS.ex 1) b l' x rr

/-- 左走跳过 `hz`。 -/
theorem blh3_step_seek_hz (b : ΓH) (l' : List ΓH) (rr : List ΓH) :
    (budgetLoopH3 a r).step ⟨Sum.inr 4, b :: l', hz, rr⟩ = ⟨Sum.inr 4, l', b, hz :: rr⟩ :=
  shell6_step_seek_hz_cons (chkStateTM a r) (QCS.ex 1) b l' hz rr

/-- 扣一格：`hw ↦ hz`、右移、转 5。 -/
theorem blh3_step_seek_hw (l : List ΓH) (b : ΓH) (rr : List ΓH) :
    (budgetLoopH3 a r).step ⟨Sum.inr 4, l, hw, b :: rr⟩ = ⟨Sum.inr 5, hz :: l, b, rr⟩ :=
  shell6_step_seek_hw_cons (chkStateTM a r) (QCS.ex 1) l b rr

/-- 右走跳过 `hz`（左表任意，可空）。 -/
theorem blh3_step_back_hz (l : List ΓH) (x : ΓH) (rr : List ΓH) :
    (budgetLoopH3 a r).step ⟨Sum.inr 5, l, hz, x :: rr⟩ = ⟨Sum.inr 5, hz :: l, x, rr⟩ := by
  show (shellTM6 (chkStateTM a r) (QCS.ex 1)).step ⟨Sum.inr 5, l, hz, x :: rr⟩ = _
  unfold TM.step
  rw [if_neg (shell6_not_halted_inr (chkStateTM a r) (QCS.ex 1) 5 l hz (x :: rr)
      (by decide) (by decide)), shell6_δ_back_hz]
  rfl

/-- 撞左墙 `ho`：预算耗尽 ⇒ 拒绝（停机）。 -/
theorem blh3_step_seek_wall (l : List ΓH) (rr : List ΓH) :
    (budgetLoopH3 a r).step ⟨Sum.inr 4, l, ho, rr⟩ = ⟨Sum.inr 3, l, ho, rr⟩ :=
  shell6_step_seek_other (chkStateTM a r) (QCS.ex 1) l ho rr (by decide) (by decide)

/-- 回到分隔符：交回判决机入口。 -/
theorem blh3_step_back_ho (l : List ΓH) (rr : List ΓH) :
    (budgetLoopH3 a r).step ⟨Sum.inr 5, l, ho, rr⟩
      = ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), l, ho, rr⟩ :=
  shell6_step_back_ho (chkStateTM a r) (QCS.ex 1) l rr

/-- **左走跳过 `c` 个 `hz`**：头从 `hz` 落到前一个非 `hz` 格上（`c+1` 步）。 -/
theorem blh3_seek_walk (x : ΓH) :
    ∀ (c : ℕ) (rest : List ΓH) (rr : List ΓH),
      (budgetLoopH3 a r).run (c + 1)
          ⟨Sum.inr 4, List.replicate c hz ++ x :: rest, hz, rr⟩
        = ⟨Sum.inr 4, rest, x, List.replicate (c + 1) hz ++ rr⟩ := by
  intro c
  induction c with
  | zero =>
    intro rest rr
    show (budgetLoopH3 a r).step ⟨Sum.inr 4, x :: rest, hz, rr⟩ = _
    rw [blh3_step_seek_hz]
    rfl
  | succ c ih =>
    intro rest rr
    show (budgetLoopH3 a r).run (c + 1)
      ((budgetLoopH3 a r).step ⟨Sum.inr 4, hz :: (List.replicate c hz ++ x :: rest), hz, rr⟩) = _
    rw [blh3_step_seek_hz, ih rest (hz :: rr)]
    exact congrArg (fun l => (⟨Sum.inr 4, rest, x, l⟩ : Cfg (QCS a r ⊕ Fin 6) ΓH))
      (replicate_append_hz (c + 1) rr)

/-- **退格 + 左走**：从 `inr 1`（头在分隔符 `ho`）退一格、左走跳过 `c` 个 `hz`，
落到 `hw` 上（`c+1` 步）。 -/
theorem blh3_walk_to_hw :
    ∀ (c : ℕ) (rest : List ΓH) (rr : List ΓH),
      (budgetLoopH3 a r).run (c + 1)
          ⟨Sum.inr 1, List.replicate c hz ++ hw :: rest, ho, rr⟩
        = ⟨Sum.inr 4, rest, hw, List.replicate c hz ++ ho :: rr⟩ := by
  intro c
  induction c with
  | zero =>
    intro rest rr
    show (budgetLoopH3 a r).step ⟨Sum.inr 1, hw :: rest, ho, rr⟩ = _
    rw [blh3_step_restart_cons]
    rfl
  | succ c ih =>
    intro rest rr
    show (budgetLoopH3 a r).run (c + 1)
      ((budgetLoopH3 a r).step
        ⟨Sum.inr 1, hz :: (List.replicate c hz ++ hw :: rest), ho, rr⟩) = _
    rw [blh3_step_restart_cons, blh3_seek_walk hw c rest (ho :: rr)]

/-- **右走跳过 `k` 个 `hz`**（头始终在 `hz` 上，左表增长）。 -/
theorem blh3_back_walk (x : ΓH) :
    ∀ (k : ℕ) (l : List ΓH) (rr : List ΓH),
      (budgetLoopH3 a r).run k ⟨Sum.inr 5, l, hz, List.replicate k hz ++ x :: rr⟩
        = ⟨Sum.inr 5, List.replicate k hz ++ l, hz, x :: rr⟩ := by
  intro k
  induction k with
  | zero => intro l rr; rfl
  | succ k ih =>
    intro l rr
    show (budgetLoopH3 a r).run k
      ((budgetLoopH3 a r).step ⟨Sum.inr 5, l, hz, hz :: (List.replicate k hz ++ x :: rr)⟩) = _
    rw [blh3_step_back_hz, ih (hz :: l) rr]
    exact congrArg (fun l' => (⟨Sum.inr 5, l', hz, x :: rr⟩ : Cfg (QCS a r ⊕ Fin 6) ΓH))
      (replicate_append_hz k l)

/-- **扣一格 + 右走回位**：从 `hw` 上扣掉一格、右走跳过 `c` 个已消耗 `hz`、
回到分隔符、交回 `R.start`（`c+2` 步）。 -/
theorem blh3_walk_back_to_start :
    ∀ (c : ℕ) (rest : List ΓH) (rr : List ΓH),
      (budgetLoopH3 a r).run (c + 2)
          ⟨Sum.inr 4, rest, hw, List.replicate c hz ++ ho :: rr⟩
        = ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), List.replicate (c + 1) hz ++ rest, ho, rr⟩ := by
  intro c
  induction c with
  | zero =>
    intro rest rr
    show (budgetLoopH3 a r).step ((budgetLoopH3 a r).step ⟨Sum.inr 4, rest, hw, ho :: rr⟩) = _
    rw [blh3_step_seek_hw, blh3_step_back_ho]
    rfl
  | succ c ih =>
    intro rest rr
    show (budgetLoopH3 a r).run (c + 2)
      ((budgetLoopH3 a r).step
        ⟨Sum.inr 4, rest, hw, hz :: (List.replicate c hz ++ ho :: rr)⟩) = _
    rw [blh3_step_seek_hw, TM.run_add (m := c) (n := 2),
      blh3_back_walk ho c (hz :: rest) rr]
    show (budgetLoopH3 a r).step ((budgetLoopH3 a r).step
      ⟨Sum.inr 5, List.replicate c hz ++ (hz :: rest), hz, ho :: rr⟩) = _
    rw [blh3_step_back_hz, blh3_step_back_ho]
    exact congrArg (fun l => (⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), l, ho, rr⟩ :
        Cfg (QCS a r ⊕ Fin 6) ΓH))
      (by
        show List.replicate (c + 1) hz ++ hz :: rest = List.replicate (c + 1 + 1) hz ++ rest
        exact replicate_append_hz (c + 1) rest)

/-! ## 4. 外壳内的一段走位（`2c+3` 步）与一个继续回合（`4q+2c+12` 步） -/

/-- **回合重启段**：`inr 1`（带 `c` 个已消耗格）→ 扣一格、右走回位、交回 `R.start`。
`(c+1) + (c+2) = 2c+3` 步。 -/
theorem blh3_round_walk (c : ℕ) (rest S : List ΓH) :
    (budgetLoopH3 a r).run (2 * c + 3)
        ⟨Sum.inr 1, List.replicate c hz ++ hw :: rest, ho, S⟩
      = ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), List.replicate (c + 1) hz ++ rest, ho, S⟩ := by
  rw [show 2 * c + 3 = (c + 1) + (c + 2) from by ring, TM.run_add (m := c + 1) (n := c + 2),
    blh3_walk_to_hw c rest S, blh3_walk_back_to_start c rest S]

/-- **第 `c` 格上的继续回合**：`E(c,n) → E(c+1,n−1)`，`n ≥ 1`。

判 `4q+8` + 出口 1 + 走位段 `2c+3` = `4q+2c+12`。 -/
theorem blh3_round_cont (c n q : ℕ) (hn : 1 ≤ n) (hne : q ≠ a) (hne2 : q ≠ r)
    (L0 t : List ΓH) :
    (budgetLoopH3 a r).run (4 * q + 2 * c + 12)
        ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩),
          List.replicate c hz ++ List.replicate n hw ++ ho :: L0, ho,
          List.replicate q ho ++ hz :: t⟩
      = ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩),
          List.replicate (c + 1) hz ++ List.replicate (n - 1) hw ++ ho :: L0, ho,
          List.replicate q ho ++ hz :: t⟩ := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h1 := blh3_run_chk_cont (a := a) (r := r) q
    (List.replicate c hz ++ List.replicate (n' + 1) hw ++ ho :: L0) t hne hne2
  rw [show 4 * q + 2 * c + 12 = (4 * q + 8) + (1 + (2 * c + 3)) from by ring,
    TM.run_add (m := 4 * q + 8) (n := 1 + (2 * c + 3)), h1,
    TM.run_add (m := 1) (n := 2 * c + 3)]
  rw [show (budgetLoopH3 a r).run 1 ⟨Sum.inl (QCS.ex 1),
      List.replicate c hz ++ List.replicate (n' + 1) hw ++ ho :: L0, ho,
      List.replicate q ho ++ hz :: t⟩
    = ⟨Sum.inr 1, List.replicate c hz ++ List.replicate (n' + 1) hw ++ ho :: L0, ho,
      List.replicate q ho ++ hz :: t⟩ from blh3_step_ex1_cont _ ho _]
  rw [show List.replicate (n' + 1) hw = hw :: List.replicate n' hw from List.replicate_succ]
  simp only [List.append_assoc, List.cons_append]
  rw [blh3_round_walk]
  rfl

end BudgetLoopH3
end PvsNP

namespace PvsNP
namespace BudgetLoopH3

open PvsNP
open PvsNP.HeadTM3 (ΓH hz ho hx hw hs)
open PvsNP.ChkStateH
open PvsNP.BudgetLoopH2

variable {a r : ℕ}

/-! ## 5. 两个定式主件：`g` 个回合扣 `g` 格 / 预算耗尽拒绝 -/

/-- 回合成本的归纳步算术：`(g+1)` 个回合 = 第 `g` 格一回合 + `g` 个回合。 -/
theorem blh3_cost_succ (g q c : ℕ) :
    (g + 1) * (4 * q + 12) + 2 * c * (g + 1) + (g + 1) * g
      = (4 * q + 2 * c + 12) + (g * (4 * q + 12) + 2 * (c + 1) * g + g * (g - 1)) := by
  have key2 : g * (g - 1) + 2 * g = (g + 1) * g := by
    cases g with
    | zero => simp
    | succ k => show (k + 1) * k + 2 * (k + 1) = (k + 2) * (k + 1); ring
  rw [← key2]
  ring

/-- **`g` 个只读回合**（从第 `c` 格起）：`hw^g ↦ hz^g`，每个回合只走
「退格 + 跳过已消耗 `c+i` 格 + 扣一格 + 右走回位」，**不重扫整带**。

`Σ_{i<g}(4q+2(c+i)+12) = g(4q+12) + 2cg + g(g−1)` 步。 -/
theorem blh3_consume_from (c g q : ℕ) (hne : q ≠ a) (hne2 : q ≠ r) (L0 t : List ΓH) :
    (budgetLoopH3 a r).run (g * (4 * q + 12) + 2 * c * g + g * (g - 1))
        ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩),
          List.replicate c hz ++ List.replicate g hw ++ ho :: L0, ho,
          List.replicate q ho ++ hz :: t⟩
      = ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩),
          List.replicate (c + g) hz ++ ho :: L0, ho,
          List.replicate q ho ++ hz :: t⟩ := by
  induction g generalizing c with
  | zero =>
    have h0 : 0 * (4 * q + 12) + 2 * c * 0 + 0 * (0 - 1) = 0 := by
      rw [Nat.zero_mul, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]
    rw [h0]
    simp only [List.replicate_zero, List.append_nil, Nat.add_zero]
    rfl
  | succ g ih =>
    have hg1 : g + 1 - 1 = g := by omega
    have hstep := blh3_round_cont (a := a) (r := r) c (g + 1) q (by omega) hne hne2 L0 t
    rw [hg1] at hstep
    rw [hg1]
    rw [blh3_cost_succ g q c, TM.run_add, hstep, ih (c + 1)]
    rw [show c + 1 + g = c + (g + 1) from by omega]

/-- **`g` 个回合把 `hw^g` 全打成 `hz^g`**（从入口格局出发）。 -/
theorem blh3_consume_g (g q : ℕ) (hne : q ≠ a) (hne2 : q ≠ r) (L0 t : List ΓH) :
    (budgetLoopH3 a r).run (g * (4 * q + 12) + g * (g - 1))
        ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩),
          List.replicate g hw ++ ho :: L0, ho,
          List.replicate q ho ++ hz :: t⟩
      = ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩),
          List.replicate g hz ++ ho :: L0, ho,
          List.replicate q ho ++ hz :: t⟩ := by
  have h := blh3_consume_from (a := a) (r := r) 0 g q hne hne2 L0 t
  simp only [Nat.zero_mul, Nat.add_zero] at h
  simpa using h

/-- **退格 + 左走穿已消耗段 + 撞左墙**：`inr 1`（预算全 `hz`）→ `inr 3`，`c+2` 步。 -/
theorem blh3_exhaust_walk :
    ∀ (c : ℕ) (rest S : List ΓH),
      (budgetLoopH3 a r).run (c + 2)
          ⟨Sum.inr 1, List.replicate c hz ++ ho :: rest, ho, S⟩
        = ⟨Sum.inr 3, rest, ho, List.replicate c hz ++ ho :: S⟩ := by
  intro c
  cases c with
  | zero =>
    intro rest S
    show (budgetLoopH3 a r).step ((budgetLoopH3 a r).step ⟨Sum.inr 1, ho :: rest, ho, S⟩) = _
    rw [blh3_step_restart_cons, blh3_step_seek_wall]
    simp only [List.replicate_zero, List.nil_append]
  | succ c =>
    intro rest S
    show (budgetLoopH3 a r).run ((c + 1) + 1)
      ((budgetLoopH3 a r).step
        ⟨Sum.inr 1, hz :: (List.replicate c hz ++ ho :: rest), ho, S⟩) = _
    rw [blh3_step_restart_cons, TM.run_add (m := c + 1) (n := 1),
      blh3_seek_walk ho c rest (ho :: S)]
    show (budgetLoopH3 a r).step
      ⟨Sum.inr 4, rest, ho, List.replicate (c + 1) hz ++ (ho :: S)⟩ = _
    rw [blh3_step_seek_wall]

/-- **预算耗尽拒绝**：预算块已全 `hz`（`g` 格）⇒ 再判一趟、退格穿过 `hz^g` 撞左墙 `ho`
⇒ `inr 3`；`4q + g + 11` 步。 -/
theorem blh3_exhaust (c q : ℕ) (hne : q ≠ a) (hne2 : q ≠ r) (L0 t : List ΓH) :
    (budgetLoopH3 a r).run (4 * q + c + 11)
        ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), List.replicate c hz ++ ho :: L0, ho,
          List.replicate q ho ++ hz :: t⟩
      = ⟨Sum.inr 3, L0, ho, List.replicate c hz ++ ho :: (List.replicate q ho ++ hz :: t)⟩ := by
  have h1 := blh3_run_chk_cont (a := a) (r := r) q
    (List.replicate c hz ++ ho :: L0) t hne hne2
  rw [show 4 * q + c + 11 = (4 * q + 8) + (1 + (c + 2)) from by ring,
    TM.run_add (m := 4 * q + 8) (n := 1 + (c + 2)), h1,
    TM.run_add (m := 1) (n := c + 2)]
  rw [show (budgetLoopH3 a r).run 1
      ⟨Sum.inl (QCS.ex 1), List.replicate c hz ++ ho :: L0, ho,
        List.replicate q ho ++ hz :: t⟩
    = ⟨Sum.inr 1, List.replicate c hz ++ ho :: L0, ho, List.replicate q ho ++ hz :: t⟩
    from blh3_step_ex1_cont _ ho _]
  exact blh3_exhaust_walk c L0 _

/-- **完整拒绝路**（`q ≠ a`、`q ≠ r`）：`g` 个回合 + 判一趟 + 撞墙。

`g(4q+12) + g(g−1) + 4q + g + 11` 步。 -/
theorem blh3_reject_exhaust (g q : ℕ) (hne : q ≠ a) (hne2 : q ≠ r) (L0 t : List ΓH) :
    (budgetLoopH3 a r).run (g * (4 * q + 12) + g * (g - 1) + (4 * q + g + 11))
        ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩),
          List.replicate g hw ++ ho :: L0, ho,
          List.replicate q ho ++ hz :: t⟩
      = ⟨Sum.inr 3, L0, ho,
          List.replicate g hz ++ ho :: (List.replicate q ho ++ hz :: t)⟩ := by
  have h1 := blh3_consume_g (a := a) (r := r) g q hne hne2 L0 t
  have h2 := blh3_exhaust (a := a) (r := r) g q hne hne2 L0 t
  rw [TM.run_add, h1, h2]

/-- **接受路**：第 1 趟就命中（`q = a`）⇒ `2q+5` 步接受，预算不动、与 `g` 无关。 -/
theorem blh3_run_accept (g q : ℕ) (hqa : q = a) (L0 t : List ΓH) :
    (budgetLoopH3 a r).run (2 * q + 5)
        ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), List.replicate g hw ++ ho :: L0, ho,
          List.replicate q ho ++ hz :: t⟩
      = ⟨Sum.inr 2, List.replicate g hw ++ ho :: L0, ho,
          List.replicate q ho ++ hz :: t⟩ := by
  have h1 := blh3_run_chk_accept (a := a) (r := r) q (List.replicate g hw ++ ho :: L0) t hqa
  rw [show 2 * q + 5 = (2 * q + 4) + 1 from by ring, TM.run_add, h1]
  show (budgetLoopH3 a r).step ⟨Sum.inl (QCS.ex 2), List.replicate g hw ++ ho :: L0, ho,
    List.replicate q ho ++ hz :: t⟩ = _
  rw [show (budgetLoopH3 a r).step ⟨Sum.inl (QCS.ex 2), List.replicate g hw ++ ho :: L0, ho,
      List.replicate q ho ++ hz :: t⟩ = ⟨Sum.inr 2, List.replicate g hw ++ ho :: L0, ho,
      List.replicate q ho ++ hz :: t⟩ from
    shell6_step_accept (chkStateTM a r) (QCS.ex 1) chk_accept_ne_reject (qcs_ex_ne (by decide)) _ _ _]

/-- **首趟判死**（`q = r`、`q ≠ a`）：`4q+9` 步拒绝。 -/
theorem blh3_run_reject_now (g q : ℕ) (hne : q ≠ a) (hqr : q = r) (L0 t : List ΓH) :
    (budgetLoopH3 a r).run (4 * q + 9)
        ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), List.replicate g hw ++ ho :: L0, ho,
          List.replicate q ho ++ hz :: t⟩
      = ⟨Sum.inr 3, List.replicate g hw ++ ho :: L0, ho,
          List.replicate q ho ++ hz :: t⟩ := by
  have h1 := blh3_run_chk_reject (a := a) (r := r) q (List.replicate g hw ++ ho :: L0) t hne hqr
  rw [show 4 * q + 9 = (4 * q + 8) + 1 from by ring, TM.run_add, h1]
  show (budgetLoopH3 a r).step ⟨Sum.inl (QCS.ex 3), List.replicate g hw ++ ho :: L0, ho,
    List.replicate q ho ++ hz :: t⟩ = _
  rw [show (budgetLoopH3 a r).step ⟨Sum.inl (QCS.ex 3), List.replicate g hw ++ ho :: L0, ho,
      List.replicate q ho ++ hz :: t⟩ = ⟨Sum.inr 3, List.replicate g hw ++ ho :: L0, ho,
      List.replicate q ho ++ hz :: t⟩ from
    shell6_step_reject (chkStateTM a r) (QCS.ex 1) (qcs_ex_ne (by decide)) (qcs_ex_ne (by decide)) _ _ _]

end BudgetLoopH3
end PvsNP

namespace PvsNP
namespace BudgetLoopH3

open PvsNP
open PvsNP.HeadTM3 (ΓH hz ho hx hw hs)
open PvsNP.ChkStateH
open PvsNP.BudgetLoopH2

variable {a r : ℕ}

/-! ## 6. 双向 `iff`（不弱化）+ `decide` 实例 -/

theorem blh3_inr_two_ne_inr_three : (Sum.inr 2 : QCS a r ⊕ Fin 6) ≠ Sum.inr 3 := by
  intro h
  exact absurd (Sum.inr.inj h) (by decide)

theorem blh3_inr_three_ne_inr_two : (Sum.inr 3 : QCS a r ⊕ Fin 6) ≠ Sum.inr 2 := by
  intro h
  exact absurd (Sum.inr.inj h) (by decide)

/-- 停机配置是固定点。 -/
theorem blh3_run_halted_const {c : Cfg (QCS a r ⊕ Fin 6) ΓH}
    (h : (budgetLoopH3 a r).halted c) : ∀ k : ℕ, (budgetLoopH3 a r).run k c = c := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show (budgetLoopH3 a r).run k ((budgetLoopH3 a r).step c) = c
    rw [TM.step_of_halted (budgetLoopH3 a r) h]
    exact ih

/-- 最终停在 `inr 3` ⇒ 全程从不经过 `inr 2`。 -/
theorem blh3_state_ne_accept_of_run_reject {c : Cfg (QCS a r ⊕ Fin 6) ΓH} {t0 : ℕ}
    {l₀ : List ΓH} {x₀ : ΓH} {rr₀ : List ΓH}
    (hfin : (budgetLoopH3 a r).run t0 c = ⟨Sum.inr 3, l₀, x₀, rr₀⟩) :
    ∀ n, ((budgetLoopH3 a r).run n c).state ≠ (Sum.inr 2 : QCS a r ⊕ Fin 6) := by
  intro n hn
  have hfinhalt : (budgetLoopH3 a r).halted ((budgetLoopH3 a r).run t0 c) := by
    rw [hfin]; exact Or.inr rfl
  by_cases hle : n ≤ t0
  · have hh : (budgetLoopH3 a r).halted ((budgetLoopH3 a r).run n c) := Or.inl hn
    have heq : (budgetLoopH3 a r).run t0 c = (budgetLoopH3 a r).run n c := by
      rw [show t0 = n + (t0 - n) from by omega, TM.run_add]
      exact blh3_run_halted_const hh (t0 - n)
    have h3 : ((budgetLoopH3 a r).run n c).state = (Sum.inr 3 : QCS a r ⊕ Fin 6) := by
      rw [← heq, hfin]
    exact blh3_inr_two_ne_inr_three (hn.symm.trans h3)
  · have heq : (budgetLoopH3 a r).run n c = (budgetLoopH3 a r).run t0 c := by
      rw [show n = t0 + (n - t0) from by omega, TM.run_add]
      exact blh3_run_halted_const hfinhalt (n - t0)
    have h3 : ((budgetLoopH3 a r).run n c).state = (Sum.inr 3 : QCS a r ⊕ Fin 6) := by
      rw [heq, hfin]
    exact blh3_inr_two_ne_inr_three (hn.symm.trans h3)

/-- 最终停在 `inr 2` ⇒ 全程从不经过 `inr 3`。 -/
theorem blh3_state_ne_reject_of_run_accept {c : Cfg (QCS a r ⊕ Fin 6) ΓH} {t0 : ℕ}
    {l₀ : List ΓH} {x₀ : ΓH} {rr₀ : List ΓH}
    (hfin : (budgetLoopH3 a r).run t0 c = ⟨Sum.inr 2, l₀, x₀, rr₀⟩) :
    ∀ n, ((budgetLoopH3 a r).run n c).state ≠ (Sum.inr 3 : QCS a r ⊕ Fin 6) := by
  intro n hn
  have hfinhalt : (budgetLoopH3 a r).halted ((budgetLoopH3 a r).run t0 c) := by
    rw [hfin]; exact Or.inl rfl
  by_cases hle : n ≤ t0
  · have hh : (budgetLoopH3 a r).halted ((budgetLoopH3 a r).run n c) := Or.inr hn
    have heq : (budgetLoopH3 a r).run t0 c = (budgetLoopH3 a r).run n c := by
      rw [show t0 = n + (t0 - n) from by omega, TM.run_add]
      exact blh3_run_halted_const hh (t0 - n)
    have h3 : ((budgetLoopH3 a r).run n c).state = (Sum.inr 2 : QCS a r ⊕ Fin 6) := by
      rw [← heq, hfin]
    exact blh3_inr_three_ne_inr_two (hn.symm.trans h3)
  · have heq : (budgetLoopH3 a r).run n c = (budgetLoopH3 a r).run t0 c := by
      rw [show n = t0 + (n - t0) from by omega, TM.run_add]
      exact blh3_run_halted_const hfinhalt (n - t0)
    have h3 : ((budgetLoopH3 a r).run n c).state = (Sum.inr 2 : QCS a r ⊕ Fin 6) := by
      rw [heq, hfin]
    exact blh3_inr_three_ne_inr_two (hn.symm.trans h3)

/-- **接受 ⟺ 状态段 = `a`**（双向，不弱化；与预算 `g` 无关：第一个回合就判）。 -/
theorem blh3_accepts_iff (g q : ℕ) (L0 t : List ΓH) :
    (∃ n, ((budgetLoopH3 a r).run n
        ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), List.replicate g hw ++ ho :: L0, ho,
          List.replicate q ho ++ hz :: t⟩).state = (Sum.inr 2 : QCS a r ⊕ Fin 6))
      ↔ q = a := by
  constructor
  · rintro ⟨n, hn⟩
    by_contra hne
    by_cases hqr : q = r
    · exact blh3_state_ne_accept_of_run_reject
        (blh3_run_reject_now g q hne hqr L0 t) n hn
    · exact blh3_state_ne_accept_of_run_reject
        (blh3_reject_exhaust g q hne hqr L0 t) n hn
  · intro hqa
    exact ⟨2 * q + 5, by rw [blh3_run_accept g q hqa L0 t]⟩

/-- **接受 ⟺ 存在 `i ≤ g` 的状态段 = `a`**（本节的状态段是只读的、每回合重判同一段，
于是「∃ i ≤ g」等价于「该段 = `a`」；这条写成卡片要求的原样）。 -/
theorem blh3_accepts_iff_exists (g q : ℕ) (L0 t : List ΓH) :
    (∃ n, ((budgetLoopH3 a r).run n
        ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), List.replicate g hw ++ ho :: L0, ho,
          List.replicate q ho ++ hz :: t⟩).state = (Sum.inr 2 : QCS a r ⊕ Fin 6))
      ↔ ∃ i, i ≤ g ∧ q = a := by
  rw [blh3_accepts_iff]
  constructor
  · intro h; exact ⟨0, by omega, h⟩
  · rintro ⟨i, -, h⟩; exact h

/-- **拒绝 ⟺ 状态段 ≠ `a`**（双向，不弱化）。

`q ≠ a` 时：`q = r` 首趟就判死；否则走满 `g` 个回合（预算真的被扣光）后撞左墙。 -/
theorem blh3_rejects_iff (g q : ℕ) (L0 t : List ΓH) :
    (∃ n, ((budgetLoopH3 a r).run n
        ⟨Sum.inl (QCS.p1 ⟨0, by omega⟩), List.replicate g hw ++ ho :: L0, ho,
          List.replicate q ho ++ hz :: t⟩).state = (Sum.inr 3 : QCS a r ⊕ Fin 6))
      ↔ q ≠ a := by
  constructor
  · rintro ⟨n, hn⟩ hqa
    exact blh3_state_ne_reject_of_run_accept
      (blh3_run_accept g q hqa L0 t) n hn
  · intro hne
    by_cases hqr : q = r
    · exact ⟨4 * q + 9, by rw [blh3_run_reject_now g q hne hqr L0 t]⟩
    · exact ⟨g * (4 * q + 12) + g * (g - 1) + (4 * q + g + 11),
        by rw [blh3_reject_exhaust g q hne hqr L0 t]⟩

/-! ### `decide` 实例（`a = 2, r = 5, g = 3`） -/

/-- 接受（`g = 3`，`q = 2 = a`）：9 步 → `inr 2`（预算原封不动）。 -/
theorem blh3_accept_g3_demo :
    (budgetLoopH3 2 5).run 9
      ⟨Sum.inl (QCS.p1 ⟨0, by decide⟩), [hw, hw, hw, ho], ho, [ho, ho, hz]⟩
      = ⟨Sum.inr 2, [hw, hw, hw, ho], ho, [ho, ho, hz]⟩ := by decide

/-- **`g = 3` 个回合真的扣掉 3 格**（`q = 3 ≠ a, ≠ r`）：`3·24 + 3·2 = 78` 步，
预算块 `hw hw hw` 变 `hz hz hz`，头回到分隔符、交回判决机入口。 -/
theorem blh3_consume_g3_demo :
    (budgetLoopH3 2 5).run 78
      ⟨Sum.inl (QCS.p1 ⟨0, by decide⟩), [hw, hw, hw, ho], ho, [ho, ho, ho, hz]⟩
      = ⟨Sum.inl (QCS.p1 ⟨0, by decide⟩), [hz, hz, hz, ho], ho, [ho, ho, ho, hz]⟩ := by
  decide

/-- 预算耗尽拒绝（`g = 3`，`q = 3`）：`78 + (4·3+3+11) = 104` 步 → `inr 3`。 -/
theorem blh3_exhaust_g3_demo :
    (budgetLoopH3 2 5).run 104
      ⟨Sum.inl (QCS.p1 ⟨0, by decide⟩), [hw, hw, hw, ho], ho, [ho, ho, ho, hz]⟩
      = ⟨Sum.inr 3, [], ho, [hz, hz, hz, ho, ho, ho, ho, hz]⟩ := by decide

/-- 首趟判死（`g = 3`，`q = 5 = r`）：29 步 → `inr 3`。 -/
theorem blh3_reject_now_g3_demo :
    (budgetLoopH3 2 5).run 29
      ⟨Sum.inl (QCS.p1 ⟨0, by decide⟩), [hw, hw, hw, ho], ho,
        [ho, ho, ho, ho, ho, hz]⟩
      = ⟨Sum.inr 3, [hw, hw, hw, ho], ho, [ho, ho, ho, ho, ho, hz]⟩ := by decide

#print axioms PvsNP.BudgetLoopH3.blh3_round_cont
#print axioms PvsNP.BudgetLoopH3.blh3_consume_g
#print axioms PvsNP.BudgetLoopH3.blh3_reject_exhaust
#print axioms PvsNP.BudgetLoopH3.blh3_accepts_iff
#print axioms PvsNP.BudgetLoopH3.blh3_rejects_iff
#print axioms PvsNP.BudgetLoopH3.blh3_accept_g3_demo
#print axioms PvsNP.BudgetLoopH3.blh3_consume_g3_demo
#print axioms PvsNP.BudgetLoopH3.blh3_exhaust_g3_demo

end BudgetLoopH3
end PvsNP
