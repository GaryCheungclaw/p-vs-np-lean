/-
# E45 — 带锁存的乘积机：不同步接受

E42 的原话缺口：`acceptsWithin_andCombine_iff_same_step` 说明 E40 的 `andCombine`
只接受「**同一步**」双接受；要处理「各自不同步接受」需要
「带锁存 + 等待相位 + 终点 `δ=∅`」的乘积机。E42 用 `AcceptsPersist` 硬接，
结果与 `hHalt` 冲突（前提互相矛盾，见 E42 报告红线）。

本文件的观察：**锁存不必是额外状态位**。两台机的接受态都已无出边（`hHalt`），
所以「`q₁ = accept₁`」本身就是锁存位。乘积机只需改变转移表：

* `q₁ = accept₁ ∧ q₂ = accept₂` → `δ = ∅`（终点，`Halted` 成立）；
* `q₁ = accept₁ ∧ q₂ ≠ accept₂` → 只走 `M₂`，`q₁` 原地冻结（等待相位）；
* `q₁ ≠ accept₁ ∧ q₂ = accept₂` → 只走 `M₁`，`q₂` 冻结；
* 都不在接受态 → 两台机的转移**同时**发生（E40 的 `pairDelta`）。

状态集仍然是 `Q1 × Q2`，接受态仍是 `(accept₁, accept₂)` —— 与 E40 同型，
`toOld` 直接可用。新增的只有转移表的分支。

## 交付

* `latchDelta` / `andCombineLatch`：带锁存的乘积机；
* `reach_invariant`：四合一不变式（投影 + 接受标志的时间上界）；
* `andCombineLatch_total`：两台各自在 `T₁/T₂` 内全分支停机 ⇒ 合并机在
  `max T₁ T₂` 内全分支停机（**无计数器**，因为等待的一侧已停机，另一侧
  由自身的总性保证在界内停）；
* `accepts_latch_iff`：`AcceptsWithin ↔ M₁.AcceptsWithin ∧ M₂.AcceptsWithin`
  （同步步数不再要求相同）；
* `inter_mem_PolyNTIME_latch`：落进 E25 的 `PolyNTIME`。

零 `sorry` / `admit` / 新增 `axiom`；`#print axioms` 见 §7。
-/

import PvsNP.E42TotalityBridge
import PvsNP.NondetTMBridge
import PvsNP.PolyNTIMEClosure
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PvsNP.E45Latch

open PvsNP
open PvsNP.PolyNTIMEAndGeneral
open PvsNP.NondetTMReal (Lang)

/-! ## §1 带锁存的乘积机 -/

/-- 转移集：按两台机是否已在接受态分支。

* 双接受 → 空（终点，`Halted`）；
* 单接受 → 只走另一台（接受侧冻结在 `q = accept`，不写带、不动）；
* 都不在接受态 → 两台同时走（写回读到的符号 `a`，方向取第一台的）。

方向一致性在「都不在接受态」分支由 `DirAgree`（`SyncOnReach`）保证。 -/
def latchDelta {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) (s : Q1 × Q2) (a : Γ) :
    Finset (Γ × Dir × (Q1 × Q2)) :=
  if s.1 = M1.accept then
    if s.2 = M2.accept then ∅
    else (M2.δ s.2 a).image (fun t => (a, t.2.1, (s.1, t.2.2)))
  else if s.2 = M2.accept then
    (M1.δ s.1 a).image (fun t => (a, t.2.1, (t.2.2, s.2)))
  else
    ((M1.δ s.1 a).product (M2.δ s.2 a)).image
      (fun p => (a, p.1.2.1, (p.1.2.2, p.2.2.2)))

/-- **带锁存的乘积机**。状态对 `(q₁,q₂)`；`qᵢ = acceptᵢ` 即「第 `i` 台已接受」。 -/
def andCombineLatch {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) : NondetTM (Q1 × Q2) Γ where
  start := (M1.start, M2.start)
  accept := (M1.accept, M2.accept)
  reject := (M1.reject, M2.reject)
  blank := M1.blank
  inp := M1.inp
  δ := fun s a => latchDelta M1 M2 s a

@[simp] theorem andCombineLatch_accept {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2]
    [DecidableEq Γ] (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) :
    (andCombineLatch M1 M2).accept = (M1.accept, M2.accept) := rfl

@[simp] theorem andCombineLatch_start {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2]
    [DecidableEq Γ] (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) :
    (andCombineLatch M1 M2).start = (M1.start, M2.start) := rfl

/-- `(accept₁, accept₂)` 无出边。 -/
theorem latchDelta_accept {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) (a : Γ) :
    latchDelta M1 M2 (M1.accept, M2.accept) a = ∅ := by
  simp [latchDelta]

/-- 接受态无出边（E41 `accepts_toOld` 需要的 `hHalt`）。 -/
theorem andCombineLatch_halt {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2]
    [DecidableEq Γ] (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) :
    ∀ a, (andCombineLatch M1 M2).δ (andCombineLatch M1 M2).accept a = ∅ := by
  intro a
  simp [andCombineLatch, latchDelta]

/-- 投影：去掉第二台。 -/
def projCfg1 {Q1 Q2 Γ : Type} (c : Cfg (Q1 × Q2) Γ) : Cfg Q1 Γ :=
  ⟨c.state.1, c.left, c.head, c.right⟩

/-- 投影：去掉第一台。 -/
def projCfg2 {Q1 Q2 Γ : Type} (c : Cfg (Q1 × Q2) Γ) : Cfg Q2 Γ :=
  ⟨c.state.2, c.left, c.head, c.right⟩

/-- `fire` 与第一台投影交换（写符号取读到的 `a`）。 -/
theorem fire_proj1 {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) (c : Cfg (Q1 × Q2) Γ)
    (a : Γ) (d : Dir) (s' : Q1 × Q2) :
    projCfg1 ((andCombineLatch M1 M2).fire c (a, d, s')) =
      M1.fire (projCfg1 c) (a, d, s'.1) := by
  obtain ⟨s, l, hd, r⟩ := c
  cases d <;> cases l <;> cases r <;> rfl

/-- `fire` 与第二台投影交换。 -/
theorem fire_proj2 {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) (hb : M2.blank = M1.blank)
    (c : Cfg (Q1 × Q2) Γ) (a : Γ) (d : Dir) (s' : Q1 × Q2) :
    projCfg2 ((andCombineLatch M1 M2).fire c (a, d, s')) =
      M2.fire (projCfg2 c) (a, d, s'.2) := by
  obtain ⟨s, l, hd, r⟩ := c
  cases d <;> cases l <;> cases r <;>
    simp [NondetTM.fire, NondetTM.moveN, projCfg2, andCombineLatch, hb]

/-- 着火后第二台投影的状态。 -/
@[simp] theorem projCfg2_fire_state {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2]
    [DecidableEq Γ] (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) (c : Cfg (Q1 × Q2) Γ)
    (a : Γ) (d : Dir) (s' : Q1 × Q2) :
    (projCfg2 ((andCombineLatch M1 M2).fire c (a, d, s'))).state = s'.2 := by
  obtain ⟨s, l, hd, r⟩ := c
  cases d <;> cases l <;> cases r <;> rfl

/-- 着火后第一台投影的状态。 -/
@[simp] theorem projCfg1_fire_state {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2]
    [DecidableEq Γ] (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) (c : Cfg (Q1 × Q2) Γ)
    (a : Γ) (d : Dir) (s' : Q1 × Q2) :
    (projCfg1 ((andCombineLatch M1 M2).fire c (a, d, s'))).state = s'.1 := by
  obtain ⟨s, l, hd, r⟩ := c
  cases d <;> cases l <;> cases r <;> rfl

@[simp] theorem latch_fire_state {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2]
    [DecidableEq Γ] (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) (c : Cfg (Q1 × Q2) Γ)
    (a : Γ) (d : Dir) (s' : Q1 × Q2) :
    ((andCombineLatch M1 M2).fire c (a, d, s')).state = s' := by
  obtain ⟨s, l, hd, r⟩ := c
  cases d <;> cases l <;> cases r <;> rfl

@[simp] theorem latch_fire_left {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2]
    [DecidableEq Γ] (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) (c : Cfg (Q1 × Q2) Γ)
    (a : Γ) (d : Dir) (s' : Q1 × Q2) :
    ((andCombineLatch M1 M2).fire c (a, d, s')).left =
      (M1.fire (projCfg1 c) (a, d, s'.1)).left := by
  obtain ⟨s, l, hd, r⟩ := c
  cases d <;> cases l <;> cases r <;> rfl

@[simp] theorem projCfg1_init {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2]
    [DecidableEq Γ] (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ) (x : List Bool) :
    projCfg1 ((andCombineLatch M1 M2).init x) = M1.init x := by
  cases x <;> rfl

@[simp] theorem projCfg2_init {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2]
    [DecidableEq Γ] (M1 : NondetTM Q1 Γ) (M2 : NondetTM Q2 Γ)
    (hp : PairSync M1 M2) (x : List Bool) :
    projCfg2 ((andCombineLatch M1 M2).init x) = M2.init x := by
  cases x <;> simp [NondetTM.init, andCombineLatch, projCfg2, hp.1, hp.2]


/-! ## §2 四合一不变式

`c ∈ reach t` 的每个格局满足：

1. `c.state.1 ≠ accept₁` ⇒ 第一台投影落在 `M1.reach t`；
2. `c.state.2 ≠ accept₂` ⇒ 第二台投影落在 `M2.reach t`；
3. `c.state.1 = accept₁` ⇒ `M1` 在 `t` 内接受；
4. `c.state.2 = accept₂` ⇒ `M2` 在 `t` 内接受。

（1/2 是「还没锁存的一侧被精确模拟」，3/4 是「锁存只发生在接受态」。） -/

theorem reach_invariant {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ}
    (h1 : HeadSync M1) (h2 : HeadSync M2) (hp : PairSync M1 M2)
    (hs : SyncOnReach M1 M2) (x : List Bool) :
    ∀ (t : ℕ) (c : Cfg (Q1 × Q2) Γ),
      c ∈ (andCombineLatch M1 M2).reach t ((andCombineLatch M1 M2).init x) →
      (c.state.1 ≠ M1.accept → projCfg1 c ∈ M1.reach t (M1.init x)) ∧
      (c.state.2 ≠ M2.accept → projCfg2 c ∈ M2.reach t (M2.init x)) ∧
      (c.state.1 = M1.accept → M1.AcceptsWithin x t) ∧
      (c.state.2 = M2.accept → M2.AcceptsWithin x t) := by
  intro t
  induction t with
  | zero =>
    intro c hc
    have hc' : c = (andCombineLatch M1 M2).init x := by
      simpa [NondetTM.reach] using hc
    subst hc'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _
      simpa using NondetTM.mem_reach_zero M1 (M1.init x)
    · intro _
      rw [projCfg2_init M1 M2 hp x]
      exact NondetTM.mem_reach_zero M2 (M2.init x)
    · intro h
      exact ⟨0, le_rfl, M1.init x, NondetTM.mem_reach_zero M1 (M1.init x), by
        cases x <;> simpa [NondetTM.init, andCombineLatch] using h⟩
    · intro h
      exact ⟨0, le_rfl, M2.init x, NondetTM.mem_reach_zero M2 (M2.init x), by
        cases x <;> simpa [NondetTM.init, andCombineLatch] using h⟩
  | succ t ih =>
    intro c hc
    obtain ⟨c0, hc0, hstep⟩ : ∃ c0 ∈ (andCombineLatch M1 M2).reach t
        ((andCombineLatch M1 M2).init x), c ∈ (andCombineLatch M1 M2).stepN c0 := by
      simpa [NondetTM.reach, Finset.mem_biUnion] using hc
    obtain ⟨tr, htr, hfire⟩ : ∃ tr ∈ (andCombineLatch M1 M2).δ c0.state c0.head,
        (andCombineLatch M1 M2).fire c0 tr = c := by
      simpa [NondetTM.stepN, Finset.mem_image] using hstep
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih c0 hc0
    obtain ⟨a, d, s'⟩ := tr
    have hcdef : c = (andCombineLatch M1 M2).fire c0 (a, d, s') := hfire.symm
    simp only [andCombineLatch] at htr
    by_cases ha1 : c0.state.1 = M1.accept
    · by_cases ha2 : c0.state.2 = M2.accept
      · -- 双接受：没有出边
        rw [latchDelta, if_pos ha1, if_pos ha2] at htr
        simp at htr
      · -- 等待相位：只走 M2
        rw [latchDelta, if_pos ha1, if_neg ha2, Finset.mem_image] at htr
        obtain ⟨t2, ht2, htr⟩ := htr
        obtain ⟨w2, d2, q2'⟩ := t2
        simp only [Prod.mk.injEq, ha1] at htr
        obtain ⟨ha, hd, hs'⟩ := htr
        subst hs'
        subst hd
        have hw2 : w2 = c0.head := h2.1 c0.state.2 c0.head (w2, d2, q2') ht2
        have hcdef' : c = (andCombineLatch M1 M2).fire c0 (a, d2, (M1.accept, q2')) := by
          rw [hcdef]
        subst hcdef'
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro hcon
          simp only [latch_fire_state, Prod.fst, Prod.snd] at hcon
          exact absurd rfl hcon
        · intro hcon
          have hm : (a, d2, q2') ∈ M2.δ c0.state.2 c0.head := by
            simpa [ha, hw2] using ht2
          have hstep2 : projCfg2 ((andCombineLatch M1 M2).fire c0 (a, d2, (M1.accept, q2')))
              ∈ M2.stepN (projCfg2 c0) := by
            rw [fire_proj2 M1 M2 hp.1 c0 a d2 (M1.accept, q2')]
            exact NondetTM.mem_stepN M2 (a, d2, q2') hm rfl
          exact NondetTM.mem_reach_succ M2 (ih2 ha2) hstep2
        · intro _
          exact PvsNP.E42Totality.acceptsWithin_mono M1 x (Nat.le_succ t) (ih3 ha1)
        · intro hcon
          have hm : (a, d2, q2') ∈ M2.δ c0.state.2 c0.head := by
            simpa [ha, hw2] using ht2
          have hstep2 : projCfg2 ((andCombineLatch M1 M2).fire c0 (a, d2, (M1.accept, q2')))
              ∈ M2.stepN (projCfg2 c0) := by
            rw [fire_proj2 M1 M2 hp.1 c0 a d2 (M1.accept, q2')]
            exact NondetTM.mem_stepN M2 (a, d2, q2') hm rfl
          exact ⟨t + 1, le_rfl, _, NondetTM.mem_reach_succ M2 (ih2 ha2) hstep2, by simpa using hcon⟩
    · by_cases ha2 : c0.state.2 = M2.accept
      · -- 等待相位：只走 M1
        rw [latchDelta, if_neg ha1, if_pos ha2, Finset.mem_image] at htr
        obtain ⟨t1, ht1, htr⟩ := htr
        obtain ⟨w1, d1, q1'⟩ := t1
        simp only [Prod.mk.injEq, ha2] at htr
        obtain ⟨ha, hd, hs'⟩ := htr
        subst hs'
        subst hd
        have hw1 : w1 = c0.head := h1.1 c0.state.1 c0.head (w1, d1, q1') ht1
        have hcdef' : c = (andCombineLatch M1 M2).fire c0 (a, d1, (q1', M2.accept)) := by
          rw [hcdef]
        subst hcdef'
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro hcon
          have hm : (a, d1, q1') ∈ M1.δ c0.state.1 c0.head := by
            simpa [ha, hw1] using ht1
          have hstep1 : projCfg1 ((andCombineLatch M1 M2).fire c0 (a, d1, (q1', M2.accept)))
              ∈ M1.stepN (projCfg1 c0) := by
            rw [fire_proj1 M1 M2 c0 a d1 (q1', M2.accept)]
            exact NondetTM.mem_stepN M1 (a, d1, q1') hm rfl
          exact NondetTM.mem_reach_succ M1 (ih1 ha1) hstep1
        · intro hcon
          simp only [latch_fire_state, Prod.fst, Prod.snd] at hcon
          exact absurd rfl hcon
        · intro hcon
          have hm : (a, d1, q1') ∈ M1.δ c0.state.1 c0.head := by
            simpa [ha, hw1] using ht1
          have hstep1 : projCfg1 ((andCombineLatch M1 M2).fire c0 (a, d1, (q1', M2.accept)))
              ∈ M1.stepN (projCfg1 c0) := by
            rw [fire_proj1 M1 M2 c0 a d1 (q1', M2.accept)]
            exact NondetTM.mem_stepN M1 (a, d1, q1') hm rfl
          exact ⟨t + 1, le_rfl, _, NondetTM.mem_reach_succ M1 (ih1 ha1) hstep1, by simpa using hcon⟩
        · intro _
          exact PvsNP.E42Totality.acceptsWithin_mono M2 x (Nat.le_succ t) (ih4 ha2)
      · -- 两台都在跑：乘积转移
        rw [latchDelta, if_neg ha1, if_neg ha2, Finset.mem_image] at htr
        obtain ⟨p, hprod, htr⟩ := htr
        obtain ⟨p1, p2⟩ := p
        obtain ⟨w1, d1, q1'⟩ := p1
        obtain ⟨w2, d2, q2'⟩ := p2
        obtain ⟨hm1, hm2⟩ := Finset.mem_product.mp hprod
        simp only [Prod.fst, Prod.snd] at hm1 hm2
        simp only [Prod.mk.injEq] at htr
        obtain ⟨ha, hd, hs'⟩ := htr
        subst hs'
        subst hd
        have hw1 : w1 = c0.head := h1.1 c0.state.1 c0.head (w1, d1, q1') hm1
        have hw2 : w2 = c0.head := h2.1 c0.state.2 c0.head (w2, d2, q2') hm2
        have hdD : d1 = d2 :=
          (hs t x (projCfg1 c0) (projCfg2 c0) (ih1 ha1) (ih2 ha2)).2
            c0.head (w1, d1, q1') (w2, d2, q2') hm1 hm2
        have hcdef' : c = (andCombineLatch M1 M2).fire c0 (a, d1, (q1', q2')) := by
          rw [hcdef]
        subst hcdef'
        subst hw1
        subst hw2
        subst ha
        subst hdD
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro hcon
          have hstep1 : projCfg1 ((andCombineLatch M1 M2).fire c0 (c0.head, d1, (q1', q2')))
              ∈ M1.stepN (projCfg1 c0) := by
            rw [fire_proj1 M1 M2 c0 c0.head d1 (q1', q2')]
            exact NondetTM.mem_stepN M1 (c0.head, d1, q1') hm1 rfl
          exact NondetTM.mem_reach_succ M1 (ih1 ha1) hstep1
        · intro hcon
          have hstep2 : projCfg2 ((andCombineLatch M1 M2).fire c0 (c0.head, d1, (q1', q2')))
              ∈ M2.stepN (projCfg2 c0) := by
            rw [fire_proj2 M1 M2 hp.1 c0 c0.head d1 (q1', q2')]
            exact NondetTM.mem_stepN M2 (c0.head, d1, q2') hm2 rfl
          exact NondetTM.mem_reach_succ M2 (ih2 ha2) hstep2
        · intro hcon
          have hstep1 : projCfg1 ((andCombineLatch M1 M2).fire c0 (c0.head, d1, (q1', q2')))
              ∈ M1.stepN (projCfg1 c0) := by
            rw [fire_proj1 M1 M2 c0 c0.head d1 (q1', q2')]
            exact NondetTM.mem_stepN M1 (c0.head, d1, q1') hm1 rfl
          exact ⟨t + 1, le_rfl, _, NondetTM.mem_reach_succ M1 (ih1 ha1) hstep1, by simpa using hcon⟩
        · intro hcon
          have hstep2 : projCfg2 ((andCombineLatch M1 M2).fire c0 (c0.head, d1, (q1', q2')))
              ∈ M2.stepN (projCfg2 c0) := by
            rw [fire_proj2 M1 M2 hp.1 c0 c0.head d1 (q1', q2')]
            exact NondetTM.mem_stepN M2 (c0.head, d1, q2') hm2 rfl
          exact ⟨t + 1, le_rfl, _, NondetTM.mem_reach_succ M2 (ih2 ha2) hstep2, by simpa using hcon⟩

/-! ## §3 总性 -/

theorem andCombineLatch_total {Q1 Q2 Γ : Type}
    [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ}
    (h1 : HeadSync M1) (h2 : HeadSync M2) (hp : PairSync M1 M2)
    (hs : SyncOnReach M1 M2) (T1 T2 : ℕ → ℕ)
    (htot1 : ∀ x : List Bool,
      ∀ c ∈ M1.reach (T1 x.length) (M1.init x), M1.stepN c = ∅)
    (htot2 : ∀ x : List Bool,
      ∀ c ∈ M2.reach (T2 x.length) (M2.init x), M2.stepN c = ∅) :
    ∀ x : List Bool,
      ∀ c ∈ (andCombineLatch M1 M2).reach
        (max (T1 x.length) (T2 x.length)) ((andCombineLatch M1 M2).init x),
        (andCombineLatch M1 M2).stepN c = ∅ := by
  intro x c hc
  obtain ⟨hp1, hp2, -, -⟩ := reach_invariant h1 h2 hp hs x _ c hc
  by_cases hacc1 : c.state.1 = M1.accept
  · by_cases hacc2 : c.state.2 = M2.accept
    · simp [NondetTM.stepN, andCombineLatch, latchDelta, hacc1, hacc2]
    · have hmem : projCfg2 c ∈ M2.reach (max (T1 x.length) (T2 x.length)) (M2.init x) :=
        hp2 hacc2
      have hz : M2.stepN (projCfg2 c) = ∅ :=
        PvsNP.E42Totality.all_halted_mono M2 (M2.init x) (le_max_right _ _) (htot2 x)
          (projCfg2 c) hmem
      have hd : M2.δ c.state.2 c.head = ∅ :=
        (PvsNP.E42Totality.stepN_eq_empty_iff M2 (projCfg2 c)).mp hz
      simp [NondetTM.stepN, andCombineLatch, latchDelta, hacc1, hacc2, hd]
  · by_cases hacc2 : c.state.2 = M2.accept
    · have hmem : projCfg1 c ∈ M1.reach (max (T1 x.length) (T2 x.length)) (M1.init x) :=
        hp1 hacc1
      have hz : M1.stepN (projCfg1 c) = ∅ :=
        PvsNP.E42Totality.all_halted_mono M1 (M1.init x) (le_max_left _ _) (htot1 x)
          (projCfg1 c) hmem
      have hd : M1.δ c.state.1 c.head = ∅ :=
        (PvsNP.E42Totality.stepN_eq_empty_iff M1 (projCfg1 c)).mp hz
      simp [NondetTM.stepN, andCombineLatch, latchDelta, hacc1, hacc2, hd]
    · have hm1 : projCfg1 c ∈ M1.reach (max (T1 x.length) (T2 x.length)) (M1.init x) :=
        hp1 hacc1
      have hm2 : projCfg2 c ∈ M2.reach (max (T1 x.length) (T2 x.length)) (M2.init x) :=
        hp2 hacc2
      have hz1 : M1.stepN (projCfg1 c) = ∅ :=
        PvsNP.E42Totality.all_halted_mono M1 (M1.init x) (le_max_left _ _) (htot1 x)
          (projCfg1 c) hm1
      have hz2 : M2.stepN (projCfg2 c) = ∅ :=
        PvsNP.E42Totality.all_halted_mono M2 (M2.init x) (le_max_right _ _) (htot2 x)
          (projCfg2 c) hm2
      have hd1 : M1.δ c.state.1 c.head = ∅ :=
        (PvsNP.E42Totality.stepN_eq_empty_iff M1 (projCfg1 c)).mp hz1
      have hd2 : M2.δ c.state.2 c.head = ∅ :=
        (PvsNP.E42Totality.stepN_eq_empty_iff M2 (projCfg2 c)).mp hz2
      simp [NondetTM.stepN, andCombineLatch, latchDelta, hacc1, hacc2, hd1, hd2]

/-! ## §4 接受性：合并机接受 ⇒ 两台各自接受 -/

theorem accepts_latch_mp {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ}
    (h1 : HeadSync M1) (h2 : HeadSync M2) (hp : PairSync M1 M2)
    (hs : SyncOnReach M1 M2) (x : List Bool) (n : ℕ)
    (h : (andCombineLatch M1 M2).AcceptsWithin x n) :
    M1.AcceptsWithin x n ∧ M2.AcceptsWithin x n := by
  obtain ⟨k, hk, c, hc, hacc⟩ := h
  obtain ⟨-, -, h3, h4⟩ := reach_invariant h1 h2 hp hs x k c hc
  exact ⟨PvsNP.E42Totality.acceptsWithin_mono M1 x hk (h3 (by rw [hacc]; rfl)),
         PvsNP.E42Totality.acceptsWithin_mono M2 x hk (h4 (by rw [hacc]; rfl))⟩

/-! ## §5 路径链 -/

/-- 从 `reach n` 的成员可以抽出逐步相容的链。 -/
theorem exists_chain {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : NondetTM Q Γ) :
    ∀ (n : ℕ) (c c' : Cfg Q Γ), c' ∈ M.reach n c →
      ∃ cs : ℕ → Cfg Q Γ, cs 0 = c ∧ cs n = c' ∧ ∀ i, i < n → cs (i+1) ∈ M.stepN (cs i) := by
  intro n
  induction n with
  | zero =>
    intro c c' hc
    have h : c' = c := by simpa [NondetTM.reach] using hc
    exact ⟨fun _ => c, rfl, h.symm, by intro i hi; omega⟩
  | succ n ih =>
    intro c c' hc
    obtain ⟨mid, hmid, hstep⟩ := by
      simpa [NondetTM.reach, Finset.mem_biUnion] using hc
    obtain ⟨cs, h0, hn, hcs⟩ := ih c mid hmid
    refine ⟨fun i => if i ≤ n then cs i else c', ?_, ?_, ?_⟩
    · simp [h0]
    · simp
    · intro i hi
      by_cases hin : i < n
      · have h1 : i ≤ n := by omega
        have h2 : i + 1 ≤ n := by omega
        simp [h1, h2, hcs i hin]
      · have hi' : i = n := by omega
        subst hi'
        simpa [hn] using hstep

/-- 链的每一段都在对应的 `reach` 里。 -/
theorem chain_reach {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : NondetTM Q Γ)
    {c : Cfg Q Γ} {cs : ℕ → Cfg Q Γ} {n : ℕ} (h0 : cs 0 = c)
    (hcs : ∀ i, i < n → cs (i+1) ∈ M.stepN (cs i)) :
    ∀ i, i ≤ n → cs i ∈ M.reach i c := by
  intro i
  induction i with
  | zero => intro _; rw [h0]; exact NondetTM.mem_reach_zero M c
  | succ i ih =>
    intro hi
    have hi' : i ≤ n := by omega
    exact NondetTM.mem_reach_succ M (ih hi') (hcs i (by omega))

/-! ## §6 对角模拟：两台都没接受时，合并机走乘积 -/

theorem latch_diag {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ}
    (h1 : HeadSync M1) (h2 : HeadSync M2) (hp : PairSync M1 M2)
    (hs : SyncOnReach M1 M2)
    (hh1 : ∀ a, M1.δ M1.accept a = ∅) (hh2 : ∀ a, M2.δ M2.accept a = ∅)
    (x : List Bool) :
    ∀ (t : ℕ) (c1 : Cfg Q1 Γ) (c2 : Cfg Q2 Γ),
      c1 ∈ M1.reach t (M1.init x) → c2 ∈ M2.reach t (M2.init x) →
      ∃ c ∈ (andCombineLatch M1 M2).reach t ((andCombineLatch M1 M2).init x),
        projCfg1 c = c1 ∧ projCfg2 c = c2 := by
  intro t
  induction t with
  | zero =>
    intro c1 c2 hc1 hc2
    have e1 : c1 = M1.init x := by simpa [NondetTM.reach] using hc1
    have e2 : c2 = M2.init x := by simpa [NondetTM.reach] using hc2
    subst e1
    subst e2
    exact ⟨(andCombineLatch M1 M2).init x, NondetTM.mem_reach_zero _ _,
      by simp, by rw [projCfg2_init M1 M2 hp]⟩
  | succ t ih =>
    intro c1 c2 hc1 hc2
    obtain ⟨c1₀, hc1₀, hstep1⟩ : ∃ c1₀ ∈ M1.reach t (M1.init x), c1 ∈ M1.stepN c1₀ := by
      simpa [NondetTM.reach, Finset.mem_biUnion] using hc1
    obtain ⟨c2₀, hc2₀, hstep2⟩ : ∃ c2₀ ∈ M2.reach t (M2.init x), c2 ∈ M2.stepN c2₀ := by
      simpa [NondetTM.reach, Finset.mem_biUnion] using hc2
    -- 接受态无出边 ⇒ 上一步不在接受态
    have hne1 : c1₀.state ≠ M1.accept := by
      intro h
      have hz : M1.stepN c1₀ = ∅ := by
        simp [NondetTM.stepN, h, hh1]
      rw [hz] at hstep1
      simp at hstep1
    have hne2 : c2₀.state ≠ M2.accept := by
      intro h
      have hz : M2.stepN c2₀ = ∅ := by
        simp [NondetTM.stepN, h, hh2]
      rw [hz] at hstep2
      simp at hstep2
    obtain ⟨c0, hc0, hproj1, hproj2⟩ := ih c1₀ c2₀ hc1₀ hc2₀
    obtain ⟨tr1, htr1, hfire1⟩ : ∃ tr1 ∈ M1.δ c1₀.state c1₀.head, M1.fire c1₀ tr1 = c1 := by
      simpa [NondetTM.stepN, Finset.mem_image] using hstep1
    obtain ⟨tr2, htr2, hfire2⟩ : ∃ tr2 ∈ M2.δ c2₀.state c2₀.head, M2.fire c2₀ tr2 = c2 := by
      simpa [NondetTM.stepN, Finset.mem_image] using hstep2
    obtain ⟨a1, d1, q1'⟩ := tr1
    obtain ⟨a2, d2, q2'⟩ := tr2
    have hw1 : a1 = c1₀.head := h1.1 c1₀.state c1₀.head (a1, d1, q1') htr1
    have hw2 : a2 = c2₀.head := h2.1 c2₀.state c2₀.head (a2, d2, q2') htr2
    have hhd : c1₀.head = c2₀.head := (hs t x c1₀ c2₀ hc1₀ hc2₀).1.2.1
    have htr2' : (a2, d2, q2') ∈ M2.δ c2₀.state c1₀.head := by simpa [← hhd] using htr2
    have hdd : d1 = d2 :=
      (hs t x c1₀ c2₀ hc1₀ hc2₀).2 c1₀.head (a1, d1, q1') (a2, d2, q2') htr1 htr2'
    -- 状态分量
    have hs1 : c0.state.1 = c1₀.state := by rw [← hproj1]; rfl
    have hs2 : c0.state.2 = c2₀.state := by rw [← hproj2]; rfl
    have hh0 : c0.head = c1₀.head := by rw [← hproj1]; rfl
    refine ⟨(andCombineLatch M1 M2).fire c0 (c0.head, d1, (q1', q2')), ?_, ?_, ?_⟩
    · -- 一步成员
      refine NondetTM.mem_reach_succ (andCombineLatch M1 M2) hc0 ?_
      refine NondetTM.mem_stepN (andCombineLatch M1 M2) (c0.head, d1, (q1', q2')) ?_ rfl
      simp only [andCombineLatch, latchDelta]
      rw [if_neg (by rw [hs1]; exact hne1), if_neg (by rw [hs2]; exact hne2)]
      refine Finset.mem_image.mpr ⟨((a1, d1, q1'), (a2, d2, q2')),
        Finset.mem_product.mpr ⟨by simpa [hs1, hh0] using htr1, by simpa [hs2, hh0] using htr2'⟩, ?_⟩
      simp
    · -- 投影到第一台
      rw [fire_proj1 M1 M2 c0 c0.head d1 (q1', q2'), hproj1, hh0, ← hw1, hfire1]
    · -- 投影到第二台
      rw [fire_proj2 M1 M2 hp.1 c0 c0.head d1 (q1', q2'), hproj2, hh0, hhd, ← hw2, hdd, hfire2]

/-! ## §7 等待相位：一侧已锁存，另一侧继续 -/

/-- 第一台已锁存（`state.1 = accept₁`），沿 `M₂` 的链继续走 `j` 步。 -/
theorem wait_run2 {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ}
    (h2 : HeadSync M2) (hb : M2.blank = M1.blank)
    (hh2 : ∀ a, M2.δ M2.accept a = ∅)
    (x : List Bool) (cs : ℕ → Cfg Q2 Γ) (N k : ℕ)
    (hcs : ∀ i, i < N → cs (i+1) ∈ M2.stepN (cs i))
    (c : Cfg (Q1 × Q2) Γ)
    (hc : c ∈ (andCombineLatch M1 M2).reach k ((andCombineLatch M1 M2).init x))
    (hst1 : c.state.1 = M1.accept) (hp2 : projCfg2 c = cs k) :
    ∀ j, k + j ≤ N →
      ∃ c' ∈ (andCombineLatch M1 M2).reach (k + j) ((andCombineLatch M1 M2).init x),
        c'.state.1 = M1.accept ∧ projCfg2 c' = cs (k + j) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨c, by simpa using hc, hst1, by simpa using hp2⟩
  | succ j ih =>
    intro hj
    have hj' : k + j ≤ N := by omega
    obtain ⟨c', hc', hst1', hp2'⟩ := ih hj'
    have hjd : k + j < N := by omega
    obtain ⟨t2, ht2, hfire2⟩ : ∃ t2 ∈ M2.δ (cs (k+j)).state (cs (k+j)).head,
        M2.fire (cs (k+j)) t2 = cs (k+j+1) := by
      simpa [NondetTM.stepN, Finset.mem_image] using hcs (k+j) hjd
    obtain ⟨w2, d2, q2'⟩ := t2
    have hne : (cs (k+j)).state ≠ M2.accept := by
      intro h
      have hz : M2.δ (cs (k+j)).state (cs (k+j)).head = ∅ := by simp [h, hh2]
      rw [hz] at ht2
      simp at ht2
    have he2 : c'.state.2 = (cs (k+j)).state := by rw [← hp2']; rfl
    have hhe : c'.head = (cs (k+j)).head := by rw [← hp2']; rfl
    have hne' : c'.state.2 ≠ M2.accept := by rw [he2]; exact hne
    have hw2 : w2 = (cs (k+j)).head := h2.1 (cs (k+j)).state (cs (k+j)).head (w2, d2, q2') ht2
    have ht2' : (w2, d2, q2') ∈ M2.δ c'.state.2 c'.head := by rw [he2, hhe]; exact ht2
    have hk : k + (j + 1) = (k + j) + 1 := by omega
    rw [hk]
    refine ⟨(andCombineLatch M1 M2).fire c' (c'.head, d2, (M1.accept, q2')),
      ?_, ?_, ?_⟩
    · refine NondetTM.mem_reach_succ (andCombineLatch M1 M2) hc' ?_
      refine NondetTM.mem_stepN (andCombineLatch M1 M2)
        (c'.head, d2, (M1.accept, q2')) ?_ rfl
      simp only [andCombineLatch, latchDelta, if_pos hst1', if_neg hne']
      exact Finset.mem_image.mpr ⟨(w2, d2, q2'), ht2', by simp [hst1']⟩
    · simp
    · rw [fire_proj2 M1 M2 hb c' c'.head d2 (M1.accept, q2'), hp2', hhe, ← hw2, hfire2]

/-- 第二台已锁存，沿 `M₁` 的链继续走 `j` 步。 -/
theorem wait_run1 {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ}
    (h1 : HeadSync M1) (hb : M2.blank = M1.blank)
    (hh1 : ∀ a, M1.δ M1.accept a = ∅)
    (x : List Bool) (cs : ℕ → Cfg Q1 Γ) (N k : ℕ)
    (hcs : ∀ i, i < N → cs (i+1) ∈ M1.stepN (cs i))
    (c : Cfg (Q1 × Q2) Γ)
    (hc : c ∈ (andCombineLatch M1 M2).reach k ((andCombineLatch M1 M2).init x))
    (hst2 : c.state.2 = M2.accept) (hp1 : projCfg1 c = cs k) :
    ∀ j, k + j ≤ N →
      ∃ c' ∈ (andCombineLatch M1 M2).reach (k + j) ((andCombineLatch M1 M2).init x),
        c'.state.2 = M2.accept ∧ projCfg1 c' = cs (k + j) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨c, by simpa using hc, hst2, by simpa using hp1⟩
  | succ j ih =>
    intro hj
    have hj' : k + j ≤ N := by omega
    obtain ⟨c', hc', hst2', hp1'⟩ := ih hj'
    have hjd : k + j < N := by omega
    obtain ⟨t1, ht1, hfire1⟩ : ∃ t1 ∈ M1.δ (cs (k+j)).state (cs (k+j)).head,
        M1.fire (cs (k+j)) t1 = cs (k+j+1) := by
      simpa [NondetTM.stepN, Finset.mem_image] using hcs (k+j) hjd
    obtain ⟨w1, d1, q1'⟩ := t1
    have hne : (cs (k+j)).state ≠ M1.accept := by
      intro h
      have hz : M1.δ (cs (k+j)).state (cs (k+j)).head = ∅ := by simp [h, hh1]
      rw [hz] at ht1
      simp at ht1
    have he1 : c'.state.1 = (cs (k+j)).state := by rw [← hp1']; rfl
    have hhe : c'.head = (cs (k+j)).head := by rw [← hp1']; rfl
    have hne' : c'.state.1 ≠ M1.accept := by rw [he1]; exact hne
    have hw1 : w1 = (cs (k+j)).head := h1.1 (cs (k+j)).state (cs (k+j)).head (w1, d1, q1') ht1
    have ht1' : (w1, d1, q1') ∈ M1.δ c'.state.1 c'.head := by rw [he1, hhe]; exact ht1
    have hk : k + (j + 1) = (k + j) + 1 := by omega
    rw [hk]
    refine ⟨(andCombineLatch M1 M2).fire c' (c'.head, d1, (q1', M2.accept)),
      ?_, ?_, ?_⟩
    · refine NondetTM.mem_reach_succ (andCombineLatch M1 M2) hc' ?_
      refine NondetTM.mem_stepN (andCombineLatch M1 M2)
        (c'.head, d1, (q1', M2.accept)) ?_ rfl
      simp only [andCombineLatch, latchDelta, if_neg hne', if_pos hst2']
      exact Finset.mem_image.mpr ⟨(w1, d1, q1'), ht1', by simp [hst2']⟩
    · simp
    · rw [fire_proj1 M1 M2 c' c'.head d1 (q1', M2.accept), hp1', hhe, ← hw1, hfire1]

/-! ## §8 接受性：两台各自接受 ⇒ 合并机接受（不同步） -/

theorem accepts_latch_mpr {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ}
    (h1 : HeadSync M1) (h2 : HeadSync M2) (hp : PairSync M1 M2) (hs : SyncOnReach M1 M2)
    (hh1 : ∀ a, M1.δ M1.accept a = ∅) (hh2 : ∀ a, M2.δ M2.accept a = ∅)
    (x : List Bool) (n : ℕ)
    (hA : M1.AcceptsWithin x n) (hB : M2.AcceptsWithin x n) :
    (andCombineLatch M1 M2).AcceptsWithin x n := by
  obtain ⟨k1, hk1, c1, hc1, ha1⟩ := hA
  obtain ⟨k2, hk2, c2, hc2, ha2⟩ := hB
  obtain ⟨cs2, h0₂, hN₂, hstep₂⟩ := exists_chain M2 k2 (M2.init x) c2 hc2
  obtain ⟨cs1, h0₁, hN₁, hstep₁⟩ := exists_chain M1 k1 (M1.init x) c1 hc1
  rcases le_total k1 k2 with hle | hle
  · -- M1 在 k1 先接受，M2 跑到 k2
    have hmem2 : cs2 k1 ∈ M2.reach k1 (M2.init x) := chain_reach M2 h0₂ hstep₂ k1 hle
    obtain ⟨c, hc, hp1, hp2⟩ := latch_diag h1 h2 hp hs hh1 hh2 x k1 c1 (cs2 k1) hc1 hmem2
    have hst1 : c.state.1 = M1.accept := by
      have e : c.state.1 = c1.state := by rw [← hp1]; rfl
      rw [e]; exact ha1
    obtain ⟨c', hc', hst1', hp2'⟩ :=
      wait_run2 h2 hp.1 hh2 x cs2 k2 k1 hstep₂ c hc hst1 hp2 (k2 - k1) (by omega)
    have hidx : k1 + (k2 - k1) = k2 := by omega
    have hst2' : c'.state.2 = M2.accept := by
      have e : c'.state.2 = (cs2 (k1 + (k2 - k1))).state := by rw [← hp2']; rfl
      rw [e, hidx, hN₂]; exact ha2
    refine ⟨k2, hk2, c', ?_, ?_⟩
    · rw [← hidx]; exact hc'
    · rw [andCombineLatch_accept]
      exact Prod.ext hst1' hst2'
  · -- M2 在 k2 先接受，M1 跑到 k1
    have hmem1 : cs1 k2 ∈ M1.reach k2 (M1.init x) := chain_reach M1 h0₁ hstep₁ k2 hle
    obtain ⟨c, hc, hp1, hp2⟩ := latch_diag h1 h2 hp hs hh1 hh2 x k2 (cs1 k2) c2 hmem1 hc2
    have hst2 : c.state.2 = M2.accept := by
      have e : c.state.2 = c2.state := by rw [← hp2]; rfl
      rw [e]; exact ha2
    obtain ⟨c', hc', hst2', hp1'⟩ :=
      wait_run1 h1 hp.1 hh1 x cs1 k1 k2 hstep₁ c hc hst2 hp1 (k1 - k2) (by omega)
    have hidx : k2 + (k1 - k2) = k1 := by omega
    have hst1' : c'.state.1 = M1.accept := by
      have e : c'.state.1 = (cs1 (k2 + (k1 - k2))).state := by rw [← hp1']; rfl
      rw [e, hidx, hN₁]; exact ha1
    refine ⟨k1, hk1, c', ?_, ?_⟩
    · rw [← hidx]; exact hc'
    · rw [andCombineLatch_accept]
      exact Prod.ext hst1' hst2'

/-- **接受性等价（不同步）**：合并机界内接受 ↔ 两台各自界内接受。 -/
theorem accepts_latch_iff {Q1 Q2 Γ : Type} [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ}
    (h1 : HeadSync M1) (h2 : HeadSync M2) (hp : PairSync M1 M2) (hs : SyncOnReach M1 M2)
    (hh1 : ∀ a, M1.δ M1.accept a = ∅) (hh2 : ∀ a, M2.δ M2.accept a = ∅)
    (x : List Bool) (n : ℕ) :
    (andCombineLatch M1 M2).AcceptsWithin x n ↔
      M1.AcceptsWithin x n ∧ M2.AcceptsWithin x n :=
  ⟨accepts_latch_mp h1 h2 hp hs x n,
   fun h => accepts_latch_mpr h1 h2 hp hs hh1 hh2 x n h.1 h.2⟩

/-! ## §9 落进 E25 的 `PolyNTIME` -/

theorem inter_mem_PolyNTIME_latch {Q1 Q2 Γ : Type}
    [Fintype Q1] [Fintype Q2] [Fintype Γ]
    [DecidableEq Q1] [DecidableEq Q2] [DecidableEq Γ]
    {M1 : NondetTM Q1 Γ} {M2 : NondetTM Q2 Γ}
    (h1 : HeadSync M1) (h2 : HeadSync M2) (hp : PairSync M1 M2) (hs : SyncOnReach M1 M2)
    (hh1 : ∀ a, M1.δ M1.accept a = ∅) (hh2 : ∀ a, M2.δ M2.accept a = ∅)
    {L1 L2 : Lang} (c1 k1 c2 k2 : ℕ)
    (hmem1 : ∀ x : List Bool, L1 x ↔ M1.AcceptsWithin x (c1 * (x.length + 1) ^ k1))
    (hmem2 : ∀ x : List Bool, L2 x ↔ M2.AcceptsWithin x (c2 * (x.length + 1) ^ k2))
    (htot1 : ∀ x : List Bool,
      ∀ c ∈ M1.reach (c1 * (x.length + 1) ^ k1) (M1.init x), M1.stepN c = ∅)
    (htot2 : ∀ x : List Bool,
      ∀ c ∈ M2.reach (c2 * (x.length + 1) ^ k2) (M2.init x), M2.stepN c = ∅) :
    PvsNP.PolyNTIMEClosure.PolyNTIME (fun x => L1 x ∧ L2 x) := by
  refine ⟨PvsNP.NondetTMBridge.toOld (andCombineLatch M1 M2),
    PvsNP.NondetTMBridge.accOf (andCombineLatch M1 M2), c1 + c2, k1 + k2, ?_, ?_⟩
  · -- 总性（旧 API）
    intro x c' hc'
    have hB : max (c1 * (x.length + 1) ^ k1) (c2 * (x.length + 1) ^ k2)
        ≤ (c1 + c2) * (x.length + 1) ^ (k1 + k2) :=
      max_le (poly_bound_le c1 c2 k1 k2 x.length) (poly_bound_le' c1 c2 k1 k2 x.length)
    have hmax : ∀ c ∈ (andCombineLatch M1 M2).reach
        (max (c1 * (x.length + 1) ^ k1) (c2 * (x.length + 1) ^ k2))
        ((andCombineLatch M1 M2).init x), (andCombineLatch M1 M2).stepN c = ∅ :=
      andCombineLatch_total h1 h2 hp hs
        (fun n => c1 * (n + 1) ^ k1) (fun n => c2 * (n + 1) ^ k2) htot1 htot2 x
    have hall : ∀ c ∈ (andCombineLatch M1 M2).reach
        ((c1 + c2) * (x.length + 1) ^ (k1 + k2))
        ((andCombineLatch M1 M2).init x), (andCombineLatch M1 M2).stepN c = ∅ :=
      PvsNP.E42Totality.all_halted_mono (andCombineLatch M1 M2)
        ((andCombineLatch M1 M2).init x) hB hmax
    rw [← PvsNP.NondetTMBridge.init_toOld] at hc'
    obtain ⟨c₂, hc₂, rfl⟩ :=
      PvsNP.E42Totality.run_subset_image (andCombineLatch M1 M2) _ _ c' hc'
    exact PvsNP.E42Totality.halted_cfgToOld (andCombineLatch M1 M2) c₂ (hall c₂ hc₂)
  · intro x
    constructor
    · rintro ⟨hA, hB⟩
      have ha1 : M1.AcceptsWithin x ((c1 + c2) * (x.length + 1) ^ (k1 + k2)) :=
        PvsNP.E42Totality.acceptsWithin_mono M1 x (poly_bound_le c1 c2 k1 k2 x.length)
          ((hmem1 x).mp hA)
      have ha2 : M2.AcceptsWithin x ((c1 + c2) * (x.length + 1) ^ (k1 + k2)) :=
        PvsNP.E42Totality.acceptsWithin_mono M2 x (poly_bound_le' c1 c2 k1 k2 x.length)
          ((hmem2 x).mp hB)
      have hcomb : (andCombineLatch M1 M2).AcceptsWithin x
          ((c1 + c2) * (x.length + 1) ^ (k1 + k2)) :=
        (accepts_latch_iff h1 h2 hp hs hh1 hh2 x _).mpr ⟨ha1, ha2⟩
      exact PvsNP.NondetTMBridge.accepts_toOld (andCombineLatch M1 M2)
        (andCombineLatch_halt M1 M2) x _ hcomb
    · intro hold
      obtain ⟨s, hsle, c, hc, _, hacc⟩ := hold
      rw [← PvsNP.NondetTMBridge.init_toOld] at hc
      obtain ⟨c₂, hc₂, rfl⟩ :=
        PvsNP.E42Totality.run_subset_image (andCombineLatch M1 M2) s _ c hc
      have hst : c₂.state = (andCombineLatch M1 M2).accept :=
        (PvsNP.E42Totality.accOf_cfgToOld (andCombineLatch M1 M2) c₂).mp hacc
      have hcomb : (andCombineLatch M1 M2).AcceptsWithin x s :=
        ⟨s, le_rfl, c₂, hc₂, hst⟩
      obtain ⟨ha1, ha2⟩ := (accepts_latch_iff h1 h2 hp hs hh1 hh2 x s).mp hcomb
      exact ⟨(hmem1 x).mpr
               (PvsNP.E42Totality.acceptsWithin_bound_of_total M1 x _ (htot1 x) s ha1),
             (hmem2 x).mpr
               (PvsNP.E42Totality.acceptsWithin_bound_of_total M2 x _ (htot2 x) s ha2)⟩

/-! ## §10 axiom 检查 -/

#print axioms reach_invariant
#print axioms andCombineLatch_total
#print axioms accepts_latch_mp
#print axioms latch_diag
#print axioms wait_run2
#print axioms wait_run1
#print axioms accepts_latch_mpr
#print axioms accepts_latch_iff
#print axioms inter_mem_PolyNTIME_latch

end PvsNP.E45Latch
