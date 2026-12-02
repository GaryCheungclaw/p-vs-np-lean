import PvsNP.RewindV3TM
import PvsNP.ReadHeadV3TM
import PvsNP.ReadStateV3TM
import PvsNP.WriteHeadV3TM
import PvsNP.WriteStateV3TM

/-!
# L7t · `stepV2`：相位携带子机状态

`stepV0`（`7e891a6`）已被证否：每个相位都把原语从 `start` 重新拉起，
原语内部子状态被丢弃，故永远走不到 accept。

本文件改成：**相位状态 = 相位标签 × 子机内部状态**。

* 子机运行中（非 accept / 非 reject）：相位不变，子机状态随之前进；
* 子机 accept：相位前进到 `next p`，子机重置为 `(M (next p)).start`，带面取子机终局；
* 子机 reject：整机落 `bad`。

通用核心是 `phase_run`：从相位 `p` 的子机起点跑 `m+1` 步到子机 accept，
整机就到了 `(next p, start)`。九段串接 = 反复套用它。

状态空间用 `P ⊕ Σ p, Q p`（`Sum.inl` 只放 accept / bad 标签），
于是运行中的状态一律 `Sum.inr`，`halted` 恒假，`step` 无需额外前提。
-/

namespace PvsNP
namespace StepTMV2

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym)

set_option autoImplicit false

variable {Γ : Type}

/-! ## 1. 通用相位系统 -/

/-- 相位系统：每个相位挂一台子机，`next` 串相位。 -/
structure PhaseSys (Γ : Type) where
  P : Type
  [instP : DecidableEq P]
  Q : P → Type
  [instQ : ∀ p, DecidableEq (Q p)]
  M : ∀ p, TM (Q p) Γ
  next : P → P
  startP : P
  blank_consistent : ∀ p, (M p).blank = (M startP).blank
  accP : P
  badP : P

attribute [instance] PhaseSys.instP PhaseSys.instQ

/-- 整机状态：`inl` 只作停机标签，`inr ⟨p,q⟩` 是「相位 p、子机态 q」。 -/
abbrev St (S : PhaseSys Γ) : Type := S.P ⊕ (Σ p, S.Q p)

/-- 运行态。 -/
def runSt {S : PhaseSys Γ} (p : S.P) (q : S.Q p) : St S := Sum.inr ⟨p, q⟩

/-- 相位转移：委托给当前相位的子机，按子机结果决定相位走向。 -/
def pdelta (S : PhaseSys Γ) : St S → Γ → St S × Γ × Dir
  | Sum.inl _, a => (Sum.inl S.badP, a, Dir.stay)
  | Sum.inr ⟨p, q⟩, a =>
      let r := (S.M p).δ q a
      if r.1 = (S.M p).accept then
        (Sum.inr ⟨S.next p, (S.M (S.next p)).start⟩, r.2.1, r.2.2)
      else if r.1 = (S.M p).reject then
        (Sum.inl S.badP, r.2.1, r.2.2)
      else (Sum.inr ⟨p, r.1⟩, r.2.1, r.2.2)

/-- 相位机本体。 -/
def phaseTM (S : PhaseSys Γ) : TM (St S) Γ where
  start := Sum.inr ⟨S.startP, (S.M S.startP).start⟩
  accept := Sum.inl S.accP
  reject := Sum.inl S.badP
  blank := (S.M S.startP).blank
  inp := (S.M S.startP).inp
  δ := pdelta S

@[simp] theorem phaseTM_start (S : PhaseSys Γ) :
    (phaseTM S).start = Sum.inr ⟨S.startP, (S.M S.startP).start⟩ := rfl

@[simp] theorem phaseTM_accept (S : PhaseSys Γ) : (phaseTM S).accept = Sum.inl S.accP := rfl

@[simp] theorem phaseTM_reject (S : PhaseSys Γ) : (phaseTM S).reject = Sum.inl S.badP := rfl

/-- 运行态永远不是停机态。 -/
theorem phaseTM_not_halted (S : PhaseSys Γ) (p : S.P) (q : S.Q p) :
    ¬ (phaseTM S).halted (⟨runSt p q, [], (S.M S.startP).blank, []⟩ : Cfg (St S) Γ) := by
  simp [TM.halted, phaseTM, runSt]

/-- 运行态的一步 = 抹掉停机判断后的 `move`。 -/
theorem phaseTM_step_run (S : PhaseSys Γ) (p : S.P) (q : S.Q p)
    (l r : List Γ) (a : Γ) :
    (phaseTM S).step ⟨runSt p q, l, a, r⟩
      = (phaseTM S).move (pdelta S (runSt p q) a).1 l (pdelta S (runSt p q) a).2.1 r
          (pdelta S (runSt p q) a).2.2 := by
  have hn : ¬ (phaseTM S).halted ⟨runSt p q, l, a, r⟩ := by
    simp [TM.halted, phaseTM, runSt]
  simp only [TM.step, hn, ite_false]
  dsimp only [phaseTM, pdelta, runSt]

/-- 子机一步（未撞 accept/reject）⇒ 相位不动，子机态跟进。 -/
theorem move_state {Q : Type} (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ)
    (r : List Γ) (d : Dir) : (M.move s l a r d).state = s := by
  cases d with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

theorem phase_step_mapInr (S : PhaseSys Γ) (p : S.P) (c : Cfg (S.Q p) Γ)
    (hacc : c.state ≠ (S.M p).accept) (hrej : c.state ≠ (S.M p).reject)
    (hδa : ((S.M p).δ c.state c.head).1 ≠ (S.M p).accept)
    (hδr : ((S.M p).δ c.state c.head).1 ≠ (S.M p).reject)
    (hb : (S.M p).blank = (S.M S.startP).blank) :
    (phaseTM S).step ⟨runSt p c.state, c.left, c.head, c.right⟩
      = ⟨runSt p ((S.M p).step c).state, ((S.M p).step c).left,
          ((S.M p).step c).head, ((S.M p).step c).right⟩ := by
  rcases hδv : (S.M p).δ c.state c.head with ⟨q', a', d⟩
  have hst : (S.M p).step c = (S.M p).move q' c.left a' c.right d := by
    simp only [TM.step, TM.halted, hacc, hrej, false_or, ite_false, hδv]
  rw [hst, phaseTM_step_run]
  dsimp only [phaseTM, pdelta, runSt]
  have hδa' : q' ≠ (S.M p).accept := by rw [hδv] at hδa; exact hδa
  have hδr' : q' ≠ (S.M p).reject := by rw [hδv] at hδr; exact hδr
  simp only [hδv, hδa', hδr', ite_false]
  cases d with
  | stay => rfl
  | left =>
    cases c.left with
    | nil => simp [TM.move, hb]
    | cons b l' => rfl
  | right =>
    cases c.right with
    | nil => simp [TM.move, hb]
    | cons b r' => rfl

/-! ## 2. 通用引理 `phase_run` -/

/-- 辅助：子机在前 `n` 步里没撞 accept/reject ⇒ 相位不变，整机 = 子机 n 步。 -/
theorem step_run {Q : Type} [DecidableEq Q] (M : TM Q Γ) :
    ∀ (m : ℕ) (c : Cfg Q Γ), M.step (M.run m c) = M.run m (M.step c)
  | 0, c => rfl
  | m + 1, c => by
      simp only [TM.run]
      exact step_run M m (M.step c)

/-- 辅助：子机在前 `n` 步里没撞 accept/reject ⇒ 相位不变，整机 = 子机 n 步。 -/
theorem phase_run_aux (S : PhaseSys Γ) (p : S.P) :
    ∀ (n : ℕ) (c : Cfg (S.Q p) Γ),
      (∀ i, i ≤ n → ((S.M p).run i c).state ≠ (S.M p).accept ∧
                     ((S.M p).run i c).state ≠ (S.M p).reject) →
      (phaseTM S).run n ⟨runSt p c.state, c.left, c.head, c.right⟩
        = ⟨runSt p ((S.M p).run n c).state, ((S.M p).run n c).left,
            ((S.M p).run n c).head, ((S.M p).run n c).right⟩
  | 0, c, _ => by simp [TM.run]
  | n + 1, c, h => by
      have hc : c.state ≠ (S.M p).accept ∧ c.state ≠ (S.M p).reject := by
        simpa only [TM.run] using h 0 (by omega)
      have hδ : ((S.M p).δ c.state c.head).1 = ((S.M p).step c).state := by
        rw [TM.step]
        split
        · rename_i hh
          exact absurd hh (by simpa [TM.halted] using hc)
        · dsimp only
          simp [move_state]
      have h1 := h 1 (by omega)
      have hδa : ((S.M p).δ c.state c.head).1 ≠ (S.M p).accept := by
        intro hh
        refine h1.1 ?_
        show ((S.M p).step c).state = (S.M p).accept
        rw [← hδ]; exact hh
      have hδr : ((S.M p).δ c.state c.head).1 ≠ (S.M p).reject := by
        intro hh
        refine h1.2 ?_
        show ((S.M p).step c).state = (S.M p).reject
        rw [← hδ]; exact hh
      have hstep := phase_step_mapInr S p c hc.1 hc.2 hδa hδr (S.blank_consistent p)
      have ih := phase_run_aux S p n ((S.M p).step c) (by
        intro i hi
        have := h (i + 1) (by omega)
        simpa [TM.run] using this)
      change (phaseTM S).run n ((phaseTM S).step ⟨runSt p c.state, c.left, c.head, c.right⟩)
        = ⟨runSt p ((S.M p).run (n + 1) c).state, ((S.M p).run (n + 1) c).left,
            ((S.M p).run (n + 1) c).head, ((S.M p).run (n + 1) c).right⟩
      rw [hstep, ih]
      rfl

/-- **相位推进（核心）**：子机从 `c` 跑 `m+1` 步恰到 accept（前 `m` 步不停），
且 accept 是「原地吸收」（`δ accept a = (accept,a,stay)`），
则整机 `m+1` 步后到达 `(next p, start)`，带面 = 子机终局带面。 -/
theorem phase_run (S : PhaseSys Γ) (p : S.P) (c : Cfg (S.Q p) Γ) (m : ℕ)
    (hne : ∀ i, i ≤ m → ((S.M p).run i c).state ≠ (S.M p).accept ∧
                        ((S.M p).run i c).state ≠ (S.M p).reject)
    (hacc : ((S.M p).run (m + 1) c).state = (S.M p).accept) :
    (phaseTM S).run (m + 1) ⟨runSt p c.state, c.left, c.head, c.right⟩
      = ⟨runSt (S.next p) (S.M (S.next p)).start,
          ((S.M p).run (m + 1) c).left, ((S.M p).run (m + 1) c).head,
          ((S.M p).run (m + 1) c).right⟩ := by
  have hpre := phase_run_aux S p m c hne
  have hm := hne m (by omega)
  rcases hδv : (S.M p).δ ((S.M p).run m c).state ((S.M p).run m c).head
    with ⟨q', a', d⟩
  have hq : q' = (S.M p).accept := by
    have hs : ((S.M p).run (m + 1) c).state
        = ((S.M p).step ((S.M p).run m c)).state :=
      congrArg (fun x => x.state) (step_run (S.M p) m c).symm
    rw [hs] at hacc
    simp only [TM.step, TM.halted, hm.1, hm.2, false_or, ite_false, hδv, move_state] at hacc
    exact hacc
  have hrun : (S.M p).run (m + 1) c
      = (S.M p).move q' ((S.M p).run m c).left a' ((S.M p).run m c).right d := by
    change (S.M p).run m ((S.M p).step c) = _
    rw [(step_run (S.M p) m c).symm]
    simp only [TM.step, TM.halted, hm.1, hm.2, false_or, ite_false, hδv]
  have hstep : (phaseTM S).step
      ⟨runSt p ((S.M p).run m c).state, ((S.M p).run m c).left,
        ((S.M p).run m c).head, ((S.M p).run m c).right⟩
      = ⟨runSt (S.next p) (S.M (S.next p)).start,
          ((S.M p).run (m + 1) c).left, ((S.M p).run (m + 1) c).head,
          ((S.M p).run (m + 1) c).right⟩ := by
    rw [phaseTM_step_run]
    dsimp only [phaseTM, pdelta, runSt]
    rw [hδv, hrun]
    simp only [hq, ite_true]
    cases d with
    | stay => rfl
    | left =>
      cases ((S.M p).run m c).left with
      | nil => simp [TM.move, S.blank_consistent p]
      | cons b l' => rfl
    | right =>
      cases ((S.M p).run m c).right with
      | nil => simp [TM.move, S.blank_consistent p]
      | cons b r' => rfl
  change (phaseTM S).run m ((phaseTM S).step ⟨runSt p c.state, c.left, c.head, c.right⟩)
    = ⟨runSt (S.next p) (S.M (S.next p)).start,
        ((S.M p).run (m + 1) c).left, ((S.M p).run (m + 1) c).head,
        ((S.M p).run (m + 1) c).right⟩
  rw [(step_run (phaseTM S) m ⟨runSt p c.state, c.left, c.head, c.right⟩).symm, hpre, hstep]

/-! ## 3. 九相位 `stepV2` -/

/-- 九相位标签（`acc` / `bad` 由 `PhaseSys` 的 `accP` / `badP` 表示）。 -/
inductive Ph : Type
  | rew1 | readH | rew2 | readS | rew3 | writeH | rew4 | writeS | rew5
  deriving DecidableEq, Repr

namespace Ph

def next : Ph → Ph
  | .rew1 => .readH
  | .readH => .rew2
  | .rew2 => .readS
  | .readS => .rew3
  | .rew3 => .writeH
  | .writeH => .rew4
  | .rew4 => .writeS
  | .writeS => .rew5
  | .rew5 => .rew5

end Ph

/-- 每相位子机状态类型（`k = 1`）。 -/
def Qph : Ph → Type
  | .rew1 => RewindV3TM.St
  | .readH => ReadHeadV3TM.Q 1
  | .rew2 => RewindV3TM.St
  | .readS => ReadStateV3TM.Q 1
  | .rew3 => RewindV3TM.St
  | .writeH => WriteHeadV3TM.Q 1
  | .rew4 => RewindV3TM.St
  | .writeS => WriteStateV3TM.Q 1
  | .rew5 => RewindV3TM.St

instance (p : Ph) : DecidableEq (Qph p) := by
  cases p <;> (unfold Qph; infer_instance)

/-- 每相位子机（`k = 1`、写头值 `v`、写状态值 `s'`）。 -/
def Mph (v s' : ℕ) : ∀ p, TM (Qph p) (Option V3Sym)
  | .rew1 => RewindV3TM.rewindV3TM
  | .readH => ReadHeadV3TM.readHeadV3TM 1
  | .rew2 => RewindV3TM.rewindV3TM
  | .readS => ReadStateV3TM.readStateV3TM 1
  | .rew3 => RewindV3TM.rewindV3TM
  | .writeH => WriteHeadV3TM.writeHeadTM 1 v
  | .rew4 => RewindV3TM.rewindV3TM
  | .writeS => WriteStateV3TM.writeStateV3TM 1 s'
  | .rew5 => RewindV3TM.rewindV3TM

/-- **`stepV2`**：相位会推进的流水线（k=1、单项表、d=0）。 -/
def stepV2 (v s' : ℕ) : PhaseSys (Option V3Sym) where
  P := Ph
  Q := Qph
  M := Mph v s'
  next := Ph.next
  startP := .rew1
  accP := .rew5
  badP := .rew5
  blank_consistent := by intro p; cases p <;> rfl

/-- 整机状态（简写）。 -/
abbrev St2 (v s' : ℕ) : Type := St (stepV2 v s')

/-! ### 3.1 小测：`phase_run` 真能推进相位（1 步机） -/

/-- 玩具子机：`start = 0`，一步进 `accept = 1`，之后 `stay` 吸收。 -/
def oneTM : TM (Fin 3) (Option V3Sym) where
  start := 0
  accept := 1
  reject := 2
  blank := none
  inp := fun _ => none
  δ := fun q a => if q = 0 then (1, a, Dir.stay) else (q, a, Dir.stay)

/-- 两相位系统：`false --next--> true`。 -/
def toySys : PhaseSys (Option V3Sym) where
  P := Bool
  Q := fun _ => Fin 3
  M := fun _ => oneTM
  next := fun b => !b
  startP := false
  accP := false
  badP := false
  blank_consistent := by intro p; rfl

/-- `phase_run` 的 `m = 0` 用例：子机 1 步到 accept ⇒ 整机 1 步进下一相位。 -/
example (l r : List (Option V3Sym)) (a : Option V3Sym) :
    (phaseTM toySys).run 1 ⟨runSt false (⟨0, by decide⟩ : Fin 3), l, a, r⟩
      = ⟨runSt true (⟨0, by decide⟩ : Fin 3), l, a, r⟩ := by
  have h := phase_run toySys false
    ({ state := (⟨0, by decide⟩ : Fin 3), left := l, head := a, right := r }
      : Cfg (toySys.Q false) (Option V3Sym)) 0
    (by
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp [toySys, oneTM, TM.run])
    (by simp [toySys, oneTM, TM.run, TM.step, TM.halted])
  exact h

end StepTMV2
end PvsNP
