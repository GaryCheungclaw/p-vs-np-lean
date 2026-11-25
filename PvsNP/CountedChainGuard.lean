import PvsNP.CountedChain

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option linter.dupNamespace false
set_option linter.unusedVariables false

/-!
# 空输入守卫：把 `satTagOTM` 的 `x ≠ []` 补成真正的 `∀ x`

九段链的引理都要求块非空（`blkOf x ≠ []`），所以 `satTagOTM` 只在 `x ≠ []` 上给判定。
这个文件补上最后一格：**守卫机** `satTagGuard d i`。

* 状态类型 `QsD d i ⊕ Unit`，入口 `Sum.inr ()`；
* `δ (inr ()) g` 看读头：空白（`g = blank`）⇒ 空输入 ⇒ 落 `inl reject`；
  非空白 ⇒ 跳进 `inl start`（`satTagOTM` 起点）；
* 其余字段逐点继承（`ask`/`yes`/`no`/`wr`/`blank`/`inp`）。

读头分叉物理上合法：`init` 时读头在第 0 格，而 `inp true = c1`、`inp false = cX` 都非空白，
故「第 0 格空白」⟺ 输入为空。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

open Polynomial

/-- 守卫机状态：`satTagOTM` 的状态 ⊕ 一个入口态。 -/
abbrev QGuard (d i : ℕ) : Type := QsD d i ⊕ Unit

/-- **空输入守卫机**。 -/
def satTagGuard (d i : ℕ) : OTM (QGuard d i) Γ₅ where
  start := Sum.inr ()
  accept := Sum.inl (satTagOTM d i).accept
  reject := Sum.inl (satTagOTM d i).reject
  blank := (satTagOTM d i).blank
  inp := (satTagOTM d i).inp
  δ := fun q g =>
    match q with
    | Sum.inl a =>
        let r := (satTagOTM d i).δ a g
        (Sum.inl r.1, r.2.1, r.2.2)
    | Sum.inr _ =>
        if g = (satTagOTM d i).blank
        then (Sum.inl (satTagOTM d i).reject, g, Dir.stay)
        else (Sum.inl (satTagOTM d i).start, g, Dir.stay)
  ask := Sum.inl (satTagOTM d i).ask
  yes := Sum.inl (satTagOTM d i).yes
  no := Sum.inl (satTagOTM d i).no
  wr := fun q g =>
    match q with
    | Sum.inl a => (satTagOTM d i).wr a g
    | Sum.inr _ => none

/-- 守卫的语言（空输入不在其中：守卫在空输入上落 `reject`）。 -/
def tagLangGuard (d i : ℕ) : Language := fun x => x ≠ [] ∧ x ∈ tagLang d i

namespace GuardProof

/-- 未停机时 `step` 就是一次 `move`。 -/
theorem step_of_not_halted {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {c : Cfg Q Γ}
    (h : ¬ M.halted c) :
    M.step c = M.move (M.δ c.state c.head).1 c.left (M.δ c.state c.head).2.1 c.right
      (M.δ c.state c.head).2.2 := by
  rw [TM.step, if_neg h]

/-- `TM.move` 与状态嵌入 `Sum.inl` 交换（`move` 只碰带子）。 -/
theorem move_embL_gen {Q Q' Γ : Type} [DecidableEq Q] (M : TM Q Γ) (N : TM (Q ⊕ Q') Γ)
    (hblank : N.blank = M.blank) (s : Q) (l : List Γ) (a : Γ) (r : List Γ) (dd : Dir) :
    N.move (Sum.inl s) l a r dd
      = ⟨Sum.inl (M.move s l a r dd).state, (M.move s l a r dd).left,
          (M.move s l a r dd).head, (M.move s l a r dd).right⟩ := by
  cases dd with
  | stay => rfl
  | left =>
      cases l with
      | nil => simp [TM.move, hblank]
      | cons b l' => simp [TM.move]
  | right =>
      cases r with
      | nil => simp [TM.move, hblank]
      | cons b r' => simp [TM.move]

/-- **单步交换（通用版）**：若 `N` 在 `inl` 半边逐点继承 `M`，则 `step` 交换。 -/
theorem step_embL_gen {Q Q' Γ : Type} [DecidableEq Q] [DecidableEq Q']
    (M : TM Q Γ) (N : TM (Q ⊕ Q') Γ)
    (hacc : N.accept = Sum.inl M.accept) (hrej : N.reject = Sum.inl M.reject)
    (hblank : N.blank = M.blank)
    (hδ : ∀ (q : Q) (g : Γ), N.δ (Sum.inl q) g
      = (Sum.inl (M.δ q g).1, (M.δ q g).2.1, (M.δ q g).2.2))
    (s : Q) (l : List Γ) (a : Γ) (r : List Γ) :
    N.step (⟨Sum.inl s, l, a, r⟩ : Cfg (Q ⊕ Q') Γ)
      = ⟨Sum.inl (M.step ⟨s, l, a, r⟩).state, (M.step ⟨s, l, a, r⟩).left,
          (M.step ⟨s, l, a, r⟩).head, (M.step ⟨s, l, a, r⟩).right⟩ := by
  by_cases h : M.halted ⟨s, l, a, r⟩
  · have hg : N.halted (⟨Sum.inl s, l, a, r⟩ : Cfg (Q ⊕ Q') Γ) := by
      rcases h with e | e
      · exact Or.inl (by rw [hacc]; exact congrArg Sum.inl e)
      · exact Or.inr (by rw [hrej]; exact congrArg Sum.inl e)
    rw [TM.step, if_pos hg, TM.step, if_pos h]
  · have hg : ¬ N.halted (⟨Sum.inl s, l, a, r⟩ : Cfg (Q ⊕ Q') Γ) := by
      intro hh
      rcases hh with e | e
      · exact h (Or.inl (by rw [hacc] at e; exact Sum.inl.inj e))
      · exact h (Or.inr (by rw [hrej] at e; exact Sum.inl.inj e))
    rw [step_of_not_halted (M := N) hg, step_of_not_halted (M := M) h, hδ]
    exact move_embL_gen M N hblank _ _ _ _ _

variable (d i : ℕ)

theorem embL_halted (c : OCfg (QsD d i) Γ₅) :
    (satTagGuard d i).toTM.halted (OSeq.embL c).cfg ↔ (satTagOTM d i).toTM.halted c.cfg := by
  simp only [TM.halted, OSeq.embL, satTagGuard, Sum.inl.injEq]

theorem embL_ask (c : OCfg (QsD d i) Γ₅) :
    (OSeq.embL c).cfg.state = (satTagGuard d i).ask ↔ c.cfg.state = (satTagOTM d i).ask := by
  simp only [OSeq.embL, satTagGuard, Sum.inl.injEq]

theorem embL_answer (c : OCfg (QsD d i) Γ₅) (b : Bool) :
    (satTagGuard d i).answer (OSeq.embL c) b = OSeq.embL ((satTagOTM d i).answer c b) := by
  cases b <;> rfl

/-- 守卫机的 `δ` 在 `inl` 半边逐点继承（显式等式，便于改写）。 -/
theorem guard_delta (q : QsD d i) (g : Γ₅) :
    (satTagGuard d i).toTM.δ (Sum.inl q) g
      = (Sum.inl ((satTagOTM d i).toTM.δ q g).1,
          ((satTagOTM d i).toTM.δ q g).2.1, ((satTagOTM d i).toTM.δ q g).2.2) := rfl

/-- `embL` 与单步交换（`Cfg` 版）。 -/
theorem embL_stepT_explicit (s : QsD d i) (l : List Γ₅) (a : Γ₅) (r : List Γ₅) :
    (satTagGuard d i).toTM.step (⟨Sum.inl s, l, a, r⟩ : Cfg (QGuard d i) Γ₅)
      = ⟨Sum.inl ((satTagOTM d i).toTM.step ⟨s, l, a, r⟩).state,
          ((satTagOTM d i).toTM.step ⟨s, l, a, r⟩).left,
          ((satTagOTM d i).toTM.step ⟨s, l, a, r⟩).head,
          ((satTagOTM d i).toTM.step ⟨s, l, a, r⟩).right⟩ :=
  step_embL_gen (satTagOTM d i).toTM (satTagGuard d i).toTM rfl rfl rfl
    (guard_delta d i) s l a r

theorem embL_stepT (c : OCfg (QsD d i) Γ₅) :
    (satTagGuard d i).toTM.step (OSeq.embL c).cfg
      = (OSeq.embL ⟨(satTagOTM d i).toTM.step c.cfg, c.buf⟩).cfg := by
  obtain ⟨⟨s, l, a, r⟩, buf⟩ := c
  have embLc : (OSeq.embL (Q₂ := Unit) ⟨⟨s, l, a, r⟩, buf⟩ : OCfg (QGuard d i) Γ₅)
      = ⟨⟨Sum.inl s, l, a, r⟩, buf⟩ := rfl
  rw [embLc, embL_stepT_explicit d i s l a r]
  rfl

/-- `plain` 交换。 -/
theorem embL_plain (c : OCfg (QsD d i) Γ₅) :
    (satTagGuard d i).plain (OSeq.embL c) = OSeq.embL ((satTagOTM d i).plain c) := by
  obtain ⟨⟨s, l, a, r⟩, buf⟩ := c
  have embLc : (OSeq.embL (Q₂ := Unit) ⟨⟨s, l, a, r⟩, buf⟩ : OCfg (QGuard d i) Γ₅)
      = ⟨⟨Sum.inl s, l, a, r⟩, buf⟩ := rfl
  rw [OTM.plain, OTM.plain, embLc, embL_stepT_explicit d i s l a r]
  rfl

/-- `embL` 与单步交换。 -/
theorem embL_ostep (O : List Bool → Bool) (c : OCfg (QsD d i) Γ₅) :
    (satTagGuard d i).ostep O (OSeq.embL c) = OSeq.embL ((satTagOTM d i).ostep O c) := by
  rw [OTM.ostep, OTM.ostep]
  by_cases h : (satTagOTM d i).toTM.halted c.cfg
  · rw [if_pos h, if_pos ((embL_halted d i c).mpr h)]
  · rw [if_neg h, if_neg (fun hh => h ((embL_halted d i c).mp hh))]
    by_cases ha : c.cfg.state = (satTagOTM d i).ask
    · rw [if_pos ha, if_pos ((embL_ask d i c).mpr ha), embL_answer]
      rfl
    · rw [if_neg ha, if_neg (fun hh => ha ((embL_ask d i c).mp hh)), embL_plain]

/-- `embL` 与 `orun` 交换。 -/
theorem embL_orun (O : List Bool → Bool) :
    ∀ (t : ℕ) (c : OCfg (QsD d i) Γ₅),
      (satTagGuard d i).orun O t (OSeq.embL c) = OSeq.embL ((satTagOTM d i).orun O t c)
  | 0, _ => rfl
  | t + 1, c => by
    show (satTagGuard d i).orun O t ((satTagGuard d i).ostep O (OSeq.embL c)) = _
    rw [embL_ostep]
    exact embL_orun O t _

end GuardProof

namespace GuardProof

variable (d i : ℕ)

/-- 入口态不停机、也不是询问态。 -/
theorem not_halted_entry (l : List Γ₅) (a : Γ₅) (r : List Γ₅) :
    ¬ (satTagGuard d i).toTM.halted (⟨Sum.inr (), l, a, r⟩ : Cfg (QGuard d i) Γ₅) := by
  intro h
  rcases h with e | e <;> exact absurd e (by simp [satTagGuard])

theorem not_ask_entry (l : List Γ₅) (a : Γ₅) (r : List Γ₅) :
    (⟨Sum.inr (), l, a, r⟩ : Cfg (QGuard d i) Γ₅).state ≠ (satTagGuard d i).ask := by
  simp [satTagGuard]

/-- 空输入：一步落 `reject`（读头空白 ⇒ 走拒绝分支）。 -/
theorem ostep_nil :
    (satTagGuard d i).ostep tableOracle2 ((satTagGuard d i).oinit [])
      = ⟨⟨Sum.inl (satTagOTM d i).reject, [], (satTagGuard d i).blank, []⟩, []⟩ := by
  have hnh : ¬ (satTagGuard d i).toTM.halted ((satTagGuard d i).oinit []).cfg :=
    not_halted_entry d i [] _ []
  have hna : ((satTagGuard d i).oinit []).cfg.state ≠ (satTagGuard d i).ask :=
    not_ask_entry d i [] _ []
  rw [OTM.ostep, if_neg hnh, if_neg hna, OTM.plain,
    step_of_not_halted (M := (satTagGuard d i).toTM) hnh]
  rfl

/-- 空输入：`T` 步内停机、且状态不是 `accept`。 -/
theorem run_nil (T : ℕ) (hT : 1 ≤ T) :
    (satTagGuard d i).toTM.halted
        ((satTagGuard d i).orun tableOracle2 T ((satTagGuard d i).oinit [])).cfg ∧
      ((satTagGuard d i).orun tableOracle2 T ((satTagGuard d i).oinit [])).cfg.state
          ≠ (satTagGuard d i).accept := by
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  have hhalt : (satTagGuard d i).toTM.halted
      (⟨Sum.inl (satTagOTM d i).reject, [], (satTagGuard d i).blank, []⟩ :
        Cfg (QGuard d i) Γ₅) := Or.inr rfl
  have hne : (⟨Sum.inl (satTagOTM d i).reject, [], (satTagGuard d i).blank, []⟩ :
      Cfg (QGuard d i) Γ₅).state ≠ (satTagGuard d i).accept := by
    simp only [satTagGuard, Sum.inl.injEq]
    exact fun h => satTagOTM_accept_ne_reject d i (Sum.inl.inj h).symm
  have hstep : (satTagGuard d i).orun tableOracle2 (T' + 1) ((satTagGuard d i).oinit [])
      = ⟨⟨Sum.inl (satTagOTM d i).reject, [], (satTagGuard d i).blank, []⟩, []⟩ := by
    show (satTagGuard d i).orun tableOracle2 T'
      ((satTagGuard d i).ostep tableOracle2 ((satTagGuard d i).oinit [])) = _
    rw [ostep_nil, OTM.orun_of_halted (M := satTagGuard d i) tableOracle2 hhalt T']
  rw [hstep]
  exact ⟨hhalt, hne⟩

/-- 非空输入：一步跳进 `satTagOTM` 的起点（即 `embL`）。 -/
theorem ostep_cons (b : Bool) (bs : List Bool) :
    (satTagGuard d i).ostep tableOracle2 ((satTagGuard d i).oinit (b :: bs))
      = OSeq.embL ((satTagOTM d i).oinit (b :: bs)) := by
  have hnb : (satTagOTM d i).inp b ≠ (satTagOTM d i).blank := by
    have hb : (satTagOTM d i).blank = 0 := rfl
    have hinp : (satTagOTM d i).inp b = (if b then c1 else cX) := rfl
    rw [hb, hinp]
    cases b with
    | false => exact fun h => absurd h (by decide)
    | true => exact fun h => absurd h (by decide)
  have hnh : ¬ (satTagGuard d i).toTM.halted ((satTagGuard d i).oinit (b :: bs)).cfg := by
    intro h
    rcases h with e | e <;> exact absurd e (by simp [satTagGuard, OTM.oinit, TM.init])
  have hna : ((satTagGuard d i).oinit (b :: bs)).cfg.state ≠ (satTagGuard d i).ask := by
    simp [satTagGuard, OTM.oinit, TM.init]
  rw [OTM.ostep, if_neg hnh, if_neg hna, OTM.plain,
    step_of_not_halted (M := (satTagGuard d i).toTM) hnh]
  have hδ : (satTagGuard d i).toTM.δ ((satTagGuard d i).oinit (b :: bs)).cfg.state
        ((satTagGuard d i).oinit (b :: bs)).cfg.head
      = (Sum.inl (satTagOTM d i).start, ((satTagGuard d i).oinit (b :: bs)).cfg.head, Dir.stay) := by
    simp [satTagGuard, OTM.oinit, TM.init, hnb]
  rw [hδ, TM.move]
  rfl

/-- 非空输入：`T` 步 = `satTagOTM` 跑 `T - 1` 步的 `embL`。 -/
theorem run_cons (b : Bool) (bs : List Bool) (T : ℕ) (hT : 1 ≤ T) :
    (satTagGuard d i).orun tableOracle2 T ((satTagGuard d i).oinit (b :: bs))
      = OSeq.embL ((satTagOTM d i).orun tableOracle2 (T - 1)
          ((satTagOTM d i).oinit (b :: bs))) := by
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  show (satTagGuard d i).orun tableOracle2 T'
      ((satTagGuard d i).ostep tableOracle2 ((satTagGuard d i).oinit (b :: bs))) = _
  rw [ostep_cons]
  exact embL_orun d i tableOracle2 T' _

end GuardProof

/-- **真正的 `∀ x`**：守卫机在 `(ChainProof.chainBudgetPoly d i).eval |x| + 1` 步内停机并判定
`tagLangGuard`（空输入包含在内，落 `reject`）。 -/
theorem satTagGuard_decidesInTime (d i : ℕ) (hd1 : 1 ≤ d) :
    ODecidesInTime (satTagGuard d i) tableOracle2 (tagLangGuard d i)
      (fun n => (ChainProof.chainBudgetPoly d i).eval n + 1) := by
  intro x
  cases x with
  | nil =>
    obtain ⟨hhalt, hne⟩ := GuardProof.run_nil d i ((ChainProof.chainBudgetPoly d i).eval 0 + 1) (by omega)
    exact ⟨hhalt, ⟨fun h => absurd h hne, fun h => absurd rfl h.1⟩⟩
  | cons b bs =>
    have hT : 1 ≤ (ChainProof.chainBudgetPoly d i).eval (b :: bs).length + 1 := by omega
    obtain ⟨hhalt, hiff⟩ := ChainProof.satTagOTM_decidesInTime_poly d i hd1 (b :: bs) (by simp)
    have hsub : (ChainProof.chainBudgetPoly d i).eval (b :: bs).length + 1 - 1
        = (ChainProof.chainBudgetPoly d i).eval (b :: bs).length := by omega
    rw [GuardProof.run_cons d i b bs ((ChainProof.chainBudgetPoly d i).eval (b :: bs).length + 1) hT, hsub]
    refine ⟨(GuardProof.embL_halted d i _).mpr hhalt, ?_⟩
    simp only [satTagGuard, OSeq.embL, Sum.inl.injEq]
    exact ⟨fun h => ⟨by simp, hiff.mp h⟩, fun h => hiff.mpr h.2⟩

/-- **`OracleP` 形状、真全称**：存在多项式 `p`，守卫机在 `p.eval |x| + 1` 步内判定 `tagLangGuard`。 -/
theorem satTagGuard_oracleP (d i : ℕ) (hd1 : 1 ≤ d) :
    ∃ p : ℕ[X], ∀ x : List Bool,
      (satTagGuard d i).toTM.halted
        ((satTagGuard d i).orun tableOracle2 (p.eval x.length + 1)
          ((satTagGuard d i).oinit x)).cfg ∧
      (((satTagGuard d i).orun tableOracle2 (p.eval x.length + 1)
          ((satTagGuard d i).oinit x)).cfg.state = (satTagGuard d i).accept
        ↔ x ∈ tagLangGuard d i) :=
  ⟨ChainProof.chainBudgetPoly d i, fun x => satTagGuard_decidesInTime d i hd1 x⟩

#print axioms PvsNP.GuardProof.embL_orun
#print axioms PvsNP.satTagGuard_decidesInTime
#print axioms PvsNP.satTagGuard_oracleP

end PvsNP
