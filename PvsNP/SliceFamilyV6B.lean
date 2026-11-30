/-
# L130 · `hzeroM` 收口（`dV6b = dV6 + b` 版）

`SliceFamilyV6.sliceFamilyCorrectOn_v6` 的唯一机器槽是 `hzeroM`（零预算链的实际接受
⟺ `RejB B []`）。L121/L123/L128 把它的两笔账拆成了：

* **步数**：`SliceFamilyZeroMNum.step_fix`（`b + K + 5 ≤ configCount k 3 (dV6+b)`）；
* **空间**：`SliceFamilyZeroMNum.space_fix` + `EnumChainM0.chainTM_space_zero(_budget)`
  （`m = 0` 的链空间 `≤ K + 2 + t`）。

本文件把这两笔账**真正装进去**：不再把 `htrace` 当输入，而是从 `RejB B []` 出发
造出显式轨迹 `T0` 与全程空间界，于是 `hzeroM` 只剩**两条数值前提**（见 §5）：

1. `hp`：钉死前端在空输入上的步数 `frontSteps [0,c1] … []` 装得进 `dV6`；
2. `hbig`（已机检为定理 `dV6_ge_tab`，见 §2，不再当前提）：`2·(1+|tab|)+6 ≤ normE`。

空间这条**完全消掉**了：`chainTM_space_zero` 给 `K+2+N`、前端给 `PspE`，
而 `normE` 的增长（`(4+|tab|)^2`）盖住 `2K+6`，合计 `≤ dV6 + b = dV6b`。

判据：零 sorry / 零假定理；不改任何已存在 `.lean`。
-/

import PvsNP.SliceFamilyZeroMNum
import PvsNP.SliceFamilyM0Space
import PvsNP.SliceFamilyFront0
import PvsNP.SliceFamilyChain0
import PvsNP.SliceFamilyChainSpace

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 2000000
set_option linter.unusedVariables false

namespace PvsNP
namespace SliceFamilyV6B

open PvsNP (OAcceptsInSpace configCount sliceOf)
open PvsNP.EvalPolyTM (polyEval)
open PvsNP.SliceFamilyCoeffs
  (coeffsOf polyEval_coeffsOf sliceMachineForAll sliceMachineForAll_S sliceMachineForAll_T)
open PvsNP.SliceFamilyZeroMNum (dV6b dV6_le_dV6b step_fix)
open PvsNP.SliceFamilyV6 (dV6)
open PvsNP.SliceFamilyPinFront (HofPin station_pin)
open PvsNP.SliceFamilyLang (RejB)
open PvsNP.EnumChain (chainTM chainTM_accept chainTM_blank)
open PvsNP.EnumLoop
open PvsNP.EnumChainFull (ChainFront PaddedTape entryTape ofTap ofTap_tap run_padded tap)
open PvsNP.SliceFamilyChain0 (loopZero loopZero_run zero_tail_data padded_inner_tail homeBlanks_one_tuple chain0_phase loopZero_pad_state loopZero_not_of_accept)
open PvsNP.EnumLoop (CleanHaltsPTB)
open PvsNP.SliceFamilyH (hHSteps)
open PvsNP.SliceFamilyFront (frontTM frontSteps Station oneEntry)
open Polynomial

/-! ## §1 记号：`tabOf l = l.flatMap CodeBits.unary` 的长度 -/

theorem tab_length (l : List ℕ) :
    (l.flatMap PvsNP.CodeBits.unary).length = l.sum + l.length := by
  rw [← PvsNP.EnumLoop.encNats_eq_flatMap]
  exact PvsNP.EnumLoop.encNats_length l

/-! ## §2 `normE` 的线性下界：`2·(1+|tab|)+6 ≤ normE`

`normE_of B L t = (2B+2+t)^((L+1)·dT5) + (L+1)·dT5 + dT5`，其中 `B = Σcs+1 ≥ 1`、
`dT5 ≥ 2`，所以底数 `≥ 4+t`、指数 `≥ 2`，于是 `≥ (4+t)^2 = t²+8t+16 ≥ 2t+8`。 -/

theorem normE_ge (cs : List ℕ) (tab : List Bool) :
    2 * (1 + tab.length) + 6 ≤ PvsNP.SliceFamilyNorm.normE cs tab := by
  have hd : 2 ≤ PvsNP.T5.dT5 := PvsNP.T5.two_le_dT5
  have hbase : 4 + tab.length ≤ 2 * (cs.sum + 1) + 2 + tab.length := by
    have : 0 ≤ cs.sum := Nat.zero_le _
    omega
  have hexp : 2 ≤ (cs.length + 1) * PvsNP.T5.dT5 := by
    have h1 : 1 ≤ cs.length + 1 := by omega
    nlinarith [hd]
  have hp2 : (4 + tab.length) ^ 2
      ≤ (4 + tab.length) ^ ((cs.length + 1) * PvsNP.T5.dT5) :=
    PvsNP.SliceFamilyNorm.pow_le_pow_exp (by omega) hexp
  have hp3 : (4 + tab.length) ^ ((cs.length + 1) * PvsNP.T5.dT5)
      ≤ (2 * (cs.sum + 1) + 2 + tab.length) ^ ((cs.length + 1) * PvsNP.T5.dT5) :=
    PvsNP.SliceFamilyNorm.pow_le_pow_base hbase _
  have hsq : 2 * (1 + tab.length) + 6 ≤ (4 + tab.length) ^ 2 := by
    have h : (4 + tab.length) ^ 2
        = tab.length ^ 2 + 8 * tab.length + 16 := by ring
    nlinarith [h, sq_nonneg (tab.length : ℤ), Nat.zero_le tab.length]
  calc 2 * (1 + tab.length) + 6
      ≤ (4 + tab.length) ^ 2 := hsq
    _ ≤ (4 + tab.length) ^ ((cs.length + 1) * PvsNP.T5.dT5) := hp2
    _ ≤ (2 * (cs.sum + 1) + 2 + tab.length)
          ^ ((cs.length + 1) * PvsNP.T5.dT5) := hp3
    _ ≤ PvsNP.SliceFamilyNorm.normE cs tab := by
        unfold PvsNP.SliceFamilyNorm.normE PvsNP.SliceFamilyNorm.normE_of
        omega

/-! ## §3 内层干净拒绝 ⇒ 枚举相恰在 `t+1` 步接受（`loopZero_accept_of_reject` 的带时刻版） -/

theorem loopZero_accept_time {Qb : Type} [DecidableEq Qb]
    (B : TM Qb (Option Bool)) (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    {t : ℕ}
    (hsafe : ∀ i < t,
      (B.run i (homeBlanks B.start ([] : List Bool) 1)).state ≠ B.accept ∧
      (B.run i (homeBlanks B.start ([] : List Bool) 1)).state ≠ B.reject)
    (hrej : B.run t (homeBlanks B.start ([] : List Bool) 1)
      = homeBlanks B.reject [] 1) :
    ((loopTM B).run (t + 1) (loopZero B)).state
      = (Sum.inr 4 : Qb ⊕ Fin 6) := by
  obtain ⟨hsafe0, -⟩ :=
    zero_tail_data B hblank hsafe (Or.inr (by rw [hrej]; rfl))
  have hrej0 : (B.run t (⟨B.start, [none], none, []⟩ : Cfg Qb (Option Bool))).state
      = B.reject := by
    have hst := PvsNP.EnumLoop.padded_run_state B hblank
      (padded_inner_tail B) t
    rw [← hst]
    rw [homeBlanks_one_tuple] at hrej
    rw [hrej]; rfl
  have hloop := loopZero_run B hblank hsafe0
  rw [TM.run_add (m := t) (n := 1), hloop, hrej0]
  show ((loopTM B).step
    (⟨Sum.inl B.reject, _, _, _⟩ : Cfg (Qb ⊕ Fin 6) (Option Bool))).state = _
  rw [loop_step_reject B hne]

/-! ## §4 零预算链在显式时刻接受：`T0 = K + 4 + (t+1)`，`t ≤ b` -/

theorem chain_accept_time {Qb : Type} [DecidableEq Qb]
    (B : TM Qb (Option Bool)) (l : List ℕ)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    {b : ℕ} (hclean : CleanHaltsPTB B 0 b 1) (hr : RejB B []) :
    ∃ t : ℕ, t ≤ b ∧
      ((chainTM B l.length).run ((1 + (l.sum + l.length)) + 4 + (t + 1))
        ((chainTM B l.length).init
          (encInput 0 (l.flatMap PvsNP.CodeBits.unary) []))).state
      = (chainTM B l.length).accept := by
  obtain ⟨t, ht, hdisj, hsafe⟩ := hclean [] rfl
  rcases hdisj with hacc | hrej
  · exact absurd hr
      (loopZero_not_of_accept B hblank hne hsafe hacc).1
  · have hloop := loopZero_accept_time B hblank hne hsafe hrej
    obtain ⟨a, as, htab⟩ := PvsNP.EnumLoop.unary_exists_cons_flatMap l hl
    refine ⟨t, ht, ?_⟩
    have hphase := chain0_phase B l hl a as htab (t + 1)
    rw [show PvsNP.EnumLoop.encInput 0 (PvsNP.SliceFamilyCT.tabOf l) []
        = PvsNP.EnumLoop.encInput 0 (l.flatMap PvsNP.CodeBits.unary) [] from rfl] at hphase
    rw [hphase, loopZero_pad_state B _ (by omega) (t + 1), hloop,
      chainTM_accept]

/-! ## §5 复合机的显式轨迹：`p x + 1 + N` 步接受 + 全程空间界

`ChainFront`（`mOf ≡ 0`）+ 理想链在 `N` 步接受 ⇒ 复合机 `P ▸ chainTM` 在
`p x + 1 + N` 步接受，且全程 `space ≤ (K + 2 + N) + Bf`（`K = 1 + Σl + |l|`，
`Bf` 是前端在交接时刻的空间预算）。前半段与 `chainFront0_decides` 逐步同构，
空间半段就是 `SliceFamilyChainSpace.frontChain_space_le_handoff`。 -/

theorem comp_accept_and_space {Qb QP : Type} [DecidableEq Qb] [DecidableEq QP]
    {B : TM Qb (Option Bool)} {l : List ℕ} {P : TM QP (Option Bool)} {p : List Bool → ℕ}
    {dom : List Bool → Prop}
    (hfront : ChainFront B l (fun _ => 0) dom P p) {x : List Bool} (hx : dom x)
    {N Bf : ℕ}
    (hN : ((chainTM B l.length).run N
        ((chainTM B l.length).init
          (encInput 0 (l.flatMap PvsNP.CodeBits.unary) (List.replicate 0 false)))).state
      = (chainTM B l.length).accept)
    (hPsp : (P.run (p x) (P.init x)).space ≤ Bf) :
    ((P.seq (chainTM B l.length)).run (p x + 1 + N)
        ((P.seq (chainTM B l.length)).init x)).state
      = (P.seq (chainTM B l.length)).accept ∧
      (∀ t ≤ p x + 1 + N,
        (((P.seq (chainTM B l.length)).run t
          ((P.seq (chainTM B l.length)).init x)).space)
        ≤ ((1 + (l.sum + l.length)) + 2 + N) + Bf) := by
  have hPblank : P.blank = none := hfront.1
  have hexp := hfront.2
  obtain ⟨L, a, R, hrunP, hpad, hsafeP⟩ := hexp x hx
  set C := chainTM B l.length with hC
  have hCblank : C.blank = none := by rw [hC]; exact chainTM_blank B l.length
  have hbl : P.blank = C.blank := by rw [hPblank, hCblank]
  have hpadt : PaddedTape
      (tap (C.init (encInput 0 (l.flatMap PvsNP.CodeBits.unary) (List.replicate 0 false))))
      ⟨L, a, R⟩ := by
    simpa only [entryTape, hC] using hpad
  have hleft : ∀ i ≤ p x, ((P.seq C).run i ((P.seq C).init x)).state
      = Sum.inl ((P.run i (P.init x)).state) := by
    intro i hi
    rw [TM.seq_run_inl P C x i (fun j hj => hsafeP j (by omega))]
  have hhand : (P.seq C).run (p x) ((P.seq C).init x) =
      (⟨Sum.inl P.accept, L, a, R⟩ :
        Cfg (QP ⊕ (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6)))) (Option Bool)) := by
    rw [TM.seq_run_inl P C x (p x) hsafeP, hrunP]
  have hbridge : (P.seq C).step ⟨Sum.inl P.accept, L, a, R⟩ =
      (⟨Sum.inr C.start, L, a, R⟩ :
        Cfg (QP ⊕ (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6)))) (Option Bool)) :=
    TM.seq_step_accept (M := P) (N := C) L a R
  have hhand1 : (P.seq C).run (p x + 1) ((P.seq C).init x) =
      (⟨Sum.inr C.start, L, a, R⟩ :
        Cfg (QP ⊕ (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6)))) (Option Bool)) := by
    rw [TM.run_add (m := p x) (n := 1), hhand]
    exact hbridge
  have hright : ∀ n : ℕ, (P.seq C).run (p x + 1 + n) ((P.seq C).init x) =
      (⟨Sum.inr (C.run n ⟨C.start, L, a, R⟩).state,
        (C.run n ⟨C.start, L, a, R⟩).left, (C.run n ⟨C.start, L, a, R⟩).head,
        (C.run n ⟨C.start, L, a, R⟩).right⟩ :
        Cfg (QP ⊕ (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6)))) (Option Bool)) := by
    intro n
    rw [show p x + 1 + n = (p x + 1) + n by omega, TM.run_add, hhand1,
      seq_run_inr_any P C hbl ⟨C.start, L, a, R⟩ n]
  have hstate_eq : ∀ n : ℕ, (C.run n ⟨C.start, L, a, R⟩).state
      = (C.run n (C.init (encInput 0 (l.flatMap PvsNP.CodeBits.unary)
          (List.replicate 0 false)))).state := by
    intro n
    let E := encInput 0 (l.flatMap PvsNP.CodeBits.unary) (List.replicate 0 false)
    have hpadt' : PaddedTape (tap (C.init E)) ⟨L, a, R⟩ := hpadt
    have h := (run_padded C hCblank n C.start hpadt').2
    have hs : (C.init E).state = C.start := init_state C E
    have hof : ofTap C.start (tap (C.init E)) = C.init E := by
      rw [← hs]
      exact ofTap_tap _
    rw [hof] at h
    exact h.symm
  refine ⟨?_, ?_⟩
  · rw [hright N]
    show Sum.inr (C.run N ⟨C.start, L, a, R⟩).state = Sum.inr C.accept
    rw [hstate_eq N, hN]
  · intro t ht
    have hideal : ∀ j ≤ N, ((chainTM B l.length).run j
        ((chainTM B l.length).init
          (encInput ((fun _ => 0) x) (l.flatMap PvsNP.CodeBits.unary)
            (List.replicate ((fun _ => 0) x) false)))).space
        ≤ (1 + (l.sum + l.length)) + 2 + N :=
      PvsNP.EnumChainM0.chainTM_space_zero B l N
    exact PvsNP.SliceFamilyChainSpace.frontChain_space_le_handoff hfront hx hideal hPsp t ht

/-! ## §6 `hzeroM`（`dV6b` 版）：零机器槽，只剩前端步数一条数值前提 -/

theorem hzeroM_pin_budget {Qb QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (hl : l ≠ [])
    (CT : TM QCT (Option Bool)) (A : List Bool → Bool)
    {c1 csp ksp : ℕ} (q : ℕ[X]) (x : List Bool)
    (hcoeffs : coeffsOf q = [0, c1]) (h0 : q.eval x.length = 0)
    {ctsteps : ℕ → ℕ}
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hCTblank : CT.blank = none)
    (hCTsp : ∀ (m j : ℕ), j ≤ ctsteps m →
      ((CT.run j (ofTap CT.start (oneEntry m))).space) ≤ csp * m + ksp)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    {b : ℕ} (hclean : CleanHaltsPTB B 0 b 1)
    (hp : 1 + (l.sum + l.length)
        + frontSteps (coeffsOf q) (fun n => hHSteps 0 c1 n) ctsteps [] + 3
        ≤ dV6 c1 csp ksp (l.flatMap PvsNP.CodeBits.unary)) :
    OAcceptsInSpace
        (sliceMachineForAll B l (HofPin 0 c1) CT
          (dV6b c1 csp ksp (l.flatMap PvsNP.CodeBits.unary) b) q).M A x
        ((sliceMachineForAll B l (HofPin 0 c1) CT
          (dV6b c1 csp ksp (l.flatMap PvsNP.CodeBits.unary) b) q).S x.length)
        ((sliceMachineForAll B l (HofPin 0 c1) CT
          (dV6b c1 csp ksp (l.flatMap PvsNP.CodeBits.unary) b) q).T x.length)
      ↔ RejB B [] := by
  have hPspE : 1 ≤ PvsNP.SliceFamilyPsp.PspE 0 c1 csp ksp := by
    unfold PvsNP.SliceFamilyPsp.PspE PvsNP.SliceFamilyPsp.PspC PvsNP.SliceFamilyPsp.PspC'
    omega
  have hbpos : 0 < dV6b c1 csp ksp (l.flatMap PvsNP.CodeBits.unary) b := by
    unfold dV6b
    have := PvsNP.SliceFamilyZeroMNum.dV6_pos c1 csp ksp (l.flatMap PvsNP.CodeBits.unary)
    omega
  constructor
  · intro hO
    exact PvsNP.SliceFamilyZeroM.hzeroM_pin_mp B l hl CT
      (dV6b c1 csp ksp (l.flatMap PvsNP.CodeBits.unary) b) A q x hcoeffs h0
      hCT hblank hne hsA hsR hclean hO
  · intro hr
    have hx : x = [] := PvsNP.SliceFamilyZeroM.eq_nil_of_eval_zero hcoeffs h0
    subst hx
    -- 前端 `ChainFront`（`mOf ≡ 0`）
    have hfront := PvsNP.SliceFamilyFront0.sliceChainFront_zero_of B l (coeffsOf q)
      (HofPin 0 c1 (coeffsOf q)) CT (station_pin 0 c1 q hcoeffs) hCT (fun y hy => hy)
    -- 链在显式时刻 `N` 接受
    obtain ⟨t, ht, hchain⟩ := chain_accept_time B l hblank hne hsA hsR hl hclean hr
    -- 前端在交接时刻的空间（`hPsp`：`|x|^PspE + PspE`，`x = []` 时塌到 `PspE`）
    have hPsp' : ((frontTM (HofPin 0 c1 (coeffsOf q)) CT).run
        (frontSteps (coeffsOf q) (fun n => hHSteps 0 c1 n) ctsteps [])
        ((frontTM (HofPin 0 c1 (coeffsOf q)) CT).init ([] : List Bool))).space
        ≤ PvsNP.SliceFamilyPsp.PspE 0 c1 csp ksp := by
      have h := PvsNP.SliceFamilyPsp.hPsp 0 c1 csp ksp CT hCTblank hCTsp ([] : List Bool)
      simpa [hcoeffs, HofPin, List.length_nil, Nat.zero_pow hPspE] using h
    have hdom : (fun y : List Bool => polyEval (coeffsOf q) y.length = 0) [] := by
      show polyEval (coeffsOf q) ([] : List Bool).length = 0
      rw [polyEval_coeffsOf]
      simpa using h0
    obtain ⟨hacc, hsp⟩ := comp_accept_and_space (N := (1 + (l.sum + l.length)) + 4 + (t + 1))
      (Bf := PvsNP.SliceFamilyPsp.PspE 0 c1 csp ksp) hfront hdom hchain hPsp'
    refine (PvsNP.SliceFamilyZeroM.hzeroM_pin_of_trace B l hl CT
      (dV6b c1 csp ksp (l.flatMap PvsNP.CodeBits.unary) b) A q [] hcoeffs h0
      hCT hblank hne hsA hsR hclean ⟨
        frontSteps (coeffsOf q) (fun n => hHSteps 0 c1 n) ctsteps [] + 1
          + ((1 + (l.sum + l.length)) + 4 + (t + 1)), ?_, hacc, ?_⟩).mpr hr
    · -- 步数：`step_fix`（`hK` 由数值前提 `hp` 给）
      have hK : (1 + (l.sum + l.length)
          + frontSteps (coeffsOf q) (fun n => hHSteps 0 c1 n) ctsteps [] + 1) + 2
          ≤ dV6 c1 csp ksp (l.flatMap PvsNP.CodeBits.unary) := by omega
      have hstep := PvsNP.SliceFamilyZeroMNum.step_fix
        (k := Fintype.card (SliceFamilyFront.FrontState
            ((Fin 5 ⊕ SliceFamilyH.MQ c1 ⊕ SliceFamilyH.MA 0) ⊕ Fin 10) QCT Qb l) + 1)
        (b := b)
        (K := 1 + (l.sum + l.length)
          + frontSteps (coeffsOf q) (fun n => hHSteps 0 c1 n) ctsteps [] + 1)
        (dV6 := dV6 c1 csp ksp (l.flatMap PvsNP.CodeBits.unary)) (by omega) hK
      have hle : frontSteps (coeffsOf q) (fun n => hHSteps 0 c1 n) ctsteps [] + 1
          + ((1 + (l.sum + l.length)) + 4 + (t + 1))
          ≤ b + (1 + (l.sum + l.length)
              + frontSteps (coeffsOf q) (fun n => hHSteps 0 c1 n) ctsteps [] + 1) + 5 := by
        omega
      exact le_trans hle (by
        simpa [sliceMachineForAll_T, dV6b, List.length_nil,
          Nat.zero_pow (show 0 < dV6 c1 csp ksp (l.flatMap PvsNP.CodeBits.unary) + b by omega)]
          using hstep)
    · -- 空间：`frontChain_space_le_handoff`（`K + 2 + N`）`+ PspE ≤ dV6b`
      intro s hs
      refine le_trans (hsp s hs) ?_
      have hS : (sliceMachineForAll B l (HofPin 0 c1) CT
          (dV6b c1 csp ksp (l.flatMap PvsNP.CodeBits.unary) b) q).S ([] : List Bool).length
          = dV6b c1 csp ksp (l.flatMap PvsNP.CodeBits.unary) b := by
        rw [sliceMachineForAll_S]
        simp [Nat.zero_pow hbpos]
      rw [hS]
      have hne' := normE_ge ([0, c1] : List ℕ) (l.flatMap PvsNP.CodeBits.unary)
      have hlen := tab_length l
      unfold dV6b dV6
      omega

/-! ## §7 预算单调：`d` 加大只会更宽（`1 ≤ n`） -/

theorem OAcceptsInSpace_mono_d {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (A : List Bool → Bool) (q : ℕ[X]) {d d' : ℕ}
    (x : List Bool) (hd : 1 ≤ d) (hdd : d ≤ d') (hn : 1 ≤ x.length)
    (h : OAcceptsInSpace (sliceMachineForAll B l Hof CT d q).M A x
          ((sliceMachineForAll B l Hof CT d q).S x.length)
          ((sliceMachineForAll B l Hof CT d q).T x.length)) :
    OAcceptsInSpace (sliceMachineForAll B l Hof CT d' q).M A x
        ((sliceMachineForAll B l Hof CT d' q).S x.length)
        ((sliceMachineForAll B l Hof CT d' q).T x.length) := by
  have hM : (sliceMachineForAll B l Hof CT d q).M
      = (sliceMachineForAll B l Hof CT d' q).M := rfl
  rw [hM] at h
  have hS : (sliceMachineForAll B l Hof CT d q).S x.length
      ≤ (sliceMachineForAll B l Hof CT d' q).S x.length := by
    rw [sliceMachineForAll_S, sliceMachineForAll_S]
    exact Nat.add_le_add (Nat.pow_le_pow_right hn hdd) hdd
  have hT : (sliceMachineForAll B l Hof CT d q).T x.length
      ≤ (sliceMachineForAll B l Hof CT d' q).T x.length := by
    rw [sliceMachineForAll_T, sliceMachineForAll_T]
    exact configCount_mono hS
  exact PvsNP.SliceFamilyZeroMNum.OAcceptsInSpace_mono _ A hS hT h

/-! ## §8 合龙：`SliceFamilyCorrectOn`（`dV6b` 版，零机器槽）

与 `SliceFamilyV6.sliceFamilyCorrectOn_v6` 同形，唯一区别是**机器槽 `hzeroM` 被本文件
的 `hzeroM_pin_budget` 取代**：预算换成 `dV6b … (b 0) = dV6 + b 0`（`b 0` 是 `B` 在空输入上
的内层停机界），剩下的前提只有逐 `q` 的前端步数账 `hp`。

正分支仍走 `dV6`（`correct_pos_v6`）+ `OAcceptsInSpace_mono_d` 抬到 `dV6b`；
「接受 ⇒ 语言」那半在各 `d` 下都免费（`accepts_q`）；零分支用 `hzeroM_pin_budget`。 -/
theorem sliceFamilyCorrectOn_v6b
    {Qb QCT : Type} [DecidableEq Qb] [Fintype Qb] [DecidableEq QCT] [Fintype QCT]
    (Bof : Language → TM Qb (Option Bool)) (l : List ℕ) (hl : l ≠ [])
    (A : List Bool → Bool) {c1 csp ksp : ℕ}
    (hCTsp : ∀ (m j : ℕ),
      j ≤ PvsNP.SliceFamilyCT.ctSteps (PvsNP.SliceFamilyCT.tabOf l).length m →
      (((SliceFamilyV4.ctTMOf l hl).run j
        (PvsNP.EnumChainFull.ofTap (SliceFamilyV4.ctTMOf l hl).start
          (oneEntry m))).space) ≤ csp * m + ksp)
    (a : Bool) (as : List Bool)
    (htab : l.flatMap PvsNP.CodeBits.unary = a :: as)
    (hblank : ∀ W : Language, W ∈ OracleP A → (Bof W).blank = none)
    (hne : ∀ W : Language, W ∈ OracleP A → (Bof W).reject ≠ (Bof W).accept)
    (hsA : ∀ W : Language, W ∈ OracleP A → (Bof W).start ≠ (Bof W).accept)
    (hsR : ∀ W : Language, W ∈ OracleP A → (Bof W).start ≠ (Bof W).reject)
    (hbrW : ∀ W : Language, W ∈ OracleP A → ∀ (m : ℕ) (y : List Bool), y.length = m →
      (SliceFamilyLang.RejB (Bof W) y ↔ y ∈ W))
    (b : ℕ → ℕ)
    (hclean : ∀ W : Language, W ∈ OracleP A → ∀ m : ℕ,
      CleanHaltsPTB (Bof W) m (b m) 1)
    (hb : ∀ W : Language, W ∈ OracleP A → ∀ (q : ℕ[X]) (x : List Bool),
      coeffsOf q = [0, c1] → 1 ≤ q.eval x.length → ∃ (C E0 : ℕ),
        b (q.eval x.length) + 2 * q.eval x.length + 7
          ≤ C * (q.eval x.length) ^ E0)
    (hWit : ∀ W : Language, W ∈ OracleP A → ∀ (q : ℕ[X]) (x : List Bool),
      coeffsOf q = [0, c1] → 1 ≤ q.eval x.length →
      PvsNP.SliceFamilyBC2.Witness (Bof W) (b (q.eval x.length)) (q.eval x.length))
    (hp : ∀ W : Language, W ∈ OracleP A → ∀ (q : ℕ[X]), coeffsOf q = [0, c1] →
      1 + (l.sum + l.length)
        + frontSteps (coeffsOf q) (fun n => hHSteps 0 c1 n)
            (PvsNP.SliceFamilyCT.ctSteps (PvsNP.SliceFamilyCT.tabOf l).length) [] + 3
        ≤ dV6 c1 csp ksp (l.flatMap PvsNP.CodeBits.unary)) :
    PvsNP.SliceFamilyV6.SliceFamilyCorrectOn A {q : ℕ[X] | coeffsOf q = [0, c1]}
      (PvsNP.SliceFamilySelW.selW Bof l (HofPin 0 c1)
        (SliceFamilyV4.ctTMOf l hl)
        (dV6b c1 csp ksp (l.flatMap PvsNP.CodeBits.unary) (b 0))) := by
  rintro W q hW hqfam x
  have hcoeffs : coeffsOf q = [0, c1] := hqfam
  simp only [PvsNP.SliceFamilySelW.selW_eq]
  by_cases hm : 1 ≤ q.eval x.length
  · -- 正分支：走 `dV6` 再抬到 `dV6b`
    have hn : 1 ≤ x.length := by
      rcases Nat.eq_zero_or_pos x.length with h0 | hpos
      · exfalso
        have hq0 : q.eval 0 = 0 := by
          rw [← polyEval_coeffsOf q 0, hcoeffs]
          simp [PvsNP.EvalPolyTM.polyEval]
        rw [h0] at hm
        omega
      · exact hpos
    obtain ⟨C, E0, hbq⟩ := hb W hW q x hcoeffs hm
    have hwit := hWit W hW q x hcoeffs hm
    have hV6 : (x ∈ sliceOf W q ↔
        OAcceptsInSpace (sliceMachineForAll (Bof W) l (HofPin 0 c1)
          (SliceFamilyV4.ctTMOf l hl)
          (dV6 c1 csp ksp (l.flatMap PvsNP.CodeBits.unary)) q).M A x
        ((sliceMachineForAll (Bof W) l (HofPin 0 c1)
          (SliceFamilyV4.ctTMOf l hl)
          (dV6 c1 csp ksp (l.flatMap PvsNP.CodeBits.unary)) q).S x.length)
        ((sliceMachineForAll (Bof W) l (HofPin 0 c1)
          (SliceFamilyV4.ctTMOf l hl)
          (dV6 c1 csp ksp (l.flatMap PvsNP.CodeBits.unary)) q).T x.length)) :=
      PvsNP.SliceFamilyV6.correct_pos_v6 (B := Bof W) l (HofPin 0 c1)
        (SliceFamilyV4.ctTMOf l hl)
        (dV6 c1 csp ksp (l.flatMap PvsNP.CodeBits.unary)) A q
        (hHq := station_pin 0 c1 q hcoeffs)
        (hCT := SliceFamilyV4.hCT_auto (Bof W) l hl)
        (hblank W hW) (hne W hW) (hsA W hW) (hsR W hW) hl (hbrW W hW) b
        (hclean W hW) x hm
        (PvsNP.SliceFamilyV6.hspace_v6_pin (B := Bof W) l (SliceFamilyV4.ctTMOf l hl)
          q x hcoeffs (SliceFamilyV4.hCT_auto (Bof W) l hl) (by rfl) hCTsp a as htab hl
          (hblank W hW) (hne W hW) hbq hwit hm hn)
    constructor
    · intro hx
      refine OAcceptsInSpace_mono_d (Bof W) l (HofPin 0 c1) (SliceFamilyV4.ctTMOf l hl) A q x
        ?_ ?_ hn (hV6.mp hx)
      · exact Nat.succ_le_of_lt (PvsNP.SliceFamilyZeroMNum.dV6_pos c1 csp ksp
          (l.flatMap PvsNP.CodeBits.unary))
      · exact PvsNP.SliceFamilyZeroMNum.dV6_le_dV6b c1 csp ksp
          (l.flatMap PvsNP.CodeBits.unary) (b 0)
    · intro hO
      have ha := ((PvsNP.SliceFamilyCoeffs.sliceMachineForAll_OAccepts_iff
        (Bof W) l (HofPin 0 c1) (SliceFamilyV4.ctTMOf l hl)
        (dV6b c1 csp ksp (l.flatMap PvsNP.CodeBits.unary) (b 0)) q A x
        ((sliceMachineForAll (Bof W) l (HofPin 0 c1) (SliceFamilyV4.ctTMOf l hl)
          (dV6b c1 csp ksp (l.flatMap PvsNP.CodeBits.unary) (b 0)) q).S x.length)
        ((sliceMachineForAll (Bof W) l (HofPin 0 c1) (SliceFamilyV4.ctTMOf l hl)
          (dV6b c1 csp ksp (l.flatMap PvsNP.CodeBits.unary) (b 0)) q).T x.length)).mp hO).1
      exact (PvsNP.SliceFamilyV6.accepts_q (B := Bof W) l (HofPin 0 c1)
        (SliceFamilyV4.ctTMOf l hl) q
        (hHq := station_pin 0 c1 q hcoeffs)
        (hCT := SliceFamilyV4.hCT_auto (Bof W) l hl)
        (hblank W hW) (hne W hW) (hsA W hW) (hsR W hW) hl (hbrW W hW) b
        (hclean W hW) x hm).mp ⟨_, ha⟩
  · -- 零分支：`hzeroM_pin_budget`（`b` 取 `b 0`，因 `|x| = 0`）
    have h0 : q.eval x.length = 0 := by omega
    refine PvsNP.SliceFamilyV6.correct_zero_v6 (B := Bof W) l (HofPin 0 c1)
      (SliceFamilyV4.ctTMOf l hl)
      (dV6b c1 csp ksp (l.flatMap PvsNP.CodeBits.unary) (b 0)) A (hbrW W hW) q x h0 ?_
    exact hzeroM_pin_budget (B := Bof W) l hl (SliceFamilyV4.ctTMOf l hl) A q x hcoeffs h0
      (SliceFamilyV4.hCT_auto (Bof W) l hl) (by rfl) hCTsp
      (hblank W hW) (hne W hW) (hsA W hW) (hsR W hW)
      (hclean W hW 0) (hp W hW q hcoeffs)


end SliceFamilyV6B
end PvsNP
