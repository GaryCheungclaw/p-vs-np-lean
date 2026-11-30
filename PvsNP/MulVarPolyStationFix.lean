import PvsNP.MulVarPolySeam

/-!
# L199 · 落地 L195 的两条修法：前段 `hhalt` 与后段 `accept := 4+b`

L195（`MulVarPolySeam`）把 `mulPolyPolyErase` 的两段义务检查完，留下两条明确的 Prop：

* `HornerPolyNoHaltPending c cs' b`（前段：`hornerPolyTM (c::cs') b` 在 `runLenR` 步内不停机）；
* `EraseStationFixPending b`（后段：`mvErase` 在 `mvEraseSteps` 步内状态 ≠ `4+b`）。

本文件把这两条都证掉，并把后段机器换成「受理号 = 出口态」的 `mvEraseFin b`
（`δ` 一字不改，只把 `accept := 4+b`），从而交出**真的** `Station` 实例。

判据：零 sorry / 零 admit；公理 ⊆ `[propext, Classical.choice, Quot.sound]`；
不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace MulVarPolyStationFix

open PvsNP.TM
open PvsNP.BlockSim
open PvsNP.HeadTM3
open PvsNP.MulVarErase
open PvsNP.MulVarBlockFin
open PvsNP.MulVarHornerPoly
open PvsNP.MulVarHornerTM
open PvsNP.MulVarRound
open PvsNP.EnumChainFull (Triple tap ofTap PaddedTape paddedTape_refl)
open PvsNP.SliceFamilyFront (Station)

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## 1. 前段：一轮内的「状态仍是 `running r _`」 -/

/-- **一轮内任意步的状态形**：在第 `r ≥ 1` 轮里跑不到 `roundLen` 步时，状态都还是
`HSt.running r inner`。三段（乘法相 / 桥 / 复制相）各自靠 `poly_run_mul`、
`poly_hstep_bridge_list`、`poly_run_dup` 给出。 -/
theorem poly_round_state (cs : List ℕ) (b K' r a : ℕ) (L : List ΓH)
    (hge : ∀ i, i < PvsNP.MulVarHorner.dupTSteps (a * b + pc cs r) b →
      9 ≤ ((PvsNP.MulVarHorner.dupT b).run i
        (cfH 9 (hz :: (List.replicate (a + b + 1) hz ++ L))
          (List.replicate (a * b + pc cs r) hw ++ [hz]))).state) :
    ∀ k, k < mulRoundSteps a b (pc cs r) + 1
        + PvsNP.MulVarHorner.dupTSteps (a * b + pc cs r) b + 1 →
      ∃ inner, ((hornerPolyTM cs b).run k
        (cfS (HSt.running r mulEntry) L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).state
        = HSt.running r inner := by
  have hstep : (hornerPolyTM cs b).run (mulRoundSteps a b (pc cs r) + 1)
      (cfS (HSt.running r mulEntry) L
        (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))
      = cfS (HSt.running r (Sum.inr 9))
          (hz :: (List.replicate (a + b + 1) hz ++ L))
          (List.replicate (a * b + pc cs r) hw ++ [hz]) := by
    rw [TM.run_succ (M := hornerPolyTM cs b) (mulRoundSteps a b (pc cs r)),
      poly_run_mul cs b K' r a L (mulRoundSteps a b (pc cs r)) le_rfl,
      PvsNP.MulVarRoundHalt.mulRound_run_uncond a b (pc cs r) L,
      cfS_state', cfS_left, cfS_head', cfS_right', ← cfS_hdTl,
      poly_hstep_bridge_list cs b K' r]
  intro k hk
  by_cases h1 : k ≤ mulRoundSteps a b (pc cs r)
  · exact ⟨Sum.inl _, by rw [poly_run_mul cs b K' r a L k h1]⟩
  by_cases h2 : k ≤ mulRoundSteps a b (pc cs r) + 1
  · have hk1 : k = mulRoundSteps a b (pc cs r) + 1 := by omega
    refine ⟨Sum.inr 9, ?_⟩
    rw [hk1, hstep, cfS_state']
  · obtain ⟨j, rfl⟩ :
        ∃ j, k = (mulRoundSteps a b (pc cs r) + 1) + j :=
      ⟨k - (mulRoundSteps a b (pc cs r) + 1), by omega⟩
    have hj : j ≤ PvsNP.MulVarHorner.dupTSteps (a * b + pc cs r) b := by omega
    rw [TM.run_add, hstep,
      poly_run_dup cs b K' r 9 (a * b + pc cs r)
        (hz :: (List.replicate (a + b + 1) hz ++ L))
        (List.replicate (a * b + pc cs r) hw ++ [hz]) j hj
        (fun i hi => hge i (by omega))]
    exact ⟨Sum.inr _, rfl⟩

/-! ## 2. 前段：整段 `runLenR` 内的状态形（`r ≥ 1`） -/

/-- **`runLenR` 内任意步的状态**：`k < runLenR cs b (r'+1) a` 时状态都是
`HSt.running rr inner` 且 `rr ≠ 0`（`accept = running 0 _` 因此撞不上）。
按剩余轮数 `r'` 归纳：前一轮跑完把 `r` 从 `r'+2` 降到 `r'+1`（≥ 1），
交给归纳假设。 -/
theorem hornerPoly_runR_state (cs : List ℕ) (b : ℕ) :
    ∀ (r' : ℕ) (a : ℕ) (L : List ΓH) (k : ℕ), k < runLenR cs b (r' + 1) a →
      ∃ rr inner, ((hornerPolyTM cs b).run k
        (cfS (HSt.running (r' + 1) mulEntry) L
          (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))).state
        = HSt.running rr inner ∧ rr ≠ 0 := by
  intro r'
  induction r' with
  | zero =>
    intro a L k hk
    have hge := (PvsNP.MulVarHornerTMOk.COk_all b (pc cs 1) 1 a L).1
    obtain ⟨inner, hst⟩ := poly_round_state cs b 0 1 a L hge k (by
      have h1 : runLenR cs b (0 + 1) a
          = (mulRoundSteps a b (pc cs 1) + 1
              + PvsNP.MulVarHorner.dupTSteps (a * b + pc cs 1) b + 1)
            + runLenR cs b 0 (a * b + pc cs 1) := rfl
      rw [h1] at hk
      have h2 : runLenR cs b 0 (a * b + pc cs 1) = 0 := rfl
      rw [h2] at hk
      omega)
    exact ⟨1, inner, hst, by omega⟩
  | succ r' ih =>
    intro a L k hk
    have hge := (PvsNP.MulVarHornerTMOk.COk_all b (pc cs (r' + 2)) 1 a L).1
    have hk' : k < (mulRoundSteps a b (pc cs (r' + 2)) + 1
        + PvsNP.MulVarHorner.dupTSteps (a * b + pc cs (r' + 2)) b + 1)
        + runLenR cs b (r' + 1) (a * b + pc cs (r' + 2)) := hk
    by_cases hlt : k < mulRoundSteps a b (pc cs (r' + 2)) + 1
        + PvsNP.MulVarHorner.dupTSteps (a * b + pc cs (r' + 2)) b + 1
    · obtain ⟨inner, hst⟩ := poly_round_state cs b 0 (r' + 2) a L hge k hlt
      exact ⟨r' + 2, inner, hst, by omega⟩
    · obtain ⟨j, rfl⟩ : ∃ j,
          k = (mulRoundSteps a b (pc cs (r' + 2)) + 1
            + PvsNP.MulVarHorner.dupTSteps (a * b + pc cs (r' + 2)) b + 1) + j :=
        ⟨k - (mulRoundSteps a b (pc cs (r' + 2)) + 1
            + PvsNP.MulVarHorner.dupTSteps (a * b + pc cs (r' + 2)) b + 1), by omega⟩
      have hj : j < runLenR cs b (r' + 1) (a * b + pc cs (r' + 2)) := by omega
      have hround : (hornerPolyTM cs b).run
          (mulRoundSteps a b (pc cs (r' + 2)) + 1
            + PvsNP.MulVarHorner.dupTSteps (a * b + pc cs (r' + 2)) b + 1)
          (cfS (HSt.running (r' + 2) mulEntry) L
            (List.replicate a hw ++ (hx :: (List.replicate b hw ++ [hz]))))
          = cfS (HSt.running (r' + 1) mulEntry)
              (List.replicate (a + b + 2) hz ++ L)
              (List.replicate (a * b + pc cs (r' + 2)) hw
                ++ (hx :: (List.replicate b hw ++ [hz]))) := by
        rw [poly_round_run cs b 0 (r' + 2) a (by omega) L hge, if_neg (by omega)]
        rw [left_shift a b L]
        rfl
      rw [TM.run_add, hround]
      exact ih (a * b + pc cs (r' + 2)) (List.replicate (a + b + 2) hz ++ L) j hj

/-- **前段的 `hhalt`（L195 留的 `HornerPolyNoHaltPending`，已兑现）**：
`hornerPolyTM (c::cs') b` 在 `runLenR` 步内不停机（状态 `r ≥ 1` ⇒ 撞不上
`accept = running 0 _`；也不可能是 `HSt.bad`）。 -/
theorem hornerPoly_noHalt (c : ℕ) (cs' : List ℕ) (b : ℕ) :
    PvsNP.MulVarPolySeam.HornerPolyNoHaltPending c cs' b := by
  intro a L k hk
  obtain ⟨rr, inner, hst, hr⟩ :=
    hornerPoly_runR_state (c :: cs') b cs'.length a L k (by simpa [List.length_cons] using hk)
  rintro (h | h)
  · have h2 : HSt.running rr inner = HSt.running 0 (Sum.inr 0) := hst.symm.trans h
    exact hr (HSt.running.inj h2).1
  · have h2 : HSt.running rr inner = HSt.bad := hst.symm.trans h
    cases h2

/-! ## 3. 后段：换受理号的机器 `mvEraseFin` -/

/-- **`mvEraseFin b`**：`mvErase b` 的 `δ` 一字不改，只把 `accept` 挪到 L183 已证的
出口态 `4+b`（`reject` 保持 `6+b`）。 -/
def mvEraseFin (b : ℕ) : TM ℕ ΓH := { mvErase b with accept := 4 + b }

@[simp] theorem mvEraseFin_start (b : ℕ) : (mvEraseFin b).start = 0 := rfl
@[simp] theorem mvEraseFin_accept (b : ℕ) : (mvEraseFin b).accept = 4 + b := rfl
@[simp] theorem mvEraseFin_reject (b : ℕ) : (mvEraseFin b).reject = 6 + b := rfl
@[simp] theorem mvEraseFin_blank (b : ℕ) : (mvEraseFin b).blank = hz := rfl
@[simp] theorem mvEraseFin_δ (b q : ℕ) (g : ΓH) :
    (mvEraseFin b).δ q g = (mvErase b).δ q g := rfl

/-- **两台机在「非停机态」上单步相同**：状态 ∉ `{4+b, 5+b, 6+b}` 时两边都不停机，
`step` 都退化成 `move (δ …)`，而 `δ` 一字不改。 -/
theorem mvEraseFin_step_eq (b : ℕ) (c : Cfg ℕ ΓH) (h4 : c.state ≠ 4 + b)
    (h5 : c.state ≠ 5 + b) (h6 : c.state ≠ 6 + b) :
    (mvEraseFin b).step c = (mvErase b).step c := by
  have hh1 : ¬ (mvEraseFin b).halted c := by
    rintro (h | h)
    · exact h4 h
    · exact h6 h
  have hh2 : ¬ (mvErase b).halted c := by
    rintro (h | h)
    · exact h5 h
    · exact h6 h
  unfold TM.step
  rw [if_neg hh1, if_neg hh2]
  rfl

/-- **`mvEraseFin` 与 `mvErase` 的跑动相同**（只要沿途状态 ≠ `4+b`）。 -/
theorem mvEraseFin_run_eq_gen (b : ℕ) :
    ∀ (k : ℕ) (c : Cfg ℕ ΓH), c.state = 0 →
      (∀ i, i < k → ((mvErase b).run i c).state ≠ 4 + b) →
      (mvEraseFin b).run k c = (mvErase b).run k c := by
  intro k
  induction k with
  | zero => intro c _ _; rfl
  | succ k ih =>
    intro c hc0 h4
    rw [show k + 1 = k + 1 from rfl, TM.run_add (m := k) (n := 1),
      TM.run_add (m := k) (n := 1)]
    rw [ih c hc0 (fun i hi => h4 i (by omega))]
    have h5 : ((mvErase b).run k c).state ≠ 5 + b :=
      (PvsNP.MulVarPolySeam.mvErase_inv b k c (by rw [hc0]; omega)
        (by rw [hc0]; omega)).1
    have h6 : ((mvErase b).run k c).state ≠ 6 + b :=
      (PvsNP.MulVarPolySeam.mvErase_inv b k c (by rw [hc0]; omega)
        (by rw [hc0]; omega)).2
    exact mvEraseFin_step_eq b _ (h4 k (by omega)) h5 h6

/-- **`mvEraseFin` 的整条 `run`**：`2m+2b+4` 步落到出口态 `4+b`（= 新受理号）。
沿途「≠ `4+b`」正是 L195 的 `EraseStationFixPending`（本文件 §4 证）。 -/
theorem mvEraseFin_run (m b : ℕ) (P' : List ΓH)
    (h4 : ∀ k, k < mvEraseSteps m b →
      ((mvErase b).run k
        (cfH 0 (hz :: P')
          (List.replicate m hw ++ (hx :: (List.replicate b hw ++ [hz]))))).state ≠ 4 + b) :
    (mvEraseFin b).run (mvEraseSteps m b)
        (cfH 0 (hz :: P')
          (List.replicate m hw ++ (hx :: (List.replicate b hw ++ [hz]))))
      = cfH (4 + b) (hz :: P')
          (List.replicate m hw ++ List.replicate (b + 2) hz) := by
  rw [mvEraseFin_run_eq_gen b (mvEraseSteps m b) _ (cfH_state 0 _ _) h4,
    PvsNP.MulVarErase.mvErase_run]

/-- **`mvEraseFin` 在第 `mvEraseSteps` 步真的停机**（落 accept）。 -/
theorem mvEraseFin_halted_end (m b : ℕ) (P' : List ΓH)
    (h4 : ∀ k, k < mvEraseSteps m b →
      ((mvErase b).run k
        (cfH 0 (hz :: P')
          (List.replicate m hw ++ (hx :: (List.replicate b hw ++ [hz]))))).state ≠ 4 + b) :
    (mvEraseFin b).halted
      ((mvEraseFin b).run (mvEraseSteps m b)
        (cfH 0 (hz :: P')
          (List.replicate m hw ++ (hx :: (List.replicate b hw ++ [hz]))))) := by
  rw [mvEraseFin_run m b P' h4]
  exact Or.inl (by rw [cfH_state]; rfl)

end MulVarPolyStationFix
end PvsNP


namespace PvsNP
namespace MulVarPolyStationFix

open PvsNP.TM
open PvsNP.HeadTM3
open PvsNP.MulVarErase
open PvsNP.MulVarRound

/-! ## 4. 后段：`mvErase` 在 `mvEraseSteps` 步内状态 ≠ `4+b` -/

/-- `blankR` 的带尾版本：右带 `hw^j ++ R` 逐格改写成 `hz^j`，尾巴 `R` 原样交接。 -/
theorem blankR_gen (b : ℕ) :
    ∀ (j : ℕ) (L R : List ΓH),
      (mvErase b).run j (cfH 1 L (List.replicate j hw ++ R))
        = cfH 1 (List.replicate j hz ++ L) R := by
  intro j
  induction j with
  | zero => intro L R; rfl
  | succ j ih =>
    intro L R
    rw [List.replicate_succ]
    show (mvErase b).run j
        ((mvErase b).step (cfH 1 L (hw :: (List.replicate j hw ++ R))))
      = cfH 1 (List.replicate (j + 1) hz ++ L) R
    rw [MulVarErase.step_right_me b 1 1 hw hz (by omega) (by omega) (MulVarErase.d1_hw b) L
      (List.replicate j hw ++ R)]
    rw [ih (hz :: L) R, MulU.rep_cons_eq]

/-- 相 4 内（左带是 `hw^{m'} ++ hz :: P'`、读头在 `hw` 上）：跑 `j ≤ m'+1` 步状态仍是 `3+b`。 -/
theorem erase_phase4_state (b m' : ℕ) :
    ∀ (j : ℕ) (P' R : List ΓH), j ≤ m' + 1 →
      ((mvErase b).run j
        (cfH (3 + b) (List.replicate m' hw ++ hz :: P') (hw :: R))).state = 3 + b := by
  intro j
  induction m' generalizing j with
  | zero =>
    intro P' R hj
    rcases Nat.eq_zero_or_pos j with hj0 | hjp
    · subst hj0; exact cfH_state _ _ _
    · have hj1 : j = 1 := by omega
      subst hj1
      show ((mvErase b).step (cfH (3 + b) (List.replicate 0 hw ++ hz :: P') (hw :: R))).state = 3 + b
      rw [List.replicate_zero, List.nil_append,
        MulVarErase.step_left_me b (3 + b) (3 + b) hw hw (by omega) (by omega)
        (MulVarErase.d_ph4_hw b) hz P' R, cfH_state]
  | succ m'' ih =>
    intro P' R hj
    rcases Nat.eq_zero_or_pos j with hj0 | hjp
    · subst hj0; exact cfH_state _ _ _
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hjp)
      rw [List.replicate_succ, List.cons_append]
      show ((mvErase b).run j'
          ((mvErase b).step
            (cfH (3 + b) (hw :: (List.replicate m'' hw ++ hz :: P')) (hw :: R)))).state = 3 + b
      rw [MulVarErase.step_left_me b (3 + b) (3 + b) hw hw (by omega) (by omega)
        (MulVarErase.d_ph4_hw b) hw (List.replicate m'' hw ++ hz :: P') R]
      exact ih j' P' (hw :: R) (by omega)

/-- **后段的 `EraseStationFixPending` 核心**：`mvErase b` 从模板入口出发，
在 `mvEraseSteps m b` 步内状态 ≠ `4+b`（`4+b` 只在最后一步才到）。
按四相切分，每相用已证的整相 / 中途引理给出状态上界。 -/
theorem erase_state_ne_four (m b : ℕ) (P' : List ΓH) :
    ∀ k, k < mvEraseSteps m b →
      ((mvErase b).run k
        (cfH 0 (hz :: P')
          (List.replicate m hw ++ (hx :: (List.replicate b hw ++ [hz]))))).state ≠ 4 + b := by
  intro k hk
  have hk' : k < 2 * m + 2 * b + 4 := hk
  by_cases h1 : k ≤ m + 1
  · by_cases h1a : k ≤ m
    · have hrep : List.replicate m hw
          = List.replicate k hw ++ List.replicate (m - k) hw := by
        rw [← List.replicate_add]; congr 1; omega
      rw [hrep, List.append_assoc, MulVarErase.walkR_hw b 0 (by omega) (by omega) (MulVarErase.d0_hw b) k (hz :: P')
            (List.replicate (m - k) hw ++ (hx :: (List.replicate b hw ++ [hz]))), cfH_state]
      omega
    · have hk1 : k = m + 1 := by omega
      rw [hk1, MulVarErase.phase1 m b P', cfH_state]
      omega
  · have hk1 : k = (m + 1) + (k - (m + 1)) := by omega
    by_cases h2 : k ≤ m + 1 + (b + 1)
    · rw [hk1, TM.run_add (m := m + 1), MulVarErase.phase1 m b P']
      by_cases h2a : k - (m + 1) ≤ b
      · have hrep : List.replicate b hw
            = List.replicate (k - (m + 1)) hw
              ++ List.replicate (b - (k - (m + 1))) hw := by
          rw [← List.replicate_add]; congr 1; omega
        rw [hrep, List.append_assoc, blankR_gen b (k - (m + 1)) (hz :: (List.replicate m hw ++ hz :: P'))
              (List.replicate (b - (k - (m + 1))) hw ++ [hz]), cfH_state]
        omega
      · have hje : k - (m + 1) = b + 1 := by omega
        rw [hje, MulVarErase.phase2 m b P', cfH_state]
        omega
    · by_cases h3 : k ≤ m + 1 + (b + 1) + (b + 1)
      · rw [show k = ((m + 1) + (b + 1)) + (k - ((m + 1) + (b + 1))) from by omega,
          TM.run_add (m := (m + 1) + (b + 1)), TM.run_add (m := m + 1),
          MulVarErase.phase1 m b P', MulVarErase.phase2 m b P']
        by_cases h3a : k - ((m + 1) + (b + 1)) ≤ b
        · have hrep : List.replicate b hz
              = List.replicate (k - ((m + 1) + (b + 1))) hz
                ++ List.replicate (b - (k - ((m + 1) + (b + 1)))) hz := by
            rw [← List.replicate_add]; congr 1; omega
          rw [hrep, List.append_assoc, MulVarErase.walkL_hz b (k - ((m + 1) + (b + 1))) 2
                (List.replicate (b - (k - ((m + 1) + (b + 1)))) hz
                  ++ (List.replicate m hw ++ hz :: P')) [hz] (by omega) (by omega), cfH_state]
          omega
        · have hje : k - ((m + 1) + (b + 1)) = b + 1 := by omega
          rcases Nat.eq_zero_or_pos m with hm0 | hmp
          · subst hm0
            rw [hje, List.replicate_zero, List.nil_append,
              MulVarErase.phase3_zero b P', cfH_state]
            omega
          · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hmp)
            rw [hje, MulVarErase.phase3_pos m' b P', cfH_state]
            omega
      · rcases Nat.eq_zero_or_pos m with hm0 | hmp
        · subst hm0
          exact absurd hk' (by omega)
        · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hmp)
          simp only [Nat.succ_eq_add_one]
          rw [show k = ((m' + 1 + 1) + (b + 1) + (b + 1))
                + (k - ((m' + 1 + 1) + (b + 1) + (b + 1))) from by omega,
            TM.run_add (m := (m' + 1 + 1) + (b + 1) + (b + 1)),
            TM.run_add (m := (m' + 1 + 1) + (b + 1)), TM.run_add (m := m' + 1 + 1),
            MulVarErase.phase1 (m' + 1) b P', MulVarErase.phase2 (m' + 1) b P',
            MulVarErase.phase3_pos m' b P']
          rw [erase_phase4_state b m' (k - ((m' + 1 + 1) + (b + 1) + (b + 1))) P'
            (List.replicate (b + 2) hz) (by omega)]
          omega

/-- **后段修法兑现**（L195 的 `EraseStationFixPending`，已证）：取 `q := fun _ => 0`。 -/
theorem eraseStationFix (b : ℕ) : PvsNP.MulVarPolySeam.EraseStationFixPending b :=
  ⟨fun _ => 0, fun m k hk => erase_state_ne_four m b [] k hk⟩

end MulVarPolyStationFix

/-! ## 5. 公理自检 -/

#print axioms PvsNP.MulVarPolyStationFix.hornerPoly_noHalt
#print axioms PvsNP.MulVarPolyStationFix.eraseStationFix
#print axioms PvsNP.MulVarPolyStationFix.mvEraseFin_run
#print axioms PvsNP.MulVarPolyStationFix.mvEraseFin_halted_end

end PvsNP
