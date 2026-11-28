import PvsNP.SetupNil
import PvsNP.DecSem

/-!
# E7b 判定语义（空输入 `x = []`）：`decP_accept_iff_nil`

E7a 的 `DecSem.decP_accept_iff` 只覆盖 `x = b :: bs`。本文件补上 `x = []`（`m = 0`）的
整条链：`setup（空输入，`SetupNil`）→ padL → padR → sim`，后三段对 `vs = []` 是全参数的
（`decP_run_padL` / `decP_run_padR` / `decP_run_sim` 直接复用）。

* §0 `finOf_blank`：交棒态里的 `finOf dflt M.blank.val` 就是 `M.blank`。
* §1 `setupNil_run_left`：`setupStepsNil` 步之前都还在左半、且非 `dead`（否则冻结，
  与 `setupTM_run_pre_fin_nil` 的 `.fin` 矛盾）。
* §2 `decP_run_setup_nil`：`decPTM` 的 setup 段（空输入）落到左插垫机 `walk`。
* §3 `decPStepsNil` + `decP_run_split_nil`：四段分解（右结合括号）。
* §4 `decP_acc_nil` / `decP_rej_nil`：给定时钟点的接受 / 拒绝出口。
* §5 `decP_accept_iff_nil`：`decPTM` 落 accept ⟺ `M` 在 `n` 步内接受 `x = []`
  （`AcceptsWithin` 沿用 `DecSem` 的定义，不另立）。

零 sorry、零 admit；不使用 `x ≠ []` 之类前提。
-/

namespace PvsNP
namespace DecSemNil

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.SetupTM
open PvsNP.PadGrow
open PvsNP.SimRel
open PvsNP.SimBound
open PvsNP.SimInit
open PvsNP.RoundDyn
open PvsNP.StepAcc
open PvsNP.DecTM
open PvsNP.ShiftTM
open PvsNP.SimIterate
open PvsNP.DecPad
open PvsNP.DecSem

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable {k K : ℕ}

/-! ## 0. `finOf dflt` 在 `blank.val` 上 -/

theorem finOf_blank (M : TM (Fin k) (Fin K)) (dflt : Fin K) :
    finOf dflt M.blank.val = M.blank := by
  rw [finOf_lt dflt _ M.blank.isLt]

/-! ## 1. 空输入 setup 段：全程在左半、非 `dead` -/

/-- 空输入时，`setupStepsNil` 步之前 `setupTM` 一直在左半、且不是 `dead`
（`dead` 会冻结、`inr` 也是自环；两者都与倒数第一步停在 `.fin` 冲突）。 -/
theorem setupNil_run_left (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W : ℕ)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) :
    ∀ j < setupStepsNil M dflt W,
      ∃ q : StCtx k K,
        ((setupTM M dflt W 0).run j ((setupTM M dflt W 0).init [])).state = Sum.inl q ∧
        q ≠ StCtx.dead := by
  intro j hj
  by_contra hcon
  have hlast := setupTM_run_pre_fin_nil M dflt W hW hK
  have hfr : (setupTM M dflt W 0).step
      ((setupTM M dflt W 0).run j ((setupTM M dflt W 0).init []))
      = (setupTM M dflt W 0).run j ((setupTM M dflt W 0).init []) := by
    cases hst : ((setupTM M dflt W 0).run j ((setupTM M dflt W 0).init [])).state with
    | inl q =>
        have hq : q = StCtx.dead := by
          by_contra hq
          exact hcon ⟨q, hst, hq⟩
        subst hq
        exact TM.step_of_halted _ (Or.inl (by rw [hst]; rfl))
    | inr s => exact setup_step_right M dflt W 0 hst
  have hfix : ∀ t, (setupTM M dflt W 0).run t
      ((setupTM M dflt W 0).run j ((setupTM M dflt W 0).init []))
      = (setupTM M dflt W 0).run j ((setupTM M dflt W 0).init []) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [TM.run_succ, ih, hfr]
  have hN1 : (setupTM M dflt W 0).run (setupStepsNil M dflt W - 1)
      ((setupTM M dflt W 0).init [])
      = (setupTM M dflt W 0).run j ((setupTM M dflt W 0).init []) := by
    rw [show setupStepsNil M dflt W - 1
        = j + (setupStepsNil M dflt W - 1 - j) from by omega, TM.run_add]
    exact hfix _
  rw [hlast] at hN1
  have hfin : ((setupTM M dflt W 0).run j ((setupTM M dflt W 0).init [])).state
      = Sum.inl (StCtx.fin M.blank.val) := by
    rw [← hN1]
    rfl
  exact hcon ⟨StCtx.fin M.blank.val, hfin, by simp⟩

/-! ## 2. `decPTM` 的 setup 段（空输入） -/

/-- **`decP_run_setup_nil`**：`setupStepsNil` 步后停在左插垫机 `walk`、带 `TOut`、
头格值 `M.blank.val` 带在状态里。 -/
theorem decP_run_setup_nil (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W j : ℕ)
    (hW : 2 ≤ W) (hK : K + 3 ≤ W) :
    (decPTM M dflt W 0 j).run (setupStepsNil M dflt W)
        ((decPTM M dflt W 0 j).init [])
      = ⟨Sum.inr (Sum.inl (finOf dflt M.blank.val, PadGrow.StQ.walk)), [], hs,
          TOut M W M.blank.val []⟩ := by
  have hleft := setupNil_run_left M dflt W hW hK
  have hpre := setupTM_run_pre_fin_nil M dflt W hW hK
  have hstep : ∀ i < setupStepsNil M dflt W - 1, ∃ q : StCtx k K,
      ((setupTM M dflt W 0).run i ((setupTM M dflt W 0).init [])).state = Sum.inl q ∧
        q ≠ StCtx.dead ∧ (∀ v, q ≠ StCtx.fin v) := by
    intro i hi
    obtain ⟨q, hqi, hqd⟩ := hleft i (by omega)
    refine ⟨q, hqi, hqd, ?_⟩
    rintro v rfl
    obtain ⟨s, hs'⟩ := setup_fin_step M dflt W 0 (v := v) hqi
    have h2 : ((setupTM M dflt W 0).run (i + 1)
        ((setupTM M dflt W 0).init [])).state = Sum.inr s := by
      rw [TM.run_succ]; exact hs'
    have h3 : (setupTM M dflt W 0).run (setupStepsNil M dflt W - 1)
        ((setupTM M dflt W 0).init [])
        = (setupTM M dflt W 0).run (i + 1) ((setupTM M dflt W 0).init []) := by
      rw [show setupStepsNil M dflt W - 1
          = (i + 1) + (setupStepsNil M dflt W - 1 - (i + 1)) from by omega, TM.run_add]
      exact setup_run_frozen M dflt W 0 _ (Or.inr ⟨s, h2⟩) _
    have h2'' := h2
    have hpre' := hpre
    rw [h3] at hpre'
    rw [hpre'] at h2''
    exact Sum.inl_ne_inr h2''
  have hc₀ : (decPTM M dflt W 0 j).init []
      = upS (Cf (Sum.inl StCtx.goL) [] hz []) := by
    rw [decPTM_init]; rfl
  have key : (decPTM M dflt W 0 j).run (setupStepsNil M dflt W - 1)
      ((decPTM M dflt W 0 j).init [])
      = upS (⟨Sum.inl (StCtx.fin M.blank.val), [], hs,
          TOut M W M.blank.val []⟩ : Cfg (StS k K) ΓH) := by
    rw [hc₀]
    rw [upS_run M dflt W 0 j (setupStepsNil M dflt W - 1)
      (Cf (Sum.inl StCtx.goL) [] hz []) hstep]
    exact congrArg upS hpre
  rw [show setupStepsNil M dflt W = (setupStepsNil M dflt W - 1) + 1 from by
    have := setupStepsNil_pos M dflt W; omega, TM.run_add, key]
  show (decPTM M dflt W 0 j).step
      (⟨Sum.inl (Sum.inl (StCtx.fin M.blank.val)), [], hs,
        TOut M W M.blank.val []⟩ : Cfg (StT k K) ΓH) = _
  rw [stepAt (decPTM M dflt W 0 j) (Sum.inl (Sum.inl (StCtx.fin M.blank.val)))
      (Sum.inr (Sum.inl (finOf dflt M.blank.val, PadGrow.StQ.walk)))
      hs hs Dir.stay (by simp [decPTM]) (by simp [decPTM])
      (by rw [decPTM_δ]; exact dP_fin M dflt W 0 j M.blank.val hs) []
      (TOut M W M.blank.val [])]
  rfl

/-! ## 3. 总步数与四段分解 -/

/-- `decPTM` 在空输入上的总步数（`setup ▸ padL ▸ padR ▸ sim`）。 -/
def decPStepsNil (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W j n : ℕ) : ℕ :=
  setupStepsNil M dflt W
    + (padLSteps M W j M.blank.val []
      + (padRGSteps k W j (cellRegionL M W j M.blank.val []).length
        + ((∑ i ∈ Finset.range n, costOf W (2 * k + 1) M
            (M.run i (initPadR M j []))) + 1)))

/-- **`decP_run_split_nil`**：`setup → padL → padR → sim` 的整段分解（右结合括号）。 -/
theorem decP_run_split_nil (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W j n' : ℕ)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W) (hj : 3 ≤ j) (t : ℕ) :
    (decPTM M dflt W 0 j).run
        (setupStepsNil M dflt W
          + (padLSteps M W j M.blank.val []
            + (padRGSteps k W j (cellRegionL M W j M.blank.val []).length + t)))
        ((decPTM M dflt W 0 j).init [])
      = upA ((stepAccTM M dflt W n').run t
          ⟨Sum.inl (StR.entry M.start M.blank), [], hs,
            TOutPadLR M W j M.blank.val []⟩) := by
  have hblv : M.blank.val + 2 ≤ W := by have := M.blank.isLt; omega
  have h1 := decP_run_setup_nil M dflt W j (by omega) hK
  have h2 := decP_run_padL M dflt W 0 j (finOf dflt M.blank.val) M.blank.val []
    hW hK hblv (by simp) hj
  have h3 := decP_run_padR M dflt W 0 j (finOf dflt M.blank.val) M.blank.val []
    hW hK hblv (by simp)
  conv_lhs => rw [TM.run_add]
  rw [h1]
  conv_lhs => rw [TM.run_add]
  rw [h2]
  conv_lhs => rw [TM.run_add]
  rw [h3]
  rw [show (⟨Sum.inl (Sum.inr (Sum.inl (StR.entry M.start (finOf dflt M.blank.val)))),
        [], hs, TOutPadLR M W j M.blank.val []⟩ : Cfg (StT k K) ΓH)
      = upA (⟨Sum.inl (StR.entry M.start M.blank), [], hs,
          TOutPadLR M W j M.blank.val []⟩ : Cfg (StA k K) ΓH) from by
    rw [finOf_blank]; rfl]
  rw [decP_run_sim M dflt W 0 j n' t]

/-! ## 4. 接受 / 拒绝出口 -/

/-- **`decP_acc_nil`**：接受面（空输入）。 -/
theorem decP_acc_nil (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W j n : ℕ)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W) (hj : 3 ≤ j)
    (hok : ∀ i < n, StepOk M W (2 * k + 1) (M.run i (initPadR M j [])))
    (hstop : (M.run n (initPadR M j [])).state = M.accept) :
    ∃ T_final : List ΓH,
      (decPTM M dflt W 0 j).run (decPStepsNil M dflt W j n)
        ((decPTM M dflt W 0 j).init [])
      = ⟨Sum.inl (Sum.inr (Sum.inr 0)), [], hs, T_final⟩ := by
  have hrep : Rep W (2 * k + 1 - (initPadR M j []).state.val) (initPadR M j []) []
      (TOutPadLR M W j M.blank.val []) := by
    have h := rep_after_pad M W j ([] : List Bool)
    rwa [show (List.map Fin.val (M.init ([] : List Bool)).right) = ([] : List ℕ) from rfl,
      show ((M.init ([] : List Bool)).head).val = M.blank.val from rfl] at h
  obtain ⟨T_final, hrun⟩ := sim_acc M dflt W (2 * k + 1) (initPadR M j []) []
    (TOutPadLR M W j M.blank.val []) n hrep (by omega) hok hstop
  refine ⟨T_final, ?_⟩
  rw [show decPStepsNil M dflt W j n
      = setupStepsNil M dflt W
        + (padLSteps M W j M.blank.val []
          + (padRGSteps k W j (cellRegionL M W j M.blank.val []).length
            + ((∑ i ∈ Finset.range n, costOf W (2 * k + 1) M
                (M.run i (initPadR M j []))) + 1))) from rfl]
  rw [decP_run_split_nil M dflt W j (2 * k + 1 - (initPadR M j []).state.val) hW hK hj
    ((∑ i ∈ Finset.range n, costOf W (2 * k + 1) M (M.run i (initPadR M j []))) + 1)]
  rw [show (⟨Sum.inl (StR.entry M.start M.blank), [], hs,
        TOutPadLR M W j M.blank.val []⟩ : Cfg (StA k K) ΓH)
      = ⟨Sum.inl (StR.entry (initPadR M j []).state (initPadR M j []).head), [], hs,
          TOutPadLR M W j M.blank.val []⟩ from by
    rw [initPadR_state]; rfl]
  rw [hrun]
  rfl

/-- **`decP_rej_nil`**：拒绝面（空输入）。 -/
theorem decP_rej_nil (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W j n : ℕ)
    (hW : 3 ≤ W) (hK : K + 3 ≤ W) (hj : 3 ≤ j) (hacc : M.accept ≠ M.reject)
    (hok : ∀ i < n, StepOk M W (2 * k + 1) (M.run i (initPadR M j [])))
    (hstop : (M.run n (initPadR M j [])).state = M.reject) :
    ∃ T_final : List ΓH,
      (decPTM M dflt W 0 j).run (decPStepsNil M dflt W j n)
        ((decPTM M dflt W 0 j).init [])
      = ⟨Sum.inl (Sum.inr (Sum.inr 1)), [], hs, T_final⟩ := by
  have hrep : Rep W (2 * k + 1 - (initPadR M j []).state.val) (initPadR M j []) []
      (TOutPadLR M W j M.blank.val []) := by
    have h := rep_after_pad M W j ([] : List Bool)
    rwa [show (List.map Fin.val (M.init ([] : List Bool)).right) = ([] : List ℕ) from rfl,
      show ((M.init ([] : List Bool)).head).val = M.blank.val from rfl] at h
  obtain ⟨T_final, hrun⟩ := sim_rej M dflt W (2 * k + 1) (initPadR M j []) []
    (TOutPadLR M W j M.blank.val []) n hrep (by omega) hok hacc hstop
  refine ⟨T_final, ?_⟩
  rw [show decPStepsNil M dflt W j n
      = setupStepsNil M dflt W
        + (padLSteps M W j M.blank.val []
          + (padRGSteps k W j (cellRegionL M W j M.blank.val []).length
            + ((∑ i ∈ Finset.range n, costOf W (2 * k + 1) M
                (M.run i (initPadR M j []))) + 1))) from rfl]
  rw [decP_run_split_nil M dflt W j (2 * k + 1 - (initPadR M j []).state.val) hW hK hj
    ((∑ i ∈ Finset.range n, costOf W (2 * k + 1) M (M.run i (initPadR M j []))) + 1)]
  rw [show (⟨Sum.inl (StR.entry M.start M.blank), [], hs,
        TOutPadLR M W j M.blank.val []⟩ : Cfg (StA k K) ΓH)
      = ⟨Sum.inl (StR.entry (initPadR M j []).state (initPadR M j []).head), [], hs,
          TOutPadLR M W j M.blank.val []⟩ from by
    rw [initPadR_state]; rfl]
  rw [hrun]
  rfl

/-! ## 5. 语义等价（接受方向 / 排他方向 / 合起来） -/

/-- **`decP_accept_of_accepts_nil`**（⟸）：`M` 在 `n` 步内接受 `[]` ⇒ `decPTM` 落 accept。 -/
theorem decP_accept_of_accepts_nil (M : TM (Fin k) (Fin K)) (dflt : Fin K)
    (W j n : ℕ) (hW : 3 ≤ W) (hK : K + 3 ≤ W) (hj : 3 ≤ j) (hjn : n + 1 ≤ j)
    (hacc : AcceptsWithin M (M.init []) n) :
    ∃ T_final : List ΓH,
      (decPTM M dflt W 0 j).run (decPStepsNil M dflt W j n)
        ((decPTM M dflt W 0 j).init [])
      = ⟨Sum.inl (Sum.inr (Sum.inr 0)), [], hs, T_final⟩ := by
  classical
  have hacc' : AcceptsWithin M (initPadR M j []) n :=
    (acceptsWithin_pad_iff M j n []).mp hacc
  simp only [AcceptsWithin] at hacc'
  obtain ⟨i₁, hi₁le, hi₁P⟩ := hacc'
  have hex : ∃ t, (M.run t (initPadR M j [])).state = M.accept := ⟨i₁, hi₁P⟩
  set i₀ : ℕ := Nat.find hex with hi₀def
  have hPi₀ : (M.run i₀ (initPadR M j [])).state = M.accept := Nat.find_spec hex
  have hi₀le : i₀ ≤ n := le_trans (Nat.find_min' hex hi₁P) hi₁le
  have hmin : ∀ t < i₀, (M.run t (initPadR M j [])).state ≠ M.accept :=
    fun t ht => Nat.find_min hex ht
  have hnh : ∀ t < i₀, ¬ M.halted (M.run t (M.init [])) := by
    intro t ht hhalt
    rcases hhalt with ha | hr
    · have hpad : (M.run t (initPadR M j [])).state = M.accept :=
        ((pad2_run_info M (pad2_initPadR M j []) t).1).trans ha
      exact hmin t ht hpad
    · have hfix : M.run i₀ (M.init []) = M.run t (M.init []) := by
        rw [show i₀ = t + (i₀ - t) from by omega, TM.run_add, TM.run_of_halted M (Or.inr hr)]
      have hacc_i : (M.run i₀ (M.init [])).state = M.accept :=
        ((pad2_run_info M (pad2_initPadR M j []) i₀).1).symm.trans hPi₀
      have heq : M.accept = M.reject := by
        rw [← hacc_i, hfix]
        exact hr
      have hpad : (M.run t (initPadR M j [])).state = M.accept :=
        ((pad2_run_info M (pad2_initPadR M j []) t).1).trans (hr.trans heq.symm)
      exact hmin t ht hpad
  have hok : ∀ t < i₀, StepOk M W (2 * k + 1) (M.run t (initPadR M j [])) :=
    stepOk_geom M dflt W i₀ j [] (by omega) hW hK hnh
  obtain ⟨T_final, hT⟩ := decP_acc_nil M dflt W j i₀ hW hK hj hok hPi₀
  refine ⟨T_final, ?_⟩
  have hle : (∑ i ∈ Finset.range i₀, costOf W (2 * k + 1) M
        (M.run i (initPadR M j [])))
      ≤ (∑ i ∈ Finset.range n, costOf W (2 * k + 1) M
        (M.run i (initPadR M j []))) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · exact Finset.range_subset_range.mpr hi₀le
    · intro x _ _; exact Nat.zero_le _
  have hsplit : decPStepsNil M dflt W j n
      = decPStepsNil M dflt W j i₀
        + (decPStepsNil M dflt W j n - decPStepsNil M dflt W j i₀) := by
    simp only [decPStepsNil]; omega
  rw [hsplit, TM.run_add, hT]
  exact TM.run_of_halted _ (Or.inl (show (Sum.inl (Sum.inr (Sum.inr (0 : Fin 2)))
      : StT k K) = (decPTM M dflt W 0 j).accept from (decPTM_accept M dflt W 0 j).symm)) _

/-- **`decP_accept_imp_nil`**（⟹）：`decPTM` 落 accept ⇒ `M` 在 `n` 步内接受 `[]`。 -/
theorem decP_accept_imp_nil (M : TM (Fin k) (Fin K)) (dflt : Fin K)
    (W j n : ℕ) (hW : 3 ≤ W) (hK : K + 3 ≤ W) (hj : 3 ≤ j) (hjn : n + 1 ≤ j)
    (hdec : M.accept ≠ M.reject)
    (hnacc : ¬ AcceptsWithin M (M.init []) n) :
    ∀ T_final : List ΓH,
      (decPTM M dflt W 0 j).run (decPStepsNil M dflt W j n)
        ((decPTM M dflt W 0 j).init [])
      ≠ ⟨Sum.inl (Sum.inr (Sum.inr 0)), [], hs, T_final⟩ := by
  classical
  intro T_final hcontra
  have hbase : Pad2 M j j (initPadR M j []) (M.init []) := pad2_initPadR M j []
  have hnacc' : ∀ i ≤ n, (M.run i (initPadR M j [])).state ≠ M.accept := by
    intro i hi h
    exact hnacc ⟨i, hi, ((pad2_run_info M hbase i).1).symm.trans h⟩
  have hsplit := decP_run_split_nil M dflt W j
    (2 * k + 1 - (initPadR M j []).state.val) hW hK hj
    ((∑ i ∈ Finset.range n, costOf W (2 * k + 1) M (M.run i (initPadR M j []))) + 1)
  have hstate : ((stepAccTM M dflt W (2 * k + 1 - (initPadR M j []).state.val)).run
        ((∑ i ∈ Finset.range n, costOf W (2 * k + 1) M
          (M.run i (initPadR M j []))) + 1)
        (⟨Sum.inl (StR.entry M.start M.blank), [], hs,
          TOutPadLR M W j M.blank.val []⟩
            : Cfg (StA k K) ΓH)).state = Sum.inr 0 := by
    set S : ℕ := setupStepsNil M dflt W
        + (padLSteps M W j M.blank.val []
          + (padRGSteps k W j (cellRegionL M W j M.blank.val []).length
            + ((∑ i ∈ Finset.range n, costOf W (2 * k + 1) M
                (M.run i (initPadR M j []))) + 1))) with hSdef
    have hrun : (decPTM M dflt W 0 j).run S ((decPTM M dflt W 0 j).init [])
        = ⟨Sum.inl (Sum.inr (Sum.inr 0)), [], hs, T_final⟩ := by
      rw [show S = decPStepsNil M dflt W j n from by simp only [decPStepsNil, hSdef]]
      exact hcontra
    rw [hsplit] at hrun
    have hst := congrArg Cfg.state hrun
    simp only [upA] at hst
    exact Sum.inr.inj (Sum.inl.inj hst)
  have hrep : Rep W (2 * k + 1 - (initPadR M j []).state.val)
      (initPadR M j []) []
      (TOutPadLR M W j M.blank.val []) := by
    have h := rep_after_pad M W j ([] : List Bool)
    rwa [show (List.map Fin.val (M.init ([] : List Bool)).right) = ([] : List ℕ) from rfl,
      show ((M.init ([] : List Bool)).head).val = M.blank.val from rfl] at h
  by_cases hhalt : ∃ t, t ≤ n ∧ M.halted (M.run t (M.init []))
  · have hex : ∃ t, M.halted (M.run t (M.init [])) := by
      obtain ⟨t, htle, ht⟩ := hhalt; exact ⟨t, ht⟩
    set t₀ : ℕ := Nat.find hex with ht₀def
    have ht₀P : M.halted (M.run t₀ (M.init [])) := Nat.find_spec hex
    have ht₀le : t₀ ≤ n := by
      obtain ⟨t, htle, ht⟩ := hhalt
      exact le_trans (Nat.find_min' hex ht) htle
    have ht₀min : ∀ t < t₀, ¬ M.halted (M.run t (M.init [])) :=
      fun t ht => Nat.find_min hex ht
    have hrej : (M.run t₀ (M.init [])).state = M.reject := by
      unfold TM.halted at ht₀P
      rcases ht₀P with ha | hr
      · exact absurd ((pad2_run_info M hbase t₀).1.trans ha) (hnacc' t₀ ht₀le)
      · exact hr
    have hnh : ∀ t < t₀, ¬ M.halted (M.run t (M.init [])) := ht₀min
    have hok : ∀ t < t₀, StepOk M W (2 * k + 1) (M.run t (initPadR M j [])) :=
      stepOk_geom M dflt W t₀ j [] (by omega) hW hK hnh
    have hstop : (M.run t₀ (initPadR M j [])).state = M.reject := by
      rw [(pad2_run_info M hbase t₀).1]; exact hrej
    obtain ⟨Tj, hTj⟩ := decP_rej_nil M dflt W j t₀ hW hK hj hdec hok hstop
    have hle : (∑ i ∈ Finset.range t₀, costOf W (2 * k + 1) M
          (M.run i (initPadR M j [])))
        ≤ (∑ i ∈ Finset.range n, costOf W (2 * k + 1) M
          (M.run i (initPadR M j []))) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · exact Finset.range_subset_range.mpr ht₀le
      · intro x _ _; exact Nat.zero_le _
    have hsplitj : decPStepsNil M dflt W j n
        = decPStepsNil M dflt W j t₀
          + (decPStepsNil M dflt W j n - decPStepsNil M dflt W j t₀) := by
      simp only [decPStepsNil]; omega
    have hrun : (decPTM M dflt W 0 j).run (decPStepsNil M dflt W j n)
        ((decPTM M dflt W 0 j).init []) = ⟨Sum.inl (Sum.inr (Sum.inr 1)), [], hs, Tj⟩ := by
      rw [hsplitj, TM.run_add, hTj]
      exact TM.run_of_halted _ (Or.inr (show (Sum.inl (Sum.inr (Sum.inr (1 : Fin 2)))
        : StT k K) = (decPTM M dflt W 0 j).reject from (decPTM_reject M dflt W 0 j).symm)) _
    rw [hrun] at hcontra
    have hst := congrArg Cfg.state hcontra
    exact absurd (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj hst))) (by decide)
  · have hnh : ∀ t < n, ¬ M.halted (M.run t (M.init [])) := by
      intro t ht hcon
      exact hhalt ⟨t, by omega, hcon⟩
    have hok : ∀ t < n, StepOk M W (2 * k + 1) (M.run t (initPadR M j [])) :=
      stepOk_geom M dflt W n j [] (by omega) hW hK hnh
    obtain ⟨Tn, hrepn, heqn⟩ :=
      sim_iterate_acc M dflt W (2 * k + 1) (initPadR M j []) []
        (TOutPadLR M W j M.blank.val []) n hrep (by omega) hok
    rw [show (⟨Sum.inl (StR.entry M.start M.blank), [], hs,
          TOutPadLR M W j M.blank.val []⟩ : Cfg (StA k K) ΓH)
        = ⟨Sum.inl (StR.entry (initPadR M j []).state (initPadR M j []).head), [], hs,
            TOutPadLR M W j M.blank.val []⟩ from by
      rw [initPadR_state]; rfl] at hstate
    rw [show (∑ i ∈ Finset.range n, costOf W (2 * k + 1) M
          (M.run i (initPadR M j []))) + 1
        = (∑ i ∈ Finset.range n, costOf W (2 * k + 1) M
            (M.run i (initPadR M j []))) + 1 from rfl, TM.run_add, heqn] at hstate
    have hqn : (M.run n (initPadR M j [])).state ≠ M.accept := hnacc' n le_rfl
    exact stepAcc_step_not_acc M dflt W (2 * k + 1 - (initPadR M j []).state.val)
      (M.run n (initPadR M j [])).state (M.run n (initPadR M j [])).head
      [] Tn hqn hstate

/-- **`decP_accept_iff_nil`**：`decPTM` 落 accept ⟺ `M` 在 `n` 步内接受 `[]`。 -/
theorem decP_accept_iff_nil (M : TM (Fin k) (Fin K)) (dflt : Fin K)
    (W j n : ℕ) (hW : 3 ≤ W) (hK : K + 3 ≤ W) (hj : 3 ≤ j) (hjn : n + 1 ≤ j)
    (hdec : M.accept ≠ M.reject) :
    (∃ T_final : List ΓH,
        (decPTM M dflt W 0 j).run (decPStepsNil M dflt W j n)
          ((decPTM M dflt W 0 j).init [])
        = ⟨Sum.inl (Sum.inr (Sum.inr 0)), [], hs, T_final⟩)
      ↔ AcceptsWithin M (M.init []) n := by
  constructor
  · rintro ⟨T, hT⟩
    by_contra hno
    exact decP_accept_imp_nil M dflt W j n hW hK hj hjn hdec hno T hT
  · exact decP_accept_of_accepts_nil M dflt W j n hW hK hj hjn

/-- 垫数取 `j = n+3` 时的空输入语义等价（与 `DecSem.decP_accept_iff_default` 同型）。 -/
theorem decP_accept_iff_nil_default (M : TM (Fin k) (Fin K)) (dflt : Fin K)
    (W n : ℕ) (hW : 3 ≤ W) (hK : K + 3 ≤ W) (hdec : M.accept ≠ M.reject) :
    (∃ T_final : List ΓH,
        (decPTM M dflt W 0 (n + 3)).run (decPStepsNil M dflt W (n + 3) n)
          ((decPTM M dflt W 0 (n + 3)).init [])
        = ⟨Sum.inl (Sum.inr (Sum.inr 0)), [], hs, T_final⟩)
      ↔ AcceptsWithin M (M.init []) n :=
  decP_accept_iff_nil M dflt W (n + 3) n hW hK (by omega) (by omega) hdec

/-! ## 6. 真表对账（`decide`） -/

/-- 见证机 `M1b`、`W = 5`、`j = 3`：`decPTM` 在空输入上跑 `setupStepsNil` 步的落点与
`decP_run_setup_nil` 的右端逐字相同（真表 vs 定理，`decide` 裁判）。 -/
example :
    (decPTM M1b (0 : Fin 1) 5 0 3).run (setupStepsNil M1b (0 : Fin 1) 5)
        ((decPTM M1b (0 : Fin 1) 5 0 3).init [])
      = ⟨Sum.inr (Sum.inl (finOf (0 : Fin 1) M1b.blank.val, PadGrow.StQ.walk)), [], hs,
          TOut M1b 5 M1b.blank.val []⟩ := by
  decide

end DecSemNil
end PvsNP
