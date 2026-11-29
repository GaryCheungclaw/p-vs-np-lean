/-
# E12 · `bridgeWhole2_run`：整趟 `readHdr ▸ relayR ▸ relayL ▸ sixWrite`

本文件把 `Whole2.lean` 的三台重铺机接到 E11 的 `sixWrite_run` 前面，给**整趟逐字 run**。

* 入口 = `readHdr` 入口：`⟨navR.start, s :: L, o, (encCellW W q).tail ++ s :: encCellsW W ((v,h)::t)⟩`
* 出口 = `sixWrite` 出口：`⟨whole2.accept, o^(mb+1) s :: L, z, w^(W-mb-2) z^(mb+3) ++ (w^(W-mb-2) ++ ([s] ++ …))⟩`
* 步数 = `(W+1) + 1 + (4W+3) + 1 + (2W+5) + 1 + sixSteps`
  （`readHdr` ▸ 交接 ▸ 右重铺 ▸ 交接 ▸ 左重铺 ▸ 交接 ▸ 六段▸写回）

复合机的状态类型：`Fin 3 ⊕ ((…⊕…) ⊕ ((…⊕…) ⊕ (Qbr ⊕ Fin 4)))`（右结合），
所以三个交接态都是「再多一层 `Sum.inr`」。

判据：零 sorry、零 admit；公理只 `propext` / `Quot.sound` / `Classical.choice`。
没改任何已存在的 `.lean`。
-/
import PvsNP.Whole2

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 20000
set_option linter.unusedVariables false

namespace PvsNP
namespace Whole2

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.BridgeWhole (sixWrite sixExit_meets_bwcIn encCellW_tail_eq)
open PvsNP.BridgeFull (brInRight brP1 brP1_run brP1_accept bridgeSteps tSeg backLen Qbr
  getD_app_cons0 getD_app_self drop_cons_at leftBy_run_succ leftBy_run_state)
open PvsNP.StepBridge (fillW fillL fillW_run fillW_run_state fillL_run fillL_run_state
  encCellW_tail_length rightBy rightBy_run rightBy_run_state cfg_mk_eq leftBy navR navR_run
  navR_run_state)
open PvsNP.SixWrite (reemitStr reemitStr_length reemit_run reemit_noHalt sixWrite_run)
open PvsNP.WriteBack (writeBackSteps)
open PvsNP.CopyFinish (writeBackClean o_ne_s s_ne_o)

/-! ## 5. `readHdr` 出口右文的形状（`hdrRight`）+ 长度 -/

/-- `readHdr` 出口右文（把「带标记位那格的 tail」与「剩余格子区」接起来）。 -/
def hdrRight (W v : ℕ) (h : Bool) (t : List (ℕ × Bool)) : List ΓL :=
  (if h then (encHeadW W v).tail else (encCellW W v).tail) ++ encCellsW W t

/-- 出口右文长 `(W-1) + W|t|`（§1 的 `seamA_ge` 就作用在它上面）。 -/
theorem hdrRight_length (W v : ℕ) (h : Bool) (t : List (ℕ × Bool)) (hv : v + 2 ≤ W)
    (htW : ∀ p ∈ t, p.1 + 2 ≤ W) :
    (hdrRight W v h t).length = (W - 1) + W * t.length := by
  have htail : (if h then (encHeadW W v).tail else (encCellW W v).tail).length = W - 1 := by
    cases h with
    | false =>
      have hl := encCellW_tail_length W v hv
      rw [if_neg (by simp)]
      omega
    | true =>
      rw [if_pos rfl]
      have hl : (encHeadW W v).length = W := encHeadW_length W v hv
      cases hc : encHeadW W v with
      | nil => rw [hc] at hl; simp only [List.length_nil] at hl; omega
      | cons c cs => simp only [hc, List.tail_cons, List.length_cons] at hl ⊢; omega
  simp only [hdrRight, List.length_append, htail, encCellsW_length W t htW]

/-- `leftBy K` 一步后状态 +1（不挑带子：左端没格子就写空白，状态照样走）。 -/
theorem leftBy_step_state (K : ℕ) (q : Fin (K + 2)) (hq : (q : ℕ) < K) (L : List ΓL)
    (a : ΓL) (R : List ΓL) :
    ((leftBy K).step ⟨q, L, a, R⟩).state.val = q.val + 1 := by
  simp only [TM.step, if_neg (PvsNP.BridgeFull.leftBy_not_halted K q hq L a R),
    PvsNP.BridgeFull.leftBy_delta K q hq a, TM.move]
  cases L <;> rfl

/-- `leftBy K` 前 `K` 步的**状态**（不需要左文够长）。 -/
theorem leftBy_run_state_any (K : ℕ) (i : ℕ) (hi : i < K) (L : List ΓL) (a : ΓL)
    (R : List ΓL) :
    ((leftBy K).run i ⟨(0 : Fin (K + 2)), L, a, R⟩).state ≠ (leftBy K).accept ∧
    ((leftBy K).run i ⟨(0 : Fin (K + 2)), L, a, R⟩).state ≠ (leftBy K).reject := by
  have hst : ∀ (i : ℕ) (q : Fin (K + 2)) (L : List ΓL) (a : ΓL) (R : List ΓL),
      q.val + i ≤ K → ((leftBy K).run i ⟨q, L, a, R⟩).state.val = q.val + i := by
    intro i
    induction i with
    | zero => intro q L a R _; show q.val = q.val + 0; omega
    | succ i ih =>
      intro q L a R h
      have hq : (q : ℕ) < K := by omega
      have h2 := leftBy_step_state K q hq L a R
      rw [PvsNP.StepBridge.run_succ_eq]
      generalize hstep : (leftBy K).step ⟨q, L, a, R⟩ = c1 at h2 ⊢
      have hc1 : c1.state.val = q.val + 1 := h2
      rw [show q.val + (i + 1) = c1.state.val + i from by omega]
      exact ih c1.state c1.left c1.head c1.right (by omega)
  have hval : ((leftBy K).run i ⟨(0 : Fin (K + 2)), L, a, R⟩).state.val = i := by
    have := hst i (0 : Fin (K + 2)) L a R (by
      have h0 : (0 : Fin (K + 2)).val = 0 := rfl
      omega)
    simpa using this
  constructor
  · intro hcon
    have hv : ((leftBy K).accept).val = K := rfl
    rw [hcon, hv] at hval; omega
  · intro hcon
    have hv : ((leftBy K).reject).val = K + 1 := rfl
    rw [hcon, hv] at hval; omega

/-! ## 6. 两台重铺机在整段里的不停机 -/

theorem relayR_noHalt (W mb : ℕ) (L : List ΓL) (a : ΓL) (R : List ΓL) :
    ∀ i < 4 * W + 3,
      ((relayR W mb).run i ⟨Sum.inl (0 : Fin (2 * W + 1 + 2)), L, a, R⟩).state
          ≠ (relayR W mb).accept
      ∧ ((relayR W mb).run i ⟨Sum.inl (0 : Fin (2 * W + 1 + 2)), L, a, R⟩).state
          ≠ (relayR W mb).reject := by
  intro i hi
  simp only [relayR]
  by_cases h1 : i < 2 * W + 1 + 1
  · -- 还在 `fillW` 段（含交接前那一步）：状态是 `Sum.inl`
    have hst : ((fillW (2 * W + 1) (relayRStr W mb)).seq (leftBy (2 * W + 1))).run i
        ⟨Sum.inl (0 : Fin (2 * W + 1 + 2)), L, a, R⟩
        = ⟨Sum.inl ((fillW (2 * W + 1) (relayRStr W mb)).run i
            ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).state,
            ((fillW (2 * W + 1) (relayRStr W mb)).run i
              ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).left,
            ((fillW (2 * W + 1) (relayRStr W mb)).run i
              ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).head,
            ((fillW (2 * W + 1) (relayRStr W mb)).run i
              ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).right⟩ :=
      TM.seq_run_inl_from (M := fillW (2 * W + 1) (relayRStr W mb))
        (N := leftBy (2 * W + 1)) _ i (fun j hj => relayR_fill_noHalt W mb L a R j (by omega))
    rw [hst]
    exact ⟨fun hcon => Sum.inl_ne_inr hcon, fun hcon => Sum.inl_ne_inr hcon⟩
  · -- 交接之后
    have hi2 : i = (2 * W + 1 + 1) + (i - (2 * W + 1 + 1)) := by omega
    have hj : i - (2 * W + 1 + 1) < 2 * W + 1 := by omega
    have hacc : ((fillW (2 * W + 1) (relayRStr W mb)).run (2 * W + 1)
        ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).state
        = (fillW (2 * W + 1) (relayRStr W mb)).accept := by
      refine Fin.ext ?_
      show ((fillW (2 * W + 1) (relayRStr W mb)).run (2 * W + 1)
        ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).state.val = 2 * W + 1
      have h0 : (0 : Fin (2 * W + 1 + 2)).val = 0 := rfl
      have hge := PvsNP.StepBridge.fillW_state_ge (2 * W + 1) (relayRStr W mb) (2 * W + 1)
        (0 : Fin (2 * W + 1 + 2)) L a R (by simp)
      rw [hge, h0, Nat.zero_add]
    have hst : ((fillW (2 * W + 1) (relayRStr W mb)).seq (leftBy (2 * W + 1))).run
        ((2 * W + 1 + 1) + (i - (2 * W + 1 + 1)))
        ⟨Sum.inl (0 : Fin (2 * W + 1 + 2)), L, a, R⟩
        = ⟨Sum.inr ((leftBy (2 * W + 1)).run (i - (2 * W + 1 + 1))
              ⟨(leftBy (2 * W + 1)).start,
               ((fillW (2 * W + 1) (relayRStr W mb)).run (2 * W + 1)
                 ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).left,
               ((fillW (2 * W + 1) (relayRStr W mb)).run (2 * W + 1)
                 ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).head,
               ((fillW (2 * W + 1) (relayRStr W mb)).run (2 * W + 1)
                 ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).right⟩).state,
            ((leftBy (2 * W + 1)).run (i - (2 * W + 1 + 1))
              ⟨(leftBy (2 * W + 1)).start,
               ((fillW (2 * W + 1) (relayRStr W mb)).run (2 * W + 1)
                 ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).left,
               ((fillW (2 * W + 1) (relayRStr W mb)).run (2 * W + 1)
                 ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).head,
               ((fillW (2 * W + 1) (relayRStr W mb)).run (2 * W + 1)
                 ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).right⟩).left,
            ((leftBy (2 * W + 1)).run (i - (2 * W + 1 + 1))
              ⟨(leftBy (2 * W + 1)).start,
               ((fillW (2 * W + 1) (relayRStr W mb)).run (2 * W + 1)
                 ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).left,
               ((fillW (2 * W + 1) (relayRStr W mb)).run (2 * W + 1)
                 ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).head,
               ((fillW (2 * W + 1) (relayRStr W mb)).run (2 * W + 1)
                 ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).right⟩).head,
            ((leftBy (2 * W + 1)).run (i - (2 * W + 1 + 1))
              ⟨(leftBy (2 * W + 1)).start,
               ((fillW (2 * W + 1) (relayRStr W mb)).run (2 * W + 1)
                 ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).left,
               ((fillW (2 * W + 1) (relayRStr W mb)).run (2 * W + 1)
                 ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).head,
               ((fillW (2 * W + 1) (relayRStr W mb)).run (2 * W + 1)
                 ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).right⟩).right⟩ := by
      rw [TM.run_add]
      rw [show 2 * W + 1 + 1 = (2 * W + 1) + 1 from rfl, TM.run_succ (n := 2 * W + 1),
        TM.seq_run_inl_from (M := fillW (2 * W + 1) (relayRStr W mb))
          (N := leftBy (2 * W + 1)) _ (2 * W + 1)
          (fun j hj => relayR_fill_noHalt W mb L a R j (by omega)), hacc]
      rw [TM.seq_step_accept (M := fillW (2 * W + 1) (relayRStr W mb))
        (N := leftBy (2 * W + 1)) _ _ _]
      rw [TM.seq_run_inr (M := fillW (2 * W + 1) (relayRStr W mb)) (N := leftBy (2 * W + 1))
        (hbl := rfl) _ _ _ (i - (2 * W + 1 + 1))
        (fun j hj => leftBy_run_state_any (2 * W + 1) j (by omega) _ _ _)]
    rw [show i = (2 * W + 1 + 1) + (i - (2 * W + 1 + 1)) from hi2, hst]
    have hno := leftBy_run_state_any (2 * W + 1) (i - (2 * W + 1 + 1)) hj
      ((fillW (2 * W + 1) (relayRStr W mb)).run (2 * W + 1)
        ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).left
      ((fillW (2 * W + 1) (relayRStr W mb)).run (2 * W + 1)
        ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).head
      ((fillW (2 * W + 1) (relayRStr W mb)).run (2 * W + 1)
        ⟨(0 : Fin (2 * W + 1 + 2)), L, a, R⟩).right
    exact ⟨fun hcon => hno.1 (Sum.inr.inj hcon), fun hcon => hno.2 (Sum.inr.inj hcon)⟩

theorem relayL_noHalt (W : ℕ) (L : List ΓL) (a : ΓL) (R : List ΓL) :
    ∀ i < 2 * W + 5,
      ((relayL W).run i ⟨Sum.inl (0 : Fin (W + 2 + 2)), L, a, R⟩).state
          ≠ (relayL W).accept
      ∧ ((relayL W).run i ⟨Sum.inl (0 : Fin (W + 2 + 2)), L, a, R⟩).state
          ≠ (relayL W).reject := by
  intro i hi
  simp only [relayL]
  by_cases h1 : i < W + 2 + 1
  · have hst : ((fillL (W + 2) (relayLStr W)).seq (rightBy (W + 2))).run i
        ⟨Sum.inl (0 : Fin (W + 2 + 2)), L, a, R⟩
        = ⟨Sum.inl ((fillL (W + 2) (relayLStr W)).run i
              ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).state,
            ((fillL (W + 2) (relayLStr W)).run i
              ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).left,
            ((fillL (W + 2) (relayLStr W)).run i
              ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).head,
            ((fillL (W + 2) (relayLStr W)).run i
              ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).right⟩ :=
      TM.seq_run_inl_from (M := fillL (W + 2) (relayLStr W)) (N := rightBy (W + 2)) _ i
        (fun j hj => relayL_fill_noHalt W L a R j (by omega))
    rw [hst]
    exact ⟨fun hcon => Sum.inl_ne_inr hcon, fun hcon => Sum.inl_ne_inr hcon⟩
  · have hi2 : i = (W + 2 + 1) + (i - (W + 2 + 1)) := by omega
    have hj : i - (W + 2 + 1) < W + 2 := by omega
    have hacc : ((fillL (W + 2) (relayLStr W)).run (W + 2)
        ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).state
        = (fillL (W + 2) (relayLStr W)).accept := by
      refine Fin.ext ?_
      show ((fillL (W + 2) (relayLStr W)).run (W + 2)
        ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).state.val = W + 2
      have h0 : (0 : Fin (W + 2 + 2)).val = 0 := rfl
      have hge := PvsNP.StepBridge.fillL_state_ge (W + 2) (relayLStr W) (W + 2)
        (0 : Fin (W + 2 + 2)) L a R (by simp)
      rw [hge, h0, Nat.zero_add]
    have hst : ((fillL (W + 2) (relayLStr W)).seq (rightBy (W + 2))).run
        ((W + 2 + 1) + (i - (W + 2 + 1)))
        ⟨Sum.inl (0 : Fin (W + 2 + 2)), L, a, R⟩
        = ⟨Sum.inr ((rightBy (W + 2)).run (i - (W + 2 + 1))
              ⟨(rightBy (W + 2)).start,
               ((fillL (W + 2) (relayLStr W)).run (W + 2)
                 ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).left,
               ((fillL (W + 2) (relayLStr W)).run (W + 2)
                 ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).head,
               ((fillL (W + 2) (relayLStr W)).run (W + 2)
                 ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).right⟩).state,
            ((rightBy (W + 2)).run (i - (W + 2 + 1))
              ⟨(rightBy (W + 2)).start,
               ((fillL (W + 2) (relayLStr W)).run (W + 2)
                 ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).left,
               ((fillL (W + 2) (relayLStr W)).run (W + 2)
                 ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).head,
               ((fillL (W + 2) (relayLStr W)).run (W + 2)
                 ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).right⟩).left,
            ((rightBy (W + 2)).run (i - (W + 2 + 1))
              ⟨(rightBy (W + 2)).start,
               ((fillL (W + 2) (relayLStr W)).run (W + 2)
                 ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).left,
               ((fillL (W + 2) (relayLStr W)).run (W + 2)
                 ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).head,
               ((fillL (W + 2) (relayLStr W)).run (W + 2)
                 ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).right⟩).head,
            ((rightBy (W + 2)).run (i - (W + 2 + 1))
              ⟨(rightBy (W + 2)).start,
               ((fillL (W + 2) (relayLStr W)).run (W + 2)
                 ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).left,
               ((fillL (W + 2) (relayLStr W)).run (W + 2)
                 ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).head,
               ((fillL (W + 2) (relayLStr W)).run (W + 2)
                 ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).right⟩).right⟩ := by
      rw [TM.run_add]
      rw [show W + 2 + 1 = (W + 2) + 1 from rfl, TM.run_succ (n := W + 2),
        TM.seq_run_inl_from (M := fillL (W + 2) (relayLStr W)) (N := rightBy (W + 2)) _ (W + 2)
          (fun j hj => relayL_fill_noHalt W L a R j (by omega)), hacc]
      rw [TM.seq_step_accept (M := fillL (W + 2) (relayLStr W)) (N := rightBy (W + 2)) _ _ _]
      rw [TM.seq_run_inr (M := fillL (W + 2) (relayLStr W)) (N := rightBy (W + 2)) (hbl := rfl)
        _ _ _ (i - (W + 2 + 1)) (fun j hj => rightBy_run_state (W + 2) j (by omega) _ _ _)]
    rw [show i = (W + 2 + 1) + (i - (W + 2 + 1)) from hi2, hst]
    have hno := rightBy_run_state (W + 2) (i - (W + 2 + 1)) hj
      ((fillL (W + 2) (relayLStr W)).run (W + 2)
        ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).left
      ((fillL (W + 2) (relayLStr W)).run (W + 2)
        ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).head
      ((fillL (W + 2) (relayLStr W)).run (W + 2)
        ⟨(0 : Fin (W + 2 + 2)), L, a, R⟩).right
    exact ⟨fun hcon => hno.1 (Sum.inr.inj hcon), fun hcon => hno.2 (Sum.inr.inj hcon)⟩

/-! ## 7. 步数与复合机 -/

/-- 六段 ▸ 写回的步数（`sixWrite_run` 的口径）。 -/
def sixSteps (W mb nA kn : ℕ) : ℕ :=
  bridgeSteps W nA kn + 1 + (writeBackSteps W mb + 1 + (W + 2))

/-- 整趟步数。 -/
def whole2Steps (W mb nA kn : ℕ) : ℕ :=
  (W + 1) + 1 + ((4 * W + 3) + 1 + ((2 * W + 5) + 1 + sixSteps W mb nA kn))

/-- **整趟机**：`readHdr(navR) ▸ relayR ▸ relayL ▸ sixWrite`（右结合）。 -/
def whole2 (W mb mn kb kn nA a : ℕ) :
    TM (Fin 3 ⊕ ((Fin (2 * W + 1 + 2) ⊕ Fin (2 * W + 1 + 2)) ⊕
      ((Fin (W + 2 + 2) ⊕ Fin (W + 2 + 2)) ⊕ (Qbr W kn nA ⊕ ((Fin 4 ⊕ Fin 10) ⊕ Fin 4))))) ΓL :=
  navR.seq ((relayR W mb).seq ((relayL W).seq (sixWrite W mb mn kb kn nA a)))

/-! ## 7b. `navR` 那一整段的不停机（照 `leftBy_run_state_any` 的口径）

`navR` 的状态**不随步数增长**（停在 `0` 直到撞 `s`），所以能给的只有「不撞两个出口」
（`= i` 那一版是假的，NOTES §4b 的那条写法要按这个修）。 -/

/-- **`navR_noHalt`**：`readHdr` 那 `|Xs|+2` 步里不撞两个出口。 -/
theorem navR_noHalt (Xs : List ΓL) (hXs : ∀ c ∈ Xs, c ≠ s) (L : List ΓL) (a b : ΓL)
    (ha : a ≠ s) (R : List ΓL) :
    ∀ i < Xs.length + 2,
      (navR.run i ⟨(0 : Fin 3), L, a, Xs ++ s :: (b :: R)⟩).state ≠ navR.accept
      ∧ (navR.run i ⟨(0 : Fin 3), L, a, Xs ++ s :: (b :: R)⟩).state ≠ navR.reject :=
  fun i hi => navR_run_state Xs hXs L a b ha R i hi

#print axioms PvsNP.Whole2.navR_noHalt
#print axioms PvsNP.Whole2.hdrRight_length
#print axioms PvsNP.Whole2.leftBy_run_state_any
#print axioms PvsNP.Whole2.relayR_noHalt
#print axioms PvsNP.Whole2.relayL_noHalt

end Whole2
end PvsNP
