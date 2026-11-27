/-
# G6：`DSPACEStrict ⊆ OracleP codeOracle2`

把 `CodePrinter` 的那台打印机（守卫 ▸ 链 ▸ 常数尾）当成真正的时间判定机用：

* 非空输入：守卫一步 ▸ 链+尾跑到底停在询问态（缓冲 = `codeQuery s x blkL.length`）▸
  oracle 答一步进接受/拒绝态。链的长度上界 `chainBudgetPoly` 给多项式时间界。
* 空输入：守卫一步直接按 `acceptsInSpace s.M [] (0^d + d)` 落接受/拒绝。
* 语义靠 `codeOracle2_codeQuery`（点值等式）+ `acceptsInSpace_eq_of_le_of_halts`
  （`HaltsInSpace` 下预算调大不改结论）把链吐出的预算 `blkL.length` 换回
  `|x|^d + d`。

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/

import PvsNP.CodeOracleRoute
import PvsNP.CodePrinter
import PvsNP.CountedChain
import PvsNP.BudgetGap
import PvsNP.ClockStrict
import PvsNP.CountedChainFin

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

namespace PvsNP

open Polynomial

/-! ## §1 内层机（链 ▸ 常数尾）的询问态形状 -/

/-- 内层机的询问态 ≠ 接受态。 -/
theorem codePrinterInner_ask_ne_accept (s : SpaceDecider) :
    (codePrinterInner s).ask ≠ (codePrinterInner s).accept := by
  intro h
  have hv : (codeTail s).length = (codeTail s).length + 1 :=
    congrArg Fin.val (Sum.inr.inj h)
  omega

/-- 内层机的询问态 ≠ 拒绝态。 -/
theorem codePrinterInner_ask_ne_reject (s : SpaceDecider) :
    (codePrinterInner s).ask ≠ (codePrinterInner s).reject := by
  intro h
  have hv : (codeTail s).length = (codeTail s).length + 2 :=
    congrArg Fin.val (Sum.inr.inj h)
  omega

/-- 内层机的接受态 ≠ 拒绝态。 -/
theorem codePrinterInner_accept_ne_reject (s : SpaceDecider) :
    (codePrinterInner s).accept ≠ (codePrinterInner s).reject := by
  intro h
  have hv : (codeTail s).length + 1 = (codeTail s).length + 2 :=
    congrArg Fin.val (Sum.inr.inj h)
  omega

theorem codePrinterInner_yes (s : SpaceDecider) :
    (codePrinterInner s).yes = (codePrinterInner s).accept := rfl

theorem codePrinterInner_no (s : SpaceDecider) :
    (codePrinterInner s).no = (codePrinterInner s).reject := rfl

/-- 外层机的接受态 = 内层接受态抬进 `Sum.inr`。 -/
theorem codePrinterOTM_accept (s : SpaceDecider) :
    (codePrinterOTM s).accept = Sum.inr (codePrinterInner s).accept := rfl

/-- 外层机的拒绝态 = 内层拒绝态抬进 `Sum.inr`。 -/
theorem codePrinterOTM_reject (s : SpaceDecider) :
    (codePrinterOTM s).reject = Sum.inr (codePrinterInner s).reject := rfl

/-- 询问态那一步：吃 oracle 答案，进接受/拒绝态。 -/
theorem codePrinterInner_ostep_ask (s : SpaceDecider) (O : List Bool → Bool)
    (c : OCfg (QI s) Γ₅) (hst : c.cfg.state = (codePrinterInner s).ask) :
    (codePrinterInner s).ostep O c =
      ⟨{ c.cfg with
          state := if O c.buf = true then (codePrinterInner s).accept
            else (codePrinterInner s).reject }, []⟩ := by
  have hnh : ¬ (codePrinterInner s).toTM.halted c.cfg := by
    intro h
    rcases h with h | h
    · exact codePrinterInner_ask_ne_accept s (hst.symm.trans h)
    · exact codePrinterInner_ask_ne_reject s (hst.symm.trans h)
  simp only [OTM.ostep, if_neg hnh, if_pos hst, OTM.answer,
    codePrinterInner_yes, codePrinterInner_no]

/-! ## §2 `codePrinterInner_run` 的加强版（多带一条块长等式） -/

/-- **链 + 常数尾**：非空位块 ⇒ 停在询问态，缓冲 = `pre ++ codeQuery s x blkL.length`；
**块长恰是 `padLen (s.d+1) |ys|`**（`|x| = 1` 时接预算要用）。 -/
theorem codePrinterInner_run_pad (s : SpaceDecider) (ys : List Γ₅) (hne : ys ≠ [])
    (hnz : ∀ g ∈ ys, g ≠ 0) (pre : List Bool) :
    ∃ K ≤ chainQueryBudget (s.d + 1) ys.length + (codeTail s).length + 1, ∃ blkL : List Γ₅,
      (codePrinterInner s).orun (fun _ => false) K
          (OSeq.embL (Q₂ := Fin ((codeTail s).length + 3)) (start7 ys pre (s.d + 1))) =
        OSeq.embR (Q₁ := QsC (s.d + 1)) (Q₂ := Fin ((codeTail s).length + 3))
          (⟨⟨(codeEmitOTM (codeTail s)).ask, blkL.reverse ++ [0], 0, []⟩,
            pre ++ List.replicate ys.length true ++ [false] ++ ys.map bitOf
              ++ List.replicate blkL.length true ++ [false] ++ codeTail s⟩ :
            OCfg (Fin ((codeTail s).length + 3)) Γ₅) ∧
      (∀ h ∈ blkL, h ≠ 0) ∧ blkL.length = padLen (s.d + 1) ys.length ∧
      ys.length ^ (s.d + 1) ≤ blkL.length := by
  classical
  set O : List Bool → Bool := fun _ => false with hO
  set d := s.d + 1 with hd
  set C := codeTail s with hC
  set E8 : OCfg (QsC d) Γ₅ := start7 ys pre d with hE8
  set buf2 : List Bool :=
    pre ++ List.replicate ys.length true ++ [false] ++ ys.map bitOf with hbuf2
  have hd1 : 1 ≤ d := by omega
  have hstep : ∀ c : OCfg (QI s) Γ₅,
      (codePrinterInner s).ostep O c
        = (OTM.oseq (queryChainOTM d) (codeEmitOTM C)).ostep O c := fun c => rfl
  have horun : ∀ (K : ℕ) (c : OCfg (QI s) Γ₅),
      (codePrinterInner s).orun O K c
        = (OTM.oseq (queryChainOTM d) (codeEmitOTM C)).orun O K c := by
    intro K
    induction K with
    | zero => intro c; rfl
    | succ k ih =>
      intro c
      show (codePrinterInner s).orun O k ((codePrinterInner s).ostep O c)
        = (OTM.oseq (queryChainOTM d) (codeEmitOTM C)).orun O k
            ((OTM.oseq (queryChainOTM d) (codeEmitOTM C)).ostep O c)
      rw [hstep]
      exact ih _
  obtain ⟨K8, hK8, blkL, h8, hnb, hpadl, hge2⟩ :=
    ChainProof.chain_to_query_bounded ys hne hnz pre d hd1
  have hB8 : (queryChainOTM d).orun O K8 E8 =
      OSeq.embR (Q₁ := QsB d) (Q₂ := Fin 7)
        (⟨⟨⟨4, by decide⟩, blkL.reverse ++ [0], 0, []⟩,
          buf2 ++ List.replicate blkL.length true ++ [false]⟩ : OCfg (Fin 7) Γ₅) := by
    rw [hE8]
    exact h8
  have hGood8 : OTM.Good O (queryChainOTM d) E8 K8 := by
    refine OTM.good_of_endpoint_ask (M := queryChainOTM d) (O := O) ?_ ?_ rfl rfl ?_
    · intro h
      have h4 : (⟨4, by decide⟩ : Fin 7) = ⟨5, by decide⟩ := Sum.inr.inj h
      exact absurd (congrArg Fin.val h4) (by simp)
    · intro h
      have h6 : (⟨4, by decide⟩ : Fin 7) = ⟨6, by decide⟩ := Sum.inr.inj h
      exact absurd (congrArg Fin.val h6) (by simp)
    · rw [hB8]; rfl
  have h9 := OSeqProof.run_oseq (M := queryChainOTM d) (N := codeEmitOTM C) (hbl := rfl) O E8 K8
    hGood8 (by rw [hB8]; rfl) C.length
  have hemit : (codeEmitOTM C).orun O C.length
      (⟨⟨(codeEmitOTM C).start, blkL.reverse ++ [0], (0 : Γ₅), []⟩,
        buf2 ++ List.replicate blkL.length true ++ [false]⟩ : OCfg (Fin (C.length + 3)) Γ₅) =
      (⟨⟨(codeEmitOTM C).ask, blkL.reverse ++ [0], (0 : Γ₅), []⟩,
        buf2 ++ List.replicate blkL.length true ++ [false] ++ C⟩ :
        OCfg (Fin (C.length + 3)) Γ₅) :=
    codeEmit_run C O (buf2 ++ List.replicate blkL.length true ++ [false])
      (blkL.reverse ++ [0]) 0 []
  refine ⟨K8 + 1 + C.length, by
    show K8 + 1 + C.length ≤ chainQueryBudget d ys.length + C.length + 1
    omega, blkL, ?_, hnb, hpadl, hge2⟩
  calc (codePrinterInner s).orun O (K8 + 1 + C.length)
        (OSeq.embL (Q₂ := Fin (C.length + 3)) E8)
      = (OTM.oseq (queryChainOTM d) (codeEmitOTM C)).orun O (K8 + 1 + C.length)
          (OSeq.embL (Q₂ := Fin (C.length + 3)) E8) := horun _ _
    _ = OSeq.embR (Q₁ := QsC d) (Q₂ := Fin (C.length + 3))
          (⟨⟨(codeEmitOTM C).ask, blkL.reverse ++ [0], 0, []⟩,
            buf2 ++ List.replicate blkL.length true ++ [false] ++ C⟩ :
            OCfg (Fin (C.length + 3)) Γ₅) := by
          rw [h9, hB8]
          show OSeq.embR (Q₁ := QsC d)
              ((codeEmitOTM C).orun O C.length
                (⟨⟨(codeEmitOTM C).start, blkL.reverse ++ [0], (0 : Γ₅), []⟩,
                  buf2 ++ List.replicate blkL.length true ++ [false]⟩ :
                  OCfg (Fin (C.length + 3)) Γ₅)) = _
          rw [hemit]

/-! ## §3 非空输入：打印机跑到停机并给出语义 -/

/-- 守卫一步（非空输入）之后就是内层机的起点。 -/
theorem codePrinterOTM_guard_to_inner (s : SpaceDecider) (b : Bool) (bs : List Bool) :
    (codePrinterOTM s).orun codeOracle2 1 ((codePrinterOTM s).oinit (b :: bs))
      = cfgInr ((codePrinterInner s).oinit (b :: bs)) := by
  rw [OTM.orun_succ]
  simp only [OTM.orun]
  rw [codePrinterOTM_oinit_cons,
    codePrinterOTM_guard_nonempty s codeOracle2 _ _ _ (by cases b <;> simp [c1, cX])]
  simp only [cfgInr, OTM.oinit, TM.init, codePrinterInner, OTM.oseq]

/-- **非空输入**：打印机在多项式步内停机；接受 ⟺ 链吐出的预算下 `s.M` 接受。 -/
theorem codePrinterOTM_halts_cons (s : SpaceDecider) (b : Bool) (bs : List Bool) :
    ∃ K S : ℕ,
      K ≤ chainQueryBudget (s.d + 1) (b :: bs).length + (2 * (codeTail s).length + 4) ∧
      (codePrinterOTM s).toTM.halted
        ((codePrinterOTM s).orun codeOracle2 K ((codePrinterOTM s).oinit (b :: bs))).cfg ∧
      (((codePrinterOTM s).orun codeOracle2 K ((codePrinterOTM s).oinit (b :: bs))).cfg.state
          = (codePrinterOTM s).accept ↔ acceptsInSpace s.M (b :: bs) S = true) ∧
      (b :: bs).length ^ s.d + s.d ≤ S := by
  classical
  obtain ⟨K0, hK0, blkL, hrun, -, hpadl, -⟩ :=
    codePrinterInner_run_pad s (blkOf (b :: bs)) (by simp [blkOf]) (blkOf_ne_zero _) []
  have hK0' : K0 ≤ chainQueryBudget (s.d + 1) (b :: bs).length + (codeTail s).length + 1 := by
    rw [blkOf_length] at hK0
    exact hK0
  -- 假 oracle 跑到底 → `Good`
  have hGood : OTM.Good (fun _ => false) (codePrinterInner s)
      (OSeq.embL (Q₂ := Fin ((codeTail s).length + 3))
        (start7 (blkOf (b :: bs)) [] (s.d + 1))) K0 := by
    refine OTM.good_of_endpoint_ask (M := codePrinterInner s) (O := fun _ => false)
      (codePrinterInner_ask_ne_accept s) (codePrinterInner_ask_ne_reject s) rfl rfl ?_
    rw [hrun]; rfl
  -- 搬到真 oracle
  have hcongr := OTM.orun_congr_of_good (codePrinterInner s) (fun _ => false) codeOracle2 K0 _
    hGood
  have hrun2 : (codePrinterInner s).orun codeOracle2 K0 ((codePrinterInner s).oinit (b :: bs))
      = OSeq.embR (Q₁ := QsC (s.d + 1)) (Q₂ := Fin ((codeTail s).length + 3))
          (⟨⟨(codeEmitOTM (codeTail s)).ask, blkL.reverse ++ [0], 0, []⟩,
            ([] : List Bool) ++ List.replicate (blkOf (b :: bs)).length true ++ [false]
              ++ (blkOf (b :: bs)).map bitOf ++ List.replicate blkL.length true ++ [false]
              ++ codeTail s⟩ : OCfg (Fin ((codeTail s).length + 3)) Γ₅) := by
    rw [codePrinterInner_oinit_cons s b bs, ← hcongr]
    exact hrun
  have hbuf : (([] : List Bool) ++ List.replicate (blkOf (b :: bs)).length true ++ [false]
      ++ (blkOf (b :: bs)).map bitOf ++ List.replicate blkL.length true ++ [false]
      ++ codeTail s) = codeQuery s (b :: bs) blkL.length := by
    rw [map_bitOf_blkOf, blkOf_length]
    simp [codeQuery, CodeBits.unary]
  -- 内层机答一步
  have hstepInner :
      (codePrinterInner s).orun codeOracle2 (K0 + 1) ((codePrinterInner s).oinit (b :: bs))
        = (⟨⟨if codeOracle2 (codeQuery s (b :: bs) blkL.length) = true
                then (codePrinterInner s).accept else (codePrinterInner s).reject,
              blkL.reverse ++ [0], 0, []⟩, []⟩ : OCfg (QI s) Γ₅) := by
    rw [OTM.orun_succ, hrun2, codePrinterInner_ostep_ask s codeOracle2 _ (by rfl)]
    simp only [hbuf, OSeq.embR]
  -- 外层机：守卫 1 步 + 内层 `K0+1` 步
  have hT : (codePrinterOTM s).orun codeOracle2 (K0 + 2) ((codePrinterOTM s).oinit (b :: bs))
      = cfgInr ((codePrinterInner s).orun codeOracle2 (K0 + 1)
          ((codePrinterInner s).oinit (b :: bs))) := by
    have h1 : (codePrinterOTM s).orun codeOracle2 (K0 + 2) ((codePrinterOTM s).oinit (b :: bs))
        = (codePrinterOTM s).orun codeOracle2 (K0 + 1)
            ((codePrinterOTM s).orun codeOracle2 1 ((codePrinterOTM s).oinit (b :: bs))) := by
      have h2 := OTM.orun_add (codePrinterOTM s) codeOracle2 1 (K0 + 1)
        ((codePrinterOTM s).oinit (b :: bs))
      rwa [show 1 + (K0 + 1) = K0 + 2 from by omega] at h2
    rw [h1, codePrinterOTM_guard_to_inner, codePrinterOTM_orun_inr]
  have hfin : cfgInr ((codePrinterInner s).orun codeOracle2 (K0 + 1)
        ((codePrinterInner s).oinit (b :: bs)))
      = (⟨⟨Sum.inr (if codeOracle2 (codeQuery s (b :: bs) blkL.length) = true
              then (codePrinterInner s).accept else (codePrinterInner s).reject),
            blkL.reverse ++ [0], 0, []⟩, []⟩ : OCfg (QP s) Γ₅) := by
    rw [hstepInner]; rfl
  have hSge : (b :: bs).length ^ s.d + s.d ≤ blkL.length := by
    rw [hpadl, blkOf_length]
    exact pow_add_le_padLen_succ s.d (b :: bs).length (by simp)
  refine ⟨K0 + 2, blkL.length, by omega, ?_, ?_, hSge⟩
  · rw [hT, hfin]
    simp only [TM.halted, codePrinterOTM_accept, codePrinterOTM_reject]
    by_cases hq : codeOracle2 (codeQuery s (b :: bs) blkL.length) = true
    · exact Or.inl (by rw [if_pos hq])
    · exact Or.inr (by rw [if_neg hq])
  · rw [hT, hfin, codePrinterOTM_accept]
    simp only [codeOracle2_codeQuery]
    by_cases hq : acceptsInSpace s.M (b :: bs) blkL.length = true
    · rw [if_pos hq]
      exact ⟨fun _ => hq, fun _ => rfl⟩
    · rw [if_neg hq]
      exact ⟨fun h => absurd (Sum.inr.inj h).symm (codePrinterInner_accept_ne_reject s),
        fun h => absurd h hq⟩

/-! ## §4 时间界多项式 -/

/-- 打印机的时间界多项式。 -/
noncomputable def codePrinterPoly (s : SpaceDecider) : ℕ[X] :=
  (ChainProof.chainBudgetPoly (s.d + 1) 0 + Polynomial.C (2 * (codeTail s).length + 4))
    * (Polynomial.X + 1) + Polynomial.C 1

theorem codePrinterPoly_eval_zero (s : SpaceDecider) : 1 ≤ (codePrinterPoly s).eval 0 := by
  have h1 : (codePrinterPoly s).eval 0
      = ((ChainProof.chainBudgetPoly (s.d + 1) 0).eval 0 + (2 * (codeTail s).length + 4))
          * (0 + 1) + 1 := by
    simp [codePrinterPoly]
  omega

theorem codePrinterPoly_eval_ge (s : SpaceDecider) (n : ℕ) (hn : 1 ≤ n) :
    (ChainProof.chainBudgetPoly (s.d + 1) 0).eval n + (2 * (codeTail s).length + 4)
      ≤ (codePrinterPoly s).eval n := by
  have h1 : (codePrinterPoly s).eval n
      = ((ChainProof.chainBudgetPoly (s.d + 1) 0).eval n + (2 * (codeTail s).length + 4))
          * (n + 1) + 1 := by
    simp [codePrinterPoly]
  rw [h1]
  have h2 : ((ChainProof.chainBudgetPoly (s.d + 1) 0).eval n + (2 * (codeTail s).length + 4)) * 1
      ≤ ((ChainProof.chainBudgetPoly (s.d + 1) 0).eval n + (2 * (codeTail s).length + 4)) * (n + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- 链上预算 ≤ 多项式（`n ≥ 1`）。 -/
theorem chainQueryBudget_le_codePrinterPoly (s : SpaceDecider) (n : ℕ) (hn : 1 ≤ n) :
    chainQueryBudget (s.d + 1) n + (2 * (codeTail s).length + 4)
      ≤ (codePrinterPoly s).eval n := by
  have hd1 : 1 ≤ s.d + 1 := by omega
  have h1 : chainBudget (s.d + 1) 0 n ≤ (ChainProof.chainBudgetPoly (s.d + 1) 0).eval n :=
    ChainProof.chainBudget_le_poly (s.d + 1) 0 n hd1 hn
  have h2 : chainBudget (s.d + 1) 0 n = chainQueryBudget (s.d + 1) n + 4 := by
    unfold chainBudget; omega
  have h3 := codePrinterPoly_eval_ge s n hn
  omega

/-! ## §5 打印机是 `codeOracle2` 的时间判定机 -/

theorem codePrinterOTM_decidesInTime (s : SpaceDecider) (L : Language)
    (hs : InSpaceStrictly s.M L (fun n => n ^ s.d + s.d)) :
    ODecidesInTime (codePrinterOTM s) codeOracle2 L
      (fun n => (codePrinterPoly s).eval n) := by
  classical
  intro x
  cases x with
  | nil =>
    have hstep : (codePrinterOTM s).orun codeOracle2 1 ((codePrinterOTM s).oinit []) =
        (⟨⟨Sum.inr (if acceptsInSpace s.M [] (0 ^ s.d + s.d)
              then (codePrinterInner s).accept else (codePrinterInner s).reject),
            [], (0 : Γ₅), []⟩, []⟩ : OCfg (QP s) Γ₅) := by
      rw [OTM.orun_succ, codePrinterOTM_oinit_nil]
      exact codePrinterOTM_guard_empty s codeOracle2 [] []
    have hhalt : (codePrinterOTM s).toTM.halted
        ((codePrinterOTM s).orun codeOracle2 1 ((codePrinterOTM s).oinit [])).cfg := by
      rw [hstep]
      simp only [TM.halted, codePrinterOTM_accept, codePrinterOTM_reject]
      by_cases hacc : acceptsInSpace s.M [] (0 ^ s.d + s.d) = true
      · exact Or.inl (by rw [if_pos hacc])
      · exact Or.inr (by rw [if_neg hacc])
    have hT1 : 1 ≤ (codePrinterPoly s).eval ([] : List Bool).length :=
      codePrinterPoly_eval_zero s
    have hT : (codePrinterOTM s).orun codeOracle2 ((codePrinterPoly s).eval ([] : List Bool).length)
          ((codePrinterOTM s).oinit [])
        = (codePrinterOTM s).orun codeOracle2 1 ((codePrinterOTM s).oinit []) := by
      have h1 := OTM.orun_add (codePrinterOTM s) codeOracle2 1
        ((codePrinterPoly s).eval ([] : List Bool).length - 1) ((codePrinterOTM s).oinit [])
      rw [Nat.add_sub_of_le hT1] at h1
      rw [h1, OTM.orun_of_halted (M := codePrinterOTM s) (O := codeOracle2) hhalt]
    refine ⟨?_, ?_⟩
    · rw [hT]; exact hhalt
    · rw [hT, hstep, codePrinterOTM_accept]
      by_cases hacc : acceptsInSpace s.M [] (0 ^ s.d + s.d) = true
      · rw [if_pos hacc]
        exact ⟨fun _ => (hs []).2.mpr (by simpa using hacc), fun _ => rfl⟩
      · rw [if_neg hacc]
        exact ⟨fun h => absurd (Sum.inr.inj h).symm (codePrinterInner_accept_ne_reject s),
          fun hmem => absurd (by simpa using ((hs []).2.mp hmem)) hacc⟩
  | cons b bs =>
    obtain ⟨K, S, hK, hhalt, hiff, hSge⟩ := codePrinterOTM_halts_cons s b bs
    have hn1 : 1 ≤ (b :: bs).length := by simp
    have hKle : K ≤ (codePrinterPoly s).eval (b :: bs).length :=
      le_trans hK (chainQueryBudget_le_codePrinterPoly s _ hn1)
    have hT : (codePrinterOTM s).orun codeOracle2 ((codePrinterPoly s).eval (b :: bs).length)
          ((codePrinterOTM s).oinit (b :: bs))
        = (codePrinterOTM s).orun codeOracle2 K ((codePrinterOTM s).oinit (b :: bs)) := by
      have h1 := OTM.orun_add (codePrinterOTM s) codeOracle2 K
        ((codePrinterPoly s).eval (b :: bs).length - K) ((codePrinterOTM s).oinit (b :: bs))
      rw [Nat.add_sub_of_le hKle] at h1
      rw [h1, OTM.orun_of_halted (M := codePrinterOTM s) (O := codeOracle2) hhalt]
    refine ⟨?_, ?_⟩
    · rw [hT]; exact hhalt
    · rw [hT, hiff]
      obtain ⟨c', hrun', hhalt'⟩ := (hs (b :: bs)).1
      have haccEq : acceptsInSpace s.M (b :: bs) S
          = acceptsInSpace s.M (b :: bs) ((b :: bs).length ^ s.d + s.d) :=
        acceptsInSpace_eq_of_le_of_halts s.M (b :: bs) hSge hrun' hhalt'
      rw [haccEq]
      exact ((hs (b :: bs)).2).symm

/-! ## §6 主定理 -/

theorem DSPACEStrict_subset_OracleP_codeOracle2 : DSPACEStrict ⊆ OracleP codeOracle2 := by
  rintro L ⟨s, hs⟩
  have hdec := codePrinterOTM_decidesInTime s L hs
  let e : QP s ≃ Fin (Fintype.card (QP s)) := Fintype.equivFin (QP s)
  refine ⟨Fintype.card (QP s), 5, OTM.reindex e (codePrinterOTM s), codePrinterPoly s, ?_⟩
  have h5 : Γ₅ = Fin 5 := rfl
  rw [← h5] at *
  exact ODecidesInTime.reindex e (codePrinterOTM s) codeOracle2 L
    (fun n => (codePrinterPoly s).eval n) hdec

end PvsNP

#print axioms PvsNP.codePrinterInner_run_pad
#print axioms PvsNP.codePrinterOTM_halts_cons
#print axioms PvsNP.DSPACEStrict_subset_OracleP_codeOracle2
