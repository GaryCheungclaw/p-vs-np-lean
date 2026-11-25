import PvsNP.CountedPadPoly
import PvsNP.Chain6

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

/-!
# 整链预算：`satTagOTM` 的显式步数

`CountedPadPoly` 已经把 pad 段压成多项式形状。这里把九段（`emit ▸ stepL ▸ bitsEmit ▸
stepL ▸ rwToStart ▸ prep ▸ pad ▸ padQuery ▸ tagEmit`）的步数从头到尾加出来：

* `chainBudget d i n` —— 九段的闭式和；
* `satTagOTM_halts_budget` —— 询问那一步的步数也压在 `chainBudget` 里且仍是多项式形状。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

open Polynomial

namespace TM

/-- **停机后唯一**：同一台机从同一格局出发，两个已停机的终点必相同。 -/
theorem run_halted_unique {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {c ca cb : Cfg Q Γ}
    {a b : ℕ} (ha : M.run a c = ca) (hha : M.halted ca)
    (hb : M.run b c = cb) (hhb : M.halted cb) : ca = cb := by
  rcases le_total a b with hle | hle
  · have hsub : a + (b - a) = b := Nat.add_sub_of_le hle
    have h1 : M.run b c = M.run (b - a) ca := by
      calc M.run b c = M.run (a + (b - a)) c := by rw [hsub]
        _ = M.run (b - a) (M.run a c) := TM.run_add (M := M) a (b - a) c
        _ = M.run (b - a) ca := by rw [ha]
    rw [h1, TM.run_of_halted (M := M) hha] at hb
    exact hb
  · have hsub : b + (a - b) = a := Nat.add_sub_of_le hle
    have h1 : M.run a c = M.run (a - b) cb := by
      calc M.run a c = M.run (b + (a - b)) c := by rw [hsub]
        _ = M.run (a - b) (M.run b c) := TM.run_add (M := M) b (a - b) c
        _ = M.run (a - b) cb := by rw [hb]
    rw [h1, TM.run_of_halted (M := M) hhb] at ha
    exact ha.symm

end TM

namespace PowCounted

/-- pow 段的预算（形状版）。 -/
def powShapeBudget (m b : ℕ) : ℕ :=
  m * (2 * PowProof.blk m b * PowProof.blk m b + 11 * PowProof.blk m b + 6)
    + (2 * PowProof.blk m b * PowProof.blk m b + 5 * PowProof.blk m b + 3)

/-- **pow 段形状版**：步数 ≤ `powShapeBudget`，终点是「左空、读头空白、右边一整块」，
块长恰好 `2 · blk m b`。 -/
theorem powTM_shape_within (m b : ℕ) :
    ∃ k ≤ powShapeBudget m b, ∃ blkL : List Γ₅,
      powTM.run k (PowProof.Pcfg m b 0) =
        (Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨6, by decide⟩ [] (0 : Γ₅) (blkL ++ [(0 : Γ₅)])) ∧
      (∀ h ∈ blkL, h ≠ 0) ∧ blkL.length = 2 * PowProof.blk m b := by
  obtain ⟨blkS, hreach, hnb, hlen⟩ := PowProof.finish_shape (PowProof.blk m b)
  have hreach' := PowProof.ReachesPow_trans (PowProof.rounds m b) hreach
  obtain ⟨K0, hK0, -⟩ := TM.exists_run_of_reaches powTM hreach'
  obtain ⟨c, hw, hacc, -⟩ := powTM_budget_within m b
  obtain ⟨k, hkle, hkrun, -⟩ := TM.exists_run_within_of_runWithin powTM hw
  have hhaltS : powTM.halted
      (Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨6, by decide⟩ [] (0 : Γ₅) (blkS ++ [(0 : Γ₅)])) :=
    Or.inl rfl
  have hhaltC : powTM.halted c := Or.inl hacc
  have heq := TM.run_halted_unique powTM hK0 hhaltS hkrun hhaltC
  refine ⟨k, hkle, blkS, ?_, hnb, hlen⟩
  rw [hkrun, ← heq]

end PowCounted

/-- `prep` 的余量空白版（带步数）：`|ys| + 3` 步。 -/
theorem prep_run_one_blank_tail_bound (ys : List Γ₅) (hne : ys ≠ []) (hn : ∀ g ∈ ys, g ≠ 0) :
    ∃ k ≤ ys.length + 3, prepTM.run k ⟨⟨0, by decide⟩, [0], ys.headD 0, ys.tail ++ [0]⟩ =
      ⟨⟨3, by decide⟩, List.replicate ys.length c1 ++ [cH], 0, []⟩ := by
  cases ys with
  | nil => exact absurd rfl hne
  | cons g t =>
    have hg : g ≠ (0 : Γ₅) := hn g (by simp)
    simp only [List.headD_cons, List.tail_cons]
    refine ⟨(2 + (g :: t).length) + 1, by simp; omega, ?_⟩
    rw [TM.run_add (M := prepTM) (2 + (g :: t).length) 1 _]
    have hmid : prepTM.run (2 + (g :: t).length) ⟨⟨0, by decide⟩, [0], g, t ++ [0]⟩
        = ⟨⟨2, by decide⟩, List.replicate (g :: t).length c1 ++ [cH], 0, []⟩ := by
      rw [show 2 + (g :: t).length = 2 + (t.length + 1) from rfl,
        TM.run_add (M := prepTM) 2 (t.length + 1) _, PrepProof.step_prep_blank hg (t ++ [0])]
      exact PrepProof.scan_run_tail (g :: t) (by simp) hn [cH]
    rw [hmid, PrepProof.step_done]

namespace PadCounted

/-- **pad 段（形状 + 显式步数）**：`1^n` 跑完接受，步数 ≤ `padBudget d n`，
终点是「左空、读头空白、右边一整块」，块长恰好 `2 · blk (m+2) (n+1)`（所以也 ≥ `n^d`）。 -/
theorem pad_run_shape_bounded (n d : ℕ) (hn : 1 ≤ n) (hd1 : 1 ≤ d) :
    ∃ K ≤ padBudget d n, ∃ blkL : List Γ₅,
      (padChainTM d).run K
        (⟨Sum.inl (⟨0, by omega⟩ : LogQd d),
          List.replicate n c1 ++ cH :: ([] : List Γ₅), (0 : Γ₅), ([] : List Γ₅)⟩ :
          Cfg (LogQd d ⊕ (RenQ ⊕ PowQ)) Γ₅) =
        (⟨Sum.inr (Sum.inr ⟨6, by decide⟩), [], (0 : Γ₅), blkL ++ [(0 : Γ₅)]⟩ :
          Cfg (LogQd d ⊕ (RenQ ⊕ PowQ)) Γ₅) ∧
      (∀ h ∈ blkL, h ≠ 0) ∧ blkL.length = 2 * PowProof.blk (d * (Nat.log 2 n + 1) + 2) (n + 1) ∧
      n ^ d ≤ blkL.length := by
  set m := d * (Nat.log 2 n + 1) with hm_def
  have hm1 : 1 ≤ m := by
    rw [hm_def]
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨k1, hk1le, h1run, h1nh⟩ := TM.exists_run_within_of_runWithin (logTMd d)
    (LogProofD.logTM_halt_shape_within (d := d) n hn hd1)
  obtain ⟨k2, hk2le, h2run, h2nh⟩ := TM.exists_run_within_of_runWithin renTM
    (RenCounted.ren_full_within n m hm1)
  obtain ⟨k3, hk3le, blkL, h3run, h3nb, h3len⟩ := PowCounted.powTM_shape_within (m + 2) (n + 1)
  have hstart : PowProof.Pcfg (m + 2) (n + 1) 0
      = Cfg.mk (Q := PowQ) ⟨0, by decide⟩
          (List.replicate (n + 1) c1 ++ List.replicate (m + 2) cH) 0 [] := by
    simp [PowProof.Pcfg, PowProof.marks]
  have h3run' : powTM.run k3 (Cfg.mk (Q := PowQ) ⟨0, by decide⟩
      (List.replicate (n + 1) c1 ++ List.replicate (m + 2) cH) 0 []) =
      (Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨6, by decide⟩ [] (0 : Γ₅) (blkL ++ [(0 : Γ₅)])) := by
    rw [← hstart]
    exact h3run
  set cRen : Cfg RenQ Γ₅ := Cfg.mk (Q := RenQ) ⟨0, by decide⟩
    (List.replicate n 0 ++ cH :: List.replicate m c1) 0 [] with hcRen
  have h2run' : renTM.run k2 cRen = Cfg.mk (Q := RenQ) ⟨3, by decide⟩
      (List.replicate (n + 1) c1 ++ List.replicate (m + 2) cH) 0 [] := h2run
  have hrenacc : (renTM.run k2 cRen).state = renTM.accept := by
    rw [h2run']; rfl
  have hinner := TM.seq_run_append_cfg_free renTM powTM rfl cRen k2 k3 h2nh hrenacc
  have hlogacc : ((logTMd d).run k1 (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩
      (List.replicate n c1 ++ cH :: ([] : List Γ₅)) 0 [])).state = (logTMd d).accept := by
    rw [h1run]; rfl
  have houter := TM.seq_run_append_cfg_free (logTMd d) (renTM.seq powTM) rfl
    (Cfg.mk (Q := LogQd d) ⟨0, by omega⟩
      (List.replicate n c1 ++ cH :: ([] : List Γ₅)) 0 []) k1 (k2 + 1 + k3) h1nh hlogacc
  dsimp only at houter hinner
  have hfinal : (padChainTM d).run (k1 + 1 + (k2 + 1 + k3))
      (⟨Sum.inl (⟨0, by omega⟩ : LogQd d),
        List.replicate n c1 ++ cH :: ([] : List Γ₅), (0 : Γ₅), ([] : List Γ₅)⟩ :
        Cfg (LogQd d ⊕ (RenQ ⊕ PowQ)) Γ₅) =
      (⟨Sum.inr (Sum.inr ⟨6, by decide⟩), [], (0 : Γ₅), blkL ++ [(0 : Γ₅)]⟩ :
        Cfg (LogQd d ⊕ (RenQ ⊕ PowQ)) Γ₅) := by
    dsimp only [padChainTM]
    rw [houter, h1run]
    rw [← hm_def]
    dsimp only
    rw [show (renTM.seq powTM).start = Sum.inl (⟨0, by decide⟩ : RenQ) from rfl]
    rw [hinner]
    rw [show powTM.start = (⟨0, by decide⟩ : PowQ) from rfl]
    rw [h2run']
    dsimp only
    rw [h3run']
  refine ⟨k1 + 1 + (k2 + 1 + k3), ?_, blkL, hfinal, h3nb, ?_, ?_⟩
  · simp only [padBudget, PowCounted.powShapeBudget] at hk3le ⊢
    rw [← hm_def]
    omega
  · exact h3len
  · rw [h3len]
    have hstep1 : n ^ d ≤ 2 ^ m := by
      rw [hm_def]; exact pow_le_two_pow n d
    have hstep2 : 2 ^ m ≤ (n + 1) * 2 ^ (m + 2) := by
      have hpow : 2 ^ m ≤ 2 ^ (m + 2) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      have hpos : 0 < 2 ^ (m + 2) := Nat.two_pow_pos (m + 2)
      nlinarith
    have hb : PowProof.blk (m + 2) (n + 1) = 2 ^ (m + 2) * (n + 1 + 1) - 1 := rfl
    have hge : (n + 1) * 2 ^ (m + 2) ≤ 2 * PowProof.blk (m + 2) (n + 1) := by
      rw [hb]
      have hpos : 1 ≤ 2 ^ (m + 2) := Nat.two_pow_pos (m + 2)
      have key : (n + 1) * 2 ^ (m + 2) + 2 ≤ 2 * (2 ^ (m + 2) * (n + 1 + 1)) := by
        nlinarith [hpos]
      have hYsub : 2 * (2 ^ (m + 2) * (n + 1 + 1) - 1) = 2 * (2 ^ (m + 2) * (n + 1 + 1)) - 2 := by
        rw [Nat.mul_sub_left_distrib]
      rw [hYsub]
      omega
    exact le_trans hstep1 (le_trans hstep2 hge)

end PadCounted

/-- 查询串里那段一元计数块的块长：`2 · blk (d(log₂n+1)+2) (n+1)`。 -/
def padLen (d n : ℕ) : ℕ := 2 * PowProof.blk (d * (Nat.log 2 n + 1) + 2) (n + 1)

/-- 查询链（前八段）的预算：`prep` 链 + pad + padQuery。 -/
def chainQueryBudget (d len : ℕ) : ℕ :=
  (PadCounted.padBudget d len
      + 2 * PowProof.blk (d * (Nat.log 2 len + 1) + 2) (len + 1))
    + (6 * (len + 1) + 24 + 32)

/-- **全链预算**：九段串起来，再加最后「答一步」。 -/
def chainBudget (d i n : ℕ) : ℕ := chainQueryBudget d n + (i + 1) + 3

/-- 这台机判定的语言：带标记的查询串被 oracle 接受。 -/
def tagLang (d i : ℕ) : Language := fun x => tableOracle2 (q2 x (padLen d x.length) i) = true

namespace ChainProof

theorem chain_to_prep_bounded (ys : List Γ₅) (hne : ys ≠ []) (hnz : ∀ g ∈ ys, g ≠ 0)
    (pre : List Bool) :
    ∃ K : ℕ, K ≤ 6 * ys.length + 24 ∧
      ((((((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).oseq stepLOTM).oseq rwToStartOTM).oseq
          prepTM.toOTM).orun (fun _ => false) K
          (OSeq.embL (Q₂ := Fin 4) (OSeq.embL (Q₂ := Fin 3) (OSeq.embL (Q₂ := Fin 2)
            (OSeq.embL (Q₂ := Fin 6) (OSeq.embL (Q₂ := Fin 2)
              (⟨⟨⟨0, by decide⟩, [], ys.headD 0, ys.tail⟩, pre⟩ : OCfg (Fin 5) Γ₅)))))) =
        OSeq.embR (Q₁ := (((Fin 5 ⊕ Fin 2) ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 3) (Q₂ := Fin 4)
          (⟨⟨⟨3, by decide⟩, List.replicate ys.length c1 ++ [cH], 0, []⟩,
            pre ++ List.replicate ys.length true ++ [false] ++ ys.map bitOf⟩ : OCfg (Fin 4) Γ₅)) := by
  set O : List Bool → Bool := fun _ => false
  set buf1 : List Bool := pre ++ List.replicate ys.length true ++ [false]
  set buf2 : List Bool := buf1 ++ ys.map bitOf
  set l' : List Γ₅ := (ys.reverse).tail
  set g' : Γ₅ := (ys.reverse).headD 0
  set c0 : OCfg (Fin 5) Γ₅ := ⟨⟨⟨0, by decide⟩, [], ys.headD 0, ys.tail⟩, pre⟩
  set E1 : OCfg (Fin 5 ⊕ Fin 2) Γ₅ := OSeq.embL (Q₂ := Fin 2) c0
  set E2 : OCfg ((Fin 5 ⊕ Fin 2) ⊕ Fin 6) Γ₅ := OSeq.embL (Q₂ := Fin 6) E1
  -- 公共前提
  have hl' : ∀ h ∈ l', h ≠ 0 := by
    intro h hh
    exact hnz h (by simpa using List.mem_of_mem_tail hh)
  have hg' : g' ≠ 0 := by
    have hmem : g' ∈ ys.reverse := by
      cases hx : ys.reverse with
      | nil => exact absurd hx (by simpa using hne)
      | cons a t => rw [← hx]; simp [g', hx]
    exact hnz g' (by simpa using hmem)
  have hblk : l'.reverse ++ [g'] = ys := by
    simpa [l', g'] using reverse_tail_block (0 : Γ₅) hne
  -- ===== 阶段 1：emit ▸ stepL ▸ bitsEmit 的终点 =====
  obtain ⟨K1, hK1, hE1⟩ := chain_emit_bits ys hne hnz pre
  have hB1 : ((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).orun O K1 E2 =
      OSeq.embR (Q₁ := Fin 5 ⊕ Fin 2) (Q₂ := Fin 6)
        (⟨⟨⟨3, by decide⟩, ys.reverse ++ [0], 0, []⟩, buf2⟩ : OCfg (Fin 6) Γ₅) := by
    rw [show E2 = OSeq.embL (Q₂ := Fin 6) (OSeq.embL (Q₂ := Fin 2)
        (⟨⟨⟨0, by decide⟩, [], ys.headD 0, ys.tail⟩, pre⟩ : OCfg (Fin 5) Γ₅)) from rfl, hE1]
  have hA1 : (((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).orun O K1 E2).cfg.state
      = ((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).ask := by
    rw [hB1]; rfl
  have hG1 : OTM.Good O ((emitOTM.oseq stepLOTM).oseq bitsEmitOTM) E2 K1 := by
    refine OTM.good_of_endpoint_ask (M := (emitOTM.oseq stepLOTM).oseq bitsEmitOTM) (O := O)
      ?_ ?_ rfl rfl hA1
    · exact (by decide : ((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).ask
        ≠ ((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).accept)
    · exact (by decide : ((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).ask
        ≠ ((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).reject)
  -- ===== 阶段 2：接 stepL =====
  have h2 := OSeqProof.run_oseq (M := (emitOTM.oseq stepLOTM).oseq bitsEmitOTM)
    (N := stepLOTM) (hbl := rfl) O E2 K1 hG1 hA1 1
  have hB2 : (((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).oseq stepLOTM).orun O (K1 + 1 + 1)
      (OSeq.embL (Q₂ := Fin 2) E2) =
      OSeq.embR (Q₁ := (Fin 5 ⊕ Fin 2) ⊕ Fin 6) (Q₂ := Fin 2)
        (⟨⟨⟨1, by decide⟩, (ys.reverse ++ [0]).tail, (ys.reverse ++ [0]).headD 0, [0]⟩,
          buf2⟩ : OCfg (Fin 2) Γ₅) := by
    rw [h2, hB1]
    simp only [OSeq.embR]
    rw [show stepLOTM.start = (⟨0, by decide⟩ : Fin 2) from rfl,
      PoseProof.stepL_run (A := O) (l := ys.reverse ++ [0]) (a := (0 : Γ₅)) (r := [])
        (buf := buf2)]
  have hA2 : ((((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).oseq stepLOTM).orun O (K1 + 1 + 1)
      (OSeq.embL (Q₂ := Fin 2) E2)).cfg.state
      = (((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).oseq stepLOTM).ask := by
    rw [hB2]; rfl
  obtain ⟨k2, hk2le, hG2, hB2'⟩ := OTM.eq_of_first_ask_halt
    (M := ((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).oseq stepLOTM) (O := O) (hacc := rfl) hB2
    (by rfl)
  -- ===== 阶段 3：接 rwToStart（回卷到块首）=====
  have hE2pos : (((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).oseq stepLOTM).orun O k2
      (OSeq.embL (Q₂ := Fin 2) E2) =
      OSeq.embR (Q₁ := (Fin 5 ⊕ Fin 2) ⊕ Fin 6) (Q₂ := Fin 2)
        (⟨⟨⟨1, by decide⟩, (ys.reverse ++ [0]).tail, (ys.reverse ++ [0]).headD 0, [0]⟩,
          buf2⟩ : OCfg (Fin 2) Γ₅) := hB2'
  have hA3 : ((((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).oseq stepLOTM).orun O k2
      (OSeq.embL (Q₂ := Fin 2) E2)).cfg.state
      = (((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).oseq stepLOTM).ask := by
    rw [hE2pos]; rfl
  have h3 := OSeqProof.run_oseq
    (M := ((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).oseq stepLOTM) (N := rwToStartOTM)
    (hbl := rfl) O (OSeq.embL (Q₂ := Fin 2) E2) k2 hG2 hA3 (l'.length + 2 + 1)
  have hB3 : ((((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).oseq stepLOTM).oseq rwToStartOTM).orun O
      (k2 + 1 + (l'.length + 2 + 1)) (OSeq.embL (Q₂ := Fin 3) (OSeq.embL (Q₂ := Fin 2) E2)) =
      OSeq.embR (Q₁ := ((Fin 5 ⊕ Fin 2) ⊕ Fin 6) ⊕ Fin 2) (Q₂ := Fin 3)
        (⟨⟨⟨2, by decide⟩, [0], ys.headD 0, ys.tail ++ [0]⟩, buf2⟩ : OCfg (Fin 3) Γ₅) := by
    rw [h3, hE2pos]
    simp only [OSeq.embR]
    have ht : (ys.reverse ++ [0]).tail = ys.reverse.tail ++ [0] :=
      tail_append_zero ys.reverse (by simpa using hne)
    have hh : (ys.reverse ++ [0]).headD 0 = ys.reverse.headD 0 :=
      headD_append_zero ys.reverse (by simpa using hne)
    rw [ht, hh, show rwToStartOTM.start = (⟨0, by decide⟩ : Fin 3) from rfl,
      PoseProof.rwToStart_run_tail (A := O) (l₀ := l') hl' (g := g') hg' (r := [0]) (buf := buf2),
      hblk]
  obtain ⟨k3, hk3le, hG3, hB3pos⟩ := OTM.eq_of_first_ask_halt
    (M := (((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).oseq stepLOTM).oseq rwToStartOTM)
    (O := O) (hacc := rfl) hB3 (by rfl)
  -- ===== 阶段 4：接 prep =====
  obtain ⟨kp, hkple, hkp⟩ := prep_run_one_blank_tail_bound ys hne hnz
  obtain ⟨kq, hkqle, hkqrun, hkqgood⟩ := TM.exists_run_first_accept prepTM (hrej := rfl)
    (N := kp) hkp rfl
  have hA4 : (((((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).oseq stepLOTM).oseq rwToStartOTM).orun O
      k3 (OSeq.embL (Q₂ := Fin 3) (OSeq.embL (Q₂ := Fin 2) E2))).cfg.state
      = ((((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).oseq stepLOTM).oseq rwToStartOTM).ask := by
    rw [hB3pos]; rfl
  have hGprep : OTM.Good O prepTM.toOTM
      (⟨⟨prepTM.start, [0], ys.headD 0, ys.tail ++ [0]⟩, buf2⟩ : OCfg (Fin 4) Γ₅) kq := by
    intro i hi
    rw [TM.toOTM_run prepTM O _ i (fun j hj => hkqgood j (by omega))]
    exact ⟨hkqgood i hi, fun h => hkqgood i hi (Or.inl h)⟩
  have hl'len : l'.length + 1 = ys.length := by
    have hlen := congrArg List.length hblk
    simp at hlen
    omega
  refine ⟨k3 + 1 + kq, by omega, ?_⟩
  rw [OSeqProof.run_oseq (M := (((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).oseq stepLOTM).oseq
      rwToStartOTM) (N := prepTM.toOTM) (hbl := rfl) O
      (OSeq.embL (Q₂ := Fin 3) (OSeq.embL (Q₂ := Fin 2) E2)) k3 hG3 hA4 kq]
  rw [hB3pos]
  simp only [OSeq.embR]
  have hend : prepTM.toOTM.orun O kq
      (⟨⟨prepTM.start, [0], ys.headD 0, ys.tail ++ [0]⟩, buf2⟩ : OCfg (Fin 4) Γ₅)
      = (⟨⟨⟨3, by decide⟩, List.replicate ys.length c1 ++ [cH], 0, []⟩,
          buf2⟩ : OCfg (Fin 4) Γ₅) := by
    rw [TM.toOTM_run prepTM O _ kq hkqgood]
    exact congrArg (fun c => (⟨c, buf2⟩ : OCfg (Fin 4) Γ₅)) hkqrun
  exact congrArg (OSeq.embR (Q₁ := (((Fin 5 ⊕ Fin 2) ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 3) (Q₂ := Fin 4)) hend



theorem chain_to_query_bounded (ys : List Γ₅) (hne : ys ≠ []) (hnz : ∀ g ∈ ys, g ≠ 0)
    (pre : List Bool) (d : ℕ) (hd1 : 1 ≤ d) :
    ∃ K : ℕ, K ≤ chainQueryBudget d ys.length ∧ ∃ blkL : List Γ₅,
      ((((((((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).oseq stepLOTM).oseq rwToStartOTM).oseq
            prepTM.toOTM).oseq (padChainTM d).toOTM).oseq padQueryOTM).orun (fun _ => false) K
          (start7 ys pre d) =
        OSeq.embR (Q₁ := QsB d) (Q₂ := Fin 7)
          (⟨⟨⟨4, by decide⟩, blkL.reverse ++ [0], 0, []⟩,
            pre ++ List.replicate ys.length true ++ [false] ++ ys.map bitOf
              ++ List.replicate blkL.length true ++ [false]⟩ : OCfg (Fin 7) Γ₅)) ∧
      (∀ h ∈ blkL, h ≠ 0) ∧ blkL.length = padLen d ys.length ∧ ys.length ^ d ≤ blkL.length := by
  set O : List Bool → Bool := fun _ => false
  set buf2 : List Bool := pre ++ List.replicate ys.length true ++ [false] ++ ys.map bitOf
  have hlen : 1 ≤ ys.length := by
    cases ys with
    | nil => exact absurd rfl hne
    | cons a t => simp
  set c0 : OCfg (Fin 5) Γ₅ := ⟨⟨⟨0, by decide⟩, [], ys.headD 0, ys.tail⟩, pre⟩
  set E1 : OCfg (Fin 5 ⊕ Fin 2) Γ₅ := OSeq.embL (Q₂ := Fin 2) c0
  set E2 : OCfg ((Fin 5 ⊕ Fin 2) ⊕ Fin 6) Γ₅ := OSeq.embL (Q₂ := Fin 6) E1
  set E3 : OCfg (((Fin 5 ⊕ Fin 2) ⊕ Fin 6) ⊕ Fin 2) Γ₅ := OSeq.embL (Q₂ := Fin 2) E2
  set E4 : OCfg ((((Fin 5 ⊕ Fin 2) ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 3) Γ₅ := OSeq.embL (Q₂ := Fin 3) E3
  set E5 : OCfg QsA Γ₅ := OSeq.embL (Q₂ := Fin 4) E4
  set E6 : OCfg (QsA ⊕ QsSQ d) Γ₅ := OSeq.embL (Q₂ := QsSQ d) E5
  set E7 : OCfg (QsC d) Γ₅ := OSeq.embL (Q₂ := Fin 7) E6
  set M5 : OTM QsA Γ₅ := ((((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).oseq stepLOTM).oseq
    rwToStartOTM).oseq prepTM.toOTM
  set M6 : OTM (QsB d) Γ₅ := M5.oseq (padChainTM d).toOTM
  set M7 : OTM (QsC d) Γ₅ := M6.oseq padQueryOTM
  -- ===== 前五段（`chain_to_prep`）=====
  obtain ⟨K1, hK1, h1⟩ := chain_to_prep_bounded ys hne hnz pre
  have hB1 : M5.orun O K1 E5 =
      OSeq.embR (Q₁ := (((Fin 5 ⊕ Fin 2) ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 3) (Q₂ := Fin 4)
        (⟨⟨⟨3, by decide⟩, List.replicate ys.length c1 ++ [cH], 0, []⟩, buf2⟩ :
          OCfg (Fin 4) Γ₅) := by
    rw [show M5 = (((((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).oseq stepLOTM).oseq
        rwToStartOTM).oseq prepTM.toOTM) from rfl,
      show E5 = OSeq.embL (Q₂ := Fin 4) E4 from rfl,
      show E4 = OSeq.embL (Q₂ := Fin 3) E3 from rfl,
      show E3 = OSeq.embL (Q₂ := Fin 2) E2 from rfl,
      show E2 = OSeq.embL (Q₂ := Fin 6) E1 from rfl,
      show E1 = OSeq.embL (Q₂ := Fin 2) c0 from rfl,
      show c0 = (⟨⟨⟨0, by decide⟩, [], ys.headD 0, ys.tail⟩, pre⟩ : OCfg (Fin 5) Γ₅) from rfl,
      h1]
  obtain ⟨k2, hk2le, hG2, hB1pos⟩ := OTM.eq_of_first_ask_halt (M := M5) (O := O)
    (hacc := rfl) hB1 (by rfl)
  -- ===== 接 pad =====
  obtain ⟨kpad, hkpadle, blkL, hpadrun, hpadnb, hpadge⟩ := PadCounted.pad_run_shape_bounded ys.length d hlen hd1
  have hpadhalt : (padChainTM d).halted
      (⟨Sum.inr (Sum.inr ⟨6, by decide⟩), [], (0 : Γ₅), blkL ++ [(0 : Γ₅)]⟩ :
        Cfg (LogQd d ⊕ (RenQ ⊕ PowQ)) Γ₅) := by
    left
    rfl
  obtain ⟨kp, hkple, hkprun, hkpnh⟩ := TM.exists_run_first_halt (padChainTM d) hpadrun hpadhalt
  have hTap : (⟨⟨(padChainTM d).toOTM.start, List.replicate ys.length c1 ++ [cH], (0 : Γ₅), []⟩,
      buf2⟩ : OCfg (QsSQ d) Γ₅)
      = (⟨⟨Sum.inl (⟨0, by omega⟩ : LogQd d), List.replicate ys.length c1 ++ cH :: ([] : List Γ₅),
          (0 : Γ₅), ([] : List Γ₅)⟩, buf2⟩ : OCfg (QsSQ d) Γ₅) := rfl
  have hprun : (padChainTM d).toOTM.orun O kp
      (⟨⟨(padChainTM d).toOTM.start, List.replicate ys.length c1 ++ [cH], (0 : Γ₅), []⟩,
        buf2⟩ : OCfg (QsSQ d) Γ₅) =
      (⟨⟨Sum.inr (Sum.inr ⟨6, by decide⟩), [], (0 : Γ₅), blkL ++ [(0 : Γ₅)]⟩, buf2⟩ :
        OCfg (QsSQ d) Γ₅) := by
    rw [hTap, TM.toOTM_run (padChainTM d) O _ kp hkpnh, hkprun]
  have h3 := OSeqProof.run_oseq (M := M5) (N := (padChainTM d).toOTM) (hbl := rfl) O E5 k2
    hG2 (by rw [hB1pos]; rfl) kp
  have hB2 : M6.orun O (k2 + 1 + kp) E6 =
      OSeq.embR (Q₁ := QsA) (Q₂ := QsSQ d)
        (⟨⟨Sum.inr (Sum.inr ⟨6, by decide⟩), [], (0 : Γ₅), blkL ++ [(0 : Γ₅)]⟩, buf2⟩ :
          OCfg (QsSQ d) Γ₅) := by
    rw [show M6 = M5.oseq (padChainTM d).toOTM from rfl,
      show E6 = OSeq.embL (Q₂ := QsSQ d) E5 from rfl, h3, hB1pos]
    simp only [OSeq.embR]
    exact congrArg (OSeq.embR (Q₁ := QsA) (Q₂ := QsSQ d)) hprun
  obtain ⟨k3, hk3le, hG3, hB2pos⟩ := OTM.eq_of_first_ask_halt (M := M6) (O := O)
    (hacc := rfl) hB2 (by rfl)
  -- ===== 接 padQuery =====
  have hblkne : blkL ≠ [] := by
    intro hc
    have h0 : blkL.length = 0 := by rw [hc]; rfl
    have hpos : 1 ≤ ys.length ^ d := by
      have : ys.length ^ d ≠ 0 := pow_ne_zero d (by omega)
      omega
    omega
  set kq : ℕ := 1 + (1 + (blkL.length + (1 + 1)))
  have hqr : padQueryOTM.orun O kq
      (⟨⟨⟨0, by decide⟩, [], (0 : Γ₅), blkL ++ [(0 : Γ₅)]⟩, buf2⟩ : OCfg (Fin 7) Γ₅) =
      (⟨⟨⟨4, by decide⟩, blkL.reverse ++ [0], 0, []⟩,
        buf2 ++ List.replicate blkL.length true ++ [false]⟩ : OCfg (Fin 7) Γ₅) :=
    PadQueryProof.padQuery_run_blank_pad O blkL hblkne hpadnb buf2
  refine ⟨k3 + 1 + kq, by simp only [chainQueryBudget]; omega, blkL, ?_, hpadnb, hpadge.1, hpadge.2⟩
  show M7.orun O (k3 + 1 + kq) E7 =
    (OSeq.embR (Q₁ := QsB d) (Q₂ := Fin 7)
      (⟨⟨⟨4, by decide⟩, blkL.reverse ++ [0], 0, []⟩,
        buf2 ++ List.replicate blkL.length true ++ [false]⟩ : OCfg (Fin 7) Γ₅))
  rw [show M7 = M6.oseq padQueryOTM from rfl, OSeqProof.run_oseq (M := M6) (N := padQueryOTM)
      (hbl := rfl) O E6 k3 hG3 (by rw [hB2pos]; rfl) kq, hB2pos]
  simp only [OSeq.embR]
  rw [show padQueryOTM.start = (⟨0, by decide⟩ : Fin 7) from rfl]
  exact congrArg (OSeq.embR (Q₁ := QsB d) (Q₂ := Fin 7)) hqr


theorem satTagOTM_run_bounded (ys : List Γ₅) (hne : ys ≠ []) (hnz : ∀ g ∈ ys, g ≠ 0)
    (pre : List Bool) (d i : ℕ) (hd1 : 1 ≤ d) :
    ∃ K : ℕ, K ≤ chainQueryBudget d ys.length + 1 + (i + 1) + 1 ∧ ∃ blkL : List Γ₅,
      (satTagOTM d i).orun (fun _ => false) K (start9 ys pre d i) =
        OSeq.embR (Q₁ := QsC d) (Q₂ := Fin (i + 4))
          (⟨⟨⟨i + 1, by omega⟩, blkL.reverse ++ [0], 0, []⟩,
            pre ++ List.replicate ys.length true ++ [false] ++ ys.map bitOf
              ++ List.replicate blkL.length true ++ [false]
              ++ List.replicate i true ++ [false]⟩ : OCfg (Fin (i + 4)) Γ₅) ∧
      (∀ h ∈ blkL, h ≠ 0) ∧ blkL.length = padLen d ys.length ∧ ys.length ^ d ≤ blkL.length := by
  set O : List Bool → Bool := fun _ => false
  set buf2 : List Bool := pre ++ List.replicate ys.length true ++ [false] ++ ys.map bitOf
  set E8 : OCfg (QsC d) Γ₅ := start7 ys pre d
  set E9 : OCfg (QsD d i) Γ₅ := OSeq.embL (Q₂ := Fin (i + 4)) E8
  set MO : OTM (QsD d i) Γ₅ := OTM.oseq (queryChainOTM d) (tagEmitOTM i)
  -- `inp` 不参与运行：两台机的 `ostep` 逐点相等
  have hstep : ∀ c : OCfg (QsD d i) Γ₅,
      (satTagOTM d i).ostep O c = MO.ostep O c := fun c => by
    show (satTagOTM d i).ostep O c = (OTM.oseq (queryChainOTM d) (tagEmitOTM i)).ostep O c
    rfl
  have horun : ∀ (K : ℕ) (c : OCfg (QsD d i) Γ₅),
      (satTagOTM d i).orun O K c = MO.orun O K c := by
    intro K
    induction K with
    | zero => intro c; rfl
    | succ k ih =>
      intro c
      show (satTagOTM d i).orun O k ((satTagOTM d i).ostep O c) =
        MO.orun O k (MO.ostep O c)
      rw [hstep]
      exact ih _
  -- ===== 前八段（`chain_to_query`）=====
  obtain ⟨K8, hK8, blkL, h8, hnb, hge, hge2⟩ := chain_to_query_bounded ys hne hnz pre d hd1
  have hB8 : (queryChainOTM d).orun O K8 E8 =
      OSeq.embR (Q₁ := QsB d) (Q₂ := Fin 7)
        (⟨⟨⟨4, by decide⟩, blkL.reverse ++ [0], 0, []⟩,
          buf2 ++ List.replicate blkL.length true ++ [false]⟩ : OCfg (Fin 7) Γ₅) := by
    rw [show E8 = start7 ys pre d from rfl]
    exact h8
  have hGood8 : OTM.Good O (queryChainOTM d) E8 K8 := by
    refine OTM.good_of_endpoint_ask (M := queryChainOTM d) (O := O)
      (by
        intro h
        have h4 : (⟨4, by decide⟩ : Fin 7) = ⟨5, by decide⟩ := Sum.inr.inj h
        exact absurd (congrArg Fin.val h4) (by simp))
      (by
        intro h
        have h6 : (⟨4, by decide⟩ : Fin 7) = ⟨6, by decide⟩ := Sum.inr.inj h
        exact absurd (congrArg Fin.val h6) (by simp)) rfl rfl ?_
    rw [hB8]; rfl
  -- ===== 接 tagEmit =====
  have h9 := OSeqProof.run_oseq (M := queryChainOTM d) (N := tagEmitOTM i) (hbl := rfl) O E8 K8
    hGood8 (by rw [hB8]; rfl) (i + 1)
  have htag : (tagEmitOTM i).orun O (i + 1)
      (⟨⟨(tagEmitOTM i).start, blkL.reverse ++ [0], (0 : Γ₅), []⟩,
        buf2 ++ List.replicate blkL.length true ++ [false]⟩ : OCfg (Fin (i + 4)) Γ₅) =
      (⟨⟨⟨i + 1, by omega⟩, blkL.reverse ++ [0], (0 : Γ₅), []⟩,
        buf2 ++ List.replicate blkL.length true ++ [false]
          ++ List.replicate i true ++ [false]⟩ : OCfg (Fin (i + 4)) Γ₅) := by
    rw [show (tagEmitOTM i).start = (⟨0, by omega⟩ : Fin (i + 4)) from rfl]
    exact TagEmitProof.tagEmit_run i O (blkL.reverse ++ [0]) 0 []
      (buf2 ++ List.replicate blkL.length true ++ [false])
  refine ⟨K8 + 1 + (i + 1), by omega, blkL, ?_, hnb, hge, hge2⟩
  show (satTagOTM d i).orun O (K8 + 1 + (i + 1)) E9 =
    OSeq.embR (Q₁ := QsC d) (Q₂ := Fin (i + 4))
      (⟨⟨⟨i + 1, by omega⟩, blkL.reverse ++ [0], 0, []⟩,
        buf2 ++ List.replicate blkL.length true ++ [false]
          ++ List.replicate i true ++ [false]⟩ : OCfg (Fin (i + 4)) Γ₅)
  have hcast : (satTagOTM d i).orun O (K8 + 1 + (i + 1)) E9 =
      MO.orun O (K8 + 1 + (i + 1)) E9 := horun _ _
  rw [hcast, show E9 = OSeq.embL (Q₂ := Fin (i + 4)) E8 from rfl, h9, hB8]
  simp only [OSeq.embR]
  exact congrArg (OSeq.embR (Q₁ := QsC d) (Q₂ := Fin (i + 4))) htag


/-- **收官（带预算）**：`satTagOTM d i` 在 `chainBudget d i |x|` 步内停机，
接受与否恰好等于「查询串被 oracle 接受」，且块长正好是 `padLen d |x|`（所以也 ≥ `|x|^d`）。 -/
theorem satTagOTM_halts_budget (d i : ℕ) (hd1 : 1 ≤ d) (x : List Bool) (hx : x ≠ []) :
    ∃ K : ℕ, K ≤ chainBudget d i x.length ∧
      (satTagOTM d i).toTM.halted
        ((satTagOTM d i).orun tableOracle2 K ((satTagOTM d i).oinit x)).cfg ∧
      (((satTagOTM d i).orun tableOracle2 K ((satTagOTM d i).oinit x)).cfg.state
          = (satTagOTM d i).accept ↔ x ∈ tagLang d i) ∧
      x.length ^ d ≤ padLen d x.length := by
  obtain ⟨K0, hK0, blkL, hrun, -, hblklen, hge⟩ := satTagOTM_run_bounded (blkOf x) (blkOf_ne_nil hx)
    (blkOf_ne_zero x) [] d i hd1
  rw [blkOf_length] at hK0 hge
  have hGood : OTM.Good (fun _ => false) (satTagOTM d i) (start9 (blkOf x) [] d i) K0 := by
    refine OTM.good_of_endpoint_ask (M := satTagOTM d i) (O := fun _ => false)
      (satTagOTM_ask_ne_accept d i) (satTagOTM_ask_ne_reject d i) rfl rfl ?_
    rw [hrun]; rfl
  have hcongr : (satTagOTM d i).orun (fun _ => false) K0 (start9 (blkOf x) [] d i)
      = (satTagOTM d i).orun tableOracle2 K0 (start9 (blkOf x) [] d i) :=
    OTM.orun_congr_of_good (satTagOTM d i) (fun _ => false) tableOracle2 K0 _ hGood
  have hrun2 : (satTagOTM d i).orun tableOracle2 K0 ((satTagOTM d i).oinit x) =
      OSeq.embR (Q₁ := QsC d) (Q₂ := Fin (i + 4))
        (⟨⟨⟨i + 1, by omega⟩, blkL.reverse ++ [0], 0, []⟩,
          [] ++ List.replicate (blkOf x).length true ++ [false]
            ++ (blkOf x).map bitOf ++ List.replicate blkL.length true ++ [false]
            ++ List.replicate i true ++ [false]⟩ : OCfg (Fin (i + 4)) Γ₅) := by
    rw [← start9_oinit d i x, ← hcongr]; exact hrun
  have hbuf : ([] ++ List.replicate (blkOf x).length true ++ [false]
      ++ (blkOf x).map bitOf ++ List.replicate blkL.length true ++ [false]
      ++ List.replicate i true ++ [false]) = q2 x blkL.length i := by
    rw [map_bitOf_blkOf]
    simp [q2, unaryBits, blkOf]
  set cf : Cfg (Fin (i + 4)) Γ₅ := ⟨⟨i + 1, by omega⟩, blkL.reverse ++ [0], 0, []⟩
  have hask : (OSeq.embR (Q₁ := QsC d) (Q₂ := Fin (i + 4))
      (⟨⟨⟨i + 1, by omega⟩, blkL.reverse ++ [0], 0, []⟩,
        ([] ++ List.replicate (blkOf x).length true ++ [false]
          ++ (blkOf x).map bitOf ++ List.replicate blkL.length true ++ [false]
          ++ List.replicate i true ++ [false])⟩ : OCfg (Fin (i + 4)) Γ₅)).cfg.state
      = (satTagOTM d i).ask := rfl
  have hstep : (satTagOTM d i).orun tableOracle2 (K0 + 1) ((satTagOTM d i).oinit x)
      = ⟨{ cf with
            state := if tableOracle2 (q2 x blkL.length i) = true
              then (satTagOTM d i).accept else (satTagOTM d i).reject },
          []⟩ := by
    rw [OTM.orun_succ, hrun2, satTagOTM_ostep_ask d i tableOracle2 _ hask]
    simp only [hbuf, OSeq.embR, cf]
  have hlen : blkL.length = padLen d x.length := by
    rw [hblklen, blkOf_length]
  have hlang : (tableOracle2 (q2 x blkL.length i) = true ↔ x ∈ tagLang d i) := by
    rw [hlen]; rfl
  refine ⟨K0 + 1, by simp only [chainBudget]; omega, ?_, ?_, ?_⟩
  · rw [hstep]
    simp only [TM.halted]
    by_cases h : tableOracle2 (q2 x blkL.length i) = true
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp [h])
  · rw [hstep]
    by_cases h : tableOracle2 (q2 x blkL.length i) = true
    · rw [if_pos h]
      exact ⟨fun _ => hlang.1 h, fun _ => rfl⟩
    · rw [if_neg h]
      constructor
      · intro hac
        exact absurd hac.symm (satTagOTM_accept_ne_reject d i)
      · intro hc
        exact absurd (hlang.2 hc) h
  · rw [← hlen]
    exact hge

/-- 全链预算的多项式外壳：系数是各段放大项的直和，指数 `2d+4`。 -/
noncomputable def chainBudgetPoly (d i : ℕ) : ℕ[X] :=
  Polynomial.C (2 ^ 24 * (d + 3) * 16 ^ d + 2 * (8 * 2 ^ d) + 62 + (i + 8))
    * (Polynomial.X + 1) ^ (2 * d + 4)

/-- 预算压进多项式：`n ≥ 1` 时 `chainBudget d i n ≤ (chainBudgetPoly d i).eval n`。 -/
theorem chainBudget_le_poly (d i : ℕ) (n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    chainBudget d i n ≤ (chainBudgetPoly d i).eval n := by
  set E : ℕ := (n + 1) ^ (2 * d + 4) with hE
  have hE1 : 1 ≤ E := by
    rw [hE]; exact Nat.one_le_pow (m := n + 1) (2 * d + 4) (by omega)
  -- pad 段
  have hpad : PadCounted.padBudget d n ≤ 2 ^ 24 * (d + 3) * 16 ^ d * E := by
    rw [hE]; exact PadCounted.padBudget_poly d n hd hn
  -- blk 段（不把 2*8 归一成 16：直接保留 (2*(8*2^d)) 这个形状）
  have hblk : 2 * PowProof.blk (d * (Nat.log 2 n + 1) + 2) (n + 1) ≤ (2 * (8 * 2 ^ d)) * E := by
    have h1 : PowProof.blk (d * (Nat.log 2 n + 1) + 2) (n + 1)
        ≤ 8 * 2 ^ d * (n + 1) ^ (d + 1) := PadCounted.blk_pad_le n d hn
    have h2 : (n + 1) ^ (d + 1) ≤ E := by
      rw [hE]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 * PowProof.blk (d * (Nat.log 2 n + 1) + 2) (n + 1)
        ≤ 2 * (8 * 2 ^ d * (n + 1) ^ (d + 1)) := Nat.mul_le_mul_left 2 h1
    have h4 : 2 * (8 * 2 ^ d * (n + 1) ^ (d + 1)) = (2 * (8 * 2 ^ d)) * (n + 1) ^ (d + 1) := by
      rw [← Nat.mul_assoc 2 (8 * 2 ^ d) ((n + 1) ^ (d + 1))]
    rw [h4] at h3
    exact le_trans h3 (Nat.mul_le_mul_left _ h2)
  -- 小项
  have hsmall : 6 * (n + 1) + 24 + 32 ≤ 62 * E := by
    have h2 : (n + 1) ^ 1 ≤ E := by
      rw [hE]; exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at h2
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    have h3 : 6 * (n + 1) + 24 + 32 ≤ 62 * (n + 1) := by nlinarith [hn1]
    exact le_trans h3 (Nat.mul_le_mul_left 62 h2)
  -- 询问那一步
  have hi : (i + 1) + 3 ≤ (i + 8) * E := by
    have h1 : i + 8 ≤ (i + 8) * E := by
      have := Nat.mul_le_mul_left (i + 8) hE1
      simpa using this
    have h2 : (i + 1) + 3 ≤ i + 8 := Nat.add_le_add_left (by norm_num : 3 ≤ 7) (i + 1)
    exact le_trans h2 h1
  -- 拼装：只用分配律反用，不做常数吸收
  have hq : chainQueryBudget d n
      ≤ (2 ^ 24 * (d + 3) * 16 ^ d * E + (2 * (8 * 2 ^ d)) * E) + 62 * E := by
    simp only [chainQueryBudget]
    exact Nat.add_le_add (Nat.add_le_add hpad hblk) hsmall
  have hall : chainQueryBudget d n + (i + 1) + 3
      ≤ ((2 ^ 24 * (d + 3) * 16 ^ d * E + (2 * (8 * 2 ^ d)) * E) + 62 * E) + (i + 8) * E := by
    rw [Nat.add_assoc]
    exact Nat.add_le_add hq hi
  have hfactor : ((2 ^ 24 * (d + 3) * 16 ^ d * E + (2 * (8 * 2 ^ d)) * E) + 62 * E) + (i + 8) * E
      = (2 ^ 24 * (d + 3) * 16 ^ d + (2 * (8 * 2 ^ d)) + 62 + (i + 8)) * E := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
  calc chainBudget d i n = chainQueryBudget d n + (i + 1) + 3 := rfl
    _ ≤ ((2 ^ 24 * (d + 3) * 16 ^ d * E + (2 * (8 * 2 ^ d)) * E) + 62 * E) + (i + 8) * E := hall
    _ = (2 ^ 24 * (d + 3) * 16 ^ d + (2 * (8 * 2 ^ d)) + 62 + (i + 8)) * E := hfactor
    _ = (chainBudgetPoly d i).eval n := by
        rw [chainBudgetPoly, hE]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

/-- **`ODecidesInTime` 形状**（例外：空输入）：在多项式步数内停机，且判定 `tagLang d i`。 -/
theorem satTagOTM_decidesInTime_poly (d i : ℕ) (hd1 : 1 ≤ d) :
    ∀ x : List Bool, x ≠ [] →
      (satTagOTM d i).toTM.halted
        ((satTagOTM d i).orun tableOracle2 ((chainBudgetPoly d i).eval x.length)
          ((satTagOTM d i).oinit x)).cfg ∧
      (((satTagOTM d i).orun tableOracle2 ((chainBudgetPoly d i).eval x.length)
          ((satTagOTM d i).oinit x)).cfg.state = (satTagOTM d i).accept ↔ x ∈ tagLang d i) := by
  intro x hx
  obtain ⟨K, hK, hhalt, hiff, -⟩ := satTagOTM_halts_budget d i hd1 x hx
  have hlen1 : 1 ≤ x.length := by
    cases x with
    | nil => exact absurd rfl hx
    | cons a t => simp
  have hT : chainBudget d i x.length ≤ (chainBudgetPoly d i).eval x.length :=
    chainBudget_le_poly d i x.length hd1 hlen1
  have hKle : K ≤ (chainBudgetPoly d i).eval x.length := le_trans hK hT
  set c0 := (satTagOTM d i).oinit x with hc0
  set T := (chainBudgetPoly d i).eval x.length with hTdef
  have hsub : K + (T - K) = T := Nat.add_sub_of_le hKle
  have hrun : (satTagOTM d i).orun tableOracle2 T c0
      = (satTagOTM d i).orun tableOracle2 K c0 := by
    calc (satTagOTM d i).orun tableOracle2 T c0
        = (satTagOTM d i).orun tableOracle2 (K + (T - K)) c0 := by rw [hsub]
      _ = (satTagOTM d i).orun tableOracle2 (T - K)
            ((satTagOTM d i).orun tableOracle2 K c0) :=
          OTM.orun_add (satTagOTM d i) tableOracle2 K (T - K) c0
      _ = (satTagOTM d i).orun tableOracle2 K c0 :=
          OTM.orun_of_halted (M := satTagOTM d i) tableOracle2 hhalt (T - K)
  refine ⟨?_, ?_⟩
  · rw [hrun]; exact hhalt
  · rw [hrun]; exact hiff

/-- **`OracleP` 形状**：存在一个多项式 `p`，使 `satTagOTM d i` 在 `p.eval |x|` 步内停机并判定 `tagLang d i`。 -/
theorem satTagOTM_oracleP (d i : ℕ) (hd1 : 1 ≤ d) :
    ∃ p : ℕ[X], ∀ x : List Bool, x ≠ [] →
      (satTagOTM d i).toTM.halted
        ((satTagOTM d i).orun tableOracle2 (p.eval x.length) ((satTagOTM d i).oinit x)).cfg ∧
      (((satTagOTM d i).orun tableOracle2 (p.eval x.length) ((satTagOTM d i).oinit x)).cfg.state
          = (satTagOTM d i).accept ↔ x ∈ tagLang d i) :=
  ⟨chainBudgetPoly d i, satTagOTM_decidesInTime_poly d i hd1⟩

end ChainProof

end PvsNP

#print axioms PvsNP.TM.run_halted_unique
#print axioms PvsNP.PowCounted.powTM_shape_within

#print axioms PvsNP.prep_run_one_blank_tail_bound
#print axioms PvsNP.PadCounted.pad_run_shape_bounded
#print axioms PvsNP.ChainProof.chain_to_prep_bounded
#print axioms PvsNP.ChainProof.chain_to_query_bounded

#print axioms PvsNP.ChainProof.satTagOTM_oracleP
#print axioms PvsNP.ChainProof.satTagOTM_halts_budget
#print axioms PvsNP.ChainProof.chainBudget_le_poly
#print axioms PvsNP.ChainProof.satTagOTM_decidesInTime_poly
