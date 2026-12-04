import PvsNP.PadTM
import PvsNP.PadQueryOTM
import PvsNP.Chain2
import PvsNP.PadChain

/-!
# pad 段的**形状**版 + padQuery 的「读头在第一格左边空白」入口

两条缺口：

1. `pad_run` 只给「一元计数 ≥ n^d」，**没给读头在哪、块连不连续** →
   补 `PowProof.finish_shape` / `powTM_budget_shape` / `PadProof.pow_seg_shape` /
   `PadProof.pad_run_shape`：端点固定是「左空、读头 = 空白、右边一整块非空白」。
2. `padQuery_run` 要求读头**在块里**；pad 跑完读头在块**左边那一格空白** →
   补 `PadQueryProof.ostep_zero_blank` / `padQuery_run_blank`。

判据：零报错、无 sorryAx。
-/

namespace PvsNP
open Relation

namespace PowProof

/-- 收尾的**形状**版：带子 = 「左空、读头在空白、右边一整块非空白 + 末端空白」。 -/
theorem finish_shape (k : ℕ) : ∃ blk : List Γ₅,
    ReachesPow (Pcfg 0 k 0)
      (Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨6, by decide⟩ [] (0 : Γ₅) (blk ++ [(0 : Γ₅)])) ∧
    (∀ h ∈ blk, h ≠ 0) ∧ blk.length = 2 * k := by
  cases k with
  | zero =>
    have hP : Pcfg 0 0 0 = Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨0, by decide⟩ [] (0 : Γ₅) [] := by
      simp [Pcfg, marks]
    have hs : ReachesPow (Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨0, by decide⟩ [] (0 : Γ₅) [])
        (Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨1, by decide⟩ [] (0 : Γ₅) [(0 : Γ₅)]) := by
      simpa using reaches_single (PowStep.step0 [] (0 : Γ₅) [])
    have hb : ReachesPow (Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨1, by decide⟩ [] (0 : Γ₅) [(0 : Γ₅)])
        (Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨6, by decide⟩ [] (0 : Γ₅) [(0 : Γ₅)]) := by
      simpa using reaches_single (PowStep.step1_blank [] [(0 : Γ₅)])
    refine ⟨[], ?_, by simp, by simp⟩
    rw [hP]
    simpa using ReachesPow_trans hs hb
  | succ j =>
    have h1 := passIter 0 (j + 1) (j + 1) (le_refl (j + 1))
    simp only [Nat.sub_self] at h1
    have hP : Pcfg 0 0 (j + 1) = Cfg.mk ⟨0, by decide⟩ (marks (j + 1)) 0 [] := by
      unfold Pcfg
      simp
    rw [hP] at h1
    have h2 : ReachesPow (Cfg.mk ⟨0, by decide⟩ (marks (j + 1)) 0 [])
        (Cfg.mk ⟨1, by decide⟩ (List.replicate j cC ++ List.replicate (j + 1) cX) cC [(0 : Γ₅)]) := by
      have hs : powTM.step (Cfg.mk ⟨0, by decide⟩ (marks (j + 1)) 0 [])
          = (match marks (j + 1) with
              | [] => Cfg.mk ⟨1, by decide⟩ [] 0 ((0 : Γ₅) :: [])
              | b :: l' => Cfg.mk ⟨1, by decide⟩ l' b ((0 : Γ₅) :: [])) :=
        PowStep.step0 _ 0 _
      simpa [marks, List.replicate_succ, List.append_assoc] using reaches_single hs
    have h3 : ReachesPow (Cfg.mk ⟨1, by decide⟩ (List.replicate j cC ++ List.replicate (j + 1) cX) cC [(0 : Γ₅)])
        (Cfg.mk ⟨6, by decide⟩ [] 0
          (List.replicate (j + 1) cX ++ List.replicate j cC ++ cC :: [(0 : Γ₅)])) := by
      have hw := walkLeft1Blank (List.replicate j cC ++ List.replicate (j + 1) cX)
        (fun y hy => by
          simp only [List.mem_append] at hy
          rcases hy with h | h
          · exact Or.inr (List.eq_of_mem_replicate h)
          · exact Or.inl (List.eq_of_mem_replicate h))
        [(0 : Γ₅)] cC (Or.inr rfl)
      refine ReachesPow_trans hw ?_
      have hb := reaches_single (PowStep.step1_blank []
        ((List.replicate j cC ++ List.replicate (j + 1) cX).reverse ++ cC :: [(0 : Γ₅)]))
      simpa [List.reverse_append, List.append_assoc, rep_cons_shift] using hb
    refine ⟨List.replicate (j + 1) cX ++ (List.replicate j cC ++ [cC]), ?_, ?_, ?_⟩
    · have hall := ReachesPow_trans h1 (ReachesPow_trans h2 h3)
      simpa [List.append_assoc, List.singleton_append] using hall
    · intro h hh
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with hh | hh | rfl
      · rw [List.eq_of_mem_replicate hh]; simp [cX]
      · rw [List.eq_of_mem_replicate hh]; simp [cC]
      · simp [cC]
    · simp only [List.length_append, List.length_replicate, List.length_singleton]
      omega

/-- 形状 + 预算：跑满 `m` 轮后右边是一整块非空白，长度 ≥ `b · 2^m`。 -/
theorem powTM_budget_shape (m b : ℕ) : ∃ blkL : List Γ₅,
    ReachesPow (Pcfg m b 0)
      (Cfg.mk (Q := PowQ) (Γ := Γ₅) ⟨6, by decide⟩ [] (0 : Γ₅) (blkL ++ [(0 : Γ₅)])) ∧
    (∀ h ∈ blkL, h ≠ 0) ∧ b * 2 ^ m ≤ blkL.length := by
  obtain ⟨blkL, h1, h2, h3⟩ := finish_shape (PowProof.blk m b)
  refine ⟨blkL, ReachesPow_trans (rounds m b) h1, h2, ?_⟩
  rw [h3]
  have hX : 0 < 2 ^ m := Nat.pow_pos (by decide : 0 < 2)
  unfold PowProof.blk
  have h1' : b * 2 ^ m + 2 ≤ 2 * (2 ^ m * (b + 1)) := by nlinarith [hX]
  omega

end PowProof

namespace PadProof

/-- 第三段（形状版）：`1^b H^m` → 「左空、读头空白、右边一整块非空白」，长度 ≥ `b·2^m`。 -/
theorem pow_seg_shape (m b : ℕ) : ∃ k : ℕ, ∃ blkL : List Γ₅,
    powTM.run k (Cfg.mk (Q := PowQ) ⟨0, by decide⟩
        (List.replicate b c1 ++ List.replicate m cH) 0 []) =
      Cfg.mk (Q := PowQ) ⟨6, by decide⟩ [] 0 (blkL ++ [(0 : Γ₅)]) ∧
    (∀ h ∈ blkL, h ≠ 0) ∧ b * 2 ^ m ≤ blkL.length := by
  obtain ⟨blkL, hreach, hnb, hlen⟩ := PowProof.powTM_budget_shape m b
  have h0 : PowProof.Pcfg m b 0
      = Cfg.mk (Q := PowQ) ⟨0, by decide⟩ (List.replicate b c1 ++ List.replicate m cH) (0 : Γ₅) [] := by
    simp [PowProof.Pcfg, PowProof.marks]
  obtain ⟨k, hrun, _⟩ := TM.exists_run_of_reaches powTM (h0 ▸ hreach)
  exact ⟨k, blkL, hrun, hnb, hlen⟩

/-- **主定理（形状版）**：`1^n` 跑完接受，带子 = 「左空、读头空白、右边一整块非空白」，长度 ≥ `n^d`。 -/
theorem pad_run_shape (n d : ℕ) (hn : 1 ≤ n) (hd1 : 1 ≤ d) :
    ∃ K : ℕ, ∃ blkL : List Γ₅,
      (padChainTM d).run K
        (⟨Sum.inl (⟨0, by omega⟩ : LogQd d),
          List.replicate n c1 ++ cH :: ([] : List Γ₅), (0 : Γ₅), ([] : List Γ₅)⟩ :
          Cfg (LogQd d ⊕ (RenQ ⊕ PowQ)) Γ₅) =
        (⟨Sum.inr (Sum.inr ⟨6, by decide⟩), [], (0 : Γ₅), blkL ++ [(0 : Γ₅)]⟩ :
          Cfg (LogQd d ⊕ (RenQ ⊕ PowQ)) Γ₅) ∧
      (∀ h ∈ blkL, h ≠ 0) ∧ n ^ d ≤ blkL.length := by
  set m := d * (Nat.log 2 n + 1) with hm_def
  have hm1 : 1 ≤ m := by
    rw [hm_def]
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨k1, h1run, h1nh⟩ := log_seg n d hn hd1
  obtain ⟨k2, h2run, h2nh⟩ := ren_seg n m hm1
  obtain ⟨k3, blkL, h3run, h3nb, h3ge⟩ := pow_seg_shape (m + 2) (n + 1)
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
    rw [h3run]
  refine ⟨k1 + 1 + (k2 + 1 + k3), blkL, hfinal, h3nb, ?_⟩
  have hstep1 : n ^ d ≤ 2 ^ m := by
    rw [hm_def]; exact pow_le_two_pow n d
  have hstep2 : 2 ^ m ≤ (n + 1) * 2 ^ (m + 2) := by
    have hpow : 2 ^ m ≤ 2 ^ (m + 2) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    have hpos : 0 < 2 ^ (m + 2) := Nat.two_pow_pos (m + 2)
    nlinarith
  exact le_trans hstep1 (le_trans hstep2 h3ge)

end PadProof

namespace PadQueryProof

variable (A : List Bool → Bool)

/-- 起始：读头正好在第一格左边那一格空白（左边也是空的）。 -/
theorem ostep_zero_blank (blk : List Γ₅) (buf : List Bool) :
    padQueryOTM.orun A 1 ⟨⟨⟨0, by decide⟩, [], (0 : Γ₅), blk⟩, buf⟩ =
      ⟨⟨⟨1, by decide⟩, [], (0 : Γ₅), blk⟩, buf⟩ := by
  have hnh := not_halted 0 (by decide) [] 0 blk
  have hne := not_ask 0 (by decide)
  rw [OTM.orun, OTM.ostep, if_neg (by simpa using hnh), if_neg hne]
  simp [OTM.orun, OTM.plain, padQueryOTM, TM.step, TM.halted, TM.move]

/-- **入口变体**：读头在块左边那一格空白上 → 缓冲 `true^{块长} ++ [false]`，状态 = 询问。 -/
theorem padQuery_run_blank (blk : List Γ₅) (hn : ∀ h ∈ blk, h ≠ 0) (pre : List Bool) :
    padQueryOTM.orun A (1 + (1 + (blk.length + (1 + 1))))
        ⟨⟨⟨0, by decide⟩, [], (0 : Γ₅), blk⟩, pre⟩ =
      ⟨⟨⟨4, by decide⟩, blk.reverse ++ [0], 0, []⟩,
        pre ++ List.replicate blk.length true ++ [false]⟩ := by
  have h1 := ostep_zero_blank A blk pre
  have h2 := ostep_begin A blk pre
  have h3 := scan_run A blk hn [0] pre
  have h4 := ostep_scan_blank A (blk.reverse ++ [0]) (pre ++ List.replicate blk.length true)
  have h5 := ostep_sep A (blk.reverse ++ [0]) (pre ++ List.replicate blk.length true)
  rw [OTM.orun_add, h1, OTM.orun_add, h2, OTM.orun_add, h3, OTM.orun_add, h4, h5]

end PadQueryProof

end PvsNP

#print axioms PvsNP.PowProof.finish_shape
#print axioms PvsNP.PowProof.powTM_budget_shape
#print axioms PvsNP.PadProof.pow_seg_shape
#print axioms PvsNP.PadProof.pad_run_shape
#print axioms PvsNP.PadQueryProof.ostep_zero_blank
#print axioms PvsNP.PadQueryProof.padQuery_run_blank
