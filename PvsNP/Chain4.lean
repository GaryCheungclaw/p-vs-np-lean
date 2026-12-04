import PvsNP.Chain3
import PvsNP.LogTMd

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000

/-!
# 前七段拼接：`emit ▸ stepL ▸ bitsEmit ▸ stepL ▸ rwToStart ▸ prep ▸ pad ▸ padQuery`

在 `chain_to_prep`（前五段）后面接上 pad 段和 padQuery 段：

* `pad`（`TM`，抬成 OTM）把带子从 `1^n #` 撑到「左空、读头空白、右边一整块非空白」，
  块长 ≥ `n^d`；缓冲不动；
* `padQuery` 从左端空白出发，把整块发成 `true^{块长} ++ [false]`，停在**询问态**。

终点缓冲 = `pre ++ 1^{|x|} 0 bits(x) ++ 1^{块长} 0`，正是查询串 v2 的前三段。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

/-- 状态类型缩写：前五段（`QsA`）、加 pad（`QsB`）、再加 padQuery（`QsC`）。 -/
abbrev QsA : Type := ((((Fin 5 ⊕ Fin 2) ⊕ Fin 6) ⊕ Fin 2) ⊕ Fin 3) ⊕ Fin 4

abbrev QsSQ (d : ℕ) : Type := LogQd d ⊕ (RenQ ⊕ PowQ)

abbrev QsB (d : ℕ) : Type := QsA ⊕ QsSQ d

abbrev QsC (d : ℕ) : Type := QsB d ⊕ Fin 7

namespace TM

/-- **首次停机**：`run N c = c'` 且 `c'` 停机 → 存在 `k ≤ N`，`k` 之前都没停机。 -/
theorem exists_run_first_halt {Q Γ : Type} [DecidableEq Q] (K : TM Q Γ) {c c' : Cfg Q Γ} {N : ℕ}
    (hN : K.run N c = c') (hhalt : K.halted c') :
    ∃ k ≤ N, K.run k c = c' ∧ ∀ i < k, ¬ K.halted (K.run i c) := by
  have hex : ∃ k, K.halted (K.run k c) := ⟨N, by rw [hN]; exact hhalt⟩
  have hkh : K.halted (K.run (Nat.find hex) c) := Nat.find_spec hex
  have hNacc : K.halted (K.run N c) := by rw [hN]; exact hhalt
  have hfr : K.run N c = K.run (Nat.find hex) c := by
    have h1 : K.run (Nat.find hex + (N - Nat.find hex)) c
        = K.run (N - Nat.find hex) (K.run (Nat.find hex) c) :=
      TM.run_add (M := K) (Nat.find hex) (N - Nat.find hex) c
    rw [Nat.add_sub_of_le (Nat.find_le hNacc), TM.run_of_halted K hkh] at h1
    exact h1
  refine ⟨Nat.find hex, Nat.find_le hNacc, by rw [← hfr]; exact hN, ?_⟩
  intro i hi hh
  exact Nat.find_min hex hi hh

end TM

namespace PadQueryProof

variable (A : List Bool → Bool)

/-- 发射段（块尾多一格空白）：`scan_run` 的变体，最后一步落在那格空白上。 -/
theorem scan_run_pad (ys : List Γ₅) (hne : ys ≠ []) (hnz : ∀ g ∈ ys, g ≠ 0)
    (l : List Γ₅) (pre : List Bool) :
    padQueryOTM.orun A ys.length ⟨⟨⟨2, by decide⟩, l, ys.headD 0, ys.tail ++ [(0 : Γ₅)]⟩, pre⟩ =
      ⟨⟨⟨2, by decide⟩, ys.reverse ++ l, 0, []⟩, pre ++ List.replicate ys.length true⟩ := by
  revert l pre
  induction ys with
  | nil => intro l pre; exact absurd rfl hne
  | cons g t ih =>
    intro l pre
    simp only [List.headD_cons, List.tail_cons]
    have hg : g ≠ (0 : Γ₅) := hnz g (by simp)
    have htnz : ∀ h ∈ t, h ≠ 0 := fun h hh => hnz h (by simp [hh])
    rw [show (g :: t).length = 1 + t.length from by rw [List.length_cons]; omega,
      OTM.orun_add, ostep_scan A hg l (t ++ [(0 : Γ₅)]) pre]
    cases t with
    | nil =>
      rfl
    | cons c t' =>
      have hhd : ((c :: t') ++ [(0 : Γ₅)]).headD 0 = (c :: t').headD 0 :=
        headD_append_of_ne 0 (by simp)
      have htl : ((c :: t') ++ [(0 : Γ₅)]).tail = (c :: t').tail ++ [(0 : Γ₅)] := by
        rw [List.tail_append_of_ne_nil (by simp)]
      have hb : pre ++ List.replicate (1 + (c :: t').length) true
          = (pre ++ [true]) ++ List.replicate (c :: t').length true := by
        rw [show 1 + (c :: t').length = (c :: t').length + 1 from by omega,
          List.replicate_succ, List.append_assoc, List.singleton_append]
      rw [hhd, htl, ih (by simp) htnz (g :: l) (pre ++ [true]), hb]
      congr 1
      simp [List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append]

/-- **入口变体（带尾空白）**：读头在块左边那一格空白上 → 缓冲 `true^{块长} ++ [false]`。 -/
theorem padQuery_run_blank_pad (blk : List Γ₅) (hne : blk ≠ [])
    (hn : ∀ h ∈ blk, h ≠ 0) (pre : List Bool) :
    padQueryOTM.orun A (1 + (1 + (blk.length + (1 + 1))))
        ⟨⟨⟨0, by decide⟩, [], (0 : Γ₅), blk ++ [(0 : Γ₅)]⟩, pre⟩ =
      ⟨⟨⟨4, by decide⟩, blk.reverse ++ [0], 0, []⟩,
        pre ++ List.replicate blk.length true ++ [false]⟩ := by
  have h1 := ostep_zero_blank A (blk ++ [(0 : Γ₅)]) pre
  have h2 := ostep_begin A (blk ++ [(0 : Γ₅)]) pre
  have hhd : (blk ++ [(0 : Γ₅)]).headD 0 = blk.headD 0 := headD_append_zero blk hne
  have htl : (blk ++ [(0 : Γ₅)]).tail = blk.tail ++ [(0 : Γ₅)] := tail_append_zero blk hne
  have h3 := scan_run_pad A blk hne hn [0] pre
  have h4 := ostep_scan_blank A (blk.reverse ++ [0]) (pre ++ List.replicate blk.length true)
  have h5 := ostep_sep A (blk.reverse ++ [0]) (pre ++ List.replicate blk.length true)
  rw [OTM.orun_add, h1, OTM.orun_add, h2, hhd, htl, OTM.orun_add, h3, OTM.orun_add, h4, h5]

end PadQueryProof

/-- 七段复合机的起点配置（六层 `embL`）。 -/
def start7 (ys : List Γ₅) (pre : List Bool) (d : ℕ) : OCfg (QsC d) Γ₅ :=
  OSeq.embL (Q₂ := Fin 7) (OSeq.embL (Q₂ := LogQd d ⊕ (RenQ ⊕ PowQ)) (OSeq.embL (Q₂ := Fin 4)
    (OSeq.embL (Q₂ := Fin 3) (OSeq.embL (Q₂ := Fin 2) (OSeq.embL (Q₂ := Fin 6)
      (OSeq.embL (Q₂ := Fin 2)
        (⟨⟨⟨0, by decide⟩, [], ys.headD 0, ys.tail⟩, pre⟩ : OCfg (Fin 5) Γ₅)))))))

/-- **前七段拼接**：位块 `x` → 查询缓冲 `pre ++ 1^{|x|} 0 bits(x) ++ 1^{块长} 0`，停在询问态。 -/
theorem chain_to_query (ys : List Γ₅) (hne : ys ≠ []) (hnz : ∀ g ∈ ys, g ≠ 0)
    (pre : List Bool) (d : ℕ) (hd1 : 1 ≤ d) :
    ∃ K : ℕ, ∃ blkL : List Γ₅,
      ((((((((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).oseq stepLOTM).oseq rwToStartOTM).oseq
            prepTM.toOTM).oseq (padChainTM d).toOTM).oseq padQueryOTM).orun (fun _ => false) K
          (start7 ys pre d) =
        OSeq.embR (Q₁ := QsB d) (Q₂ := Fin 7)
          (⟨⟨⟨4, by decide⟩, blkL.reverse ++ [0], 0, []⟩,
            pre ++ List.replicate ys.length true ++ [false] ++ ys.map bitOf
              ++ List.replicate blkL.length true ++ [false]⟩ : OCfg (Fin 7) Γ₅)) ∧
      (∀ h ∈ blkL, h ≠ 0) ∧ ys.length ^ d ≤ blkL.length := by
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
  obtain ⟨K1, h1⟩ := chain_to_prep ys hne hnz pre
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
  obtain ⟨kpad, blkL, hpadrun, hpadnb, hpadge⟩ := PadProof.pad_run_shape ys.length d hlen hd1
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
  refine ⟨k3 + 1 + kq, blkL, ?_, hpadnb, hpadge⟩
  show M7.orun O (k3 + 1 + kq) E7 =
    (OSeq.embR (Q₁ := QsB d) (Q₂ := Fin 7)
      (⟨⟨⟨4, by decide⟩, blkL.reverse ++ [0], 0, []⟩,
        buf2 ++ List.replicate blkL.length true ++ [false]⟩ : OCfg (Fin 7) Γ₅))
  rw [show M7 = M6.oseq padQueryOTM from rfl, OSeqProof.run_oseq (M := M6) (N := padQueryOTM)
      (hbl := rfl) O E6 k3 hG3 (by rw [hB2pos]; rfl) kq, hB2pos]
  simp only [OSeq.embR]
  rw [show padQueryOTM.start = (⟨0, by decide⟩ : Fin 7) from rfl]
  exact congrArg (OSeq.embR (Q₁ := QsB d) (Q₂ := Fin 7)) hqr

end PvsNP

#print axioms PvsNP.TM.exists_run_first_halt
#print axioms PvsNP.PadQueryProof.scan_run_pad
#print axioms PvsNP.PadQueryProof.padQuery_run_blank_pad
#print axioms PvsNP.chain_to_query
