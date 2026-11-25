import PvsNP.RunSafe
import PvsNP.Chain1
import PvsNP.PoseTail

/-!
# 第一条半链：`emit ▸ stepL ▸ bitsEmit ▸ stepL ▸ rwToStart ▸ prep`

把六块砖里的前四段真串起来（`prep` 用 `TM.toOTM` 抬成 OTM）：

* 输入：带子上一个位块 `x`（读头在块头、左边空），缓冲前缀 `pre`；
* 输出：带子 `1^{|x|} #`（= `padChainTM` 的输入约定）、缓冲 `pre ++ 1^{|x|} 0 (x 的位)`
  （= 查询串 v2 的前两段）、状态 = `prep` 的接受态。

拼接方式是「逐段接」：每段跑完拿到**具体终点**，再用 `OTM.eq_of_first_ask_halt`
之类的引理把「第一次到询问态那一步」换出来，于是 `run_oseq` 的前提自动满足 ——
**不需要**给每块砖单独写前缀轨迹引理。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

/-- 左表尾接一格空白：`tail` 只掉第一个元素，所以原样穿过去。 -/
theorem tail_append_zero (l : List Γ₅) (h : l ≠ []) : (l ++ [0]).tail = l.tail ++ [0] := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => rfl

/-- 左表尾接一格空白：`headD` 看的是第一个元素，不受影响。 -/
theorem headD_append_zero (l : List Γ₅) (h : l ≠ []) : (l ++ [0]).headD 0 = l.headD 0 := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => rfl

/-- **前四段拼接**：位块 `x` → 带子 `1^{|x|} #`、缓冲 `pre ++ 1^{|x|} 0 (x 的位)`。 -/
theorem chain_to_prep (ys : List Γ₅) (hne : ys ≠ []) (hnz : ∀ g ∈ ys, g ≠ 0)
    (pre : List Bool) :
    ∃ K : ℕ,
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
  obtain ⟨K1, -, hE1⟩ := chain_emit_bits ys hne hnz pre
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
  obtain ⟨kp, hkp⟩ := PrepProof.prep_run_one_blank_tail ys hne hnz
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
  refine ⟨k3 + 1 + kq, ?_⟩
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

end PvsNP

#print axioms PvsNP.chain_to_prep
