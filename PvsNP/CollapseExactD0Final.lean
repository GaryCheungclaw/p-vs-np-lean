import PvsNP.CollapseExactD0
import PvsNP.CollapseExactD2
import PvsNP.CollapseExactBigDSmall

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000

/-!
# L288 · 义务 A 的 `d = 0` 分支收口 + `ExactGapSmallD` 装配

`CollapseExactD0.lean` 已经给出 `d = 0` 的整机 `d0OTM s`，但只到「步数 ≤ `3|x|+8`」这一层
（`chain_gen` 是 `∃ K ≤ …` 的形式），**不足以**喂 `PrintsExactQueryAt`（那里要求
**恰好** `T |x|` 步时停在询问态）。

本文件补两件事：

* §1：把 `Chain1.chain_emit_bits` 的证明重做一遍，但把**常数取成闭式** `3|ys|+8`
  （原证明里的见证本来就是这个数，只是被 `∃ K` 藏掉了）；空块分支同法（`8 = 3·0+8`）；
* §2：把 `d0OTM s` 跑满 `3|x|+8+1+|d0Tail s|` 步，得到**具体**终点
  `⟨⟨ask, l, a, r⟩, codeQuery s x 1⟩`；`reindex` 打包成 `PrintsExactQueryAt s (fun _ => 1)`；
* §3：`s.d = 0 ⇒ PrintsExactQuery s`，进而 `ExactGapSmallD`；
* §4：接线 —— `pspace_subset_OracleP_of_smallD` + `ExactGapSmallD` ⇒
  `PSPACE ⊆ OracleP codeOracle2`，**不再有任何义务参数**。

判据：零 sorry / 零 admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`；未改任何既有 `.lean`。
-/

namespace PvsNP

namespace D0Proof

/-! ## §0 oracle 机器只改 `inp` 不动运行（`oinit` 以外） -/

/-- 只改 `inp` 字段不改 `orun`：`orun` 只看 `toTM / ask / yes / no / wr`。 -/
theorem OTM.orun_inp_irrel {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (f : Bool → Γ) (O : List Bool → Bool) :
    ∀ (n : ℕ) (c : OCfg Q Γ),
      ({ M with inp := f } : OTM Q Γ).orun O n c = M.orun O n c := by
  intro n
  induction n with
  | zero => intro c; rfl
  | succ n ih =>
    intro c
    rw [OTM.orun_succ, OTM.orun_succ, ih c]
    rfl

/-! ## §1 链的**精确**步数版（常数 `3|ys|+8`，闭式） -/

/-- **空块**：`chain_gen_nil` 的精确版（`8` 步，`8 = 3·0+8`）。 -/
theorem chain_gen_exact_nil (pre : List Bool) :
    front.orun (fun _ => false) 8
        (OSeq.embL (Q₂ := Fin 6) (OSeq.embL (Q₂ := Fin 2)
          (⟨⟨⟨0, by decide⟩, [], ([] : List Γ₅).headD 0, ([] : List Γ₅).tail⟩,
            pre⟩ : OCfg (Fin 5) Γ₅))) =
      OSeq.embR (Q₁ := Fin 5 ⊕ Fin 2) (Q₂ := Fin 6)
        (⟨⟨⟨3, by decide⟩, ([] : List Γ₅).reverse ++ [0], 0, []⟩,
          pre ++ CodeBits.unary ([] : List Γ₅).length
            ++ ([] : List Γ₅).map bitOf⟩ : OCfg (Fin 6) Γ₅) := by
  set O : List Bool → Bool := fun _ => false with hO
  set c0 : OCfg (Fin 5) Γ₅ := ⟨⟨⟨0, by decide⟩, [], (0 : Γ₅), []⟩, pre⟩ with hc0
  have hnz : ∀ g ∈ ([] : List Γ₅), g ≠ 0 := by simp
  have hG1 : OTM.Good O emitOTM c0 2 := by
    have h := EmitProof.emit_good ([] : List Γ₅) hnz pre
    simpa [OTM.Good, c0] using h
  have hemit : emitOTM.orun O 2 c0 =
      (⟨⟨⟨2, by decide⟩, [], (0 : Γ₅), []⟩, pre ++ [false]⟩ : OCfg (Fin 5) Γ₅) := by
    show emitOTM.orun O (([] : List Γ₅).length + 2) _ = _
    rw [show c0 = (⟨⟨⟨0, by decide⟩, [], ([] : List Γ₅).headD 0, ([] : List Γ₅).tail⟩,
        pre⟩ : OCfg (Fin 5) Γ₅) from rfl,
      EmitProof.emit_run ([] : List Γ₅) hnz pre]
    simp
  have hc1 : (emitOTM.orun O 2 c0).cfg.state = emitOTM.ask := by rw [hemit]; rfl
  -- 阶段 A：`emit` 跑完再交接左移一格
  have hmid3 : (emitOTM.oseq stepLOTM).orun O 3 (OSeq.embL (Q₂ := Fin 2) c0) =
      OSeq.embR (Q₁ := Fin 5) (Q₂ := Fin 2)
        (⟨⟨stepLOTM.start, [], (0 : Γ₅), []⟩, pre ++ [false]⟩ :
          OCfg (Fin 2) Γ₅) := by
    have h := OSeqProof.run_oseq (M := emitOTM) (N := stepLOTM) (hbl := rfl) O c0 2
      hG1 hc1 0
    rw [h, hemit]
    simp only [OSeq.embR, OTM.orun]
  have hstep1 : (emitOTM.oseq stepLOTM).orun O 4 (OSeq.embL (Q₂ := Fin 2) c0) =
      OSeq.embR (Q₁ := Fin 5) (Q₂ := Fin 2)
        (⟨⟨⟨1, by decide⟩, [], (0 : Γ₅), [0]⟩, pre ++ [false]⟩ :
          OCfg (Fin 2) Γ₅) := by
    have h := OSeqProof.run_oseq (M := emitOTM) (N := stepLOTM) (hbl := rfl) O c0 2
      hG1 hc1 1
    rw [h, hemit]
    simp only [OSeq.embR]
    rw [show stepLOTM.start = (⟨0, by decide⟩ : Fin 2) from rfl,
      PoseProof.stepL_run (A := O) (l := ([] : List Γ₅)) (a := (0 : Γ₅)) (r := [])
        (buf := pre ++ [false])]
    simp
  -- 阶段 A 前缀无害
  have hpre2 : ∀ i < 4,
      ¬ (emitOTM.oseq stepLOTM).toTM.halted
          ((emitOTM.oseq stepLOTM).orun O i (OSeq.embL (Q₂ := Fin 2) c0)).cfg ∧
        ((emitOTM.oseq stepLOTM).orun O i (OSeq.embL (Q₂ := Fin 2) c0)).cfg.state
          ≠ (emitOTM.oseq stepLOTM).ask := by
    intro i hi
    by_cases hle : i ≤ 2
    · rw [OSeqProof.run_embL (M := emitOTM) (N := stepLOTM) (O := O) (c := c0) (t := i)
        (fun j hj => hG1 j (by omega))]
      exact ⟨OSeqProof.not_halted_inl emitOTM stepLOTM _ _ _ _,
        OSeqProof.not_ask_inl emitOTM stepLOTM _⟩
    · have hi' : i = 3 := by omega
      subst hi'
      refine ⟨?_, ?_⟩
      · rw [hmid3]
        rintro (h | h) <;>
          exact absurd (congrArg Fin.val (Sum.inr.inj h)) (by simp [stepLOTM])
      · rw [hmid3]
        intro h
        exact absurd (congrArg Fin.val (Sum.inr.inj h)) (by simp [stepLOTM])
  have hc2 : ((emitOTM.oseq stepLOTM).orun O 4 (OSeq.embL (Q₂ := Fin 2) c0)).cfg.state
      = (emitOTM.oseq stepLOTM).ask := by rw [hstep1]; rfl
  -- 阶段 B：接位发射段（空转 3 步）
  have h := OSeqProof.run_oseq (M := emitOTM.oseq stepLOTM) (N := bitsEmitOTM) (hbl := rfl)
    O (OSeq.embL (Q₂ := Fin 2) c0) 4 hpre2 hc2 3
  have hh := h
  simp only [hstep1, OSeq.embR] at hh
  rw [show bitsEmitOTM.start = (⟨0, by decide⟩ : Fin 6) from rfl] at hh
  rw [bitsEmit_blank_run O (pre ++ [false])] at hh
  have hbuf : pre ++ CodeBits.unary ([] : List Γ₅).length ++ ([] : List Γ₅).map bitOf
      = pre ++ [false] := by
    simp [CodeBits.unary]
  rw [hbuf]
  exact hh

/-- **非空块**：`chain_emit_bits` 的精确版（常数取闭式 `3|ys|+8`）。 -/
theorem chain_gen_exact_cons (ys : List Γ₅) (hne : ys ≠ []) (hnz : ∀ g ∈ ys, g ≠ 0)
    (pre : List Bool) :
    front.orun (fun _ => false) (3 * ys.length + 8)
        (OSeq.embL (Q₂ := Fin 6) (OSeq.embL (Q₂ := Fin 2)
          (⟨⟨⟨0, by decide⟩, [], ys.headD 0, ys.tail⟩, pre⟩ : OCfg (Fin 5) Γ₅))) =
      OSeq.embR (Q₁ := Fin 5 ⊕ Fin 2) (Q₂ := Fin 6)
        (⟨⟨⟨3, by decide⟩, ys.reverse ++ [0], 0, []⟩,
          pre ++ CodeBits.unary ys.length ++ ys.map bitOf⟩ : OCfg (Fin 6) Γ₅) := by
  set O : List Bool → Bool := fun _ => false
  set buf1 : List Bool := pre ++ List.replicate ys.length true ++ [false]
  set l' : List Γ₅ := (ys.reverse).tail
  set g' : Γ₅ := (ys.reverse).headD 0
  set c0 : OCfg (Fin 5) Γ₅ := ⟨⟨⟨0, by decide⟩, [], ys.headD 0, ys.tail⟩, pre⟩
  have hpre1 := EmitProof.emit_good ys hnz pre
  have hc1 : (emitOTM.orun O (ys.length + 2) c0).cfg.state = emitOTM.ask := by
    rw [EmitProof.emit_run ys hnz pre]; rfl
  -- 步骤 1：`emit` 跑完 → 交接 → `stepL` 左移一格
  have hstep1 : (emitOTM.oseq stepLOTM).orun O ((ys.length + 2) + 1 + 1) (OSeq.embL (Q₂ := Fin 2) c0) =
      OSeq.embR (Q₁ := Fin 5) (Q₂ := Fin 2)
        (⟨⟨⟨1, by decide⟩, l', g', [0]⟩, buf1⟩ : OCfg (Fin 2) Γ₅) := by
    have hemit : emitOTM.orun O (ys.length + 2) c0 =
        (⟨⟨⟨2, by decide⟩, ys.reverse, 0, []⟩, buf1⟩ : OCfg (Fin 5) Γ₅) := by
      rw [show c0 = (⟨⟨⟨0, by decide⟩, [], ys.headD 0, ys.tail⟩, pre⟩ : OCfg (Fin 5) Γ₅)
        from rfl, EmitProof.emit_run ys hnz pre]
    have h := OSeqProof.run_oseq (M := emitOTM) (N := stepLOTM) (hbl := rfl) (O := O)
      (c := c0) (t := ys.length + 2) (hpre := hpre1) (hc := hc1) (j := 1)
    have h' : (emitOTM.oseq stepLOTM).orun O ((ys.length + 2) + 1 + 1) (OSeq.embL (Q₂ := Fin 2) c0) =
        OSeq.embR (Q₁ := Fin 5) (Q₂ := Fin 2)
          (stepLOTM.orun O 1 (⟨⟨stepLOTM.start, ys.reverse, 0, []⟩, buf1⟩ : OCfg (Fin 2) Γ₅)) := by
      simpa [hemit, OSeq.embR] using h
    rw [show stepLOTM.start = (⟨0, by decide⟩ : Fin 2) from rfl] at h'
    rw [PoseProof.stepL_run (A := O) (l := ys.reverse) (a := (0 : Γ₅)) (r := [])
      (buf := buf1)] at h'
    exact h'
  -- 交接那一刻（还没跑 `stepL`）
  have hmid : (emitOTM.oseq stepLOTM).orun O ((ys.length + 2) + 1) (OSeq.embL (Q₂ := Fin 2) c0) =
      OSeq.embR (Q₁ := Fin 5) (Q₂ := Fin 2)
        (⟨⟨⟨0, by decide⟩, ys.reverse, 0, []⟩, buf1⟩ : OCfg (Fin 2) Γ₅) := by
    rw [OTM.orun_succ, OSeqProof.run_embL (M := emitOTM) (N := stepLOTM) (O := O)
      (c := c0) (t := ys.length + 2) hpre1, EmitProof.emit_run ys hnz pre]
    exact OSeqProof.ostep_embL_ask (M := emitOTM) (N := stepLOTM) O _ rfl
  -- 步骤 2 的前提
  have hpre2 : ∀ i < (ys.length + 2) + 1 + 1,
      ¬ (emitOTM.oseq stepLOTM).toTM.halted ((emitOTM.oseq stepLOTM).orun O i (OSeq.embL (Q₂ := Fin 2) c0)).cfg ∧
      ((emitOTM.oseq stepLOTM).orun O i (OSeq.embL (Q₂ := Fin 2) c0)).cfg.state ≠ (emitOTM.oseq stepLOTM).ask := by
    intro i hi
    by_cases hle : i ≤ ys.length + 2
    · rw [OSeqProof.run_embL (M := emitOTM) (N := stepLOTM) (O := O) (c := c0) (t := i)
        (fun j hj => hpre1 j (by omega))]
      exact ⟨OSeqProof.not_halted_inl emitOTM stepLOTM _ _ _ _,
        OSeqProof.not_ask_inl emitOTM stepLOTM _⟩
    · have hi' : i = ys.length + 2 + 1 := by omega
      subst hi'
      refine ⟨?_, ?_⟩
      · rw [hmid]
        rintro (h | h) <;> exact absurd (congrArg Fin.val (Sum.inr.inj h)) (by simp [stepLOTM])
      · rw [hmid]
        intro h
        exact absurd (congrArg Fin.val (Sum.inr.inj h)) (by simp [stepLOTM])
  have hc2 : ((emitOTM.oseq stepLOTM).orun O ((ys.length + 2) + 1 + 1) (OSeq.embL (Q₂ := Fin 2) c0)).cfg.state
      = (emitOTM.oseq stepLOTM).ask := by
    rw [hstep1]; rfl
  -- `bitsEmit` 的接缝前提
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
  have hl'len : l'.length + 1 = ys.length := by
    have hlen := congrArg List.length hblk
    simp at hlen
    omega
  have hblklen : (l'.reverse ++ [g']).length = ys.length := by
    rw [hblk]
  have hmain : front.orun O (((ys.length + 2) + 1 + 1) + 1 +
      (((l'.length + 2) + 1) + ((l'.reverse ++ [g']).length + 1)))
      (OSeq.embL (Q₂ := Fin 6) (OSeq.embL (Q₂ := Fin 2) c0)) =
      OSeq.embR (Q₁ := Fin 5 ⊕ Fin 2) (Q₂ := Fin 6)
        (⟨⟨⟨3, by decide⟩, ys.reverse ++ [0], 0, []⟩,
          buf1 ++ ys.map bitOf⟩ : OCfg (Fin 6) Γ₅) := by
    rw [OSeqProof.run_oseq (M := emitOTM.oseq stepLOTM) (N := bitsEmitOTM) (hbl := rfl)
      (O := O) (c := (OSeq.embL (Q₂ := Fin 2) c0)) (t := (ys.length + 2) + 1 + 1)
      (hpre := hpre2) (hc := hc2)
      (j := ((l'.length + 2) + 1) + ((l'.reverse ++ [g']).length + 1))]
    rw [hstep1]
    simp only [OSeq.embR]
    have hbits : bitsEmitOTM.orun O (((l'.length + 2) + 1) + ((l'.reverse ++ [g']).length + 1))
        (⟨⟨⟨0, by decide⟩, l', g', [0]⟩, buf1⟩ : OCfg (Fin 6) Γ₅) =
        ⟨⟨⟨3, by decide⟩, ys.reverse ++ [0], 0, []⟩,
          pre ++ List.replicate ys.length true ++ [false] ++ ys.map bitOf⟩ := by
      rw [BitsEmitProof.bitsEmit_block (A := O) (l := l') hl' hg' []]
      rw [hblk]
    rw [show bitsEmitOTM.start = (⟨0, by decide⟩ : Fin 6) from rfl]
    rw [hbits]
  have harith : ((ys.length + 2) + 1 + 1) + 1 +
      (((l'.length + 2) + 1) + ((l'.reverse ++ [g']).length + 1)) = 3 * ys.length + 8 := by
    omega
  rw [harith] at hmain
  simpa only [buf1, CodeBits.unary, List.append_assoc] using hmain

/-- **总汇（精确步数）**：任意非空白块（含空块）→ 恰好 `3|ys|+8` 步后
缓冲 `pre ++ unary |ys| ++ ys 的位`、状态 = 询问态。 -/
theorem chain_gen_exact (ys : List Γ₅) (hnz : ∀ g ∈ ys, g ≠ 0) (pre : List Bool) :
    front.orun (fun _ => false) (3 * ys.length + 8)
        (OSeq.embL (Q₂ := Fin 6) (OSeq.embL (Q₂ := Fin 2)
          (⟨⟨⟨0, by decide⟩, [], ys.headD 0, ys.tail⟩, pre⟩ : OCfg (Fin 5) Γ₅))) =
      OSeq.embR (Q₁ := Fin 5 ⊕ Fin 2) (Q₂ := Fin 6)
        (⟨⟨⟨3, by decide⟩, ys.reverse ++ [0], 0, []⟩,
          pre ++ CodeBits.unary ys.length ++ ys.map bitOf⟩ : OCfg (Fin 6) Γ₅) := by
  cases ys with
  | nil => simpa using chain_gen_exact_nil pre
  | cons g t => exact chain_gen_exact_cons (g :: t) (by simp) hnz pre

/-! ## §2 整机 `d0OTM s` 的**具体**终点（恰好多步数） -/

theorem d0_accept_ne_reject (s : SpaceDecider) :
    (d0OTM s).accept ≠ (d0OTM s).reject := by
  intro h
  have h' := congrArg Fin.val (Sum.inr.inj h)
  simp only [codeEmitOTM, Fin.val_mk] at h'
  omega

/-- **`d0OTM_run`**：`d = 0` 的整机跑 `3|x|+8+1+|d0Tail s|` 步，停在询问态，
缓冲逐字 `codeQuery s x 1`（即 `g n = n ^ 0 + 0 = 1`）。 -/
theorem d0OTM_run (s : SpaceDecider) (x : List Bool) :
    ∃ (l : List Γ₅) (a : Γ₅) (r : List Γ₅),
      (d0OTM s).orun codeOracle2 (3 * x.length + 8 + 1 + (d0Tail s).length)
          ((d0OTM s).oinit x) =
        ⟨⟨(d0OTM s).ask, l, a, r⟩, codeQuery s x 1⟩ := by
  set ys : List Γ₅ := blkOf x
  have hlen : ys.length = x.length := by simpa [ys] using blkOf_length x
  have hmap : ys.map bitOf = x := by simpa [ys] using map_bitOf_blkOf x
  have hnz : ∀ g ∈ ys, g ≠ 0 := by simpa [ys] using blkOf_ne_zero x
  set c0 : OCfg (Fin 5) Γ₅ := ⟨⟨⟨0, by decide⟩, [], ys.headD 0, ys.tail⟩, []⟩
  set c0' : OCfg ((Fin 5 ⊕ Fin 2) ⊕ Fin 6) Γ₅ :=
    OSeq.embL (Q₂ := Fin 6) (OSeq.embL (Q₂ := Fin 2) c0)
  -- 前段：精确 `3|x|+8` 步
  have hexact : front.orun (fun _ => false) (3 * x.length + 8) c0' =
      ⟨⟨front.ask, ys.reverse ++ [0], (0 : Γ₅), []⟩,
        CodeBits.unary x.length ++ x⟩ := by
    have h := chain_gen_exact ys hnz []
    rw [hlen, hmap] at h
    have hrhs : OSeq.embR (Q₁ := Fin 5 ⊕ Fin 2) (Q₂ := Fin 6)
        (⟨⟨⟨3, by decide⟩, ys.reverse ++ [0], (0 : Γ₅), []⟩,
          [] ++ CodeBits.unary x.length ++ x⟩ : OCfg (Fin 6) Γ₅)
        = ⟨⟨front.ask, ys.reverse ++ [0], (0 : Γ₅), []⟩, CodeBits.unary x.length ++ x⟩ := rfl
    have hlhs : (OSeq.embL (Q₂ := Fin 6) (OSeq.embL (Q₂ := Fin 2)
        (⟨⟨⟨0, by decide⟩, [], ys.headD 0, ys.tail⟩, []⟩ : OCfg (Fin 5) Γ₅))) = c0' := rfl
    rw [hlhs, hrhs] at h
    exact h
  -- Good（在 `fun _ => false` 下）+ oracle 无关性
  have hgood : OTM.Good (fun _ => false) front c0' (3 * x.length + 8) :=
    OTM.good_of_endpoint_ask front (fun _ => false)
      front_ask_ne_accept front_ask_ne_reject rfl rfl (by rw [hexact])
  have hrun0 : front.orun codeOracle2 (3 * x.length + 8) c0' =
      ⟨⟨front.ask, ys.reverse ++ [0], (0 : Γ₅), []⟩,
        CodeBits.unary x.length ++ x⟩ := by
    rw [← OTM.orun_congr_of_good front (fun _ => false) codeOracle2 _ _ hgood]
    exact hexact
  have hstate : (front.orun codeOracle2 (3 * x.length + 8) c0').cfg.state = front.ask := by
    rw [hrun0]
  have hpre : ∀ i < 3 * x.length + 8,
      ¬ front.toTM.halted ((front.orun codeOracle2 i c0')).cfg ∧
        ((front.orun codeOracle2 i c0')).cfg.state ≠ front.ask := by
    intro i hi
    rw [← OTM.orun_congr_of_good front (fun _ => false) codeOracle2 i c0'
      (fun j hj => hgood j (by omega))]
    exact hgood i hi
  have hrun := OSeqProof.run_oseq (M := front) (N := codeEmitOTM (d0Tail s)) (hbl := rfl)
    codeOracle2 c0' (3 * x.length + 8) hpre hstate (d0Tail s).length
  rw [hrun0] at hrun
  have hE := codeEmit_run (d0Tail s) codeOracle2
    (CodeBits.unary x.length ++ x) (ys.reverse ++ [0]) (0 : Γ₅) []
  rw [hE] at hrun
  have hbuf : (CodeBits.unary x.length ++ x) ++ d0Tail s = codeQuery s x 1 := by
    simp only [d0Tail, codeQuery, List.append_assoc]
  rw [hbuf] at hrun
  refine ⟨ys.reverse ++ [0], (0 : Γ₅), [], ?_⟩
  have hbridge : (d0OTM s).orun codeOracle2 (3 * x.length + 8 + 1 + (d0Tail s).length)
        ((d0OTM s).oinit x)
      = (front.oseq (codeEmitOTM (d0Tail s))).orun codeOracle2
          (3 * x.length + 8 + 1 + (d0Tail s).length)
          (OSeq.embL (Q₂ := Fin ((d0Tail s).length + 3)) c0') := by
    have h1 : (d0OTM s).orun codeOracle2 (3 * x.length + 8 + 1 + (d0Tail s).length)
          ((d0OTM s).oinit x)
        = (front.oseq (codeEmitOTM (d0Tail s))).orun codeOracle2
            (3 * x.length + 8 + 1 + (d0Tail s).length) ((d0OTM s).oinit x) :=
      OTM.orun_inp_irrel (front.oseq (codeEmitOTM (d0Tail s)))
        (fun b => if b then c1 else cX) codeOracle2
        (3 * x.length + 8 + 1 + (d0Tail s).length) ((d0OTM s).oinit x)
    rw [h1, d0_start s x]
  rw [hbridge]
  have hfin : OSeq.embR (Q₁ := (Fin 5 ⊕ Fin 2) ⊕ Fin 6)
      (Q₂ := Fin ((d0Tail s).length + 3))
      (⟨⟨(codeEmitOTM (d0Tail s)).ask, ys.reverse ++ [0], (0 : Γ₅), []⟩,
        codeQuery s x 1⟩ : OCfg (Fin ((d0Tail s).length + 3)) Γ₅)
      = ⟨⟨(d0OTM s).ask, ys.reverse ++ [0], (0 : Γ₅), []⟩, codeQuery s x 1⟩ := rfl
  rw [hfin] at hrun
  exact hrun

end D0Proof

/-! ## §3 打包：`PrintsExactQueryAt s (fun _ => 1)` -/

/-- **`d = 0` 的精确打印机（预算恒 `1`）**：`d0OTM s` 跑 `d0Steps s |x|` 步停在询问态，
缓冲逐字 `codeQuery s x 1`。 -/
theorem printsExactQueryAt_const1 (s : SpaceDecider) :
    PrintsExactQueryAt s (fun _ => 1) := by
  let K : ℕ := Fintype.card (((Fin 5 ⊕ Fin 2) ⊕ Fin 6)
    ⊕ Fin ((D0Proof.d0Tail s).length + 3))
  let e : (((Fin 5 ⊕ Fin 2) ⊕ Fin 6) ⊕ Fin ((D0Proof.d0Tail s).length + 3)) ≃ Fin K :=
    Fintype.equivFin _
  let M : OTM (Fin K) (Fin 5) := (D0Proof.d0OTM s).reindex e
  refine ⟨K, 5, M, D0Proof.d0Steps s, D0Proof.d0Steps_poly s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact D0Proof.d0_ask_ne_accept s (e.injective h)
  · intro h
    exact D0Proof.d0_ask_ne_reject s (e.injective h)
  · rfl
  · rfl
  · intro h
    exact D0Proof.d0_accept_ne_reject s (e.injective h)
  · intro x
    obtain ⟨l, a, r, hrun⟩ := D0Proof.d0OTM_run s x
    have hK : D0Proof.d0Steps s x.length = 3 * x.length + 8 + 1 + (D0Proof.d0Tail s).length := by
      simp only [D0Proof.d0Steps]
      omega
    have h1 : M.orun codeOracle2 (D0Proof.d0Steps s x.length) (M.oinit x)
        = OCfg.reindex e ⟨⟨(D0Proof.d0OTM s).ask, l, a, r⟩, codeQuery s x 1⟩ := by
      rw [hK, OTMProof.reindex_oinit, OTMProof.reindex_orun, hrun]
    exact ⟨by rw [h1]; rfl, by rw [h1]; rfl⟩

/-! ## §4 `s.d = 0` ⇒ `PrintsExactQuery s`，以及 `ExactGapSmallD` 装配 -/

/-- **`d = 0` 分支**：`s.d = 0 ⇒ PrintsExactQuery s`（预算 `|x|^0+0 = 1`）。 -/
theorem ExactGapSmallD_d0 (s : SpaceDecider) (hd : s.d = 0) : PrintsExactQuery s := by
  obtain ⟨k, m, M, T, hP, h1, h2, h3, h4, h5, hpt⟩ := printsExactQueryAt_const1 s
  refine ⟨k, m, M, T, hP, h1, h2, h3, h4, h5, fun x => ?_⟩
  obtain ⟨hs, hb⟩ := hpt x
  refine ⟨hs, ?_⟩
  rw [hb]
  have hidx : x.length ^ s.d + s.d = 1 := by simp [hd]
  show codeQuery s x 1 = codeQuery s x (x.length ^ s.d + s.d)
  rw [hidx]

/-- **义务 A 收口**：`ExactGapSmallD`（`s.d = 0` 本文件 + `s.d = 2` 走 `ExactGapD2`）。 -/
theorem ExactGapSmallD_final : ExactGapSmallD :=
  fun s h => h.elim (fun h0 => ExactGapSmallD_d0 s h0) (fun h2 => ExactGapD2 s h2)

/-- **最终接线（无条件）**：`PSPACE ⊆ P^{codeOracle2}` —— 义务 A、B 都不再是参数。 -/
theorem pspace_subset_OracleP_unconditional_final : PSPACE ⊆ OracleP codeOracle2 :=
  pspace_subset_OracleP_of_smallD ExactGapSmallD_final

end PvsNP

#print axioms PvsNP.D0Proof.OTM.orun_inp_irrel
#print axioms PvsNP.D0Proof.chain_gen_exact_nil
#print axioms PvsNP.D0Proof.chain_gen_exact_cons
#print axioms PvsNP.D0Proof.chain_gen_exact
#print axioms PvsNP.D0Proof.d0_accept_ne_reject
#print axioms PvsNP.D0Proof.d0OTM_run
#print axioms PvsNP.printsExactQueryAt_const1
#print axioms PvsNP.ExactGapSmallD_d0
#print axioms PvsNP.ExactGapSmallD_final
#print axioms PvsNP.pspace_subset_OracleP_unconditional_final
