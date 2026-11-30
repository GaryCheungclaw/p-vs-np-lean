import PvsNP.ExactPrinter
import PvsNP.Chain6

set_option maxHeartbeats 1600000

/-!
# L276 · 工单②：`d = 0` 的精确预算打印机（预算恒为 `1`）

`s.d = 0` 时预算函数 `fun n => n ^ 0 + 0` 恒等于 `1`，所以查询串是

    codeQuery s x 1 = unary |x| ++ x ++ unary 1 ++ codeTail s

* 前半截 `unary |x| ++ x`：仓库已证（`Chain1.chain_emit_bits`，`emit ▸ stepL ▸ bitsEmit`）；
* 尾巴 `unary 1 ++ codeTail s = [true, false] ++ codeTail s`：常数串，用 `codeEmitOTM` 发。

本文件把两者用 `oseq` 串成整机 `d0OTM s`，并补齐 `chain_emit_bits` 没覆盖的空输入
（`x = []`：`emit` 的 `ys = []` 分支照跑，吐 `[false]`，位发射段空转 3 步）。

判据：零 sorry / 零 admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`；未改任何既有 `.lean`。
-/

namespace PvsNP

namespace D0Proof

/-- 前段机：`emit ▸ stepL ▸ bitsEmit`（把位块变成 `1^{|x|} 0 ++ x` 的位流）。 -/
abbrev front : OTM ((Fin 5 ⊕ Fin 2) ⊕ Fin 6) Γ₅ := (emitOTM.oseq stepLOTM).oseq bitsEmitOTM

theorem front_ask_ne_accept : front.ask ≠ front.accept := by decide
theorem front_ask_ne_reject : front.ask ≠ front.reject := by decide
theorem front_yes : front.yes = front.accept := rfl
theorem front_no : front.no = front.reject := rfl

/-- 空块位流：`bitsEmit` 从「回卷后的空白姿势」空转 3 步进询问态，一位不发。 -/
theorem bitsEmit_blank_run (A : List Bool → Bool) (pre : List Bool) :
    bitsEmitOTM.orun A 3 ⟨⟨⟨0, by decide⟩, [], (0 : Γ₅), [0]⟩, pre⟩ =
      ⟨⟨⟨3, by decide⟩, [0], (0 : Γ₅), []⟩, pre⟩ := by
  have h0 : bitsEmitOTM.orun A 1 ⟨⟨⟨0, by decide⟩, [], (0 : Γ₅), [0]⟩, pre⟩ =
      (⟨⟨⟨1, by decide⟩, [], (0 : Γ₅), [0]⟩, pre⟩ : OCfg (Fin 6) Γ₅) :=
    BitsEmitProof.ostep_stop A ([] : List Γ₅) [0] pre
  have h1 : bitsEmitOTM.orun A 1 ⟨⟨⟨1, by decide⟩, [], (0 : Γ₅), [0]⟩, pre⟩ =
      (⟨⟨⟨2, by decide⟩, [0], (0 : Γ₅), []⟩, pre⟩ : OCfg (Fin 6) Γ₅) :=
    BitsEmitProof.ostep_begin A [0] pre
  have h2 : bitsEmitOTM.orun A 1 ⟨⟨⟨2, by decide⟩, [0], (0 : Γ₅), []⟩, pre⟩ =
      (⟨⟨⟨3, by decide⟩, [0], (0 : Γ₅), []⟩, pre⟩ : OCfg (Fin 6) Γ₅) :=
    BitsEmitProof.ostep_scan_blank A [0] pre
  show bitsEmitOTM.orun A (1 + (1 + 1)) _ = _
  rw [OTM.orun_add, OTM.orun_add, h0, h1, h2]

/-! ## §1 前段机的两种输入（非空块 / 空块） -/

/-- **非空块**：直接用 `chain_emit_bits`。 -/
theorem chain_gen_cons (ys : List Γ₅) (hne : ys ≠ []) (hnz : ∀ g ∈ ys, g ≠ 0)
    (pre : List Bool) :
    ∃ K : ℕ, K ≤ 3 * ys.length + 8 ∧
      front.orun (fun _ => false) K
          (OSeq.embL (Q₂ := Fin 6) (OSeq.embL (Q₂ := Fin 2)
            (⟨⟨⟨0, by decide⟩, [], ys.headD 0, ys.tail⟩, pre⟩ : OCfg (Fin 5) Γ₅))) =
        OSeq.embR (Q₁ := Fin 5 ⊕ Fin 2) (Q₂ := Fin 6)
          (⟨⟨⟨3, by decide⟩, ys.reverse ++ [0], 0, []⟩,
            pre ++ CodeBits.unary ys.length ++ ys.map bitOf⟩ : OCfg (Fin 6) Γ₅) := by
  obtain ⟨K, hK, h⟩ := chain_emit_bits ys hne hnz pre
  refine ⟨K, hK, ?_⟩
  rw [h]
  simp only [CodeBits.unary, List.append_assoc]

/-- **空块**：`emit` 吐 `[false]`、位发射段空转 3 步，共 8 步。 -/
theorem chain_gen_nil (pre : List Bool) :
    ∃ K : ℕ, K ≤ 3 * ([] : List Γ₅).length + 8 ∧
      front.orun (fun _ => false) K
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
  refine ⟨8, by omega, ?_⟩
  have hh := h
  simp only [hstep1, OSeq.embR] at hh
  rw [show bitsEmitOTM.start = (⟨0, by decide⟩ : Fin 6) from rfl] at hh
  rw [bitsEmit_blank_run O (pre ++ [false])] at hh
  have hbuf : pre ++ CodeBits.unary ([] : List Γ₅).length ++ ([] : List Γ₅).map bitOf
      = pre ++ [false] := by
    simp [CodeBits.unary]
  rw [hbuf]
  exact hh

/-- **总汇**：任意非空白块（含空块）→ 缓冲 `pre ++ 1^{|ys|} 0 ++ ys 的位`、状态 = 询问态。 -/
theorem chain_gen (ys : List Γ₅) (hnz : ∀ g ∈ ys, g ≠ 0) (pre : List Bool) :
    ∃ K : ℕ, K ≤ 3 * ys.length + 8 ∧
      front.orun (fun _ => false) K
          (OSeq.embL (Q₂ := Fin 6) (OSeq.embL (Q₂ := Fin 2)
            (⟨⟨⟨0, by decide⟩, [], ys.headD 0, ys.tail⟩, pre⟩ : OCfg (Fin 5) Γ₅))) =
        OSeq.embR (Q₁ := Fin 5 ⊕ Fin 2) (Q₂ := Fin 6)
          (⟨⟨⟨3, by decide⟩, ys.reverse ++ [0], 0, []⟩,
            pre ++ CodeBits.unary ys.length ++ ys.map bitOf⟩ : OCfg (Fin 6) Γ₅) := by
  cases ys with
  | nil => simpa using chain_gen_nil pre
  | cons g t => exact chain_gen_cons (g :: t) (by simp) hnz pre

end D0Proof
end PvsNP
