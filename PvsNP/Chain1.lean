import PvsNP.PoseTM
import PvsNP.BitsEmit
import PvsNP.EmitOTM

/-!
# 第一条真拼接：`emit ▸ stepL ▸ bitsEmit`

目标：位块 `x`（读头在块头、左边空白）→ 走有限步后，缓冲里出现查询串 v2 的前两段

```
1^{|x|} 0   ++   x 的位
```

本文件先补三块「姿势可松动」的引理（`bitsEmit` 原来的扫描要求右边全非空白，
而拼接时读头右边一定跟着一格空白，所以补 `scan_stop`），再拼机器、证轨迹。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

theorem headD_append_of_ne {α : Type} {l₁ l₂ : List α} (d : α) (h : l₁ ≠ []) :
    (l₁ ++ l₂).headD d = l₁.headD d := by
  cases l₁ with
  | nil => exact absurd rfl h
  | cons a t => rfl

namespace BitsEmitProof

variable (A : List Bool → Bool)

/-- 见空白 → 进询问态（右边可以是任意东西，不只是空）。 -/
theorem stop_gen (l : List Γ₅) (r : List Γ₅) (buf : List Bool) :
    bitsEmitOTM.orun A 1 ⟨⟨⟨2, by decide⟩, l, 0, r⟩, buf⟩ =
      ⟨⟨⟨3, by decide⟩, l, 0, r⟩, buf⟩ := by
  have hnh := not_halted 2 (by decide) l 0 r
  have hne := not_ask 2 (by decide)
  rw [OTM.orun, OTM.ostep, if_neg (by simpa using hnh), if_neg hne]
  simp [OTM.orun, OTM.plain, bitsEmitOTM, TM.step, TM.halted, TM.move]

/-- 从块头一路发位，撞到空白就停（后面接任意尾巴 `rest`）。 -/
theorem scan_stop (ys : List Γ₅) (hne : ys ≠ []) (hnz : ∀ g ∈ ys, g ≠ 0) (rest : List Γ₅) :
    ∀ (l : List Γ₅) (pre : List Bool),
      bitsEmitOTM.orun A (ys.length + 1)
          ⟨⟨⟨2, by decide⟩, l, ys.headD 0, ys.tail ++ 0 :: rest⟩, pre⟩ =
        ⟨⟨⟨3, by decide⟩, ys.reverse ++ l, 0, rest⟩, pre ++ ys.map bitOf⟩ := by
  induction ys with
  | nil => exact absurd rfl hne
  | cons g t ih =>
    intro l pre
    have hg : g ≠ (0 : Γ₅) := hnz g (by simp)
    have htnz : ∀ h ∈ t, h ≠ 0 := fun h hh => hnz h (by simp [hh])
    cases t with
    | nil =>
      simp only [List.headD_cons, List.tail_cons, List.nil_append]
      rw [show ([g] : List Γ₅).length + 1 = 1 + 1 from rfl, OTM.orun_add,
        ostep_scan A hg l (0 :: rest) pre]
      have hred : (⟨⟨⟨2, by decide⟩, g :: l, (0 :: rest).headD 0, (0 :: rest).tail⟩,
          pre ++ [bitOf g]⟩ : OCfg (Fin 6) Γ₅)
          = ⟨⟨⟨2, by decide⟩, g :: l, 0, rest⟩, pre ++ [bitOf g]⟩ := rfl
      rw [hred, stop_gen A (g :: l) rest (pre ++ [bitOf g])]
      simp
    | cons a t' =>
      simp only [List.headD_cons, List.tail_cons]
      rw [show (g :: a :: t').length + 1 = 1 + ((a :: t').length + 1) from by
          rw [List.length_cons, List.length_cons]; omega,
        OTM.orun_add, ostep_scan A hg l (a :: t' ++ 0 :: rest) pre]
      have hws2 : a :: t' ++ 0 :: rest = (a :: t') ++ (0 :: rest) := rfl
      rw [hws2, headD_append_of_ne 0 (by simp), List.tail_append_of_ne_nil (by simp),
        ih (by simp) htnz (g :: l) (pre ++ [bitOf g])]
      congr 1
      · simp [List.reverse_cons, List.append_assoc]
      · simp [List.map_cons]

/-- **接缝引理**：读头在块内非空格上、右边紧跟一格空白 → 缓冲追加整块位、进询问态。 -/
theorem bitsEmit_block (l : List Γ₅) (hnz : ∀ h ∈ l, h ≠ 0) {g : Γ₅} (hg : g ≠ 0)
    (rest : List Γ₅) (pre : List Bool) :
    bitsEmitOTM.orun A (((l.length + 2) + 1) + ((l.reverse ++ [g]).length + 1))
        ⟨⟨⟨0, by decide⟩, l, g, 0 :: rest⟩, pre⟩ =
      ⟨⟨⟨3, by decide⟩, (l.reverse ++ [g]).reverse ++ [0], 0, rest⟩,
        pre ++ (l.reverse ++ [g]).map bitOf⟩ := by
  have hblock : ∀ h ∈ l.reverse ++ [g], h ≠ 0 := by
    intro h hh
    simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil,
      or_false] at hh
    rcases hh with hh | rfl
    · exact hnz h hh
    · exact hg
  have hne : l.reverse ++ [g] ≠ [] := by simp
  have h1 := rw_run A l hnz hg (0 :: rest) pre
  have h2 := ostep_begin A (l.reverse ++ g :: 0 :: rest) pre
  have h3 := scan_stop A (l.reverse ++ [g]) hne hblock rest [0] pre
  have hws : l.reverse ++ g :: 0 :: rest = (l.reverse ++ [g]) ++ (0 :: rest) := by simp
  rw [show ((l.length + 2) + 1) + ((l.reverse ++ [g]).length + 1)
      = (l.length + 2) + (1 + ((l.reverse ++ [g]).length + 1)) from by omega,
    OTM.orun_add, h1, OTM.orun_add, h2]
  rw [hws, headD_append_of_ne 0 hne, List.tail_append_of_ne_nil hne, h3]

end BitsEmitProof

namespace EmitProof

/-- **前缀形状**：从块头出发走 `k` 步（`k ≤ |ys|`），已扫过的格全部翻转进左表。 -/
theorem emit_prefix (ys : List Γ₅) (hnz : ∀ g ∈ ys, g ≠ 0) :
    ∀ (k : ℕ) (hk : k ≤ ys.length) (l : List Γ₅) (pre : List Bool),
      emitOTM.orun (fun _ => false) k
          ⟨⟨⟨0, by decide⟩, l, ys.headD 0, ys.tail⟩, pre⟩ =
        ⟨⟨⟨0, by decide⟩, (ys.take k).reverse ++ l, (ys.drop k).headD 0,
            (ys.drop k).tail⟩, pre ++ List.replicate k true⟩
  | 0, _, l, pre => by simp [OTM.orun]
  | k + 1, hk, l, pre => by
    have hk' : k < ys.length := by omega
    have hprev := emit_prefix ys hnz k (by omega) l pre
    have hdrop := List.drop_eq_getElem_cons (l := ys) hk'
    have hg : ys[k] ≠ 0 := fun h0 => hnz ys[k] (List.getElem_mem hk') h0
    rw [OTM.orun_succ, hprev, hdrop]
    simp only [List.headD_cons, List.tail_cons]
    rw [ostep_scan (g := ys[k]) hg ((ys.take k).reverse ++ l)
      (ys.drop (k + 1)) (pre ++ List.replicate k true)]
    congr 1
    · rw [List.take_succ_eq_append_getElem hk', List.reverse_append, List.reverse_singleton]
      simp [List.append_assoc]
    · rw [List.replicate_add (m := k) (n := 1), List.append_assoc]; simp

/-- 扫块阶段（`k ≤ |ys|`）一直待在状态 `0`：既不停机也不询问。 -/
theorem emit_good (ys : List Γ₅) (hnz : ∀ g ∈ ys, g ≠ 0) (pre : List Bool) :
    ∀ i < ys.length + 2,
      ¬ emitOTM.toTM.halted (emitOTM.orun (fun _ => false) i
          ⟨⟨⟨0, by decide⟩, [], ys.headD 0, ys.tail⟩, pre⟩).cfg ∧
      (emitOTM.orun (fun _ => false) i
          ⟨⟨⟨0, by decide⟩, [], ys.headD 0, ys.tail⟩, pre⟩).cfg.state ≠ emitOTM.ask := by
  intro i hi
  by_cases h1 : i ≤ ys.length
  · rw [emit_prefix ys hnz i h1 [] pre]
    exact ⟨not_halted_0 _ _ _, not_ask_0⟩
  · -- i = |ys| + 1：emit 已扫完，正处在分隔符态
    have hi' : i = ys.length + 1 := by omega
    subst hi'
    rw [show ys.length + 1 = ys.length + 1 from rfl, OTM.orun_succ (M := emitOTM),
      emit_prefix ys hnz ys.length (by omega) [] pre]
    simp only [List.take_length, List.drop_length, List.append_nil]
    show ¬ emitOTM.toTM.halted (emitOTM.orun (fun _ => false) 1
        ⟨⟨⟨0, by decide⟩, ys.reverse, 0, []⟩, pre ++ List.replicate ys.length true⟩).cfg ∧
      (emitOTM.orun (fun _ => false) 1
        ⟨⟨⟨0, by decide⟩, ys.reverse, 0, []⟩, pre ++ List.replicate ys.length true⟩).cfg.state
        ≠ emitOTM.ask
    rw [show emitOTM.orun (fun _ => false) 1
        ⟨⟨⟨0, by decide⟩, ys.reverse, 0, []⟩, pre ++ List.replicate ys.length true⟩
        = emitOTM.ostep (fun _ => false)
          ⟨⟨⟨0, by decide⟩, ys.reverse, 0, []⟩, pre ++ List.replicate ys.length true⟩ from rfl,
      ostep_blank (l := ys.reverse) (pre ++ List.replicate ys.length true)]
    exact ⟨not_halted_1 _ _ _, not_ask_1⟩

end EmitProof

/-- `ys ≠ []` 时：把「倒着放」的块（`ys.reverse` 做左表）还原回 `ys`。 -/
theorem reverse_tail_block {α : Type} (d : α) {ys : List α} (h : ys ≠ []) :
    (ys.reverse).tail.reverse ++ [(ys.reverse).headD d] = ys := by
  have hne : ys.reverse ≠ [] := by simpa using h
  have hmk : (ys.reverse).headD d :: (ys.reverse).tail = ys.reverse := by
    cases hx : ys.reverse with
    | nil => exact absurd hx hne
    | cons a t => rfl
  calc (ys.reverse).tail.reverse ++ [(ys.reverse).headD d]
      = ((ys.reverse).headD d :: (ys.reverse).tail).reverse := by
        simp [List.reverse_cons]
    _ = (ys.reverse).reverse := by rw [hmk]
    _ = ys := by simp



/-- **第一条真拼接**：位块 `x`（读头在块头）→ 缓冲 = `1^{|x|} 0 <x 的位>`，状态 = 询问态。 -/
theorem chain_emit_bits (ys : List Γ₅) (hne : ys ≠ []) (hnz : ∀ g ∈ ys, g ≠ 0)
    (pre : List Bool) :
    ∃ K : ℕ, K ≤ 3 * ys.length + 8 ∧
      (((emitOTM.oseq stepLOTM).oseq bitsEmitOTM).orun (fun _ => false) K
          (OSeq.embL (Q₂ := Fin 6) (OSeq.embL (Q₂ := Fin 2)
            (⟨⟨⟨0, by decide⟩, [], ys.headD 0, ys.tail⟩, pre⟩ : OCfg (Fin 5) Γ₅))) =
        OSeq.embR (Q₁ := Fin 5 ⊕ Fin 2) (Q₂ := Fin 6)
          (⟨⟨⟨3, by decide⟩, ys.reverse ++ [0], 0, []⟩,
            pre ++ List.replicate ys.length true ++ [false] ++ ys.map bitOf⟩ : OCfg (Fin 6) Γ₅)) := by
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
  refine ⟨((ys.length + 2) + 1 + 1) + 1 +
    (((l'.length + 2) + 1) + ((l'.reverse ++ [g']).length + 1)), by omega, ?_⟩
  rw [OSeqProof.run_oseq (M := emitOTM.oseq stepLOTM) (N := bitsEmitOTM) (hbl := rfl)
    (O := O) (c := (OSeq.embL (Q₂ := Fin 2) c0)) (t := (ys.length + 2) + 1 + 1) (hpre := hpre2) (hc := hc2)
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

end PvsNP

#print axioms PvsNP.BitsEmitProof.scan_stop
#print axioms PvsNP.BitsEmitProof.bitsEmit_block
#print axioms PvsNP.EmitProof.emit_prefix
#print axioms PvsNP.EmitProof.emit_good
#print axioms PvsNP.chain_emit_bits
