import PvsNP.WriteThenShift

/-!
# L7v：三连 `writeRewindShift`（写头 → 回首页 → 右挪头）

按 `CARD_L7v_三连.md`：L7r 结论是写头机停机读头压在 `sep` 上，右挪头机入口却要求
读头在 `start`、左带为空 ⇒ 中间插 `rewindV3TM`：

```
writeRewindShift k v = seqTM (seqTM (writeHeadTM k v) rewindV3TM) (shiftRightV3TM k)
```

本文件给出：
1. `runW_state_ne_accept`：`writeHeadTM` 首次进 `acceptS` 恰在 `d+1+k` 步；
2. `rewindV3_run_go`：`rewindV3TM` 在踩到 `start` 前状态一直是 `go`（首次 accept 恰在 `|xs|+2`）；
3. `inner_run` / `writeRewindShift_run`：端到端运行定理 + 步数；
4. `writeRewindShift_cells_eq`：格数不变；
5. `decide` 小测（k=1、v=1）。

零 `sorry`、零新 axiom、零 `native_decide`。
-/

namespace PvsNP
namespace WriteRewindShift

open PvsNP.TapeV3
open PvsNP.WriteHeadV3TM

/-- 带面（左带反序 + 读头格 + 右带）。 -/
def tape {Q : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

/-- 三连机。 -/
def writeRewindShift (k v : ℕ) :
    TM ((Q k ⊕ RewindV3TM.St) ⊕ ShiftRightV3TM.St) Γ :=
  SeqTM.seqTM (SeqTM.seqTM (writeHeadTM k v) RewindV3TM.rewindV3TM)
    (ShiftRightV3TM.shiftRightV3TM k)

/-! ## 1. 入口配置的 zipper 形态（与 `runW_zc` 的前半段相同） -/

theorem initCfg_eq (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) (s : ℕ) (tail : List Γ) :
    initCfg k L h R s tail
      = PvsNP.WriteHeadV3TM.zc k (scanS k) []
          ((prehd k L).map some ++ ((posthd k h R s).map some ++ tail)) := by
  show PvsNP.WriteHeadV3TM.zc k (scanS k) []
      ((encodeV3 k ⟨L, h, R, s⟩).map some ++ tail) = _
  rw [encodeV3_eq k L h R s, List.map_append, List.append_assoc]

/-- `prehd` 反序后 `start` 落在最右（近端）——回首页机的左带入参形态。 -/
theorem prehd_rev_map (k : ℕ) (L : List ℕ) :
    (prehd k L).reverse.map some
      = (cells k L.reverse).reverse.map some ++ [some V3Sym.start] := by
  simp [prehd, List.reverse_cons, List.map_append]

/-! ## 2. `writeHeadTM` 首次进 accept 恰在 `d+1+k` 步 -/

theorem runW_state_ne_accept (k v : ℕ) (hk : 0 < k) (L : List ℕ) (h : ℕ) (R : List ℕ)
    (s : ℕ) (tail : List Γ) {t : ℕ}
    (ht : t < (prehd k L).length + 1 + (bits k v).length) :
    ((writeHeadTM k v).run t (initCfg k L h R s tail)).state ≠ acceptS k := by
  intro heq
  have hv : ((writeHeadTM k v).run t (initCfg k L h R s tail)).state.val = k + 1 := by
    rw [heq]; rfl
  by_cases hle : t ≤ (prehd k L).length
  · -- 扫描段
    have hlen : ((prehd k L).take t).length = t := by
      rw [List.length_take]; omega
    have hscan := run_scan k v (scanS k) (by simp) ((prehd k L).take t) []
      (((prehd k L).drop t).map some ++ ((posthd k h R s).map some ++ tail))
      (by intro x hx; exact prehd_scan k L x (List.mem_of_mem_take hx))
    rw [List.append_nil, hlen] at hscan
    have hsplit : ((prehd k L).take t).map some ++
        (((prehd k L).drop t).map some ++ ((posthd k h R s).map some ++ tail))
        = (prehd k L).map some ++ ((posthd k h R s).map some ++ tail) := by
      rw [← List.append_assoc, ← List.map_append, List.take_append_drop]
    rw [initCfg_eq, ← hsplit, hscan] at hv
    simp [PvsNP.WriteHeadV3TM.zc] at hv
  · -- 写位段
    have hle' : (prehd k L).length < t := Nat.lt_of_not_ge hle
    have hj : t - ((prehd k L).length + 1) < k := by
      have := bits_length k v; omega
    have ht_eq : t = (prehd k L).length + 1 + (t - ((prehd k L).length + 1)) := by omega
    set j := t - ((prehd k L).length + 1) with hjdef
    have hjlen : ((bits k v).take j).length = j := by
      rw [List.length_take]; omega
    have hbk : (bits k v).length = k := bits_length k v
    have hbh : (bits k h).length = k := bits_length k h
    have hbits : ∀ i, (hi : i < ((bits k v).take j).length) →
        ((bits k v).take j)[i]'hi = v / 2 ^ (0 + i) % 2 := by
      intro i hi
      rw [List.getElem_take]
      rw [bits_getElem k v i (by rw [hjlen] at hi; omega)]
      simp
    have hrunw := run_write k v 0 ((bits k v).take j) ((bits k h).take j)
      (some V3Sym.hd :: (prehd k L).reverse.map some)
      (((bits k h).drop j).map bitSym ++ (some V3Sym.sep :: restAfter k R s tail))
      (by rw [hjlen]; omega) hbits
      (by rw [List.length_take, List.length_take, hbk, hbh])
    have hrunw' : (writeHeadTM k v).run j
        (PvsNP.WriteHeadV3TM.zc k (writeS k 0 (Nat.zero_le k))
          (some V3Sym.hd :: (prehd k L).reverse.map some)
          (((bits k h).take j).map bitSym ++
            (((bits k h).drop j).map bitSym ++ (some V3Sym.sep :: restAfter k R s tail))))
        = PvsNP.WriteHeadV3TM.zc k ⟨0 + 1 + j, by omega⟩
            (((bits k v).take j).reverse.map bitSym ++
              (some V3Sym.hd :: (prehd k L).reverse.map some))
            (((bits k h).drop j).map bitSym ++ (some V3Sym.sep :: restAfter k R s tail)) := by
      simpa only [hjlen] using hrunw
    have hinit2 : initCfg k L h R s tail
        = PvsNP.WriteHeadV3TM.zc k (scanS k) []
            ((prehd k L).map some ++
              (some V3Sym.hd :: ((bits k h).map bitSym ++
                (some V3Sym.sep :: restAfter k R s tail)))) := by
      rw [initCfg_eq, posthd_map]
    have hscan := run_scan k v (scanS k) (by simp) (prehd k L) []
      (some V3Sym.hd :: ((bits k h).map bitSym ++ (some V3Sym.sep :: restAfter k R s tail)))
      (prehd_scan k L)
    rw [List.append_nil] at hscan
    have hstep1 : (writeHeadTM k v).run 1
        (PvsNP.WriteHeadV3TM.zc k (scanS k) ((prehd k L).reverse.map some)
          (some V3Sym.hd :: ((bits k h).map bitSym ++
            (some V3Sym.sep :: restAfter k R s tail))))
        = PvsNP.WriteHeadV3TM.zc k (writeS k 0 (Nat.zero_le k))
            (some V3Sym.hd :: (prehd k L).reverse.map some)
            ((bits k h).map bitSym ++ (some V3Sym.sep :: restAfter k R s tail)) := by
      simp only [TM.run]
      rw [step_hd (v := v) hk (by simp) _ _]
    have hsplit2 : (bits k h).map bitSym ++ (some V3Sym.sep :: restAfter k R s tail)
        = ((bits k h).take j).map bitSym ++ ((((bits k h).drop j).map bitSym) ++
            (some V3Sym.sep :: restAfter k R s tail)) := by
      rw [← List.append_assoc, ← List.map_append, List.take_append_drop]
    rw [ht_eq, show (prehd k L).length + 1 + j
        = (prehd k L).length + (1 + j) from by omega,
      TM.run_add (m := (prehd k L).length), TM.run_add (m := 1),
      hinit2, hscan, hstep1, hsplit2, hrunw'] at hv
    change 0 + 1 + j = k + 1 at hv
    omega

/-! ## 3. `rewindV3TM` 在踩到 `start` 前一直是 `go` -/

theorem rewindV3_run_go : ∀ (xs : List Γ) (a : Γ) (M R : List Γ) (j : ℕ),
    (∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none) → a ≠ some V3Sym.start → a ≠ none →
    j ≤ xs.length + 1 →
    (RewindV3TM.rewindV3TM.run j
      (⟨RewindV3TM.St.go, xs ++ some V3Sym.start :: M, a, R⟩ : Cfg RewindV3TM.St Γ)).state
      = RewindV3TM.St.go
  | [], a, M, R, j, _, ha, han, hj => by
    cases j with
    | zero => rfl
    | succ n =>
      have : n = 0 := by simp at hj; omega
      subst this
      show (RewindV3TM.rewindV3TM.step
        (⟨RewindV3TM.St.go, ([] : List Γ) ++ some V3Sym.start :: M, a, R⟩ :
          Cfg RewindV3TM.St Γ)).state = RewindV3TM.St.go
      cases a with
      | none => exact absurd rfl han
      | some sy =>
        have hs : sy ≠ V3Sym.start := fun hh => ha (by rw [hh])
        rw [List.nil_append,
          RewindV3TM.step_go_left_cons (b := some V3Sym.start) (L' := M) hs R]
  | x :: xs', a, M, R, j, hxs, ha, han, hj => by
    have hx := hxs x (List.mem_cons_self ..)
    have hxs' : ∀ y ∈ xs', y ≠ some V3Sym.start ∧ y ≠ none :=
      fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    cases j with
    | zero => rfl
    | succ n =>
      cases a with
      | none => exact absurd rfl han
      | some sy =>
        have hs : sy ≠ V3Sym.start := fun hh => ha (by rw [hh])
        have hstep : RewindV3TM.rewindV3TM.step
            (⟨RewindV3TM.St.go, (x :: xs') ++ some V3Sym.start :: M, some sy, R⟩ :
              Cfg RewindV3TM.St Γ)
            = ⟨RewindV3TM.St.go, xs' ++ some V3Sym.start :: M, x, some sy :: R⟩ :=
          RewindV3TM.step_go_left_cons (b := x) (L' := xs' ++ some V3Sym.start :: M) hs R
        show (RewindV3TM.rewindV3TM.run (n + 1)
          (⟨RewindV3TM.St.go, (x :: xs') ++ some V3Sym.start :: M, some sy, R⟩ :
            Cfg RewindV3TM.St Γ)).state = RewindV3TM.St.go
        rw [TM.run, hstep]
        exact rewindV3_run_go xs' x M (some sy :: R) n hxs' hx.1 hx.2 (by simp at hj; omega)


/-! ## 4. 回首页段：左带入参的符号检查 -/

theorem xs_mem (k v : ℕ) (L : List ℕ) :
    ∀ x ∈ ((bits k v).reverse.map bitSym ++
      (some V3Sym.hd :: (cells k L.reverse).reverse.map some) : List Γ),
      x ≠ some V3Sym.start ∧ x ≠ none := by
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · rw [List.mem_map] at hx
    obtain ⟨n, -, rfl⟩ := hx
    exact ⟨(by intro hh; cases hh), (by simp [bitSym])⟩
  · rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨(by intro hh; cases hh), (by intro hh; cases hh)⟩
    · rw [List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      rcases mem_cells (List.mem_reverse.mp ht) with ⟨n, rfl⟩ | rfl
      · exact ⟨(by intro hh; cases hh), (by simp)⟩
      · exact ⟨(by intro hh; cases hh), (by simp)⟩

/-! ## 5. 内层二连的 `run` -/

theorem inner_run (k v : ℕ) (hk : 0 < k) (L : List ℕ) (h : ℕ) (y : ℕ) (R : List ℕ)
    (s : ℕ) (tail : List Γ) :
    (SeqTM.seqTM (writeHeadTM k v) RewindV3TM.rewindV3TM).run
        ((prehd k L).length + 1 + (bits k v).length + 1 +
          (((bits k v).reverse.map bitSym ++
            (some V3Sym.hd :: (cells k L.reverse).reverse.map some)).length + 2))
        (SeqTM.mapState Sum.inl (initCfg k L h (y :: R) s tail))
      = SeqTM.mapState Sum.inr
          (⟨RewindV3TM.St.done, [], some V3Sym.start,
            ((bits k v).reverse.map bitSym ++
              (some V3Sym.hd :: (cells k L.reverse).reverse.map some)).reverse ++
              some V3Sym.sep :: restAfter k (y :: R) s tail⟩ : Cfg RewindV3TM.St Γ) := by
  set A : List Γ := (bits k v).reverse.map bitSym with hA
  set B : List Γ := (cells k L.reverse).reverse.map some with hB
  have hrun := SeqTM.seqTM_run (M₁ := writeHeadTM k v) (M₂ := RewindV3TM.rewindV3TM)
    rfl RewindV3TM.rewindV3_wf (PvsNP.WriteThenShift.premise_hne k v)
    (initCfg k L h (y :: R) s tail)
    ((prehd k L).length + 1 + (bits k v).length)
    ((A ++ (some V3Sym.hd :: B)).length + 2)
    (runW k v L h (y :: R) s tail) rfl
    (writeHeadV3_run k v hk L h (y :: R) s tail).1
    (by intro t' ht'; exact runW_state_ne_accept k v hk L h (y :: R) s tail ht')
  have hcfg : (⟨RewindV3TM.St.go, (runW k v L h (y :: R) s tail).left,
      (runW k v L h (y :: R) s tail).head,
      (runW k v L h (y :: R) s tail).right⟩ : Cfg RewindV3TM.St Γ)
      = ⟨RewindV3TM.St.go, (A ++ (some V3Sym.hd :: B)) ++ [some V3Sym.start],
          some V3Sym.sep, restAfter k (y :: R) s tail⟩ := by
    rw [PvsNP.WriteThenShift.runW_zc k v hk L h (y :: R) s tail, prehd_rev_map k L]
    simp [hA, hB, List.append_assoc]
  have hxs : ∀ x ∈ A ++ (some V3Sym.hd :: B), x ≠ some V3Sym.start ∧ x ≠ none := by
    rw [hA, hB]; exact xs_mem k v L
  rw [hrun, show RewindV3TM.rewindV3TM.start = RewindV3TM.St.go from rfl, hcfg,
    RewindV3TM.rewindV3_run (A ++ (some V3Sym.hd :: B)) (some V3Sym.sep) []
      (restAfter k (y :: R) s tail) hxs (by simp) (by simp)]

/-! ## 6. 内层的首次 accept -/

theorem inner_hne (k v : ℕ) :
    (SeqTM.seqTM (writeHeadTM k v) RewindV3TM.rewindV3TM).accept
      ≠ (SeqTM.seqTM (writeHeadTM k v) RewindV3TM.rewindV3TM).reject := by
  intro hh; nomatch hh

theorem inner_first (k v : ℕ) (hk : 0 < k) (L : List ℕ) (h : ℕ) (y : ℕ) (R : List ℕ)
    (s : ℕ) (tail : List Γ) :
    ∀ t < (prehd k L).length + 1 + (bits k v).length + 1 +
        (((bits k v).reverse.map bitSym ++
          (some V3Sym.hd :: (cells k L.reverse).reverse.map some)).length + 2),
      ((SeqTM.seqTM (writeHeadTM k v) RewindV3TM.rewindV3TM).run t
        (SeqTM.mapState Sum.inl (initCfg k L h (y :: R) s tail))).state
      ≠ (SeqTM.seqTM (writeHeadTM k v) RewindV3TM.rewindV3TM).accept := by
  intro t ht
  set A : List Γ := (bits k v).reverse.map bitSym with hA
  set B : List Γ := (cells k L.reverse).reverse.map some with hB
  set c : Cfg (Q k) Γ := initCfg k L h (y :: R) s tail with hc
  set t₁ : ℕ := (prehd k L).length + 1 + (bits k v).length with ht1
  by_cases hlt : t < t₁
  · have hrun := SeqTM.run_inl (M₁ := writeHeadTM k v) (M₂ := RewindV3TM.rewindV3TM)
      rfl t c (by intro t' ht'; exact runW_state_ne_accept k v hk L h (y :: R) s tail (by omega))
    rw [hrun]
    simp
  · have hge : t₁ ≤ t := Nat.le_of_not_lt hlt
    by_cases h2 : t < t₁ + 1
    · have ht_eq : t = t₁ := by omega
      have hrun := SeqTM.run_inl (M₁ := writeHeadTM k v) (M₂ := RewindV3TM.rewindV3TM)
        rfl t₁ c (by intro t' ht'; exact runW_state_ne_accept k v hk L h (y :: R) s tail (by omega))
      rw [ht_eq, hrun]
      simp
    · have ht_eq : t = (t₁ + 1) + (t - (t₁ + 1)) := by omega
      have hj : t - (t₁ + 1) ≤ (A ++ (some V3Sym.hd :: B)).length + 1 := by
        rw [ht1] at ht; omega
      have hrn := SeqTM.run_handoff (M₁ := writeHeadTM k v) (M₂ := RewindV3TM.rewindV3TM)
        rfl (PvsNP.WriteThenShift.premise_hne k v) c t₁ (runW k v L h (y :: R) s tail)
        rfl (writeHeadV3_run k v hk L h (y :: R) s tail).1
        (by intro t' ht'; exact runW_state_ne_accept k v hk L h (y :: R) s tail (by omega))
      have hcfg : (⟨RewindV3TM.St.go, (runW k v L h (y :: R) s tail).left,
          (runW k v L h (y :: R) s tail).head,
          (runW k v L h (y :: R) s tail).right⟩ : Cfg RewindV3TM.St Γ)
          = ⟨RewindV3TM.St.go, (A ++ (some V3Sym.hd :: B)) ++ [some V3Sym.start],
              some V3Sym.sep, restAfter k (y :: R) s tail⟩ := by
        rw [PvsNP.WriteThenShift.runW_zc k v hk L h (y :: R) s tail, prehd_rev_map k L]
        simp [hA, hB, List.append_assoc]
      have hxs : ∀ x ∈ A ++ (some V3Sym.hd :: B), x ≠ some V3Sym.start ∧ x ≠ none := by
        rw [hA, hB]; exact xs_mem k v L
      have hgo := rewindV3_run_go (A ++ (some V3Sym.hd :: B)) (some V3Sym.sep) []
        (restAfter k (y :: R) s tail) (t - (t₁ + 1)) hxs (by simp) (by simp) hj
      rw [ht_eq, TM.run_add, hrn, SeqTM.run_inr RewindV3TM.rewindV3_wf,
        show RewindV3TM.rewindV3TM.start = RewindV3TM.St.go from rfl, hcfg]
      simp only [SeqTM.mapState]
      rw [hgo, show (SeqTM.seqTM (writeHeadTM k v) RewindV3TM.rewindV3TM).accept
        = Sum.inr RewindV3TM.St.done from rfl]
      simp

/-! ## 7. 三连的端到端 `run` -/


theorem mapState_mk {Q Q' : Type} (f : Q → Q') (s : Q) (l : List Γ) (a : Γ) (r : List Γ) :
    SeqTM.mapState f (⟨s, l, a, r⟩ : Cfg Q Γ) = ⟨f s, l, a, r⟩ := rfl

/-- 回首页出口的带子恰是右挪头机的入口配置。 -/
theorem shiftEntry_eq (k v : ℕ) (L R : List ℕ) (y s : ℕ) :
    (⟨ShiftRightV3TM.St.go, ([] : List Γ), some V3Sym.start,
      ((bits k v).reverse.map bitSym ++
        (some V3Sym.hd :: (cells k L.reverse).reverse.map some)).reverse ++
        some V3Sym.sep :: restAfter k (y :: R) s []⟩ : Cfg ShiftRightV3TM.St Γ)
      = ShiftRightV3TM.mkCfg ShiftRightV3TM.St.go (encodeV3 k ⟨L, v, y :: R, s⟩) := by
  rw [encodeV3_mk, ShiftRightV3TM.mkCfg_cons]
  simp [ShiftRightV3TM.emb, PvsNP.WriteHeadV3TM.restAfter, postRest, cell_eq, bitSym]

theorem writeRewindShift_run (k v : ℕ) (hk : 0 < k) (L R : List ℕ) (h y s : ℕ) :
    ((writeRewindShift k v).run
        ((prehd k L).length + 1 + (bits k v).length + 1 +
          (((bits k v).reverse.map bitSym ++
            (some V3Sym.hd :: (cells k L.reverse).reverse.map some)).length + 2) + 1 +
          (L.length * (k + 1) + 4 * k + 5))
        (SeqTM.mapState Sum.inl
          (SeqTM.mapState Sum.inl (initCfg k L h (y :: R) s [])))).state
      = (writeRewindShift k v).accept ∧
    tape ((writeRewindShift k v).run
        ((prehd k L).length + 1 + (bits k v).length + 1 +
          (((bits k v).reverse.map bitSym ++
            (some V3Sym.hd :: (cells k L.reverse).reverse.map some)).length + 2) + 1 +
          (L.length * (k + 1) + 4 * k + 5))
        (SeqTM.mapState Sum.inl
          (SeqTM.mapState Sum.inl (initCfg k L h (y :: R) s []))))
      = ShiftRightV3TM.emb (encodeV3 k ⟨v :: L, y, R, s⟩) := by
  set A : List Γ := (bits k v).reverse.map bitSym with hA
  set B : List Γ := (cells k L.reverse).reverse.map some with hB
  set t₁ : ℕ := (prehd k L).length + 1 + (bits k v).length with ht1
  set t₂ : ℕ := (A ++ (some V3Sym.hd :: B)).length + 2 with ht2
  set t₃ : ℕ := L.length * (k + 1) + 4 * k + 5 with ht3
  have hrun := SeqTM.seqTM_run
    (M₁ := SeqTM.seqTM (writeHeadTM k v) RewindV3TM.rewindV3TM)
    (M₂ := ShiftRightV3TM.shiftRightV3TM k) rfl (ShiftRightV3TM.shiftRightV3TM_wf k)
    (inner_hne k v) (SeqTM.mapState Sum.inl (initCfg k L h (y :: R) s []))
    (t₁ + 1 + t₂) t₃
    (SeqTM.mapState Sum.inr
      (⟨RewindV3TM.St.done, [], some V3Sym.start,
        (A ++ (some V3Sym.hd :: B)).reverse ++ some V3Sym.sep :: restAfter k (y :: R) s []⟩ :
          Cfg RewindV3TM.St Γ))
    (by
      rw [ht1, ht2]
      exact inner_run k v hk L h y R s [])
    rfl
    (by
      intro t' ht'
      rw [ht1, ht2] at ht'
      exact inner_first k v hk L h y R s [] t' ht')
  have hcfg := shiftEntry_eq k v L R y s
  have hshift := ShiftRightV3TM.shiftRightV3TM_run k L R v y s
  constructor
  · rw [writeRewindShift]
    rw [ht1, ht2, ht3] at hrun ⊢
    rw [hA, hB] at hrun ⊢
    rw [hrun]
    simp only [SeqTM.mapState]
    rw [show (ShiftRightV3TM.shiftRightV3TM k).start = ShiftRightV3TM.St.go from rfl,
      shiftEntry_eq k v L R y s, hshift.1]
    rfl
  · rw [writeRewindShift]
    rw [ht1, ht2, ht3] at hrun ⊢
    rw [hA, hB] at hrun ⊢
    rw [hrun]
    simp only [SeqTM.mapState]
    rw [show (ShiftRightV3TM.shiftRightV3TM k).start = ShiftRightV3TM.St.go from rfl,
      shiftEntry_eq k v L R y s]
    simpa [tape, ShiftRightV3TM.tapeΓ] using hshift.2

/-! ## 8. 格数不变 -/

/-- 三连的入口配置（两层 `inl` 包装的写头机入口）。 -/
def entryCfg (k : ℕ) (_v : ℕ) (L R : List ℕ) (h y s : ℕ) :
    Cfg ((Q k ⊕ RewindV3TM.St) ⊕ ShiftRightV3TM.St) Γ :=
  SeqTM.mapState
    (Sum.inl : (Q k ⊕ RewindV3TM.St) → ((Q k ⊕ RewindV3TM.St) ⊕ ShiftRightV3TM.St))
    (SeqTM.mapState (Sum.inl : Q k → (Q k ⊕ RewindV3TM.St)) (initCfg k L h (y :: R) s []))

theorem tape_entryCfg (k v : ℕ) (L R : List ℕ) (h y s : ℕ) :
    tape (entryCfg k v L R h y s) = (encodeV3 k ⟨L, h, y :: R, s⟩).map some := by
  simp [entryCfg, tape, SeqTM.mapState, initCfg, PvsNP.WriteHeadV3TM.zc,
    PvsNP.WriteHeadV3TM.headOpt]

/-- 三连总步数。 -/
def steps (k v : ℕ) (L : List ℕ) : ℕ :=
  (prehd k L).length + 1 + (bits k v).length + 1 +
    (((bits k v).reverse.map bitSym ++
      (some V3Sym.hd :: (cells k L.reverse).reverse.map some)).length + 2) + 1 +
    (L.length * (k + 1) + 4 * k + 5)

theorem writeRewindShift_cells_eq (k v : ℕ) (hk : 0 < k) (L R : List ℕ) (h y s : ℕ) :
    SeqTM.cells ((writeRewindShift k v).run (steps k v L) (entryCfg k v L R h y s))
      = SeqTM.cells (entryCfg k v L R h y s) := by
  have hcell : ∀ c : Cfg ((Q k ⊕ RewindV3TM.St) ⊕ ShiftRightV3TM.St) Γ,
      SeqTM.cells c + 1 = (tape c).length := by
    intro c; simp [SeqTM.cells, tape]; omega
  have hrun := writeRewindShift_run k v hk L R h y s
  have e1 : (tape ((writeRewindShift k v).run (steps k v L) (entryCfg k v L R h y s))).length
      = 4 + (((v :: L).length + R.length + 2) * (k + 1)) := by
    rw [steps, entryCfg, hrun.2, ShiftRightV3TM.emb, List.length_map, encodeV3_length]
  have e2 : (tape (entryCfg k v L R h y s)).length
      = 4 + ((L.length + (y :: R).length + 2) * (k + 1)) := by
    rw [tape_entryCfg, List.length_map, encodeV3_length]
  have e : (tape ((writeRewindShift k v).run (steps k v L) (entryCfg k v L R h y s))).length
      = (tape (entryCfg k v L R h y s)).length := by
    rw [e1, e2]
    simp only [List.length_cons]
    ring
  have h1 := hcell ((writeRewindShift k v).run (steps k v L) (entryCfg k v L R h y s))
  have h2 := hcell (entryCfg k v L R h y s)
  rw [e] at h1
  omega

/-! ## 9. `decide` 小测：k = 1、v = 1 -/

example :
    ((writeRewindShift 1 1).run 18
      (SeqTM.mapState Sum.inl
        (SeqTM.mapState Sum.inl (initCfg 1 [] 0 [0] 0 [])))).state
      = (writeRewindShift 1 1).accept := by decide

example :
    tape ((writeRewindShift 1 1).run 18
      (SeqTM.mapState Sum.inl
        (SeqTM.mapState Sum.inl (initCfg 1 [] 0 [0] 0 []))))
      = ShiftRightV3TM.emb (encodeV3 1 ⟨[1], 0, [], 0⟩) := by decide

/-! ## 10. 公理表 -/

#print axioms PvsNP.WriteRewindShift.runW_state_ne_accept
#print axioms PvsNP.WriteRewindShift.rewindV3_run_go
#print axioms PvsNP.WriteRewindShift.inner_run
#print axioms PvsNP.WriteRewindShift.writeRewindShift_run
#print axioms PvsNP.WriteRewindShift.writeRewindShift_cells_eq

end WriteRewindShift
end PvsNP
