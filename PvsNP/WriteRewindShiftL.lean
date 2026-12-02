import PvsNP.WriteRewindShift
import PvsNP.ShiftLeftV3TM

/-!
# L7y：三连左向 `writeRewindShiftL`（写头 → 回首页 → 左挪头）

按 `CARD_L7y_三连左向.md`：右向三连的镜像版，最后一段换成 `shiftLeftV3TM`：

```
writeRewindShiftL k v = seqTM (seqTM (writeHeadTM k v) rewindV3TM) (shiftLeftV3TM k)
```

回首页出口的带面恰是 `mkCfg go (encodeV3 ⟨L, v, y::R, s⟩)`（`shiftEntryL_eq`），
正好落在左挪头机入口前提（`encodeV3 ⟨x::A, h, R, s⟩`）上，取 `x::A = L`：
左移后头值 = `L` 首元素，旧头值 `v` 被推向右带（`v :: y :: R`）。

本文件给出：
1. `writeRewindShiftL_run`：端到端运行定理 + 步数（左移段 `(A.length+1)*(k+1)+4k+8`）；
2. `writeRewindShiftL_cells_eq`：格数不变；
3. `writeRewindShiftL_reject`：`L = []`（已在带首）→ 左挪头 reject、整机永不 accept；
4. `decide` 小测（k = 1、v = 1）。

零 `sorry`、零新 axiom、零 `native_decide`。
-/

namespace PvsNP
namespace WriteRewindShiftL

open PvsNP.TapeV3
open PvsNP.WriteHeadV3TM

/-- 带面（左带反序 + 读头格 + 右带）。 -/
def tape {Q : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

/-- 三连左向机。 -/
def writeRewindShiftL (k v : ℕ) :
    TM ((Q k ⊕ RewindV3TM.St) ⊕ ShiftLeftV3TM.St) Γ :=
  SeqTM.seqTM (SeqTM.seqTM (writeHeadTM k v) RewindV3TM.rewindV3TM)
    (ShiftLeftV3TM.shiftLeftV3TM k)

/-- 内层（写头 + 回首页）的步数。 -/
def innerT (k v : ℕ) (L : List ℕ) : ℕ :=
  (prehd k L).length + 1 + (bits k v).length + 1 +
    (((bits k v).reverse.map bitSym ++
      (some V3Sym.hd :: (cells k L.reverse).reverse.map some)).length + 2)

/-- 左移段步数。 -/
def shiftT (k : ℕ) (A : List ℕ) : ℕ := (A.length + 1) * (k + 1) + 4 * k + 8

/-- 回首页出口的带子恰是左挪头机的入口配置。 -/
theorem shiftEntryL_eq (k v : ℕ) (L R : List ℕ) (y s : ℕ) :
    (⟨ShiftLeftV3TM.St.go, ([] : List Γ), some V3Sym.start,
      ((bits k v).reverse.map bitSym ++
        (some V3Sym.hd :: (cells k L.reverse).reverse.map some)).reverse ++
        some V3Sym.sep :: restAfter k (y :: R) s []⟩ : Cfg ShiftLeftV3TM.St Γ)
      = ShiftLeftV3TM.mkCfg ShiftLeftV3TM.St.go (encodeV3 k ⟨L, v, y :: R, s⟩) := by
  rw [encodeV3_mk, ShiftLeftV3TM.mkCfg_cons]
  simp [ShiftLeftV3TM.emb, PvsNP.WriteHeadV3TM.restAfter, postRest, cell_eq, bitSym]

/-! ## 1. 端到端 `run` -/

theorem writeRewindShiftL_run (k v : ℕ) (hk : 0 < k) (x h y s : ℕ) (A R : List ℕ) :
    ((writeRewindShiftL k v).run (innerT k v (x :: A) + 1 + shiftT k A)
        (SeqTM.mapState Sum.inl
          (SeqTM.mapState Sum.inl (initCfg k (x :: A) h (y :: R) s [])))).state
      = (writeRewindShiftL k v).accept ∧
    tape ((writeRewindShiftL k v).run (innerT k v (x :: A) + 1 + shiftT k A)
        (SeqTM.mapState Sum.inl
          (SeqTM.mapState Sum.inl (initCfg k (x :: A) h (y :: R) s []))))
      = ShiftLeftV3TM.emb (encodeV3 k ⟨A, x, v :: y :: R, s⟩) := by
  have hrun := SeqTM.seqTM_run
    (M₁ := SeqTM.seqTM (writeHeadTM k v) RewindV3TM.rewindV3TM)
    (M₂ := ShiftLeftV3TM.shiftLeftV3TM k) rfl (ShiftLeftV3TM.shiftLeftV3TM_wf k)
    (PvsNP.WriteRewindShift.inner_hne k v)
    (SeqTM.mapState Sum.inl (initCfg k (x :: A) h (y :: R) s []))
    (innerT k v (x :: A)) (shiftT k A)
    (SeqTM.mapState Sum.inr
      (⟨RewindV3TM.St.done, [], some V3Sym.start,
        ((bits k v).reverse.map bitSym ++
          (some V3Sym.hd :: (cells k (x :: A).reverse).reverse.map some)).reverse ++
          some V3Sym.sep :: restAfter k (y :: R) s []⟩ : Cfg RewindV3TM.St Γ))
    (by
      rw [innerT]
      exact PvsNP.WriteRewindShift.inner_run k v hk (x :: A) h y R s [])
    rfl
    (by
      intro t' ht'
      rw [innerT] at ht'
      exact PvsNP.WriteRewindShift.inner_first k v hk (x :: A) h y R s [] t' ht')
  have hshift := ShiftLeftV3TM.shiftLeftV3TM_run k A (y :: R) x v s
  simp only [shiftT] at hrun ⊢
  constructor
  · rw [writeRewindShiftL, hrun]
    simp only [SeqTM.mapState]
    rw [show (ShiftLeftV3TM.shiftLeftV3TM k).start = ShiftLeftV3TM.St.go from rfl,
      shiftEntryL_eq k v (x :: A) R y s, hshift.1]
    rfl
  · rw [writeRewindShiftL, hrun]
    simp only [SeqTM.mapState]
    rw [show (ShiftLeftV3TM.shiftLeftV3TM k).start = ShiftLeftV3TM.St.go from rfl,
      shiftEntryL_eq k v (x :: A) R y s]
    simpa [tape, ShiftLeftV3TM.tapeΓ] using hshift.2

/-! ## 2. 格数不变 -/

/-- 三连的入口配置（两层 `inl` 包装的写头机入口）。 -/
def entryCfg (k : ℕ) (_v : ℕ) (L R : List ℕ) (h y s : ℕ) :
    Cfg ((Q k ⊕ RewindV3TM.St) ⊕ ShiftLeftV3TM.St) Γ :=
  SeqTM.mapState
    (Sum.inl : (Q k ⊕ RewindV3TM.St) → ((Q k ⊕ RewindV3TM.St) ⊕ ShiftLeftV3TM.St))
    (SeqTM.mapState (Sum.inl : Q k → (Q k ⊕ RewindV3TM.St)) (initCfg k L h (y :: R) s []))

theorem tape_entryCfg (k v : ℕ) (L R : List ℕ) (h y s : ℕ) :
    tape (entryCfg k v L R h y s) = (encodeV3 k ⟨L, h, y :: R, s⟩).map some := by
  simp [entryCfg, tape, SeqTM.mapState, initCfg, PvsNP.WriteHeadV3TM.zc,
    PvsNP.WriteHeadV3TM.headOpt]

theorem writeRewindShiftL_cells_eq (k v : ℕ) (hk : 0 < k) (x h y s : ℕ) (A R : List ℕ) :
    SeqTM.cells ((writeRewindShiftL k v).run (innerT k v (x :: A) + 1 + shiftT k A)
        (entryCfg k v (x :: A) R h y s))
      = SeqTM.cells (entryCfg k v (x :: A) R h y s) := by
  have hcell : ∀ c : Cfg ((Q k ⊕ RewindV3TM.St) ⊕ ShiftLeftV3TM.St) Γ,
      SeqTM.cells c + 1 = (tape c).length := by
    intro c; simp [SeqTM.cells, tape]; omega
  have hrun := writeRewindShiftL_run k v hk x h y s A R
  have e1 : (tape ((writeRewindShiftL k v).run (innerT k v (x :: A) + 1 + shiftT k A)
      (entryCfg k v (x :: A) R h y s))).length
      = 4 + ((A.length + (v :: y :: R).length + 2) * (k + 1)) := by
    rw [show entryCfg k v (x :: A) R h y s
        = SeqTM.mapState Sum.inl
          (SeqTM.mapState Sum.inl (initCfg k (x :: A) h (y :: R) s [])) from rfl,
      hrun.2, ShiftLeftV3TM.emb, List.length_map, encodeV3_length]
  have e2 : (tape (entryCfg k v (x :: A) R h y s)).length
      = 4 + (((x :: A).length + (y :: R).length + 2) * (k + 1)) := by
    rw [tape_entryCfg, List.length_map, encodeV3_length]
  have e : (tape ((writeRewindShiftL k v).run (innerT k v (x :: A) + 1 + shiftT k A)
      (entryCfg k v (x :: A) R h y s))).length
      = (tape (entryCfg k v (x :: A) R h y s)).length := by
    rw [e1, e2]
    simp only [List.length_cons]
    ring
  have h1 := hcell ((writeRewindShiftL k v).run (innerT k v (x :: A) + 1 + shiftT k A)
    (entryCfg k v (x :: A) R h y s))
  have h2 := hcell (entryCfg k v (x :: A) R h y s)
  rw [e] at h1
  omega

/-! ## 3. 带首 ⇒ 左挪头 reject（整机永不 accept） -/

/-- 左移段从 `bad` 起永不离开（停机自环）。 -/
theorem shift_bad_run (k : ℕ) (c : Cfg ShiftLeftV3TM.St Γ) (hc : c.state = .bad)
    (t : ℕ) : ((ShiftLeftV3TM.shiftLeftV3TM k).run t c).state = .bad := by
  have h := TM.run_of_halted (M := ShiftLeftV3TM.shiftLeftV3TM k) (Or.inr hc) t
  rw [h, hc]

/-- 组合机里 `inr bad` 也永不离开。 -/
theorem inr_bad_run (k : ℕ) {Q₁ : Type} [DecidableEq Q₁] (M₁ : TM Q₁ Γ)
    (c : Cfg ShiftLeftV3TM.St Γ) (hc : c.state = .bad) (t : ℕ) :
    (SeqTM.seqTM M₁ (ShiftLeftV3TM.shiftLeftV3TM k)).run t (SeqTM.mapState Sum.inr c)
      = SeqTM.mapState Sum.inr c := by
  induction t with
  | zero => rfl
  | succ n ih =>
    show (SeqTM.seqTM M₁ (ShiftLeftV3TM.shiftLeftV3TM k)).run n
        ((SeqTM.seqTM M₁ (ShiftLeftV3TM.shiftLeftV3TM k)).step (SeqTM.mapState Sum.inr c))
      = SeqTM.mapState Sum.inr c
    rw [SeqTM.step_inr (ShiftLeftV3TM.shiftLeftV3TM_wf k) c
      (by rw [hc]; show ShiftLeftV3TM.St.bad ≠ ShiftLeftV3TM.St.done; simp)]
    have hstep : (ShiftLeftV3TM.shiftLeftV3TM k).step c = c := by
      obtain ⟨s, l, a, r⟩ := c
      simp only at hc
      subst hc
      simp [ShiftLeftV3TM.shiftLeftV3TM, ShiftLeftV3TM.tm, TM.step, TM.halted]
    rw [hstep]
    exact ih

/-- 左移段前 4 步的状态都不是 `done`（go → scan → at1 → probe1 → bad）。 -/
theorem shift_trace_ne_done (k v s : ℕ) (R : List ℕ) :
    ∀ t ≤ 4, ((ShiftLeftV3TM.shiftLeftV3TM k).run t
      (ShiftLeftV3TM.mkCfg ShiftLeftV3TM.St.go (encodeV3 k ⟨[], v, R, s⟩))).state
      ≠ ShiftLeftV3TM.St.done := by
  set E : List Γ := ShiftLeftV3TM.emb
    (cell k v ++ (cells k R ++ (V3Sym.endCfg :: (cell k s ++ [V3Sym.endSt])))) with hE
  have hcfg : ShiftLeftV3TM.mkCfg ShiftLeftV3TM.St.go (encodeV3 k ⟨[], v, R, s⟩)
      = ⟨ShiftLeftV3TM.St.go, [], some V3Sym.start, some V3Sym.hd :: E⟩ := by
    rw [encodeV3_mk, ShiftLeftV3TM.mkCfg_cons]
    simp [ShiftLeftV3TM.emb, hE, cells_nil, List.map_append]
  have h1 : (ShiftLeftV3TM.shiftLeftV3TM k).run 1
      (ShiftLeftV3TM.mkCfg ShiftLeftV3TM.St.go (encodeV3 k ⟨[], v, R, s⟩))
      = ⟨ShiftLeftV3TM.St.scan, [some V3Sym.start], some V3Sym.hd, E⟩ := by
    rw [ShiftLeftV3TM.shiftLeftV3TM, ShiftLeftV3TM.run_one, hcfg,
      ShiftLeftV3TM.step_go_start]
  have h2 : (ShiftLeftV3TM.shiftLeftV3TM k).run 2
      (ShiftLeftV3TM.mkCfg ShiftLeftV3TM.St.go (encodeV3 k ⟨[], v, R, s⟩))
      = ⟨ShiftLeftV3TM.St.at1, [some V3Sym.start], some V3Sym.hd, E⟩ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add, h1, ShiftLeftV3TM.shiftLeftV3TM,
      ShiftLeftV3TM.run_one, ShiftLeftV3TM.step_scan_hd]
  have h3 : (ShiftLeftV3TM.shiftLeftV3TM k).run 3
      (ShiftLeftV3TM.mkCfg ShiftLeftV3TM.St.go (encodeV3 k ⟨[], v, R, s⟩))
      = ⟨ShiftLeftV3TM.St.probe1, [], some V3Sym.start, some V3Sym.hd :: E⟩ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, TM.run_add, h2, ShiftLeftV3TM.shiftLeftV3TM,
      ShiftLeftV3TM.run_one, ShiftLeftV3TM.step_at1]
    simp
  have h4 : (ShiftLeftV3TM.shiftLeftV3TM k).run 4
      (ShiftLeftV3TM.mkCfg ShiftLeftV3TM.St.go (encodeV3 k ⟨[], v, R, s⟩))
      = ⟨ShiftLeftV3TM.St.bad, [], some V3Sym.start, some V3Sym.hd :: E⟩ := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, TM.run_add, h3, ShiftLeftV3TM.shiftLeftV3TM,
      ShiftLeftV3TM.run_one,
      ShiftLeftV3TM.step_probe1_bad [] (some V3Sym.start) _ (by simp)]
  intro t ht
  have h : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [hcfg]; show ShiftLeftV3TM.St.go ≠ ShiftLeftV3TM.St.done; simp
  · rw [h1]; simp
  · rw [h2]; simp
  · rw [h3]; simp
  · rw [h4]; simp

/-- 左移段入口的显式形态（回首页出口的字面配置）。 -/
def entrySL (k v : ℕ) (R : List ℕ) (y s : ℕ) : Cfg ShiftLeftV3TM.St Γ :=
  ⟨ShiftLeftV3TM.St.go, [], some V3Sym.start,
    ((bits k v).reverse.map bitSym ++
      (some V3Sym.hd :: (cells k ([] : List ℕ).reverse).reverse.map some)).reverse ++
      some V3Sym.sep :: restAfter k (y :: R) s []⟩

theorem entrySL_eq (k v : ℕ) (R : List ℕ) (y s : ℕ) :
    entrySL k v R y s
      = ShiftLeftV3TM.mkCfg ShiftLeftV3TM.St.go (encodeV3 k ⟨[], v, y :: R, s⟩) :=
  shiftEntryL_eq k v [] R y s

/-- 组合机在左移段第 `j` 步的配置（`L = []`）。 -/
theorem runJ (k v : ℕ) (hk : 0 < k) (h y s : ℕ) (R : List ℕ) (j : ℕ) :
    ((writeRewindShiftL k v).run (innerT k v [] + 1 + j) (entryCfg k v [] R h y s))
      = SeqTM.mapState Sum.inr
          ((ShiftLeftV3TM.shiftLeftV3TM k).run j (entrySL k v R y s)) := by
  have hrun := SeqTM.seqTM_run
    (M₁ := SeqTM.seqTM (writeHeadTM k v) RewindV3TM.rewindV3TM)
    (M₂ := ShiftLeftV3TM.shiftLeftV3TM k) rfl (ShiftLeftV3TM.shiftLeftV3TM_wf k)
    (PvsNP.WriteRewindShift.inner_hne k v)
    (SeqTM.mapState Sum.inl (initCfg k [] h (y :: R) s []))
    (innerT k v []) j
    (SeqTM.mapState Sum.inr
      (⟨RewindV3TM.St.done, [], some V3Sym.start,
        ((bits k v).reverse.map bitSym ++
          (some V3Sym.hd :: (cells k ([] : List ℕ).reverse).reverse.map some)).reverse ++
          some V3Sym.sep :: restAfter k (y :: R) s []⟩ : Cfg RewindV3TM.St Γ))
    (by
      rw [innerT]
      exact PvsNP.WriteRewindShift.inner_run k v hk [] h y R s [])
    rfl
    (by
      intro t' ht'
      rw [innerT] at ht'
      exact PvsNP.WriteRewindShift.inner_first k v hk [] h y R s [] t' ht')
  rw [show entryCfg k v [] R h y s
      = SeqTM.mapState Sum.inl
        (SeqTM.mapState Sum.inl (initCfg k [] h (y :: R) s [])) from rfl,
    writeRewindShiftL, hrun]
  simp only [SeqTM.mapState]
  rw [show (ShiftLeftV3TM.shiftLeftV3TM k).start = ShiftLeftV3TM.St.go from rfl]
  rfl

theorem writeRewindShiftL_reject (k v : ℕ) (hk : 0 < k) (h y s : ℕ) (R : List ℕ) :
    ((writeRewindShiftL k v).run (innerT k v [] + 1 + 4)
        (entryCfg k v [] R h y s)).state
      = Sum.inr ShiftLeftV3TM.St.bad ∧
    tape ((writeRewindShiftL k v).run (innerT k v [] + 1 + 4)
        (entryCfg k v [] R h y s))
      = ShiftLeftV3TM.emb (encodeV3 k ⟨[], v, y :: R, s⟩) ∧
    ∀ t, ((writeRewindShiftL k v).run t (entryCfg k v [] R h y s)).state
      ≠ (writeRewindShiftL k v).accept := by
  have hshift := ShiftLeftV3TM.shiftLeftV3TM_reject k v s (y :: R)
  have hc : ((ShiftLeftV3TM.shiftLeftV3TM k).run 4 (entrySL k v R y s)).state
      = ShiftLeftV3TM.St.bad := by
    rw [entrySL_eq]; exact hshift.1
  have h4 := runJ k v hk h y s R 4
  refine ⟨?_, ?_, ?_⟩
  · rw [h4]; simp [hc]
  · rw [h4]
    show ShiftLeftV3TM.tapeΓ ((ShiftLeftV3TM.shiftLeftV3TM k).run 4 (entrySL k v R y s))
      = ShiftLeftV3TM.emb (encodeV3 k ⟨[], v, y :: R, s⟩)
    rw [entrySL_eq, hshift.2,
      ShiftLeftV3TM.tapeΓ_mkCfg ShiftLeftV3TM.St.go (encodeV3 k ⟨[], v, y :: R, s⟩)
        (by rw [encodeV3_mk]; simp)]
  · intro t
    by_cases hle : t ≤ innerT k v []
    · have hrs := SeqTM.run_inl (M₁ := SeqTM.seqTM (writeHeadTM k v) RewindV3TM.rewindV3TM)
        (M₂ := ShiftLeftV3TM.shiftLeftV3TM k) rfl t
        (SeqTM.mapState Sum.inl (initCfg k [] h (y :: R) s []))
        (by
          intro t' ht'
          exact PvsNP.WriteRewindShift.inner_first k v hk [] h y R s [] t'
            (lt_of_lt_of_le ht' hle))
      rw [writeRewindShiftL, show entryCfg k v [] R h y s
          = SeqTM.mapState Sum.inl
            (SeqTM.mapState Sum.inl (initCfg k [] h (y :: R) s [])) from rfl, hrs]
      simp
    · have hge : innerT k v [] < t := Nat.lt_of_not_ge hle
      by_cases hle2 : t ≤ innerT k v [] + 1 + 4
      · have hb : innerT k v [] + 1 ≤ t := Nat.succ_le_of_lt hge
        have hj : t - (innerT k v [] + 1) ≤ 4 := by
          rw [Nat.sub_le_iff_le_add]; omega
        have htj : t = (innerT k v [] + 1) + (t - (innerT k v [] + 1)) :=
          (Nat.add_sub_of_le hb).symm
        rw [htj, runJ k v hk h y s R (t - (innerT k v [] + 1)), entrySL_eq]
        have hne := shift_trace_ne_done k v s (y :: R) (t - (innerT k v [] + 1)) hj
        intro hh
        apply hne
        have hh' : (SeqTM.mapState Sum.inr
            ((ShiftLeftV3TM.shiftLeftV3TM k).run (t - (innerT k v [] + 1))
              (ShiftLeftV3TM.mkCfg ShiftLeftV3TM.St.go (encodeV3 k ⟨[], v, y :: R, s⟩)))).state
            = Sum.inr ShiftLeftV3TM.St.done := hh
        have hh3 : Sum.inr ((ShiftLeftV3TM.shiftLeftV3TM k).run (t - (innerT k v [] + 1))
            (ShiftLeftV3TM.mkCfg ShiftLeftV3TM.St.go (encodeV3 k ⟨[], v, y :: R, s⟩))).state
            = Sum.inr ShiftLeftV3TM.St.done := hh
        exact Sum.inr.inj hh3
      · have hgt : innerT k v [] + 1 + 4 < t := by omega
        have hb' : innerT k v [] + 1 + 4 ≤ t := Nat.le_of_lt hgt
        have htj : t = (innerT k v [] + 1 + 4) + (t - (innerT k v [] + 1 + 4)) :=
          (Nat.add_sub_of_le hb').symm
        rw [htj, TM.run_add, h4]
        have hbad := inr_bad_run k (SeqTM.seqTM (writeHeadTM k v) RewindV3TM.rewindV3TM)
          ((ShiftLeftV3TM.shiftLeftV3TM k).run 4 (entrySL k v R y s)) hc
          (t - (innerT k v [] + 1 + 4))
        rw [show writeRewindShiftL k v
            = SeqTM.seqTM (SeqTM.seqTM (writeHeadTM k v) RewindV3TM.rewindV3TM)
                (ShiftLeftV3TM.shiftLeftV3TM k) from rfl, hbad]
        simp [hc, show (ShiftLeftV3TM.shiftLeftV3TM k).accept = ShiftLeftV3TM.St.done from rfl]

/-! ## 4. `decide` 小测：k = 1、v = 1 -/

example :
    ((writeRewindShiftL 1 1).run (innerT 1 1 [0] + 1 + shiftT 1 [])
      (SeqTM.mapState Sum.inl
        (SeqTM.mapState Sum.inl (initCfg 1 [0] 0 [0] 0 [])))).state
      = (writeRewindShiftL 1 1).accept := by
  exact (writeRewindShiftL_run 1 1 (by decide) 0 0 0 0 [] []).1

example :
    tape ((writeRewindShiftL 1 1).run (innerT 1 1 [0] + 1 + shiftT 1 [])
      (SeqTM.mapState Sum.inl
        (SeqTM.mapState Sum.inl (initCfg 1 [0] 0 [0] 0 []))))
      = ShiftLeftV3TM.emb (encodeV3 1 ⟨[], 0, [1, 0], 0⟩) := by
  exact (writeRewindShiftL_run 1 1 (by decide) 0 0 0 0 [] []).2

/-! ## 5. 公理表 -/

#print axioms PvsNP.WriteRewindShiftL.writeRewindShiftL_run
#print axioms PvsNP.WriteRewindShiftL.writeRewindShiftL_cells_eq
#print axioms PvsNP.WriteRewindShiftL.writeRewindShiftL_reject

end WriteRewindShiftL
end PvsNP
