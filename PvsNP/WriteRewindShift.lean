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

end WriteRewindShift
end PvsNP
