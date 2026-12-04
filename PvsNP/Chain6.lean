import PvsNP.Chain5
import PvsNP.TableQuery2
import PvsNP.LogTMd

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-!
# 收官：`satTagOTM` 当真正的判定机用

四段：

1. **输入对齐**（`start9_oinit`）：原始输入位串 `x` 经 `oinit` 得到的配置，就是链的起点
   `start9 (blkOf x) [] d i`。`blkOf` 把位 `b` 映射成 `1 ↦ c1`、`0 ↦ cX`（全非空白，
   这是 `satTagOTM_run` 的前提）。
2. **oracle 无关性**（`OTM.orun_congr_of_good`）：跑到询问态之前，`orun` 根本不看 oracle。
   链是拿 `fun _ => false` 证的，这一步把结论搬到真 oracle `tableOracle2` 上。
3. **答一步就停机**（`satTagOTM_halts`）：询问态再走一步，答案写进状态
   （`true` → 接受态、`false` → 拒绝态），并且停机。
4. **语义**：接受 ⟺ `tableOracle2 (q2 x S i) = true`，`S` 是 pad 造的块长（≥ `|x|^d`）。

`x = []` 是已知边界（空块没有非空白可发射），暂时要求 `x ≠ []`。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

/-- **oracle 无关性**：前 `K` 步既不停机也不询问，则 `orun` 与 oracle 无关。 -/
theorem OTM.orun_congr_of_good {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (A B : List Bool → Bool) :
    ∀ (K : ℕ) (c : OCfg Q Γ),
      (∀ i < K, ¬ M.toTM.halted (M.orun A i c).cfg ∧ (M.orun A i c).cfg.state ≠ M.ask) →
      M.orun A K c = M.orun B K c := by
  intro K
  induction K with
  | zero => intro c _; rfl
  | succ k ih =>
    intro c h
    rw [OTM.orun_succ, OTM.orun_succ]
    have hnh : ¬ M.toTM.halted (M.orun A k c).cfg := (h k (by omega)).1
    have hna : (M.orun A k c).cfg.state ≠ M.ask := (h k (by omega)).2
    have hstep : M.ostep A (M.orun A k c) = M.ostep B (M.orun A k c) := by
      simp only [OTM.ostep, if_neg hnh, if_neg hna]
    rw [hstep, ih c (fun i hi => h i (by omega))]

/-- `blkOf` 发出去的位流就是原输入：`map bitOf (blkOf x) = x`。 -/
theorem map_bitOf_blkOf (x : List Bool) : (blkOf x).map bitOf = x := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    have hb : bitOf (if b then c1 else cX) = b := by
      cases b with
      | false => simp [bitOf, cX, c1]
      | true => simp [bitOf, c1]
    simp only [blkOf, List.map_cons] at ih ⊢
    rw [hb, ih]

/-- **输入对齐**：`oinit` 的起点 = 链的起点。 -/
theorem start9_oinit (d i : ℕ) (x : List Bool) :
    start9 (blkOf x) [] d i = (satTagOTM d i).oinit x := by
  cases x with
  | nil => rfl
  | cons b bs => cases b <;> rfl

/-- 位块非空（`x ≠ []` 时）。 -/
theorem blkOf_ne_nil {x : List Bool} (hx : x ≠ []) : blkOf x ≠ [] := by
  cases x with
  | nil => exact absurd rfl hx
  | cons b bs => simp [blkOf]

/-- 位块全非空白。 -/
theorem blkOf_ne_zero (x : List Bool) : ∀ g ∈ blkOf x, g ≠ 0 := by
  intro g hg
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hg
  cases b with
  | false => simp [cX]
  | true => simp [c1]

/-- 位块长度 = 输入长度。 -/
theorem blkOf_length (x : List Bool) : (blkOf x).length = x.length := by
  simp [blkOf]

/-- 复合机的询问态 ≠ 接受态。 -/
theorem satTagOTM_ask_ne_accept (d i : ℕ) :
    (satTagOTM d i).ask ≠ (satTagOTM d i).accept := by
  intro h
  have hv : i + 1 = i + 2 := congrArg Fin.val (Sum.inr.inj h)
  omega

/-- 复合机的询问态 ≠ 拒绝态。 -/
theorem satTagOTM_ask_ne_reject (d i : ℕ) :
    (satTagOTM d i).ask ≠ (satTagOTM d i).reject := by
  intro h
  have hv : i + 1 = i + 3 := congrArg Fin.val (Sum.inr.inj h)
  omega

/-- 复合机接受态 ≠ 拒绝态。 -/
theorem satTagOTM_accept_ne_reject (d i : ℕ) :
    (satTagOTM d i).accept ≠ (satTagOTM d i).reject := by
  intro h
  have hv : i + 2 = i + 3 := congrArg Fin.val (Sum.inr.inj h)
  omega

/-- 复合机的 `yes` / `no` 就是接受 / 拒绝态。 -/
theorem satTagOTM_yes (d i : ℕ) : (satTagOTM d i).yes = (satTagOTM d i).accept := rfl
theorem satTagOTM_no (d i : ℕ) : (satTagOTM d i).no = (satTagOTM d i).reject := rfl

/-- 询问态那一步：吃 oracle 答案，进接受/拒绝态。 -/
theorem satTagOTM_ostep_ask (d i : ℕ) (O : List Bool → Bool)
    (c : OCfg (QsD d i) Γ₅) (hst : c.cfg.state = (satTagOTM d i).ask) :
    (satTagOTM d i).ostep O c =
      ⟨{ c.cfg with
          state := if O c.buf = true then (satTagOTM d i).accept
            else (satTagOTM d i).reject },
        []⟩ := by
  have hnh : ¬ (satTagOTM d i).toTM.halted c.cfg := by
    intro h
    rcases h with h | h
    · exact satTagOTM_ask_ne_accept d i (hst.symm.trans h)
    · exact satTagOTM_ask_ne_reject d i (hst.symm.trans h)
  simp only [OTM.ostep, if_neg hnh, if_pos hst, OTM.answer, satTagOTM_yes, satTagOTM_no]

/-- **收官定理**：从原始输入起步，`K` 步后停机；接受 ⟺ oracle 对完整查询串答 `true`。 -/
theorem satTagOTM_halts (d i : ℕ) (hd1 : 1 ≤ d) (x : List Bool) (hx : x ≠ []) :
    ∃ K S : ℕ,
      (satTagOTM d i).toTM.halted
        ((satTagOTM d i).orun tableOracle2 K ((satTagOTM d i).oinit x)).cfg ∧
      (((satTagOTM d i).orun tableOracle2 K ((satTagOTM d i).oinit x)).cfg.state
          = (satTagOTM d i).accept ↔ tableOracle2 (q2 x S i) = true) ∧
      x.length ^ d ≤ S := by
  obtain ⟨K0, blkL, hrun, -, hge⟩ := satTagOTM_run (blkOf x) (blkOf_ne_nil hx)
    (blkOf_ne_zero x) [] d i hd1
  -- 链的 run 用的是「假 oracle」；先把它搬过来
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
  refine ⟨K0 + 1, blkL.length, ?_, ?_, by rwa [blkOf_length] at hge⟩
  · rw [hstep]
    simp only [TM.halted]
    by_cases h : tableOracle2 (q2 x blkL.length i) = true
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp [h])
  · rw [hstep]
    by_cases h : tableOracle2 (q2 x blkL.length i) = true
    · rw [if_pos h]
      exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [if_neg h]
      constructor
      · intro hac
        exact absurd hac.symm (satTagOTM_accept_ne_reject d i)
      · intro hc; exact absurd hc h

end PvsNP

#print axioms PvsNP.OTM.orun_congr_of_good
#print axioms PvsNP.satTagOTM_halts
#print axioms PvsNP.start9_oinit
