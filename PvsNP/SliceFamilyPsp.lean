import PvsNP.SliceFamilyAssembly2
import PvsNP.SliceFamilyFrontSpace2
import PvsNP.ChainFrontUnary

/-!
# L66 · 前端空间账 `hPsp` 的打包
(开发中)
-/

namespace PvsNP
namespace SliceFamilyPsp

open PvsNP.EnumChainFull (Triple ofTap tap PaddedTape ChainFront entryTape)
open PvsNP.SliceFamilyFront (Station oneEntry frontTM frontSteps frontCard)
open PvsNP.SliceFamilyH (HTM HStation hHSteps hSteps KHh KHh_eq MQ MA markTM cleanTM hTM)
open PvsNP.SliceFamilyH (zz oo markStation hStation cleanTM_run)
open PvsNP.SliceFamilyFrontSpace2
open PvsNP.EvalPolyTM (polyEval)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

local instance instDE_MQMA (c0 c1 : ℕ) : DecidableEq (MQ c1 ⊕ MA c0) :=
  inferInstance

local instance instDE_Hstate (c0 c1 : ℕ) :
    DecidableEq ((Fin 5 ⊕ (MQ c1 ⊕ MA c0)) ⊕ Fin 10) := inferInstance

/-- **站 `H` 的精确出口带**：`hHSteps` 步后是 `B^{n+1} Z 1^{c₀+c₁n} ␣`（左带全空白）。

与 `HTM_run_end_space` 的差别：那边只留了 `space`，这里留**整个格局**
（喂 `CT` 段的起点 / 空间搬运用）。 -/
theorem HTM_run_exact (c0 c1 n : ℕ) :
    (HTM c0 c1).run (hHSteps c0 c1 n) (ofTap (HTM c0 c1).start (oneEntry n))
      = ⟨(HTM c0 c1).accept, List.replicate (n + 1) none, zz,
          List.replicate (c0 + c1 * n) oo ++ [none]⟩ := by
  have hMsafe : ∀ j < (n + 3) + 1 + hSteps c0 c1 n,
      ¬ (markTM.seq (hTM c0 c1)).halted
        ((markTM.seq (hTM c0 c1)).run j
          (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n))) :=
    fun j hj => SliceFamilyFrontSpace2.not_halted_comp markStation (hStation c0 c1) n j hj
  have hacc : ((markTM.seq (hTM c0 c1)).run ((n + 3) + 1 + hSteps c0 c1 n)
      (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n))).state
      = (markTM.seq (hTM c0 c1)).accept := by
    rw [markHM_run_exact]
    rfl
  have hseq := TM.seq_run_append_cfg_free (M := markTM.seq (hTM c0 c1)) (N := cleanTM) rfl
    (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n)) ((n + 3) + 1 + hSteps c0 c1 n)
    (2 * n + 4 + (2 * (c0 + c1 * n) + 4)) hMsafe hacc
  rw [markHM_run_exact c0 c1 n] at hseq
  dsimp only at hseq
  have hb2 : (⟨(cleanTM).start, List.replicate n none ++ [zz], zz,
      List.replicate (c0 + c1 * n) oo ++ [zz]⟩ : Cfg (Fin 10) (Option Bool))
      = ⟨0, List.replicate n none ++ [zz], zz,
          List.replicate (c0 + c1 * n) oo ++ [zz]⟩ := rfl
  rw [hb2, cleanTM_run n (c0 + c1 * n)] at hseq
  have hinit : (⟨Sum.inl (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n)).state,
      (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n)).left,
      (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n)).head,
      (ofTap (markTM.seq (hTM c0 c1)).start (oneEntry n)).right⟩ :
        Cfg (((Fin 5 ⊕ (MQ c1 ⊕ MA c0)) ⊕ Fin 10)) (Option Bool))
      = ofTap ((markTM.seq (hTM c0 c1)).seq cleanTM).start (oneEntry n) := rfl
  rw [show HTM c0 c1 = (markTM.seq (hTM c0 c1)).seq cleanTM from rfl,
    show hHSteps c0 c1 n
      = ((n + 3) + 1 + hSteps c0 c1 n) + 1
        + (2 * n + 4 + (2 * (c0 + c1 * n) + 4)) from rfl,
    ← hinit, hseq]
  rfl

/-! ## 2. 远端空白搬运：单步空间差

`run_padded`（`EnumChainFull`）说的是「带子只差远端空白」这个**形状**沿轨迹保持；
这里要的是**空间**版本：`t'` 比 `t` 在远端多 `p`/`q` 格空白时，跑 `j` 步后
`space(t') ≤ space(t) + p + q`。关键事实：多出来的空白只会被**消耗**（机器走到
远端空白时，`t` 那台要多占一格、`t'` 那台只是把已有的空白走掉），总量不增。 -/

/-- **单步**：远端多 `p`/`q` 格空白，走一步后新的空白量 `p' + q' ≤ p + q`。

六个方向 / 边界情形逐一算：`stay` 不变；`right` 走进 `q` 格空白时消耗一格；
`left` 同理（消耗 `p`）；`nil` 边界靠 `M.blank = none` 对齐。 -/
theorem step_pad_gap {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool)) (hbl : M.blank = none)
    (s : Q) (l r : List (Option Bool)) (hd : Option Bool) (p q : ℕ) :
    ∃ p' q', (M.step (⟨s, l ++ List.replicate p none, hd,
          r ++ List.replicate q none⟩ : Cfg Q (Option Bool))).state
        = (M.step (⟨s, l, hd, r⟩ : Cfg Q (Option Bool))).state ∧
      (M.step (⟨s, l ++ List.replicate p none, hd,
          r ++ List.replicate q none⟩ : Cfg Q (Option Bool))).left
        = (M.step (⟨s, l, hd, r⟩ : Cfg Q (Option Bool))).left
            ++ List.replicate p' none ∧
      (M.step (⟨s, l ++ List.replicate p none, hd,
          r ++ List.replicate q none⟩ : Cfg Q (Option Bool))).head
        = (M.step (⟨s, l, hd, r⟩ : Cfg Q (Option Bool))).head ∧
      (M.step (⟨s, l ++ List.replicate p none, hd,
          r ++ List.replicate q none⟩ : Cfg Q (Option Bool))).right
        = (M.step (⟨s, l, hd, r⟩ : Cfg Q (Option Bool))).right
            ++ List.replicate q' none ∧
      p' + q' ≤ p + q := by
  by_cases h : M.halted (⟨s, l, hd, r⟩ : Cfg Q (Option Bool))
  · have h' : M.halted (⟨s, l ++ List.replicate p none, hd,
        r ++ List.replicate q none⟩ : Cfg Q (Option Bool)) := h
    rw [TM.step_of_halted M h, TM.step_of_halted M h']
    exact ⟨p, q, rfl, rfl, rfl, rfl, le_rfl⟩
  · have h' : ¬ M.halted (⟨s, l ++ List.replicate p none, hd,
        r ++ List.replicate q none⟩ : Cfg Q (Option Bool)) := h
    rw [TM.step]
    rw [if_neg h']
    rw [TM.step]
    rw [if_neg h]
    dsimp only
    cases hdir : (M.δ s hd).2.2 with
    | stay =>
      exact ⟨p, q, rfl, rfl, rfl, rfl, le_rfl⟩
    | right =>
      cases r with
      | nil =>
        cases q with
        | zero =>
          exact ⟨p, 0, rfl, rfl, rfl, rfl, by omega⟩
        | succ q =>
          exact ⟨p, q, rfl, rfl, hbl.symm, rfl, by omega⟩
      | cons b r' =>
        exact ⟨p, q, rfl, rfl, rfl, rfl, le_rfl⟩
    | left =>
      cases l with
      | nil =>
        cases p with
        | zero =>
          exact ⟨0, q, rfl, rfl, rfl, rfl, by omega⟩
        | succ p =>
          exact ⟨p, q, rfl, rfl, hbl.symm, rfl, by omega⟩
      | cons b l' =>
        exact ⟨p, q, rfl, rfl, rfl, rfl, le_rfl⟩

/-- **跑 `j` 步**：`space(t') ≤ space(t) + p + q`（`t'` 在远端多 `p`/`q` 格空白）。 -/
theorem run_pad_space_le {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (hbl : M.blank = none) (j : ℕ) :
    ∀ (s : Q) (l r : List (Option Bool)) (hd : Option Bool) (p q : ℕ),
      (M.run j (ofTap s ⟨l ++ List.replicate p none, hd, r ++ List.replicate q none⟩)).space
        ≤ (M.run j (ofTap s ⟨l, hd, r⟩)).space + p + q := by
  induction j with
  | zero =>
    intro s l r hd p q
    simp only [TM.run, ofTap, Cfg.space, List.length_append, List.length_replicate]
    omega
  | succ j ih =>
    intro s l r hd p q
    change (M.run j (M.step (⟨s, l ++ List.replicate p none, hd,
        r ++ List.replicate q none⟩ : Cfg Q (Option Bool)))).space
      ≤ (M.run j (M.step (⟨s, l, hd, r⟩ : Cfg Q (Option Bool)))).space + p + q
    obtain ⟨p', q', hst, hl', hhd', hr', hle⟩ := step_pad_gap M hbl s l r hd p q
    cases hb : (M.step (⟨s, l, hd, r⟩ : Cfg Q (Option Bool))) with
    | mk s1 l1 hd1 r1 =>
      rw [hb] at hst hl' hhd' hr'
      have hstep : (M.step (⟨s, l ++ List.replicate p none, hd,
          r ++ List.replicate q none⟩ : Cfg Q (Option Bool)))
          = ⟨s1, l1 ++ List.replicate p' none, hd1, r1 ++ List.replicate q' none⟩ := by
        rw [Cfg.mk.injEq]
        exact ⟨hst, hl', hhd', hr'⟩
      rw [hstep]
      have hIH := ih s1 l1 r1 hd1 p' q'
      simp only [ofTap] at hIH ⊢
      omega

end SliceFamilyPsp
end PvsNP
