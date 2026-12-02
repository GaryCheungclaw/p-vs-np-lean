/-
# L7am · 补完 `StepFinal` 剩下七段（回首页 ×4 + 读状态/写头值/写状态）

交接卡：`CARD_L7am_补完七段.md`。本文件只新增，不改任何已有文件。

范围：`k = 1`、单项表（`L = R = []`）、`d = 0`；
入口带面 `R0 v s'`，另需 `v < 2`、`s' < 2`（读头/读状态机的 `acceptcfg` 前提，
纯算术界，非 `Leg` 假设）。

七段全部构造性落地：`rew2 / readS / rew3 / writeH / rew4 / writeS / rew5`，
最后用 `stepV2_run` 串成无 `Leg` 假设的全链（48 步）。
-/
import PvsNP.StepFinal
import PvsNP.RewindNotHalted

namespace PvsNP
namespace StepFinal2

open PvsNP.TapeV3 (V3Sym encodeV3)
open PvsNP.StepTMV2
open PvsNP.StepFinal (R0)

set_option autoImplicit false

/-- 回首页机的标准入口：左带 = `xs ++ [start] ++ M`，读头 `a`（非 `start`、非空白）。 -/
def rewCfg (xs : List (Option V3Sym)) (a : Option V3Sym) (M R : List (Option V3Sym)) :
    Cfg RewindV3TM.St (Option V3Sym) :=
  ⟨RewindV3TM.St.go, xs ++ some V3Sym.start :: M, a, R⟩

/-! ## 1. 通用回首页段（四个相位各一份，形状相同） -/

def leg_rew2_std (v s' : ℕ) (xs : List (Option V3Sym)) (a : Option V3Sym)
    (M R : List (Option V3Sym))
    (hxs : ∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none)
    (ha : a ≠ some V3Sym.start) (han : a ≠ none) :
    Leg (stepV2 v s') Ph.rew2 (rewCfg xs a M R) where
  m := xs.length + 1
  hne := by
    intro i hi
    have h := RewindV3TM.rewindV3_not_halted_before xs a M R hxs ha han i (by omega)
    change (RewindV3TM.rewindV3TM.run i (⟨RewindV3TM.St.go, xs ++ some V3Sym.start :: M, a, R⟩ :
        Cfg RewindV3TM.St (Option V3Sym))).state ≠ RewindV3TM.rewindV3TM.accept ∧
      (RewindV3TM.rewindV3TM.run i (⟨RewindV3TM.St.go, xs ++ some V3Sym.start :: M, a, R⟩ :
        Cfg RewindV3TM.St (Option V3Sym))).state ≠ RewindV3TM.rewindV3TM.reject
    rw [h]
    refine ⟨?_, ?_⟩ <;> intro hh <;> cases hh
  hacc := by
    change (RewindV3TM.rewindV3TM.run (xs.length + 1 + 1) (rewCfg xs a M R)).state
      = RewindV3TM.rewindV3TM.accept
    change (RewindV3TM.rewindV3TM.run (xs.length + 2)
      (⟨RewindV3TM.St.go, xs ++ some V3Sym.start :: M, a, R⟩ :
        Cfg RewindV3TM.St (Option V3Sym))).state = RewindV3TM.rewindV3TM.accept
    rw [show xs.length + 1 + 1 = xs.length + 2 from by omega,
      RewindV3TM.rewindV3_run xs a M R hxs ha han]
    rfl

def leg_rew3_std (v s' : ℕ) (xs : List (Option V3Sym)) (a : Option V3Sym)
    (M R : List (Option V3Sym))
    (hxs : ∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none)
    (ha : a ≠ some V3Sym.start) (han : a ≠ none) :
    Leg (stepV2 v s') Ph.rew3 (rewCfg xs a M R) where
  m := xs.length + 1
  hne := by
    intro i hi
    have h := RewindV3TM.rewindV3_not_halted_before xs a M R hxs ha han i (by omega)
    change (RewindV3TM.rewindV3TM.run i (⟨RewindV3TM.St.go, xs ++ some V3Sym.start :: M, a, R⟩ :
        Cfg RewindV3TM.St (Option V3Sym))).state ≠ RewindV3TM.rewindV3TM.accept ∧
      (RewindV3TM.rewindV3TM.run i (⟨RewindV3TM.St.go, xs ++ some V3Sym.start :: M, a, R⟩ :
        Cfg RewindV3TM.St (Option V3Sym))).state ≠ RewindV3TM.rewindV3TM.reject
    rw [h]
    refine ⟨?_, ?_⟩ <;> intro hh <;> cases hh
  hacc := by
    change (RewindV3TM.rewindV3TM.run (xs.length + 1 + 1) (rewCfg xs a M R)).state
      = RewindV3TM.rewindV3TM.accept
    change (RewindV3TM.rewindV3TM.run (xs.length + 2)
      (⟨RewindV3TM.St.go, xs ++ some V3Sym.start :: M, a, R⟩ :
        Cfg RewindV3TM.St (Option V3Sym))).state = RewindV3TM.rewindV3TM.accept
    rw [show xs.length + 1 + 1 = xs.length + 2 from by omega,
      RewindV3TM.rewindV3_run xs a M R hxs ha han]
    rfl

def leg_rew4_std (v s' : ℕ) (xs : List (Option V3Sym)) (a : Option V3Sym)
    (M R : List (Option V3Sym))
    (hxs : ∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none)
    (ha : a ≠ some V3Sym.start) (han : a ≠ none) :
    Leg (stepV2 v s') Ph.rew4 (rewCfg xs a M R) where
  m := xs.length + 1
  hne := by
    intro i hi
    have h := RewindV3TM.rewindV3_not_halted_before xs a M R hxs ha han i (by omega)
    change (RewindV3TM.rewindV3TM.run i (⟨RewindV3TM.St.go, xs ++ some V3Sym.start :: M, a, R⟩ :
        Cfg RewindV3TM.St (Option V3Sym))).state ≠ RewindV3TM.rewindV3TM.accept ∧
      (RewindV3TM.rewindV3TM.run i (⟨RewindV3TM.St.go, xs ++ some V3Sym.start :: M, a, R⟩ :
        Cfg RewindV3TM.St (Option V3Sym))).state ≠ RewindV3TM.rewindV3TM.reject
    rw [h]
    refine ⟨?_, ?_⟩ <;> intro hh <;> cases hh
  hacc := by
    change (RewindV3TM.rewindV3TM.run (xs.length + 1 + 1) (rewCfg xs a M R)).state
      = RewindV3TM.rewindV3TM.accept
    change (RewindV3TM.rewindV3TM.run (xs.length + 2)
      (⟨RewindV3TM.St.go, xs ++ some V3Sym.start :: M, a, R⟩ :
        Cfg RewindV3TM.St (Option V3Sym))).state = RewindV3TM.rewindV3TM.accept
    rw [show xs.length + 1 + 1 = xs.length + 2 from by omega,
      RewindV3TM.rewindV3_run xs a M R hxs ha han]
    rfl

def leg_rew5_std (v s' : ℕ) (xs : List (Option V3Sym)) (a : Option V3Sym)
    (M R : List (Option V3Sym))
    (hxs : ∀ x ∈ xs, x ≠ some V3Sym.start ∧ x ≠ none)
    (ha : a ≠ some V3Sym.start) (han : a ≠ none) :
    Leg (stepV2 v s') Ph.rew5 (rewCfg xs a M R) where
  m := xs.length + 1
  hne := by
    intro i hi
    have h := RewindV3TM.rewindV3_not_halted_before xs a M R hxs ha han i (by omega)
    change (RewindV3TM.rewindV3TM.run i (⟨RewindV3TM.St.go, xs ++ some V3Sym.start :: M, a, R⟩ :
        Cfg RewindV3TM.St (Option V3Sym))).state ≠ RewindV3TM.rewindV3TM.accept ∧
      (RewindV3TM.rewindV3TM.run i (⟨RewindV3TM.St.go, xs ++ some V3Sym.start :: M, a, R⟩ :
        Cfg RewindV3TM.St (Option V3Sym))).state ≠ RewindV3TM.rewindV3TM.reject
    rw [h]
    refine ⟨?_, ?_⟩ <;> intro hh <;> cases hh
  hacc := by
    change (RewindV3TM.rewindV3TM.run (xs.length + 1 + 1) (rewCfg xs a M R)).state
      = RewindV3TM.rewindV3TM.accept
    change (RewindV3TM.rewindV3TM.run (xs.length + 2)
      (⟨RewindV3TM.St.go, xs ++ some V3Sym.start :: M, a, R⟩ :
        Cfg RewindV3TM.St (Option V3Sym))).state = RewindV3TM.rewindV3TM.accept
    rw [show xs.length + 1 + 1 = xs.length + 2 from by omega,
      RewindV3TM.rewindV3_run xs a M R hxs ha han]
    rfl


/-! ## 2. `rew2` 段：入口 = 读头机终局的 `[start]` 左带 -/

theorem cfg_ext {Q Γ : Type} {a b : Cfg Q Γ}
    (h1 : a.state = b.state) (h2 : a.left = b.left) (h3 : a.head = b.head)
    (h4 : a.right = b.right) : a = b := by
  obtain ⟨s, l, a, r⟩ := a
  obtain ⟨s2, l2, a2, r2⟩ := b
  simp only at h1 h2 h3 h4
  subst h1; subst h2; subst h3; subst h4; rfl

theorem c2_eq (v s' : ℕ) :
    c2 v s' (R0 v s') = ReadHeadV3TM.initCfg 1 [] v [] s' [] :=
  cfg_ext rfl
    ((StepFinal.c2_left v s').trans (StepFinal.init_left v s').symm)
    ((StepFinal.c2_head v s').trans (StepFinal.init_head v s').symm)
    ((StepFinal.c2_right v s').trans (StepFinal.init_right v s').symm)

theorem run8_c2 (v s' : ℕ) (hv : v < 2) :
    (ReadHeadV3TM.readHeadV3TM 1).run 8 (c2 v s' (R0 v s'))
      = ⟨ReadHeadV3TM.acceptS 1, (ReadHeadV3TM.junk 1 []).map some,
          some V3Sym.hd, ReadHeadV3TM.seen 1 v [] s' []⟩ := by
  rw [c2_eq v s']
  have hlen : (ReadHeadV3TM.preList 1 [] v []).length = 4 := by
    simp [ReadHeadV3TM.preList, TapeV3.cells, TapeV3.bits]
  have h := StepBridges.readHeadV3_run_cfg 1 v [] [] s' [] hv (by simp)
  rw [show (ReadHeadV3TM.preList 1 [] v []).length + ([] : List ℕ).length * (1 + 1)
        + 1 + 3 = 8 from by rw [hlen]; rfl] at h
  exact h

theorem c3_eq (v s' : ℕ) (hv : v < 2) :
    c3 v s' (R0 v s') 7
      = rewCfg [] (some V3Sym.hd) [] (ReadHeadV3TM.seen 1 v [] s' []) := by
  change (⟨RewindV3TM.St.go,
      ((ReadHeadV3TM.readHeadV3TM 1).run 8 (c2 v s' (R0 v s'))).left,
      ((ReadHeadV3TM.readHeadV3TM 1).run 8 (c2 v s' (R0 v s'))).head,
      ((ReadHeadV3TM.readHeadV3TM 1).run 8 (c2 v s' (R0 v s'))).right⟩ :
      Cfg RewindV3TM.St (Option V3Sym))
    = rewCfg [] (some V3Sym.hd) [] (ReadHeadV3TM.seen 1 v [] s' [])
  rw [run8_c2 v s' hv]
  simp [rewCfg, ReadHeadV3TM.junk, TapeV3.cells]

def leg_rew2 (v s' : ℕ) (hv : v < 2) :
    Leg (stepV2 v s') Ph.rew2 (c3 v s' (R0 v s') 7) where
  m := 1
  hne := by
    intro i hi
    rw [c3_eq v s' hv]
    change (RewindV3TM.rewindV3TM.run i
        (⟨RewindV3TM.St.go, [] ++ some V3Sym.start :: [], some V3Sym.hd,
          ReadHeadV3TM.seen 1 v [] s' []⟩ : Cfg RewindV3TM.St (Option V3Sym))).state ≠ RewindV3TM.rewindV3TM.accept ∧
      (RewindV3TM.rewindV3TM.run i (⟨RewindV3TM.St.go, [] ++ some V3Sym.start :: [], some V3Sym.hd,
          ReadHeadV3TM.seen 1 v [] s' []⟩ : Cfg RewindV3TM.St (Option V3Sym))).state ≠ RewindV3TM.rewindV3TM.reject
    have h := RewindV3TM.rewindV3_not_halted_before [] (some V3Sym.hd) []
      (ReadHeadV3TM.seen 1 v [] s' []) (by simp) (by simp) (by simp) i (by omega)
    rw [h]
    refine ⟨?_, ?_⟩ <;> intro hh <;> cases hh
  hacc := by
    rw [c3_eq v s' hv]
    change (RewindV3TM.rewindV3TM.run (([] : List (Option V3Sym)).length + 2)
        (⟨RewindV3TM.St.go, [] ++ some V3Sym.start :: [], some V3Sym.hd,
          ReadHeadV3TM.seen 1 v [] s' []⟩ : Cfg RewindV3TM.St (Option V3Sym))).state = RewindV3TM.rewindV3TM.accept
    rw [RewindV3TM.rewindV3_run [] (some V3Sym.hd) [] (ReadHeadV3TM.seen 1 v [] s' [])
        (by simp) (by simp) (by simp)]
    rfl


/-! ## 3. `readS` 段：回首页把读头带回 `start`，读状态机 11 步 -/

theorem c4_eq (v s' : ℕ) (hv : v < 2) :
    c4 v s' (R0 v s') 7 1 = ReadStateV3TM.initCfg 1 [] v [] s' [] := by
  have hrun : RewindV3TM.rewindV3TM.run 2
      (⟨RewindV3TM.St.go, [] ++ some V3Sym.start :: [], some V3Sym.hd,
        ReadHeadV3TM.seen 1 v [] s' []⟩ : Cfg RewindV3TM.St (Option V3Sym))
      = ⟨RewindV3TM.St.done, ([] : List (Option V3Sym)), some V3Sym.start,
          some V3Sym.hd :: ReadHeadV3TM.seen 1 v [] s' []⟩ :=
    RewindV3TM.rewindV3_run [] (some V3Sym.hd) [] (ReadHeadV3TM.seen 1 v [] s' [])
      (by simp) (by simp) (by simp)
  change (⟨ReadStateV3TM.scanS 1,
      (RewindV3TM.rewindV3TM.run 2 (c3 v s' (R0 v s') 7)).left,
      (RewindV3TM.rewindV3TM.run 2 (c3 v s' (R0 v s') 7)).head,
      (RewindV3TM.rewindV3TM.run 2 (c3 v s' (R0 v s') 7)).right⟩ :
      Cfg (ReadStateV3TM.Q 1) (Option V3Sym)) = ReadStateV3TM.initCfg 1 [] v [] s' []
  rw [c3_eq v s' hv]
  rw [show rewCfg [] (some V3Sym.hd) [] (ReadHeadV3TM.seen 1 v [] s' [])
      = (⟨RewindV3TM.St.go, [] ++ some V3Sym.start :: [], some V3Sym.hd,
          ReadHeadV3TM.seen 1 v [] s' []⟩ : Cfg RewindV3TM.St (Option V3Sym)) from rfl]
  rw [hrun]
  simp [ReadStateV3TM.initCfg, ReadStateV3TM.zc, ReadStateV3TM.headOpt, TapeV3.encodeV3,
    TapeV3.cells, TapeV3.cell_eq, TapeV3.bits, ReadHeadV3TM.seen]

def leg_readS (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    Leg (stepV2 v s') Ph.readS (c4 v s' (R0 v s') 7 1) where
  m := 10
  hne := by
    intro i hi
    rw [c4_eq v s' hv]
    have hlen : (ReadStateV3TM.preVal 1 [] v [] s').length = 7 := by
      simp [ReadStateV3TM.preVal, ReadStateV3TM.preList, TapeV3.cells, TapeV3.bits,
        TapeV3.cell_length]
    have h := ReadNotHalted.readStateV3_not_halted_before 1 [] v [] s' [] i
      (by rw [hlen, TapeV3.cell_length]; omega)
    change ((ReadStateV3TM.readStateV3TM 1).run i
        (ReadStateV3TM.initCfg 1 [] v [] s' [])).state
        ≠ (ReadStateV3TM.readStateV3TM 1).accept ∧
      ((ReadStateV3TM.readStateV3TM 1).run i
        (ReadStateV3TM.initCfg 1 [] v [] s' [])).state
        ≠ (ReadStateV3TM.readStateV3TM 1).reject
    exact ⟨fun hacc => h (Or.inl hacc), fun hrej => h (Or.inr hrej)⟩
  hacc := by
    rw [c4_eq v s' hv]
    have hlen : (ReadStateV3TM.preVal 1 [] v [] s').length = 7 := by
      simp [ReadStateV3TM.preVal, ReadStateV3TM.preList, TapeV3.cells, TapeV3.bits,
        TapeV3.cell_length]
    have h := StepBridges.readStateV3_run_cfg 1 [] v [] s' [] hs
    rw [show (ReadStateV3TM.preVal 1 [] v [] s').length + 1
        + (TapeV3.cell 1 s').length + 1 = 11 from by
      simp [hlen, TapeV3.cell_length]] at h
    change ((ReadStateV3TM.readStateV3TM 1).run (10 + 1)
        (ReadStateV3TM.initCfg 1 [] v [] s' [])).state
      = (ReadStateV3TM.readStateV3TM 1).accept
    exact congrArg Cfg.state h


/-! ## 4. `rew3` 段：读状态机终局左带（`sep`、值位、`hd`）→ 回首页 -/

theorem c5_eq (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    c5 v s' (R0 v s') 7 1 10
      = rewCfg (some V3Sym.sep :: ((TapeV3.bits 1 v).map (fun b => some (V3Sym.b b))
            ++ [some V3Sym.hd]))
          (some V3Sym.endCfg) []
          ((TapeV3.bits 1 s').map (fun b => some (V3Sym.b b)) ++
            (some V3Sym.sep :: (some V3Sym.endSt :: []))) := by
  have hrun := StepBridges.readStateV3_run_cfg 1 [] v [] s' [] hs
  rw [show (ReadStateV3TM.preVal 1 [] v [] s').length + 1
      + (TapeV3.cell 1 s').length + 1 = 11 from by
    simp [ReadStateV3TM.preVal, ReadStateV3TM.preList, TapeV3.cells, TapeV3.bits,
      TapeV3.cell_length]] at hrun
  change (⟨RewindV3TM.St.go,
      ((ReadStateV3TM.readStateV3TM 1).run 11 (c4 v s' (R0 v s') 7 1)).left,
      ((ReadStateV3TM.readStateV3TM 1).run 11 (c4 v s' (R0 v s') 7 1)).head,
      ((ReadStateV3TM.readStateV3TM 1).run 11 (c4 v s' (R0 v s') 7 1)).right⟩ :
      Cfg RewindV3TM.St (Option V3Sym))
    = rewCfg (some V3Sym.sep :: ((TapeV3.bits 1 v).map (fun b => some (V3Sym.b b))
            ++ [some V3Sym.hd]))
        (some V3Sym.endCfg) []
        ((TapeV3.bits 1 s').map (fun b => some (V3Sym.b b)) ++
          (some V3Sym.sep :: (some V3Sym.endSt :: [])))
  rw [c4_eq v s' hv]
  rw [hrun]
  simp [rewCfg, ReadStateV3TM.preList, TapeV3.cells, TapeV3.bits]

theorem xs3_ok (v : ℕ) :
    ∀ x ∈ (some V3Sym.sep :: ((TapeV3.bits 1 v).map (fun b => some (V3Sym.b b))
      ++ [some V3Sym.hd])), x ≠ some V3Sym.start ∧ x ≠ none := by
  intro x hx
  simp only [List.mem_cons, List.mem_append, List.mem_map] at hx
  rcases hx with rfl | ⟨b, -, rfl⟩ | rfl | hnil
  · exact ⟨(by intro hh; cases hh), (by simp)⟩
  · exact ⟨(by intro hh; cases hh), (by simp)⟩
  · exact ⟨(by intro hh; cases hh), (by simp)⟩
  · simp at hnil

theorem c6_eq (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    c6 v s' (R0 v s') 7 1 10 4 = WriteHeadV3TM.initCfg 1 [] v [] s' [] := by
  have hrun := RewindV3TM.rewindV3_run
    (some V3Sym.sep :: ((TapeV3.bits 1 v).map (fun b => some (V3Sym.b b))
      ++ [some V3Sym.hd]))
    (some V3Sym.endCfg) []
    ((TapeV3.bits 1 s').map (fun b => some (V3Sym.b b)) ++
      (some V3Sym.sep :: (some V3Sym.endSt :: [])))
    (xs3_ok v) (by intro hh; cases hh) (by simp)
  change (⟨WriteHeadV3TM.scanS 1,
      (RewindV3TM.rewindV3TM.run 5 (c5 v s' (R0 v s') 7 1 10)).left,
      (RewindV3TM.rewindV3TM.run 5 (c5 v s' (R0 v s') 7 1 10)).head,
      (RewindV3TM.rewindV3TM.run 5 (c5 v s' (R0 v s') 7 1 10)).right⟩ :
      Cfg (WriteHeadV3TM.Q 1) (Option V3Sym)) = WriteHeadV3TM.initCfg 1 [] v [] s' []
  rw [c5_eq v s' hv hs]
  rw [show rewCfg (some V3Sym.sep :: ((TapeV3.bits 1 v).map (fun b => some (V3Sym.b b))
        ++ [some V3Sym.hd])) (some V3Sym.endCfg) []
        ((TapeV3.bits 1 s').map (fun b => some (V3Sym.b b)) ++
          (some V3Sym.sep :: (some V3Sym.endSt :: [])))
      = (⟨RewindV3TM.St.go,
          (some V3Sym.sep :: ((TapeV3.bits 1 v).map (fun b => some (V3Sym.b b))
            ++ [some V3Sym.hd])) ++ some V3Sym.start :: [],
          some V3Sym.endCfg,
          (TapeV3.bits 1 s').map (fun b => some (V3Sym.b b)) ++
            (some V3Sym.sep :: (some V3Sym.endSt :: []))⟩ :
          Cfg RewindV3TM.St (Option V3Sym)) from rfl]
  rw [show (5 : ℕ) = (some V3Sym.sep :: ((TapeV3.bits 1 v).map (fun b => some (V3Sym.b b))
      ++ [some V3Sym.hd])).length + 2 from by simp [TapeV3.bits_length]]
  rw [hrun]
  simp [WriteHeadV3TM.initCfg, WriteHeadV3TM.zc, WriteHeadV3TM.headOpt, TapeV3.encodeV3,
    TapeV3.cells, TapeV3.cell_eq, TapeV3.bits]

def leg_rew3 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    Leg (stepV2 v s') Ph.rew3 (c5 v s' (R0 v s') 7 1 10) where
  m := 4
  hne := by
    intro i hi
    rw [c5_eq v s' hv hs]
    change (RewindV3TM.rewindV3TM.run i (⟨RewindV3TM.St.go, (some V3Sym.sep :: ((TapeV3.bits 1 v).map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd])) ++ some V3Sym.start :: [],
          some V3Sym.endCfg, (TapeV3.bits 1 s').map (fun b => some (V3Sym.b b)) ++ (some V3Sym.sep :: (some V3Sym.endSt :: []))⟩ : Cfg RewindV3TM.St (Option V3Sym))).state ≠ RewindV3TM.rewindV3TM.accept ∧
      (RewindV3TM.rewindV3TM.run i (⟨RewindV3TM.St.go, (some V3Sym.sep :: ((TapeV3.bits 1 v).map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd])) ++ some V3Sym.start :: [],
          some V3Sym.endCfg, (TapeV3.bits 1 s').map (fun b => some (V3Sym.b b)) ++ (some V3Sym.sep :: (some V3Sym.endSt :: []))⟩ : Cfg RewindV3TM.St (Option V3Sym))).state ≠ RewindV3TM.rewindV3TM.reject
    have h := RewindV3TM.rewindV3_not_halted_before (some V3Sym.sep :: ((TapeV3.bits 1 v).map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd]))
      (some V3Sym.endCfg) [] ((TapeV3.bits 1 s').map (fun b => some (V3Sym.b b)) ++ (some V3Sym.sep :: (some V3Sym.endSt :: []))) (xs3_ok v) (by intro hh; cases hh) (by simp) i (by simp [TapeV3.bits_length]; omega)
    rw [h]
    refine ⟨?_, ?_⟩ <;> intro hh <;> cases hh
  hacc := by
    rw [c5_eq v s' hv hs]
    change (RewindV3TM.rewindV3TM.run ((some V3Sym.sep :: ((TapeV3.bits 1 v).map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd])).length + 2) (⟨RewindV3TM.St.go, (some V3Sym.sep :: ((TapeV3.bits 1 v).map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd])) ++ some V3Sym.start :: [],
          some V3Sym.endCfg, (TapeV3.bits 1 s').map (fun b => some (V3Sym.b b)) ++ (some V3Sym.sep :: (some V3Sym.endSt :: []))⟩ : Cfg RewindV3TM.St (Option V3Sym))).state
      = RewindV3TM.rewindV3TM.accept
    rw [RewindV3TM.rewindV3_run (some V3Sym.sep :: ((TapeV3.bits 1 v).map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd])) (some V3Sym.endCfg) [] ((TapeV3.bits 1 s').map (fun b => some (V3Sym.b b)) ++ (some V3Sym.sep :: (some V3Sym.endSt :: [])))
        (xs3_ok v) (by intro hh; cases hh) (by simp)]
    rfl


/-! ## 5. `writeH` 段：回首页后从 `start` 重扫，写头值 3 步 -/



def leg_writeH (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    Leg (stepV2 v s') Ph.writeH (c6 v s' (R0 v s') 7 1 10 4) where
  m := 2
  hne := by
    intro i hi
    rw [c6_eq v s' hv hs]
    have hpre : (WriteHeadV3TM.prehd 1 []).length = 1 := by
      simp [WriteHeadV3TM.prehd, TapeV3.cells]
    have h := StepBridges.writeHeadV3_not_halted_before 1 v (by norm_num) [] v [] s' [] i
      (by rw [hpre]; omega)
    change ((WriteHeadV3TM.writeHeadTM 1 v).run i
        (WriteHeadV3TM.initCfg 1 [] v [] s' [])).state
        ≠ (WriteHeadV3TM.writeHeadTM 1 v).accept ∧
      ((WriteHeadV3TM.writeHeadTM 1 v).run i
        (WriteHeadV3TM.initCfg 1 [] v [] s' [])).state
        ≠ (WriteHeadV3TM.writeHeadTM 1 v).reject
    exact ⟨fun hacc => h (Or.inl hacc), fun hrej => h (Or.inr hrej)⟩
  hacc := by
    rw [c6_eq v s' hv hs]
    have hpre : (WriteHeadV3TM.prehd 1 []).length = 1 := by
      simp [WriteHeadV3TM.prehd, TapeV3.cells]
    have h := StepBridges.writeHeadV3_run_cfg 1 v (by norm_num) [] v [] s' []
    change ((WriteHeadV3TM.writeHeadTM 1 v).run (2 + 1)
        (WriteHeadV3TM.initCfg 1 [] v [] s' [])).state
      = (WriteHeadV3TM.writeHeadTM 1 v).accept
    simpa [hpre, TapeV3.bits_length, WriteHeadV3TM.writeHeadTM, WriteHeadV3TM.runW]
      using congrArg Cfg.state h


/-! ## 6. `rew4` 段：写头机终局左带（值位、`hd`、`start`）→ 回首页 -/

theorem xs4_ok (v : ℕ) :
    ∀ x ∈ ((TapeV3.bits 1 v).reverse.map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd]),
      x ≠ some V3Sym.start ∧ x ≠ none := by
  intro x hx
  simp only [List.mem_append, List.mem_map] at hx
  rcases hx with ⟨b, -, rfl⟩ | hmem
  · exact ⟨(by intro hh; cases hh), (by simp)⟩
  · simp only [List.mem_singleton] at hmem
    subst hmem
    exact ⟨(by intro hh; cases hh), (by simp)⟩

theorem c7_eq (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    c7 v s' (R0 v s') 7 1 10 4 2
      = rewCfg ((TapeV3.bits 1 v).reverse.map (fun b => some (V3Sym.b b))
          ++ [some V3Sym.hd]) (some V3Sym.sep) [] (WriteHeadV3TM.restAfter 1 [] s' []) := by
  have h3' : (WriteHeadV3TM.writeHeadTM 1 v).run 3 (WriteHeadV3TM.initCfg 1 [] v [] s' [])
      = ⟨WriteHeadV3TM.acceptS 1, StepBridges.whLeft 1 v [], some V3Sym.sep,
          WriteHeadV3TM.restAfter 1 [] s' []⟩ := by
    simpa [WriteHeadV3TM.runW, WriteHeadV3TM.prehd, TapeV3.cells, TapeV3.bits_length]
      using StepBridges.writeHeadV3_run_cfg 1 v (by norm_num) [] v [] s' []
  change (⟨RewindV3TM.St.go,
      ((WriteHeadV3TM.writeHeadTM 1 v).run 3 (c6 v s' (R0 v s') 7 1 10 4)).left,
      ((WriteHeadV3TM.writeHeadTM 1 v).run 3 (c6 v s' (R0 v s') 7 1 10 4)).head,
      ((WriteHeadV3TM.writeHeadTM 1 v).run 3 (c6 v s' (R0 v s') 7 1 10 4)).right⟩ :
      Cfg RewindV3TM.St (Option V3Sym))
    = rewCfg ((TapeV3.bits 1 v).reverse.map (fun b => some (V3Sym.b b))
        ++ [some V3Sym.hd]) (some V3Sym.sep) [] (WriteHeadV3TM.restAfter 1 [] s' [])
  rw [c6_eq v s' hv hs]
  rw [h3']
  simp [rewCfg, StepBridges.whLeft, WriteHeadV3TM.prehd, WriteHeadV3TM.bitSym,
    TapeV3.cells, TapeV3.bits]


def leg_rew4 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    Leg (stepV2 v s') Ph.rew4 (c7 v s' (R0 v s') 7 1 10 4 2) where
  m := 3
  hne := by
    intro i hi
    rw [c7_eq v s' hv hs]
    change (RewindV3TM.rewindV3TM.run i (⟨RewindV3TM.St.go, ((TapeV3.bits 1 v).reverse.map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd]) ++ some V3Sym.start :: [],
          some V3Sym.sep, WriteHeadV3TM.restAfter 1 [] s' []⟩ : Cfg RewindV3TM.St (Option V3Sym))).state ≠ RewindV3TM.rewindV3TM.accept ∧
      (RewindV3TM.rewindV3TM.run i (⟨RewindV3TM.St.go, ((TapeV3.bits 1 v).reverse.map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd]) ++ some V3Sym.start :: [],
          some V3Sym.sep, WriteHeadV3TM.restAfter 1 [] s' []⟩ : Cfg RewindV3TM.St (Option V3Sym))).state ≠ RewindV3TM.rewindV3TM.reject
    have h := RewindV3TM.rewindV3_not_halted_before ((TapeV3.bits 1 v).reverse.map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd]) (some V3Sym.sep) []
      (WriteHeadV3TM.restAfter 1 [] s' []) (xs4_ok v) (by intro hh; cases hh) (by simp)
      i (by simp [TapeV3.bits_length]; omega)
    rw [h]
    refine ⟨?_, ?_⟩ <;> intro hh <;> cases hh
  hacc := by
    rw [c7_eq v s' hv hs]
    change (RewindV3TM.rewindV3TM.run (((TapeV3.bits 1 v).reverse.map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd]).length + 2) (⟨RewindV3TM.St.go, ((TapeV3.bits 1 v).reverse.map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd]) ++ some V3Sym.start :: [],
          some V3Sym.sep, WriteHeadV3TM.restAfter 1 [] s' []⟩ : Cfg RewindV3TM.St (Option V3Sym))).state
      = RewindV3TM.rewindV3TM.accept
    rw [RewindV3TM.rewindV3_run ((TapeV3.bits 1 v).reverse.map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd]) (some V3Sym.sep) []
        (WriteHeadV3TM.restAfter 1 [] s' []) (xs4_ok v) (by intro hh; cases hh) (by simp)]
    rfl


/-! ## 7. `writeS` 段：回首页后从 `start` 重扫，写状态 7 步 -/

theorem c8_eq (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    c8 v s' (R0 v s') 7 1 10 4 2 3
      = WriteStateV3TM.initCfg 1 (ReadStateV3TM.preList 1 [] v [])
          (TapeV3.bits 1 s') [some V3Sym.endSt] := by
  have hrun := RewindV3TM.rewindV3_run
    ((TapeV3.bits 1 v).reverse.map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd])
    (some V3Sym.sep) [] (WriteHeadV3TM.restAfter 1 [] s' [])
    (xs4_ok v) (by intro hh; cases hh) (by simp)
  change (⟨WriteStateV3TM.scanS 1,
      (RewindV3TM.rewindV3TM.run 4 (c7 v s' (R0 v s') 7 1 10 4 2)).left,
      (RewindV3TM.rewindV3TM.run 4 (c7 v s' (R0 v s') 7 1 10 4 2)).head,
      (RewindV3TM.rewindV3TM.run 4 (c7 v s' (R0 v s') 7 1 10 4 2)).right⟩ :
      Cfg (WriteStateV3TM.Q 1) (Option V3Sym))
    = WriteStateV3TM.initCfg 1 (ReadStateV3TM.preList 1 [] v [])
        (TapeV3.bits 1 s') [some V3Sym.endSt]
  rw [c7_eq v s' hv hs]
  rw [show (4 : ℕ) = ((TapeV3.bits 1 v).reverse.map (fun b => some (V3Sym.b b))
      ++ [some V3Sym.hd]).length + 2 from by simp [TapeV3.bits_length]]
  rw [show rewCfg ((TapeV3.bits 1 v).reverse.map (fun b => some (V3Sym.b b))
        ++ [some V3Sym.hd]) (some V3Sym.sep) [] (WriteHeadV3TM.restAfter 1 [] s' [])
      = (⟨RewindV3TM.St.go,
          ((TapeV3.bits 1 v).reverse.map (fun b => some (V3Sym.b b))
            ++ [some V3Sym.hd]) ++ some V3Sym.start :: [],
          some V3Sym.sep, WriteHeadV3TM.restAfter 1 [] s' []⟩ :
          Cfg RewindV3TM.St (Option V3Sym)) from rfl]
  rw [hrun]
  simp [WriteStateV3TM.initCfg, WriteStateV3TM.zc, WriteStateV3TM.headOpt,
    ReadStateV3TM.preList, WriteHeadV3TM.restAfter, WriteHeadV3TM.postRest,
    TapeV3.cells, TapeV3.cell_eq, TapeV3.bits]


theorem cells_wpass (k : ℕ) (vs : List ℕ) :
    ∀ x ∈ TapeV3.cells k vs, WriteStateV3TM.ScanPass x := by
  intro x hx
  simp only [TapeV3.cells, TapeV3.cell_eq, List.mem_flatMap, List.mem_map,
    List.mem_append, List.mem_singleton] at hx
  obtain ⟨v, -, hx⟩ := hx
  rcases hx with ⟨b, -, rfl⟩ | rfl
  · exact Or.inr (Or.inl ⟨b, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl rfl))

theorem preList_wpass (k : ℕ) (L : List ℕ) (h : ℕ) (R : List ℕ) :
    ∀ x ∈ ReadStateV3TM.preList k L h R, WriteStateV3TM.ScanPass x := by
  intro x hx
  simp only [ReadStateV3TM.preList, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hx | rfl | hx | rfl | hx
  · exact Or.inl rfl
  · exact cells_wpass k L.reverse x hx
  · exact Or.inr (Or.inr (Or.inr rfl))
  · simp only [List.mem_map] at hx
    obtain ⟨b, -, rfl⟩ := hx
    exact Or.inr (Or.inl ⟨b, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact cells_wpass k R x hx

def leg_writeS (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    Leg (stepV2 v s') Ph.writeS (c8 v s' (R0 v s') 7 1 10 4 2 3) where
  m := 6
  hne := by
    intro i hi
    rw [c8_eq v s' hv hs]
    have hpre4 : (ReadStateV3TM.preList 1 [] v []).length = 4 := by
      simp [ReadStateV3TM.preList, TapeV3.cells, TapeV3.bits]
    have h := StepBridges.writeStateV3_not_halted_before 1 s' (ReadStateV3TM.preList 1 [] v [])
      (TapeV3.bits 1 s') [some V3Sym.endSt] (preList_wpass 1 [] v [])
      (by simp [TapeV3.bits_length]) i (by rw [hpre4]; omega)
    change ((WriteStateV3TM.writeStateV3TM 1 s').run i
        (WriteStateV3TM.initCfg 1 (ReadStateV3TM.preList 1 [] v []) (TapeV3.bits 1 s') [some V3Sym.endSt])).state
        ≠ (WriteStateV3TM.writeStateV3TM 1 s').accept ∧
      ((WriteStateV3TM.writeStateV3TM 1 s').run i
        (WriteStateV3TM.initCfg 1 (ReadStateV3TM.preList 1 [] v []) (TapeV3.bits 1 s') [some V3Sym.endSt])).state
        ≠ (WriteStateV3TM.writeStateV3TM 1 s').reject
    exact ⟨fun hacc => h (Or.inl hacc), fun hrej => h (Or.inr hrej)⟩
  hacc := by
    rw [c8_eq v s' hv hs]
    have hpre4 : (ReadStateV3TM.preList 1 [] v []).length = 4 := by
      simp [ReadStateV3TM.preList, TapeV3.cells, TapeV3.bits]
    have h := StepBridges.writeStateV3_run_cfg 1 s' (ReadStateV3TM.preList 1 [] v [])
      (TapeV3.bits 1 s') [some V3Sym.endSt] (preList_wpass 1 [] v [])
      (by simp [TapeV3.bits_length])
    rw [show (ReadStateV3TM.preList 1 [] v []).length + 1 + 2 = 7 from by rw [hpre4]] at h
    change ((WriteStateV3TM.writeStateV3TM 1 s').run (6 + 1)
        (WriteStateV3TM.initCfg 1 (ReadStateV3TM.preList 1 [] v []) (TapeV3.bits 1 s')
          [some V3Sym.endSt])).state
      = (WriteStateV3TM.writeStateV3TM 1 s').accept
    exact congrArg Cfg.state h


/-! ## 8. `rew5` 段：写状态机终局左带 → 回首页 -/

theorem c9_eq (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    c9 v s' (R0 v s') 7 1 10 4 2 3 6
      = rewCfg ((TapeV3.bits 1 s').reverse.map (fun b => some (V3Sym.b b)) ++ (some V3Sym.endCfg :: some V3Sym.sep :: ((TapeV3.bits 1 v).map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd])))
          (some V3Sym.sep) [] [some V3Sym.endSt] := by
  have hrun := StepBridges.writeStateV3_run_cfg 1 s' (ReadStateV3TM.preList 1 [] v [])
    (TapeV3.bits 1 s') [some V3Sym.endSt] (preList_wpass 1 [] v [])
    (by simp [TapeV3.bits_length])
  have hpre4 : (ReadStateV3TM.preList 1 [] v []).length = 4 := by
    simp [ReadStateV3TM.preList, TapeV3.cells, TapeV3.bits]
  rw [show (ReadStateV3TM.preList 1 [] v []).length + 1 + 2 = 7 from by rw [hpre4]] at hrun
  change (⟨RewindV3TM.St.go,
      ((WriteStateV3TM.writeStateV3TM 1 s').run 7
        (c8 v s' (R0 v s') 7 1 10 4 2 3)).left,
      ((WriteStateV3TM.writeStateV3TM 1 s').run 7
        (c8 v s' (R0 v s') 7 1 10 4 2 3)).head,
      ((WriteStateV3TM.writeStateV3TM 1 s').run 7
        (c8 v s' (R0 v s') 7 1 10 4 2 3)).right⟩ :
      Cfg RewindV3TM.St (Option V3Sym))
    = rewCfg ((TapeV3.bits 1 s').reverse.map (fun b => some (V3Sym.b b)) ++ (some V3Sym.endCfg :: some V3Sym.sep :: ((TapeV3.bits 1 v).map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd])))
        (some V3Sym.sep) [] [some V3Sym.endSt]
  rw [c8_eq v s' hv hs]
  rw [hrun]
  simp [rewCfg, StepBridges.wsLeft, ReadStateV3TM.preList, TapeV3.cells, TapeV3.bits]

theorem xs5_ok (v s' : ℕ) :
    ∀ x ∈ ((TapeV3.bits 1 s').reverse.map (fun b => some (V3Sym.b b)) ++ (some V3Sym.endCfg :: some V3Sym.sep :: ((TapeV3.bits 1 v).map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd]))),
      x ≠ some V3Sym.start ∧ x ≠ none := by
  intro x hx
  simp only [List.mem_append, List.mem_cons, List.mem_map] at hx
  rcases hx with ⟨b, -, rfl⟩ | rfl | rfl | ⟨b, -, rfl⟩ | hmem
  · exact ⟨(by intro hh; cases hh), (by simp)⟩
  · exact ⟨(by intro hh; cases hh), (by simp)⟩
  · exact ⟨(by intro hh; cases hh), (by simp)⟩
  · exact ⟨(by intro hh; cases hh), (by simp)⟩
  · simp at hmem
    subst hmem
    exact ⟨(by intro hh; cases hh), (by simp)⟩

def leg_rew5 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    Leg (stepV2 v s') Ph.rew5 (c9 v s' (R0 v s') 7 1 10 4 2 3 6) where
  m := 6
  hne := by
    intro i hi
    rw [c9_eq v s' hv hs]
    change (RewindV3TM.rewindV3TM.run i
        (⟨RewindV3TM.St.go, ((TapeV3.bits 1 s').reverse.map (fun b => some (V3Sym.b b)) ++ (some V3Sym.endCfg :: some V3Sym.sep :: ((TapeV3.bits 1 v).map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd]))) ++ some V3Sym.start :: [],
          some V3Sym.sep, [some V3Sym.endSt]⟩ : Cfg RewindV3TM.St (Option V3Sym))).state
        ≠ RewindV3TM.rewindV3TM.accept ∧
      (RewindV3TM.rewindV3TM.run i
        (⟨RewindV3TM.St.go, ((TapeV3.bits 1 s').reverse.map (fun b => some (V3Sym.b b)) ++ (some V3Sym.endCfg :: some V3Sym.sep :: ((TapeV3.bits 1 v).map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd]))) ++ some V3Sym.start :: [],
          some V3Sym.sep, [some V3Sym.endSt]⟩ : Cfg RewindV3TM.St (Option V3Sym))).state
        ≠ RewindV3TM.rewindV3TM.reject
    have h := RewindV3TM.rewindV3_not_halted_before ((TapeV3.bits 1 s').reverse.map (fun b => some (V3Sym.b b)) ++ (some V3Sym.endCfg :: some V3Sym.sep :: ((TapeV3.bits 1 v).map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd]))) (some V3Sym.sep) []
      [some V3Sym.endSt] (xs5_ok v s') (by intro hh; cases hh) (by simp) i (by simp [TapeV3.bits_length]; omega)
    rw [h]
    refine ⟨?_, ?_⟩ <;> intro hh <;> cases hh
  hacc := by
    rw [c9_eq v s' hv hs]
    change (RewindV3TM.rewindV3TM.run (((TapeV3.bits 1 s').reverse.map (fun b => some (V3Sym.b b)) ++ (some V3Sym.endCfg :: some V3Sym.sep :: ((TapeV3.bits 1 v).map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd]))).length + 2)
        (⟨RewindV3TM.St.go, ((TapeV3.bits 1 s').reverse.map (fun b => some (V3Sym.b b)) ++ (some V3Sym.endCfg :: some V3Sym.sep :: ((TapeV3.bits 1 v).map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd]))) ++ some V3Sym.start :: [],
          some V3Sym.sep, [some V3Sym.endSt]⟩ : Cfg RewindV3TM.St (Option V3Sym))).state
      = RewindV3TM.rewindV3TM.accept
    rw [RewindV3TM.rewindV3_run ((TapeV3.bits 1 s').reverse.map (fun b => some (V3Sym.b b)) ++ (some V3Sym.endCfg :: some V3Sym.sep :: ((TapeV3.bits 1 v).map (fun b => some (V3Sym.b b)) ++ [some V3Sym.hd]))) (some V3Sym.sep) [] [some V3Sym.endSt]
        (xs5_ok v s') (by intro hh; cases hh) (by simp)]
    rfl

/-! ## 9. 全链：`stepV2_run` 无 `Leg` 假设（48 步）

各段 `m`：`readH = 7`、`rew2 = 1`、`readS = 10`、`rew3 = 4`、`writeH = 2`、
`rew4 = 3`、`writeS = 6`、`rew5 = 6`（均为结构字面量），故总步数
`1 + 8 + 2 + 11 + 5 + 3 + 4 + 7 + 7 = 48`。 -/

theorem m_readH (v s' : ℕ) (hv : v < 2) : (StepFinal.leg_readH v s' hv).m = 7 := rfl
theorem m_rew2 (v s' : ℕ) (hv : v < 2) : (leg_rew2 v s' hv).m = 1 := rfl
theorem m_readS (v s' : ℕ) (hv : v < 2) (hs : s' < 2) : (leg_readS v s' hv hs).m = 10 := rfl
theorem m_rew3 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) : (leg_rew3 v s' hv hs).m = 4 := rfl
theorem m_writeH (v s' : ℕ) (hv : v < 2) (hs : s' < 2) : (leg_writeH v s' hv hs).m = 2 := rfl
theorem m_rew4 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) : (leg_rew4 v s' hv hs).m = 3 := rfl
theorem m_writeS (v s' : ℕ) (hv : v < 2) (hs : s' < 2) : (leg_writeS v s' hv hs).m = 6 := rfl
theorem m_rew5 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) : (leg_rew5 v s' hv hs).m = 6 := rfl

theorem stepV2_run2 (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    (phaseTM (stepV2 v s')).run 48
        ⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start, R0 v s'⟩
      = ⟨runSt Ph.rew5 RewindV3TM.rewindV3TM.start,
          (RewindV3TM.rewindV3TM.run (6 + 1) (c9 v s' (R0 v s') 7 1 10 4 2 3 6)).left,
          (RewindV3TM.rewindV3TM.run (6 + 1) (c9 v s' (R0 v s') 7 1 10 4 2 3 6)).head,
          (RewindV3TM.rewindV3TM.run (6 + 1) (c9 v s' (R0 v s') 7 1 10 4 2 3 6)).right⟩ := by
  simpa only [m_readH, m_rew2, m_readS, m_rew3, m_writeH, m_rew4, m_writeS, m_rew5,
    Nat.reduceAdd] using StepTMV2.stepV2_run (v := v) (s' := s') (R := R0 v s')
    (StepFinal.leg_readH v s' hv) (leg_rew2 v s' hv) (leg_readS v s' hv hs)
    (leg_rew3 v s' hv hs) (leg_writeH v s' hv hs) (leg_rew4 v s' hv hs)
    (leg_writeS v s' hv hs) (leg_rew5 v s' hv hs)

/-! ## 10. 公理表 -/

#print axioms cfg_ext
#print axioms leg_rew2
#print axioms leg_readS
#print axioms leg_rew3
#print axioms leg_writeH
#print axioms leg_rew4
#print axioms leg_writeS
#print axioms leg_rew5
#print axioms stepV2_run2

end StepFinal2
end PvsNP
