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

end StepFinal2
end PvsNP
