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

end SliceFamilyPsp
end PvsNP
