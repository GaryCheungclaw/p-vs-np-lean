import PvsNP.ChainJoin
namespace PvsNP
namespace ProbeFix
open PvsNP Lookup Lookup.CfgCodec StepB
set_option autoImplicit false
set_option synthInstance.maxSize 2000
theorem g_o_ne_z : (o : ΓL) ≠ z := by decide
theorem g_w_ne_z : (w : ΓL) ≠ z := by decide

theorem encCellW_tail_form (W q : ℕ) :
    (encCellW W q).tail = List.replicate q o ++ (z :: List.replicate (W - (q + 2)) w) := by
  have h : encCellW W q = o :: (List.replicate q o ++ (z :: List.replicate (W - (q + 2)) w)) := by
    simp [encCellW, List.replicate_succ, List.cons_append, List.append_assoc]
  rw [h, List.tail_cons]

theorem cntZ_cellW_tail (W q : ℕ) : ((encCellW W q).tail).count (z : ΓL) = 1 := by
  rw [encCellW_tail_form]
  simp [List.count_append, List.count_replicate, g_o_ne_z, g_w_ne_z]

-- oneStepSteps_succ
theorem stepAsteps_succ (W q k a v : ℕ) (A : List (ℕ × Bool)) (hW : 1 ≤ W) :
    StepA.stepAsteps W q (k + 1) a v A = StepA.stepAsteps W q k a v A + (2 * W + 8) := by
  simp only [StepA.stepAsteps]
  have h1 : (k + 1 + 1) * (2 * (W - 1) + 8)
      = (k + 1) * (2 * (W - 1) + 8) + (2 * (W - 1) + 8) := by ring
  rw [h1]
  omega

theorem oneStepSteps_succ (W q m k a v : ℕ) (A : List (ℕ × Bool)) (hW : 1 ≤ W) :
    StepB.oneStepSteps W q m (k + 1) a v A = StepB.oneStepSteps W q m k a v A + (2 * W + 9) := by
  simp only [StepB.oneStepSteps]
  rw [stepAsteps_succ W q k a v ((m,false)::A) hW]
  omega
end ProbeFix
end PvsNP
