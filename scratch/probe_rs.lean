import PvsNP.ChainJoin
namespace PvsNP
namespace ProbeRs
open PvsNP Lookup ChainJoin
set_option autoImplicit false
set_option synthInstance.maxSize 2000
def roundSteps (W q m k a v : ℕ) (A : List (ℕ × Bool)) : ℕ :=
  StepB.oneStepSteps W q m k a v A + 1 + phase12Steps W k A
#eval (roundSteps 5 1 2 0 3 2 [], roundSteps 5 1 2 1 3 2 [], roundSteps 5 1 2 2 3 2 [], roundSteps 5 1 2 3 3 2 [])
#eval (StepB.oneStepSteps 5 1 2 0 3 2 [], StepB.oneStepSteps 5 1 2 1 3 2 [], StepB.oneStepSteps 5 1 2 2 3 2 [])
#eval (phase12Steps 5 0 [], phase12Steps 5 1 [], phase12Steps 5 2 [])
example : DecidableEq (Qjoin) := inferInstance
end ProbeRs
end PvsNP
