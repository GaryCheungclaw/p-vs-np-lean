import PvsNP.StepBFree
import PvsNP.BranchMirror

namespace PvsNP
namespace StepBAssemble

open PvsNP Lookup

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 64

abbrev Q3 : Type := (Fin 4 ⊕ Fin 10) ⊕ Fin 3
abbrev Q3L : Type := (((Fin 4 ⊕ (Fin 5 ⊕ Fin 6)) ⊕ Fin 8) ⊕ Fin 10) ⊕ Fin 3

instance : DecidableEq Q3 := inferInstance
instance : DecidableEq Q3L := inferInstance

end StepBAssemble
end PvsNP
