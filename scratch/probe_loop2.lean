import PvsNP.StepLeftEnd
import PvsNP.StepOneStep

open PvsNP Lookup Lookup.CfgCodec StepBFinal StepLeftWrite StepB StepLeftEnd

set_option synthInstance.maxSize 2000

abbrev S := (QnavL ⊕ (Fin 5 ⊕ Fin 10)) ⊕ Qrest

#check (inferInstance : DecidableEq S)

def c0 : Cfg S ΓL := ⟨Sum.inl (Sum.inl (0 : Fin 4)), [s], o, []⟩

#eval (leftStep.run 1 c0).left.length
