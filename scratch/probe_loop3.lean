import PvsNP.StepLeftEnd
import PvsNP.StepOneStep

open PvsNP Lookup Lookup.CfgCodec StepBFinal StepLeftWrite StepB StepLeftEnd

#check (inferInstanceAs (DecidableEq (Fin 4)))
#check (inferInstance : DecidableEq (Fin 4 ⊕ (Fin 3 ⊕ Fin 4)))
#check (inferInstance : DecidableEq QnavL)
#check (inferInstance : DecidableEq Qrest)
#check @Sum.inl
#check (Sum.inl (0 : Fin 4) : QnavL)
#check (Sum.inl (Sum.inl (0 : Fin 4)) : QnavL ⊕ (Fin 5 ⊕ Fin 10))
