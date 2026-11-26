import PvsNP.StepOneStep
namespace PvsNP
namespace StepB
open PvsNP Lookup Lookup.CfgCodec
set_option synthInstance.maxSize 2000
example : True := by
  have h : TM Qrest ΓL := toMark3.seq (rearm.seq (slotWriteS.seq (slotNavX.seq toSlot0)))
  trivial
example : True := by
  have h : TM (Fin 5 ⊕ (Fin 4 ⊕ ((Fin 5 ⊕ (Fin 6 ⊕ Fin 10)) ⊕ (Fin 3 ⊕ Fin 4)))) ΓL :=
    toMark3.seq (rearm.seq (slotWriteS.seq (slotNavX.seq toSlot0)))
  trivial
end StepB
end PvsNP
