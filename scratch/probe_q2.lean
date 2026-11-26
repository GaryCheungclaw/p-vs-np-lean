import PvsNP.StepLeftSeam
import PvsNP.StepOneStep
namespace PvsNP
namespace StepLeftEnd
open PvsNP Lookup Lookup.CfgCodec StepBFinal StepLeftWrite StepB
set_option synthInstance.maxSize 2000
example : TM ((QnavL ⊕ (Fin 5 ⊕ Fin 10)) ⊕ Qrest) ΓL :=
  (navL.seq StepLeftWrite.copyRunL).seq
    (toMark3.seq (rearm.seq (slotWriteS.seq (slotNavX.seq toSlot0))))
end StepLeftEnd
end PvsNP
