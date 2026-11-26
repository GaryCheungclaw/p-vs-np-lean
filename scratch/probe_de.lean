import PvsNP.ChainJoin
namespace PvsNP
namespace ProbeDE
open PvsNP Lookup Lookup.CfgCodec ChainJoin
set_option autoImplicit false
set_option synthInstance.maxSize 2000
abbrev roundTM : TM Qjoin ΓL := joinTM
example : DecidableEq Qjoin := inferInstance
#eval (roundTM.run 2 (roundIn 5 1 2 1 3 2 [] [] [])).head
#eval (roundTM.run 2 (inject (StepB.oneStepIn 5 1 2 1 3 2 [] [] []))).head
end ProbeDE
end PvsNP
