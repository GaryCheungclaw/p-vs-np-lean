import PvsNP.CntFullUncond

open PvsNP
open PvsNP.HeadTM3
open PvsNP.PadCount
open PvsNP.PadCountMulU
open PvsNP.CntFullExplicit

namespace Probe31

def rmc := RoundMove.roundMove 2

def entry : Cfg ℕ ΓH := HornerPoly.mulOut 1 3 []

def isDang (M : TM ℕ ΓH) (c : Cfg ℕ ΓH) : Bool :=
  c.right.isEmpty && ((M.δ c.state c.head).2.2 == Dir.right) && !(decide (M.halted c))

#eval (List.range (RoundMove.roundMoveSteps 3 2)).filter (fun i => isDang rmc (rmc.run i entry))

#eval (List.range (RoundMove.roundMoveSteps 3 2)).map
  (fun i => let c := rmc.run i entry; (i, c.state, c.head.val, c.right.length))

end Probe31
