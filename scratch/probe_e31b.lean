import PvsNP.CntFullUncond

open PvsNP
open PvsNP.HeadTM3
open PvsNP.PadCount
open PvsNP.PadCountMulU
open PvsNP.CntFullExplicit

namespace Probe31b

def isDang (M : TM ℕ ΓH) (c : Cfg ℕ ΓH) : Bool :=
  c.right.isEmpty && ((M.δ c.state c.head).2.2 == Dir.right) && !(decide (M.halted c))

def cntC (M : TM ℕ ΓH) : ℕ → Cfg ℕ ΓH → ℕ
  | 0, _ => 0
  | n + 1, c => cntC M n (M.step c) + (if isDang M c then 1 else 0)

def segCounts (a n c : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let X := HornerPoly.roundIn a n []
  let X1 := MulU.mulU.run (MulU.mulSteps a n) X
  let X2 := (RoundMove.roundMove c).run (RoundMove.roundMoveSteps (a * n) c) X1
  let X3 := AddU.addU.run (AddU.addSteps (a * n) c) X2
  let X4 := (TmplReemit.tmplReemit n).run (RoundMove.roundMoveSteps (a * n + c) n) X3
  ( cntC MulU.mulU (MulU.mulSteps a n) X
  , cntC (RoundMove.roundMove c) (RoundMove.roundMoveSteps (a * n) c) X1
  , cntC AddU.addU (AddU.addSteps (a * n) c) X2
  , cntC (TmplReemit.tmplReemit n) (RoundMove.roundMoveSteps (a * n + c) n) X3)

#eval (List.range 5).map (fun a => ((a, 3, 2), segCounts a 3 2, a * 3))
#eval (List.range 5).map (fun a => ((a, 4, 1), segCounts a 4 1, a * 4))
#eval (List.range 5).map (fun c => ((2, 3, c), segCounts 2 3 c, 6))

end Probe31b
