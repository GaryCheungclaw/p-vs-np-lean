import PvsNP.StepOneStep
import PvsNP.ChainJoin
import PvsNP.StepChain12
import PvsNP.BranchMirror

/-! 探针：stepA/stepB/bridge3/restoreBack/dirStep 的接缝，逐字实测。 -/

open PvsNP
open PvsNP.Lookup

namespace Probe

def gch : ΓL → Char
  | 0 => 'z' | 1 => 'o' | 2 => 's' | 3 => 'x' | 4 => 'w' | 5 => 'y' | _ => 't'

def showTape (l : List ΓL) (h : ΓL) (r : List ΓL) : String :=
  "L=" ++ String.ofList (l.reverse.map gch) ++ " <" ++ String.ofList [gch h] ++ "> " ++
  "R=" ++ String.ofList (r.map gch)

end Probe

open Probe

-- ① sB3 的出口 vs tail3 的入口（应逐字相同）
#eval showTape
  (PvsNP.Carry.slotOut 0 2 (PvsNP.Carry.slotOut 0 2 (PvsNP.Carry.slotOut 0 2 (PvsNP.StepB.L1 1 []))))
  x
  (PvsNP.StepB.tail9 1 2 3 0 [])

-- ② tail3_run 的入口（同上，展开写）
#eval showTape ([] : List ΓL) x
  (List.replicate 1 w ++ List.replicate 3 o ++ z ::
    (List.replicate 3 w ++ s :: (PvsNP.Lookup.encU 0 ++ ([] : List ΓL))))

-- ③ tail3_run 的出口
#eval showTape
  (s :: (List.replicate (3 - (0 + 1)) w ++
    (x :: (List.replicate (0 + 1) o ++
      ((List.replicate 1 w ++ List.replicate 1 o).reverse ++ z :: ([] : List ΓL))))))
  o (List.replicate 0 o ++ z :: ([] : List ΓL))
