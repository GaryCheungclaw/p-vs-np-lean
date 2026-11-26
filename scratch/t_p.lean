import PvsNP.StepBAssemble
open PvsNP PvsNP.StepBAssemble
def gch : ΓL → Char
  | 0 => 'z' | 1 => 'o' | 2 => 's' | 3 => 'x' | 4 => 'w' | 5 => 'y' | _ => 't'
def sh (c : Cfg QD ΓL) : String :=
  "L=" ++ String.ofList (c.left.reverse.map gch) ++ " <" ++ String.ofList [gch c.head] ++ "> R="
    ++ String.ofList (c.right.map gch) ++ " q=" ++ toString (repr c.state)
#eval sh ((dirStep true).run 35 (dirStepInR 1 0 3 0 [] []))
#eval sh ((dirStep false).run 61 (dirStepInL 1 0 1 [PvsNP.Lookup.z, PvsNP.Lookup.o] []))
