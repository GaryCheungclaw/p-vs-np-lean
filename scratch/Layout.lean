import PvsNP.StepA
open PvsNP Lookup Lookup.CfgCodec

namespace Scratch

def ch : ΓL → Char
  | 0 => 'z' | 1 => 'o' | 2 => 'S' | 3 => 'X' | 4 => 'W' | 5 => 'Y' | _ => 'T'

def str (l : List ΓL) : String := String.mk (l.map ch)

def showCfg {Q : Type} (c : Cfg Q ΓL) : String :=
  (str c.left.reverse) ++ " ⟨" ++ String.mk [ch c.head] ++ "⟩ " ++ str c.right

end Scratch

open Scratch
#eval showCfg (PvsNP.StepA.stepAIn 4 1 1 2 1 [(1, false)] [] [])
#eval showCfg (PvsNP.StepA.stepAOut 4 1 1 2 1 [(1, false)] [] [])
