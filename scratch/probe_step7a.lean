import PvsNP.StepOneStep
import PvsNP.StepA

namespace PvsNP
open Lookup StepB

def symName (c : ΓL) : Char :=
  match (c : ℕ) with
  | 0 => 'z' | 1 => 'o' | 2 => 's' | 3 => 'x' | 4 => 'w' | 5 => 'y' | _ => 't'

def showsym (c : ΓL) : String := String.ofList [symName c]

def pred : List ΓL → String
  | [] => ""
  | c :: r => showsym c ++ pred r

/-- 带空格的物理串：`o o z w w | s ...`，头用 `⟨⟩` 圈 -/
def showCfg {Q : Type} [ToString Q] (c : Cfg Q ΓL) : String :=
  String.intercalate " " ((c.left.reverse.map showsym) ++ ["⟨" ++ showsym c.head ++ "⟩"] ++
    (c.right.map showsym)) ++ "  ‖ " ++ toString c.state

def showTape {Q : Type} (c : Cfg Q ΓL) : String :=
  pred c.left.reverse ++ showsym c.head ++ pred c.right

#eval showCfg (StepA.stepAIn 5 1 1 3 2 [(0, false)] [] [])
#eval showCfg (StepA.stepA.run (StepA.stepAsteps 5 1 1 3 2 [(0, false)])
  (StepA.stepAIn 5 1 1 3 2 [(0, false)] [] []))
#eval (StepA.stepA.run (StepA.stepAsteps 5 1 1 3 2 [(0, false)])
  (StepA.stepAIn 5 1 1 3 2 [(0, false)] [] [])).left.length
#eval (StepA.stepA.run (StepA.stepAsteps 5 1 1 3 2 [(0, false)])
  (StepA.stepAIn 5 1 1 3 2 [(0, false)] [] [])).right.length

-- 带两个数据格 + 非空左文
#eval showCfg (StepA.stepA.run (StepA.stepAsteps 5 1 1 3 2 [(0, false), (1, false)])
  (StepA.stepAIn 5 1 1 3 2 [(0, false), (1, false)] [y, y] []))

end PvsNP
