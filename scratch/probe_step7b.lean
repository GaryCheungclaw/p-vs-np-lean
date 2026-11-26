import PvsNP.StepOneStep

open PvsNP Lookup Lookup.CfgCodec StepB

namespace PvsNP
namespace StepB

set_option synthInstance.maxSize 2000

/-- 符号名（`0=z 1=o 2=s 3=x 4=w 5=y`）。 -/
def symName (c : ΓL) : Char :=
  match (c : ℕ) with
  | 0 => 'z' | 1 => 'o' | 2 => 's' | 3 => 'x' | 4 => 'w' | 5 => 'y' | _ => 't'

def showsym (c : ΓL) : String := String.ofList [symName c]

/-- 带空格的物理串，头用 `⟨⟩` 圈。 -/
def showCfg {Q : Type} [ToString Q] (c : Cfg Q ΓL) : String :=
  String.intercalate " " ((c.left.reverse.map showsym) ++ ["⟨" ++ showsym c.head ++ "⟩"] ++
    (c.right.map showsym)) ++ "  ‖ " ++ toString c.state

/-! ### §3 `slotWriteS`：`W=5, v=1, k=1`（`pad=4`） -/

#eval swsSteps 1 1 5
#eval showCfg (slotWriteS.run (swsSteps 1 1 5) ⟨Sum.inl eraseSlot.start, [o, o, s], x, [w, w, s, o, o, z]⟩)
#eval (slotWriteS.run (swsSteps 1 1 5) ⟨Sum.inl eraseSlot.start, [o, o, s], x, [w, w, s, o, o, z]⟩).left
-- 少一步：状态还在跑（`inr (inr 7)`，不是 8 也不是 9）
#eval showCfg (slotWriteS.run (swsSteps 1 1 5 - 1) ⟨Sum.inl eraseSlot.start, [o, o, s], x, [w, w, s, o, o, z]⟩)

/-! ### §4 `slotNavX`：`K=[s,w,w]`，5 步回 `x` -/

#eval showCfg (slotNavX.run (([s, w, w] : List ΓL).length + 2)
  ⟨(0 : Fin 3), [s, w, w] ++ x :: [o, o, s], z, []⟩)

/-! ### §5 整趟 `oneStep` -/

-- (a) W=5, q=1, m=2, k=1, a=3, v=2, A=[]：实测 226 步
#eval oneStepSteps 5 1 2 1 3 2 []
#eval showCfg (oneStep.run (oneStepSteps 5 1 2 1 3 2 []) (oneStepIn 5 1 2 1 3 2 [] [] []))
#eval showCfg (oneStepOut 5 1 2 1 3 2 [] [] [])
#eval decide (showCfg (oneStep.run (oneStepSteps 5 1 2 1 3 2 []) (oneStepIn 5 1 2 1 3 2 [] [] []))
  == showCfg (oneStepOut 5 1 2 1 3 2 [] [] []))
-- 少一步：还在跑（`inr^5 0`）
#eval showCfg (oneStep.run (oneStepSteps 5 1 2 1 3 2 [] - 1) (oneStepIn 5 1 2 1 3 2 [] [] []))

-- (b) W=6, q=3, m=1, k=1, a=4, v=2, A=[(1,false)]，L=[w,z]，R6=[y]：实测 251 步
#eval oneStepSteps 6 3 1 1 4 2 [(1, false)]
#eval showCfg (oneStep.run (oneStepSteps 6 3 1 1 4 2 [(1, false)])
  (oneStepIn 6 3 1 1 4 2 [(1, false)] [w, z] [y]))
#eval decide (showCfg (oneStep.run (oneStepSteps 6 3 1 1 4 2 [(1, false)])
    (oneStepIn 6 3 1 1 4 2 [(1, false)] [w, z] [y]))
  == showCfg (oneStepOut 6 3 1 1 4 2 [(1, false)] [w, z] [y]))

end StepB
end PvsNP
