import PvsNP.StepOneStep
import PvsNP.StepA
import PvsNP.StepChain12
open PvsNP Lookup Lookup.CfgCodec StepB
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 400

namespace PvsNP
namespace StepB

def symName (c : ΓL) : Char :=
  match (c : ℕ) with
  | 0 => 'z' | 1 => 'o' | 2 => 's' | 3 => 'x' | 4 => 'w' | 5 => 'y' | _ => 't'

def pred : List ΓL → String
  | [] => ""
  | c :: r => String.ofList [symName c] ++ pred r

def slotPipe : TM (Fin 5 ⊕ (Fin 4 ⊕ ((Fin 5 ⊕ (Fin 6 ⊕ Fin 10)) ⊕ (Fin 3 ⊕ Fin 4)))) ΓL :=
  toMark3.seq (rearm.seq (slotWriteS.seq (slotNavX.seq toSlot0)))

/-- 探针版整趟（库里已有 `StepB.oneStep`，这里换名避免重名） -/
def oneStepProbe := StepA.stepA.seq slotPipe

def base : Cfg (Fin 4 ⊕ (Fin 3 ⊕ (Fin 4 ⊕ (Fin 5 ⊕ (Fin 6 ⊕ Fin 10))))) ΓL :=
  StepA.stepAIn 4 1 1 2 1 [(1, false)] [s] []

#eval pred (base.right)

def cfg1 := StepA.stepA.run (StepA.stepAsteps 4 1 1 2 1 [(1, false)]) base

#eval (pred cfg1.left, symName cfg1.head, pred cfg1.right, cfg1.state == StepA.stepA.accept)

def cfg2 := slotPipe.run 400 ⟨slotPipe.start, cfg1.left, cfg1.head, cfg1.right⟩

#eval (pred cfg2.left, symName cfg2.head, pred cfg2.right,
  cfg2.state == slotPipe.accept, cfg2.state == slotPipe.reject)

def cfg2b := slotPipe.run 401 ⟨slotPipe.start, cfg1.left, cfg1.head, cfg1.right⟩

#eval (cfg2 == cfg2b)

end StepB
end PvsNP
