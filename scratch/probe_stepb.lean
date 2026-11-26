import PvsNP.GapBridge3
import PvsNP.StepBSafety
import PvsNP.Step1Dir
import PvsNP.Carry
import PvsNP.RestoreBack

/-! 探针：用 #eval 打出各段的**真实**出口形状（不是读代码推的）。 -/

namespace PvsNP
open Lookup

def symName (c : ΓL) : Char :=
  match (c : ℕ) with
  | 0 => 'z' | 1 => 'o' | 2 => 's' | 3 => 'x' | 4 => 'w' | 5 => 'y' | _ => 't'

def showsym (c : ΓL) : String := String.mk [symName c]

def pred : List ΓL → String
  | [] => ""
  | c :: r => showsym c ++ pred r

def showCfg {Q : Type} [ToString Q] (c : Cfg Q ΓL) : String :=
  pred c.left.reverse ++ " ⟨" ++ showsym c.head ++ "⟩ " ++ pred c.right ++
    "   ‖ 状态 " ++ toString c.state

#eval showCfg (StepA.stepAOut 4 1 1 2 1 [(1, false)] [] [])
#eval StepA.stepAsteps 4 1 1 2 1 [(1, false)]

-- 阶段 7：restore（k = 1）
#eval showCfg (StepWrite.restore.run 3 ⟨(0 : Fin 3), [s, w], y, [y, z, o]⟩)
-- markX
#eval showCfg (Carry.markX.run 1 ⟨(0 : Fin 3), [s, w], z, [o, z]⟩)
-- carry3（pad=3, k1=0,k2=1,k3=0）
#eval showCfg (Carry.carry3.run (Carry.carry3steps 3 0 1 0)
  ⟨Carry.carry3.start, [s], x,
    List.replicate 3 w ++ s :: (Lookup.encU 0 ++ (List.replicate 3 w ++ s ::
      (Lookup.encU 1 ++ (List.replicate 3 w ++ s :: (Lookup.encU 0 ++ [o, o, z, w, w, s, o, o, z])))))⟩)
-- 阶段 9：moveRight（npad=2,u=1）
#eval showCfg (StepMove.moveRight.run (2 + 1 + 3) ⟨(0 : Fin 4), [s], x,
  List.replicate 2 w ++ List.replicate 2 o ++ z :: [w, w, w, s, o, o, z]⟩)
-- 阶段 10：copyRun（k=1,pad=3）
#eval showCfg (StepWrite.copyRun.run ((1 + 1) * (2 * 3 + 8) + (3 + 2 * 1 + 8))
  ⟨(0 : Fin 10), [s, o, o], x, [w, w, w, s, o, o, z]⟩)
-- 阶段 11：backToSep
#eval showCfg (StepBack.backToSep.run 5 ⟨(0 : Fin 3), [o, o, o, s, w, x], z, [o]⟩)
-- stepA ▸ backToSep 出口（86 步）
#eval showCfg (StepAJoin.stepAback.run 86 (StepAJoin.stepAbackIn 4 1 1 2 1 [(1, false)] [] []))

end PvsNP
