import PvsNP.StepOneStep
import PvsNP.GapBridge

open PvsNP Lookup Lookup.CfgCodec StepB GapBridge

namespace PvsNP
namespace StepBFinal

set_option synthInstance.maxSize 2000
set_option autoImplicit false

def symName (c : ΓL) : Char :=
  match (c : ℕ) with
  | 0 => 'z' | 1 => 'o' | 2 => 's' | 3 => 'x' | 4 => 'w' | 5 => 'y' | 6 => 't' | _ => '?'

def showsym (c : ΓL) : String := String.ofList [symName c]

def showCfg {Q : Type} [ToString Q] (c : Cfg Q ΓL) : String :=
  String.intercalate " " ((c.left.reverse.map showsym) ++ ["⟨" ++ showsym c.head ++ "⟩"] ++
    (c.right.map showsym)) ++ "  ‖ " ++ toString c.state

def showCells (l : List (ℕ × Bool)) : String :=
  toString l

/-! ## A. 固定槽链：入口/出口的格子表与「头格子序号」 -/

#eval showCells (( ((2, false) :: []) ++ (3, true) :: (2, false) :: [] : List (ℕ × Bool)))
#eval showCfg (oneStepIn 5 1 2 1 3 2 [] [] [])
#eval showCfg (oneStepOut 5 1 2 1 3 2 [] [] [])

-- 用解码器读回格子表（燃料 = 格数 + 2）
#eval decCellsAuxW 4 ([] : List ΓL)
-- oneStepIn 的格子区（跳过状态段）
#eval (showCfg (oneStepIn 5 1 2 1 3 2 [] [] []))

/-! ## B. dir=0：`moveLeft` 在固定槽布局上真跑
入口：`⟨0, o^(a+1) ++ (w^npad ++ z :: pre_left), x, w^q ++ o^(v+1) ++ z :: ...⟩`
取 `W=5, a=3, z0=1 (npad=2), q=2, v=2, A'=[(1,false)]` -/

def pr := [z, w, w, w]  -- 占位，见下

-- `moveLeft` 的入口（逐字照 `moveLeft_run`）
#eval showCfg ((StepMove.moveLeft).run (3 + 2 + 3)
  ⟨(0 : Fin 4), List.replicate 4 o ++ (List.replicate 2 w ++ z ::
      ([o, z, w, w, w] : List ΓL)), x, [w, w, o, o, o, z]⟩)

/-! ## C. 把 dir=0 的真形状拼出来：`o^4 x w^2 | o^4 z w^2 | o^3 z w^2 | s :: o o z`
（a=3、z0=1、v=2、k=1、W=5） -/

#eval showCfg ((StepMove.moveLeft).run (3 + 2 + 3)
  ⟨(0 : Fin 4), List.replicate 4 o ++ (List.replicate 2 w ++ z ::
      ([] : List ΓL)), x,
      [w, w] ++ List.replicate 4 o ++ z :: ([w, w] ++ List.replicate 3 o ++ z ::
        ([w, w] ++ s :: (List.replicate 2 o ++ z :: ([] : List ΓL))))⟩)

/-! ## D. 对上一步的出口直接喂 `copyRun`：证明「接不上」（真跑，看状态） -/

#eval showCfg (StepWrite.copyRun.run 60
  ⟨(0 : Fin 10), List.replicate 4 o, x,
    [w, w] ++ s :: (List.replicate 2 o ++ z :: ([] : List ΓL))⟩)

end StepBFinal
end PvsNP
