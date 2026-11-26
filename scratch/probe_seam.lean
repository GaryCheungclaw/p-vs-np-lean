import PvsNP.StepLeftWrite
import PvsNP.StepOneStep

open PvsNP Lookup Lookup.CfgCodec StepBFinal StepLeftWrite

set_option maxRecDepth 100000

/-! 接缝探针：左向整趟（navL ▸ munch ▸ copyRun）出口 vs `oneStep` 入口 -/

def sym : ΓL → Char
  | 0 => 'z'   -- z
  | 1 => 'o'   -- o
  | 2 => 's'   -- s
  | 3 => 'x'   -- x
  | 4 => 'w'
  | 5 => 'y'
  | 6 => 't'   -- w
  | _ => '?'

def str (l : List ΓL) : String := String.mk (l.map sym)

def showCfgP {Q : Type} [ToString Q] (c : Cfg Q ΓL) : String :=
  str c.left.reverse ++ " ⟨" ++ String.singleton (sym c.head) ++ "⟩ " ++ str c.right
    ++ "  ‖ " ++ toString c.state

def showCfg {Q : Type} [ToString Q] (c : Cfg Q ΓL) : String :=
  str c.left ++ " ⟨" ++ String.singleton (sym c.head) ++ "⟩ " ++ str c.right
    ++ "  ‖ " ++ toString c.state

def leftRound : TM (QnavL ⊕ (Fin 5 ⊕ Fin 10)) ΓL := navL.seq copyRunL

def leftRoundIn (W q m k a v z0 : ℕ) (A' : List (ℕ × Bool)) (L R6 : List ΓL) :
    Cfg (QnavL ⊕ (Fin 5 ⊕ Fin 10)) ΓL :=
  ⟨Sum.inl (Sum.inl (0 : Fin 4)), s :: L, o,
    (encCfgW W q (((m, false) :: (A' ++ [(z0, false)]))
        ++ (a, true) :: (v, false) :: [])).tail
      ++ (s :: List.replicate (k + 1) o ++ z :: R6)⟩

/-- 左向整趟总步数：navL + 交接 1 + (磨段 3(z0+1)+2 + 交接 1 + 写段) -/
def leftSteps (W a z0 m : ℕ) (A' : List (ℕ × Bool)) (RestLen : ℕ) : ℕ :=
  navLsteps W a z0 A' + 1
    + (3 * (z0 + 1) + 2 + 1 + (m * (2 * (W - 1 + RestLen) + 8)
        + ((W - 1 - m + RestLen) + 3 * m + 6)))

/-! ### 组 1：W=5, q=1, m=2(mirror), k=1, a=3, v=2, z0=1, A'=[], L=[s], R6=[]
`Rest = o^(a+1) ++ z :: (w^(W-(a+2)) ++ encCellW W v)`，长度 = 4 + 2 + 2 = ... -/

def R1 : List ΓL := List.replicate 4 o ++ z :: (List.replicate 0 w ++ encCellW 5 2)
#eval R1.length

#eval ("g1 steps = " ++ toString (leftSteps 5 3 1 2 [] R1.length))
#eval showCfg (navL.run (navLsteps 5 3 1 []) (navLIn 5 1 2 1 3 2 1 [] [s] []))
#eval showCfg (leftRoundIn 5 1 2 1 3 2 1 [] [s] [])
#eval showCfgP (leftRound.run (leftSteps 5 3 1 2 [] R1.length) (leftRoundIn 5 1 2 1 3 2 1 [] [s] []))
#eval showCfgP (StepB.oneStepIn 5 1 2 1 3 2 [(1, false)] [s] [])
#eval showCfg (StepB.oneStepIn 5 1 2 1 3 2 ([] : List (ℕ × Bool)) [s] [])

/-! ### 组 2：W=6, q=3, m=1, k=2, a=4, v=1, z0=2, A'=[], L=[s], R6=[] -/

def R2 : List ΓL := List.replicate 5 o ++ z :: (List.replicate 0 w ++ encCellW 6 1)
#eval R2.length

#eval ("g2 steps = " ++ toString (leftSteps 6 4 2 3 [] R2.length))
#eval showCfg (navL.run (navLsteps 6 4 2 []) (navLIn 6 3 1 2 4 1 2 [] [s] []))
#eval showCfgP (leftRound.run (leftSteps 6 4 2 3 [] R2.length) (leftRoundIn 6 3 1 2 4 1 2 [] [s] []))
#eval showCfg (StepB.oneStepIn 6 3 1 2 4 1 [(2, false)] [s] [])

/-! ### A' 非空的一组：W=6, q=2, m=2, k=1, a=2, v=3, z0=0, A'=[(0,false)] -/

def R3 : List ΓL := List.replicate 3 o ++ z :: (List.replicate 2 w ++ encCellW 6 3)
#eval R3.length

#eval ("g3 steps = " ++ toString (leftSteps 6 2 0 2 [(0, false)] R3.length))
#eval showCfg (navL.run (navLsteps 6 2 0 [(0, false)]) (navLIn 6 2 2 1 2 3 0 [(0, false)] [s] []))
#eval showCfgP (leftRound.run (leftSteps 6 2 0 2 [(0, false)] R3.length)
  (leftRoundIn 6 2 2 1 2 3 0 [(0, false)] [s] []))
