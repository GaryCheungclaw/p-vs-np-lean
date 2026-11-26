import PvsNP.StepLeftWrite

open PvsNP Lookup Lookup.CfgCodec StepLeftWrite

namespace PvsNP
namespace CopyRunLProbe

set_option autoImplicit false
set_option synthInstance.maxSize 2000

def symName (c : ΓL) : Char :=
  match (c : ℕ) with
  | 0 => 'z' | 1 => 'o' | 2 => 's' | 3 => 'x' | 4 => 'w' | 5 => 'y' | _ => '?'

def showsym (c : ΓL) : String := String.ofList [symName c]

def str (l : List ΓL) : String := String.intercalate " " (l.map showsym)

def showCfg {Q : Type} [ToString Q] (c : Cfg Q ΓL) : String :=
  String.intercalate " " ((c.left.reverse.map showsym) ++ ["⟨" ++ showsym c.head ++ "⟩"] ++
    (c.right.map showsym)) ++ "  ‖ " ++ toString c.state

/-! ### 目标格的「逐字」测量

出口里 `x` 在左文中间：左手（nearest-first）`x` 之后是这一格的 `o^m`，
`x` 之前那段的**末尾**是这一格的 pad `w^(W-1-m)`。把两半拼起来 = 左向的格内容。 -/

def destLeft (l : List ΓL) (m : ℕ) : List ΓL := ((l.dropWhile (· ≠ x))).tail.take m

def destRight (l : List ΓL) (W m : ℕ) : List ΓL := ((l.takeWhile (· ≠ x)).reverse).take (W - 1 - m)

def destCell (l : List ΓL) (W m : ℕ) : List ΓL := destLeft l m ++ [x] ++ destRight l W m

def entry (W m z0 : ℕ) (Rest L1 R6 : List ΓL) (g : ΓL) : Cfg (Sum (Fin 5) (Fin 10)) ΓL :=
  ⟨Sum.inl 0, List.replicate (z0 + 1) o ++ g :: L1, x,
    List.replicate (W - (z0 + 2)) w ++ Rest ++ s :: (List.replicate m o ++ z :: R6)⟩

def total (W m z0 : ℕ) (Rest : List ΓL) : ℕ :=
  3 * (z0 + 1) + 2 + 1
    + (m * (2 * (W - 1 + Rest.length) + 8) + ((W - 1 - m + Rest.length) + 3 * m + 6))

/-! ## A. 参数组 1：`W=5, z0=1, k=1, m=2, a=3, v=2` -/

def Rest1 : List ΓL := List.replicate (3 + 1) o ++ z :: (List.replicate (5 - (3 + 2)) w
  ++ encCellW 5 2)

def Lfar1 : List ΓL := (encCellW 5 2).reverse ++ s :: ([] : List ΓL)

def R6one : List ΓL := []

def g1 : ΓL := ((encCellW 5 2).reverse).headD z

def e1 : Cfg (Sum (Fin 5) (Fin 10)) ΓL := entry 5 2 1 Rest1 Lfar1 R6one g1

#eval showCfg e1
#eval total 5 2 1 Rest1

def out1 := copyRunL.run (total 5 2 1 Rest1) e1

#eval showCfg out1
#eval out1.state == Sum.inr (8 : Fin 10)

-- 定理右端（逐字）
#eval (out1 == (⟨Sum.inr (8 : Fin 10),
    List.replicate 2 o ++ (s :: ((List.replicate (5 - 1 - 2) w ++ Rest1).reverse
      ++ (x :: (List.replicate 2 o ++ g1 :: Lfar1)))), z, R6one⟩
    : Cfg (Sum (Fin 5) (Fin 10)) ΓL))

-- 目标格逐字 = `encHeadW 5 1`
#eval str (destCell out1.left 5 2)
#eval (destCell out1.left 5 2 == encHeadW 5 1)

/-! ## B. 参数组 2：`W=6, z0=2, k=2, m=3, a=4, v=1` -/

def Rest2 : List ΓL := List.replicate (4 + 1) o ++ z :: (List.replicate (6 - (4 + 2)) w
  ++ encCellW 6 1)

def Lfar2 : List ΓL := (encCellW 6 3).reverse ++ s :: [w, z]

def R6two : List ΓL := [y]

def g2 : ΓL := ((encCellW 6 3).reverse).headD z

def e2 : Cfg (Sum (Fin 5) (Fin 10)) ΓL := entry 6 3 2 Rest2 Lfar2 R6two g2

#eval total 6 3 2 Rest2

def out2 := copyRunL.run (total 6 3 2 Rest2) e2

#eval showCfg out2
#eval out2.state == Sum.inr (8 : Fin 10)

#eval (out2 == (⟨Sum.inr (8 : Fin 10),
    List.replicate 3 o ++ (s :: ((List.replicate (6 - 1 - 3) w ++ Rest2).reverse
      ++ (x :: (List.replicate 3 o ++ g2 :: Lfar2)))), z, R6two⟩
    : Cfg (Sum (Fin 5) (Fin 10)) ΓL))

#eval str (destCell out2.left 6 3)
#eval (destCell out2.left 6 3 == encHeadW 6 2)

end CopyRunLProbe
end PvsNP
