import PvsNP.StepLeftWrite

open PvsNP Lookup Lookup.CfgCodec StepBFinal StepLeftWrite

namespace PvsNP
namespace LeftWriteProbe2

set_option autoImplicit false
set_option synthInstance.maxSize 2000

def symName (c : ΓL) : Char :=
  match (c : ℕ) with
  | 0 => 'z' | 1 => 'o' | 2 => 's' | 3 => 'x' | 4 => 'w' | 5 => 'y' | _ => '?'

def showsym (c : ΓL) : String := String.ofList [symName c]

def showCfg {Q : Type} [ToString Q] (c : Cfg Q ΓL) : String :=
  String.intercalate " " ((c.left.reverse.map showsym) ++ ["⟨" ++ showsym c.head ++ "⟩"] ++
    (c.right.map showsym)) ++ "  ‖ " ++ toString c.state

/-! ## A. 参数组 1：`W=5, q=1, m=2, k=1, a=3, v=2, z0=1, A'=[]`

`navLOut` 的带子 →
* 磨段 `3*(z0+1)+2 = 8` 步 → `x` 到目标格左端
* 写段 `m = k+1 = 2` 轮，每轮 `2*(W-1+|Rest|)+8`
* 出口 `(W-1-m+|Rest|)+3m+6`
-/

def Rest1 : List ΓL := List.replicate (3 + 1) o ++ z :: (List.replicate (5 - (3 + 2)) w
  ++ encCellW 5 2)

def Lfar1 : List ΓL := (encCellsW 5 ([] : List (ℕ × Bool))).reverse
  ++ ((encCellW 5 2).reverse ++ s :: (List.replicate (5 - (1 + 2)) w
    ++ z :: (List.replicate (1 + 1) x ++ s :: [s])))

def R6one : List ΓL := []

-- navL 出口（左文/头/右文）与 §1 的磨段接上
def nav1 := navLOut 5 1 2 3 2 1 1 ([] : List (ℕ × Bool)) [s] []

#eval showCfg nav1

def munchIn1 : Cfg (Fin 5) ΓL := ⟨0, nav1.left, nav1.head, nav1.right⟩
def afterMunch1 := munchRun.run (3 * (1 + 1) + 2) munchIn1

#eval showCfg afterMunch1
-- 磨完应当是 `x` + `w^(W-1) ++ Rest1 ++ s :: 源段`
#eval (afterMunch1 == (⟨1, Lfar1, x, List.replicate (5 - 1) w ++ Rest1
        ++ s :: (List.replicate (1 + 1) o ++ z :: R6one)⟩ : Cfg (Fin 5) ΓL))

-- 写段：2 轮
def w1Input : Cfg (Fin 10) ΓL := ⟨0, afterMunch1.left, afterMunch1.head, afterMunch1.right⟩

#eval (StepWrite.copyRun.run ((2 * (5 - 1 + Rest1.length) + 8) * (1 + 1)) w1Input).state
#eval showCfg (StepWrite.copyRun.run ((2 * (5 - 1 + Rest1.length) + 8) * (1 + 1)) w1Input)

-- 出口
def exit1 := StepWrite.copyRun.run ((5 - 1 - (1 + 1) + Rest1.length) + 3 * (1 + 1) + 6)
  (StepWrite.copyRun.run ((2 * (5 - 1 + Rest1.length) + 8) * (1 + 1)) w1Input)

#eval showCfg exit1
#eval exit1.state
-- 出口 = 「目标格写成 `o^(k+1) x w^(W-k-2)`，其余原样」的物理列
#eval (exit1 == (⟨(8 : Fin 10),
    List.replicate (1 + 1) o ++ (s :: ((List.replicate (5 - 1 - (1 + 1)) w ++ Rest1).reverse
      ++ (x :: (List.replicate (1 + 1) o ++ Lfar1)))), z, R6one⟩ : Cfg (Fin 10) ΓL))

/-! ## B. 参数组 2：`W=6, q=3, m=1, k=2, a=4, v=1, z0=2, A'=[]` -/

def Rest2 : List ΓL := List.replicate (4 + 1) o ++ z :: (List.replicate (6 - (4 + 2)) w
  ++ encCellW 6 1)

def Lfar2 : List ΓL := (encCellsW 6 ([] : List (ℕ × Bool))).reverse
  ++ ((encCellW 6 1).reverse ++ s :: (List.replicate (6 - (3 + 2)) w
    ++ z :: (List.replicate (3 + 1) x ++ s :: [s, w, z])))

def R6two : List ΓL := [y]

def nav2 := navLOut 6 3 1 4 1 2 2 ([] : List (ℕ × Bool)) [s, w, z] [y]

#eval showCfg nav2

def munchIn2 : Cfg (Fin 5) ΓL := ⟨0, nav2.left, nav2.head, nav2.right⟩
def afterMunch2 := munchRun.run (3 * (2 + 1) + 2) munchIn2

#eval showCfg afterMunch2
#eval (afterMunch2 == (⟨1, Lfar2, x, List.replicate (6 - 1) w ++ Rest2
        ++ s :: (List.replicate (2 + 1) o ++ z :: R6two)⟩ : Cfg (Fin 5) ΓL))

def w2Input : Cfg (Fin 10) ΓL := ⟨0, afterMunch2.left, afterMunch2.head, afterMunch2.right⟩

def exit2 := StepWrite.copyRun.run ((6 - 1 - (2 + 1) + Rest2.length) + 3 * (2 + 1) + 6)
  (StepWrite.copyRun.run ((2 * (6 - 1 + Rest2.length) + 8) * (2 + 1)) w2Input)

#eval showCfg exit2
#eval exit2.state
#eval (exit2 == (⟨(8 : Fin 10),
    List.replicate (2 + 1) o ++ (s :: ((List.replicate (6 - 1 - (2 + 1)) w ++ Rest2).reverse
      ++ (x :: (List.replicate (2 + 1) o ++ Lfar2)))), z, R6two⟩ : Cfg (Fin 10) ΓL))

end LeftWriteProbe2
end PvsNP
