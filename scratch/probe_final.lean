import PvsNP.StepBFinal

open PvsNP Lookup Lookup.CfgCodec StepB StepBFinal ChainJoin

namespace PvsNP
namespace StepBFinalProbe

set_option synthInstance.maxSize 2000
set_option autoImplicit false

def symName (c : ΓL) : Char :=
  match (c : ℕ) with
  | 0 => 'z' | 1 => 'o' | 2 => 's' | 3 => 'x' | 4 => 'w' | _ => '?'

def showsym (c : ΓL) : String := String.ofList [symName c]

def showCfg {Q : Type} [ToString Q] (c : Cfg Q ΓL) : String :=
  String.intercalate " " ((c.left.reverse.map showsym) ++ ["⟨" ++ showsym c.head ++ "⟩"] ++
    (c.right.map showsym)) ++ "  ‖ " ++ toString c.state

/-! ## A. 头格子序号：入口 vs 出口（右移一格） -/

#eval (markerIdx (((2, false) :: ([] : List (ℕ × Bool))) ++ (3, true) :: (2, false) :: []),
       markerIdx ((2, false) :: (([] : List (ℕ × Bool)) ++ (3, false) :: (1, true) :: [])))
-- 带一格 `A = [(1,false)]`：
#eval (markerIdx (((2, false) :: [(1, false)]) ++ (3, true) :: (2, false) :: []),
       markerIdx ((2, false) :: ([(1, false)] ++ (3, false) :: (1, true) :: [])))

/-! ## B. 端到端（右）：`oneStep ▸ phase12` 真跑

`W=5, q=1, m=2, k=1, a=3, v=2, A=[], L=[s], R6=[]`（与 `NOTES_STEP7.md` 同参数）。 -/

def rW := 5
def rr := StepB.oneStepSteps 5 1 2 1 3 2 [] + 1 + phase12Steps 5 1 []

#eval rr

#eval showCfg (joinTM.run rr (inject (StepB.oneStepIn 5 1 2 1 3 2 [] [s] [])))

-- 落点是否**逐字**等于定理给的出口：
#eval (joinTM.run rr (inject (StepB.oneStepIn 5 1 2 1 3 2 [] [s] []))
        == oneStepThenPhase12Out 5 1 2 1 3 2 [] [s] [])

-- 第二组：`A=[(1,false)]`（第 0 格与头格之间多一格）
def rr2 := StepB.oneStepSteps 5 1 2 1 3 2 [(1, false)] + 1 + phase12Steps 5 1 [(1, false)]

#eval rr2

#eval showCfg (joinTM.run rr2 (inject (StepB.oneStepIn 5 1 2 1 3 2 [(1, false)] [s] [])))

#eval (joinTM.run rr2 (inject (StepB.oneStepIn 5 1 2 1 3 2 [(1, false)] [s] []))
        == oneStepThenPhase12Out 5 1 2 1 3 2 [(1, false)] [s] [])

/-! ## C. 左方向（`dir = 0`）：`navL` 真跑，落点是否逐字 = `navLOut`

`A' = []`、目标格 `z0 = 1`（所以 `A = [(1,false)]`，入口与 `dir=1` 的那组**同一条带子**）。 -/

def rl := navLsteps 5 3 1 ([] : List (ℕ × Bool))

#eval rl

#eval showCfg (navL.run rl (navLIn 5 1 2 1 3 2 1 [] [s] []))

#eval (navL.run rl (navLIn 5 1 2 1 3 2 1 [] [s] []) == navLOut 5 1 2 3 2 1 1 [] [s] [])

-- 第二组：`A' = [(1,false)]`、`z0 = 2`、`L = [w, z]`、`R6 = [y]`
def rl2 := navLsteps 6 4 2 [(1, false)]

#eval rl2

#eval showCfg (navL.run rl2 (navLIn 6 3 1 2 4 1 2 [(1, false)] [s, w, z] [y]))

#eval (navL.run rl2 (navLIn 6 3 1 2 4 1 2 [(1, false)] [s, w, z] [y])
        == navLOut 6 3 1 4 1 2 2 [(1, false)] [s, w, z] [y])

/-! ## D. 缺口证据：左移出口的窗口喂不进 `copyRun`（真跑 60 步仍不落接受态）

左移出口右文（`W=5, a=3, z0=1, k=1`）开头是 `w w o o o o z …`：
pad 之后紧跟的是**旧头格的 `o`-串**，`copyRun` 要的是 `s`。 -/

#eval showCfg (StepWrite.copyRun.run 60
  ⟨(0 : Fin 10), [o, o, o, o], x, [w, w, o, o, o, o, z, w, w, o, o, z, s, o, o, z]⟩)

#eval (StepWrite.copyRun.run 60
  ⟨(0 : Fin 10), [o, o, o, o], x, [w, w, o, o, o, o, z, w, w, o, o, z, s, o, o, z]⟩).state
      == (8 : Fin 10)

end StepBFinalProbe
end PvsNP
