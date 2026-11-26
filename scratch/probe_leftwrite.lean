import PvsNP.StepLeftWrite

open PvsNP Lookup Lookup.CfgCodec StepBFinal StepLeftWrite

namespace PvsNP
namespace LeftWriteProbe

set_option autoImplicit false
set_option synthInstance.maxSize 2000

def symName (c : ΓL) : Char :=
  match (c : ℕ) with
  | 0 => 'z' | 1 => 'o' | 2 => 's' | 3 => 'x' | 4 => 'w' | 5 => 'y' | _ => '?'

def showsym (c : ΓL) : String := String.ofList [symName c]

def showCfg {Q : Type} [ToString Q] (c : Cfg Q ΓL) : String :=
  String.intercalate " " ((c.left.reverse.map showsym) ++ ["⟨" ++ showsym c.head ++ "⟩"] ++
    (c.right.map showsym)) ++ "  ‖ " ++ toString c.state

/-! ## A. 磨段：从 `navL` 的出口（目标格 `x`）磨到格子左端

`W=5, q=1, m=2, k=1, a=3, v=2, z0=1, A'=[]`。目标格左邻 = 上一格 `m` 的 pad `w^(W-m-2) = w`。 -/

def navOut1 := navLOut 5 1 2 3 2 1 1 ([] : List (ℕ × Bool)) [s] []

#eval showCfg navOut1

def munchIn1 : Cfg (Fin 5) ΓL := ⟨0, navOut1.left, navOut1.head, navOut1.right⟩

-- 磨段真跑：`3*(z0+1)+2 = 8` 步
#eval (munchRun.run (3 * (1 + 1) + 2) munchIn1).state
#eval showCfg (munchRun.run (3 * (1 + 1) + 2) munchIn1)

-- 落点是否逐字 = 定理 `munch_run` 的形状（左邻 `g = w`；左文 = 去掉目标格那段 `o^(z0+1)`）
#eval ((munchRun.run (3 * (1 + 1) + 2) munchIn1)
        == (⟨1, navOut1.left.drop (1 + 1), x, List.replicate (1 + 1) w ++ navOut1.right⟩
              : Cfg (Fin 5) ΓL))

-- 磨完的东西：目标格整段是 `w`（`z0+1 + npad = W-1 = 4` 个 `w` 在 `x` 右边）
#eval (munchRun.run (3 * (1 + 1) + 2) munchIn1).right.take 6

/-! ## B. 第二组参数：`W=6, m=1`（上一格 pad 长 `W-m-2 = 3`），目标格 `z0=2` -/

def navOut2 := navLOut 6 3 1 2 1 1 2 ([] : List (ℕ × Bool)) [s, w, z] [y]

def munchIn2 : Cfg (Fin 5) ΓL := ⟨0, navOut2.left, navOut2.head, navOut2.right⟩

#eval showCfg navOut2

-- `z0 = 2` → `3*(2+1)+2 = 11` 步
#eval (munchRun.run (3 * (2 + 1) + 2) munchIn2).state
#eval showCfg (munchRun.run (3 * (2 + 1) + 2) munchIn2)

-- 磨完头格子左边是不是 `w^(W-m-2) = w w w`
#eval (munchRun.run (3 * (2 + 1) + 2) munchIn2).left.take 4

end LeftWriteProbe
end PvsNP
