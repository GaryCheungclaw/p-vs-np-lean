import PvsNP.FlipAcceptSat

namespace PvsNP
namespace T26Probe

open Polynomial

set_option synthInstance.maxSize 4000

/-- 走右直到读到 blank（`0`），然后接受。字母表 `Fin 2`：`0`=blank，`1`=输入格。 -/
def walkTM : OTM (Fin 3) (Fin 2) where
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp := fun _ => 1
  δ := fun _ a => if a = 0 then (1, 0, Dir.stay) else (0, a, Dir.right)
  ask := 2
  yes := 0
  no := 0
  wr := fun _ _ => none

example : (0 : Fin 3) ≠ 1 := by decide
example : (0 : Fin 2) ≠ 1 := by decide

/-- 长度 1 输入、1 步：状态还是 `start = 0`。 -/
example : (walkTM.orun upspaceOracle 1 (walkTM.oinit [true])).cfg.state = (0 : Fin 3) := by
  simp [OTM.orun, OTM.ostep, OTM.plain, OTM.oinit, TM.init, TM.step, TM.halted, TM.move,
    walkTM]

/-- 长度 2 输入、4 步：接受。 -/
example : (walkTM.orun upspaceOracle 4 (walkTM.oinit [true, true])).cfg.state = (1 : Fin 3) := by
  simp [OTM.orun, OTM.ostep, OTM.plain, OTM.oinit, TM.init, TM.step, TM.halted, TM.move,
    walkTM]

example : (Polynomial.X * Polynomial.X : ℕ[X]).eval 1 = 1 := by
  simp [Polynomial.eval_mul]

example : (Polynomial.X * Polynomial.X : ℕ[X]).eval 2 = 4 := by
  simp [Polynomial.eval_mul]

end T26Probe
end PvsNP
