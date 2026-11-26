import PvsNP.StepA

/-!
# `stepA` 整体 `decide` 验算（质检第 5 项补课）

小参数真跑一遍 `stepA_run` 的两端，验证落点与步数：
`W = 4, q = 1, k = 1, a = 2, v = 1, A = [(1,false)]`，步数 `81`。
-/

namespace PvsNP
namespace StepA

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- `stepA` 跑 81 步，从 `stepAIn` 到 `stepAOut`（与 `stepA_run` 同参数）。 -/
example : stepA.run 81 (stepAIn 4 1 1 2 1 [(1, false)] [] [])
    = stepAOut 4 1 1 2 1 [(1, false)] [] [] := by
  decide

/-- 步数表达式在同样参数下等于 `81`。 -/
example : stepAsteps 4 1 1 2 1 [(1, false)] = 81 := by
  decide

end StepA
end PvsNP
