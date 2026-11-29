import PvsNP.HornerUnary
import PvsNP.DblH

/-!
# D5-2：`polyEval [0,2] n = 2n` 的整链真跑（`dblH` 填 Horner 的 A 槽位）

`HornerUnary.horner_chain` 要一台算术机 `A` 满足「`hw^n ↦ hw^m`、左带 `[hx]` 原样、
读头回块首」。D5-1 交了 `DblH.dblH`（`hw^n ↦ hw^{2n}`）。本文件把它接进链契约，
端到端跑 `polyEval [0,2] n = 2n`：

```
⟨0, [], some false, 1^n⟩                      （链入口，rest = []）
  │ markTM          1 步
  │ encU            2n+1 步
  │ dblH            dblSteps n 步（n²+9n 量级，二次）
  │ decU            2·(2n)+1 步
出口  hx :: 1^{2n}                             （= 1^{polyEval [0,2] n}）
```

⚠️ **`rest = []` 是这道题的硬边界**：`dblH` 让块长大 `n` 格，会吃掉块尾的空白，
单带机在无哨兵时**无法**把任意后缀 `rest` 整体右移（见 `NOTES_E2_SHIFT`）。所以链在
`rest = []`（块尾只一个空白）上成立——这正是 `encU` 出口的天然形状，也够端到端给出
`polyEval [0,2]` 的真跑。`rest` 非空的情形要另配「铺段/移位」件，不在本文件假装做掉。

判据：零 sorry、零 admit；公理只有 `propext` / `Quot.sound`。
-/

namespace PvsNP
namespace HornerDouble

open PvsNP.HeadTM3
open PvsNP.TranscodeU
open PvsNP.HornerUnary
open PvsNP.DblH
open PvsNP.EvalPolyTM (polyEval polyEval_cons polyEval_nil)

set_option maxHeartbeats 800000

/-! ## 1. `polyEval [0,2] n = 2n` -/

theorem polyEval_dbl (n : ℕ) : polyEval [0, 2] n = 2 * n := by
  rw [polyEval_cons, polyEval_cons, polyEval_nil]
  ring

/-! ## 2. 整链真跑（在 `horner_chain` 契约上实例化 `A := dblH`） -/

/-- **`horner_double`**：`polyEval [0,2] n = 2n` 的完整实例。从链入口
`⟨0, [], some false, 1^n⟩` 跑 `1 + (2n+1) + dblSteps n + (2·(2n)+1)` 步，
带面回到 `some false :: 1^{polyEval [0,2] n}`。三段转码 + 加倍机全真跑。 -/
theorem horner_double (n : ℕ) :
    tapeBits (decU.run (decUSteps (polyEval [0, 2] n))
        (rehead (dblH.run (dblSteps n)
          (rehead (encU.run (encUSteps n) (markTM.step (hornerIn n [])))))))
      = hx :: List.replicate (polyEval [0, 2] n) ho ++ hz :: [] := by
  have h := horner_chain dblH n (2*n) (dblSteps n) 9 [] (dblH_run n [hx])
  rw [polyEval_dbl]
  exact h

/-- 整链步数账（`horner_chain` 那本账 + `dblSteps`）。 -/
theorem horner_double_steps (n : ℕ) :
    hornerSteps n (2*n) (dblSteps n)
      = 1 + (2*n + 1) + dblSteps n + (2*(2*n) + 1) :=
  hornerSteps_eq n (2*n) (dblSteps n)

/-! ## 3. `decide` 真跑：`n = 1`（`polyEval [0,2] 1 = 2`） -/

theorem horner_double_one :
    tapeBits (decU.run (decUSteps (polyEval [0, 2] 1))
        (rehead (dblH.run (dblSteps 1)
          (rehead (encU.run (encUSteps 1) (markTM.step (hornerIn 1 [])))))))
      = hx :: List.replicate (polyEval [0, 2] 1) ho ++ hz :: [] := by
  decide

end HornerDouble
end PvsNP

#print axioms PvsNP.HornerDouble.polyEval_dbl
#print axioms PvsNP.HornerDouble.horner_double
#print axioms PvsNP.HornerDouble.horner_double_steps
#print axioms PvsNP.HornerDouble.horner_double_one
