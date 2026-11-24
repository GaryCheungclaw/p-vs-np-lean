import PvsNP.SpaceSim

/-!
# Space budgets only need to be large enough

BGS 缺口的构造里，每层模拟都要把「外层给我的空间」拿去做内层计算，所以必须能随时
把预算调大而不改结论。本文件证：

* `runInSpace_mono`：若 t 步内所有格局都装得进 S，则用任何更大的 S' 跑，结果一样。
* `acceptsInSpace_mono`：`S` 足够时，`acceptsInSpace` 换更大的预算不改变布尔值。

判据：`lake env lean PvsNP/SpaceMono.lean` 零报错、无 sorryAx。
-/

namespace PvsNP

open Polynomial

/-- 预算调大不改变结果（前提：这 t 步本来就装得进小预算）。 -/
theorem TM.runInSpace_mono {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    {S S' t : ℕ} (hSS : S ≤ S') (c : Cfg Q Γ)
    (h : ∀ i ≤ t, (M.run i c).space ≤ S) :
    M.runInSpace S' t c = M.runInSpace S t c := by
  rw [M.runInSpace_eq_run S' t c (fun i hi => le_trans (h i hi) hSS),
      M.runInSpace_eq_run S t c h]

/-- 于是 `acceptsInSpace` 在「小预算够用」时对大预算给出同一个答案。 -/
theorem acceptsInSpace_mono {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool)
    {S S' : ℕ} (hSS : S ≤ S')
    (h : ∀ i ≤ configCount k m S, (M.run i (M.init x)).space ≤ S) :
    M.acceptsInSpaceBound x S' (configCount k m S) =
      M.acceptsInSpaceBound x S (configCount k m S) := by
  unfold TM.acceptsInSpaceBound
  rw [TM.runInSpace_mono M hSS (M.init x) h]

end PvsNP

#print axioms PvsNP.TM.runInSpace_mono
#print axioms PvsNP.acceptsInSpace_mono
