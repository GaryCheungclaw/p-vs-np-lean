import PvsNP.HrestProof

/-!
# E32 · 按**真实**计数收口（`Eiter = a*n + c + n + 2`）

`HrestProof` 已证：`Erest a n c (roundIn a n L) = c + n + 2`、
`Eiter a n c (roundIn a n L) = a*n + c + n + 2`（`Eiter_closed`）。
`CntFullExplicit.cntFKExp` 里每拍硬编码 `a*n`，因此那条显式式在入口形上**不成立**。

本文件（新文件，不改任何已存在 `.lean`）把每拍换成真实值：

* `cntFKExp'`：`a_i*n + c_i + n + 2` 的显式递归；
* `cntFK_final`：在入口形 `roundIn a n L` 上 `cntFK = cntFKExp'`（逐拍归纳，用 `Eiter_closed`）；
* `cntFull_final`：整趟 = `cntFKExp' + streamEnd 段`；
* `seamThenEval_count_final`：`j = k - cntFull_final`；
* 闭式化：`cntFKExp' n cs a = Σ_{i<K} a_{i+1} + K*(n+2)`
  （`sumSucc`，因 `a_{i+1} = a_i*n + c_i`），见 `cntFKExp'_eq_sumSucc`；
  再进一步 `Σ a_{i+1} = n·Σ a_i + Σ c_i`（`sumSucc_eq`），
  得终态式 `n·Σ a_i + Σ c_i + K·(n+2)`（`cntFKExp'_eq_affine`）。

零 sorry / 零 admit；未改任何已存在 `.lean`。
-/

namespace PvsNP
namespace CntFullFinal

open Classical
open PvsNP.HeadTM3
open PvsNP.PadCount
open PvsNP.PadCountMulU

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2000000

variable {Q Γ : Type} [DecidableEq Q]

/-! ## 1. 每拍真实值的显式递归 -/

/-- `cntFK` 的真实显式形式：每拍照为 `a*n + c + n + 2`，`a ↦ a*n + c`。 -/
noncomputable def cntFKExp' (n : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, a => a * n + c + n + 2 + cntFKExp' n cs (a * n + c)

theorem cntFKExp'_nil (n a : ℕ) : cntFKExp' n [] a = 0 := rfl

/-! ## 2. `cntFK = cntFKExp'`（入口形上的逐拍归纳） -/

/-- **`cntFK_final`**：从 `roundIn a n L` 出发，`cntFK` 恰为 `cntFKExp'`。
逐拍用 `Eiter_closed`，下一拍入口由 `hornerIterStep_run` 保持 `roundIn` 形。 -/
theorem cntFK_final (n : ℕ) :
    ∀ (cs : List ℕ) (a : ℕ) (L : List ΓH),
      cntFK n cs a (HornerPoly.roundIn a n L) = cntFKExp' n cs a
  | [], a, _ => rfl
  | c :: cs, a, L => by
    show Eiter a n c (HornerPoly.roundIn a n L)
        + cntFK n cs (a * n + c)
            (HornerIter.iterStep a n c (HornerPoly.roundIn a n L))
      = (a * n + c + n + 2) + cntFKExp' n cs (a * n + c)
    rw [HrestProof.Eiter_closed, HornerIter.hornerIterStep_run,
      cntFK_final n cs (a * n + c) (hz :: (List.replicate (a + n + 1) hz ++ L))]

/-! ## 3. 整趟 + 收口 -/

/-- **`cntFull_final`**：整趟计数 = 真实显式迭代段 + `streamEnd` 段。 -/
theorem cntFull_final (n : ℕ) (cs : List ℕ) (a : ℕ) (L' : List ΓH) :
    cntFull n cs a L'
      = cntFKExp' n cs a
        + cnt StreamEnd.streamEnd (CoeffPerRound.accFK n cs a + n + 3)
            (CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' [])) := by
  unfold cntFull
  rw [EvalTail.roundInT_nil, cntFK_final]

/-- **`seamThenEval_count_final`**：`seamThenEval_count_run` 的 `j` 写成真实显式式。 -/
theorem seamThenEval_count_final (n : ℕ) (cs : List ℕ) (a : ℕ) (L' : List ΓH) (k : ℕ) :
    ∃ j ≤ k,
      StreamEnd.streamEnd.run (CoeffPerRound.accFK n cs a + n + 3)
          (CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' (List.replicate k hz)))
        = TailForms.pad (List.replicate j hz) (BlankContract.evalOut n cs a L')
      ∧ j = k - (cntFKExp' n cs a
            + cnt StreamEnd.streamEnd (CoeffPerRound.accFK n cs a + n + 3)
                (CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' []))) := by
  obtain ⟨j, hj, hrun, hje⟩ := seamThenEval_count_run n cs a L' k
  exact ⟨j, hj, hrun, by rw [hje, cntFull_final]⟩

/-! ## 4. 闭式的算术化简 -/

/-- 各拍的「下一档 acc」之和：`Σ_{i<K} a_{i+1}`（`a_{i+1} = a_i*n + c_i`）。 -/
def sumSucc (n : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, a => (a * n + c) + sumSucc n cs (a * n + c)

theorem sumSucc_cons (n c : ℕ) (cs : List ℕ) (a : ℕ) :
    sumSucc n (c :: cs) a = (a * n + c) + sumSucc n cs (a * n + c) := rfl

/-- **`cntFKExp'_eq_sumSucc`**（闭式）：
`cntFKExp' = Σ_{i<K} a_{i+1} + K*(n+2)`。
因为每拍 `a_i*n + c_i + n + 2 = a_{i+1} + (n+2)`，`a_{i+1}` 逐拍求和、`(n+2)` 共 `K` 份。 -/
theorem cntFKExp'_eq_sumSucc (n : ℕ) :
    ∀ (cs : List ℕ) (a : ℕ),
      cntFKExp' n cs a = sumSucc n cs a + cs.length * (n + 2)
  | [], a => by
    show (0 : ℕ) = 0 + ([] : List ℕ).length * (n + 2)
    simp
  | c :: cs, a => by
    show a * n + c + n + 2 + cntFKExp' n cs (a * n + c)
      = (a * n + c) + sumSucc n cs (a * n + c) + (cs.length + 1) * (n + 2)
    rw [cntFKExp'_eq_sumSucc n cs (a * n + c)]
    ring

/-- 各拍入口 acc 的前缀和：`Σ_{i=0}^{K-1} a_i`（`a_0 = a`，`a_{i+1} = a_i*n + c_i`）。 -/
def sumAcc (n : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, a => a + sumAcc n cs (a * n + c)

theorem sumAcc_cons (n c : ℕ) (cs : List ℕ) (a : ℕ) :
    sumAcc n (c :: cs) a = a + sumAcc n cs (a * n + c) := rfl

/-- **`sumSucc_eq`**：`Σ_{i<K} a_{i+1} = n·Σ_{i<K} a_i + Σ_{i<K} c_i`。
逐拍 `a_{i+1} = a_i*n + c_i`，求和后把 `n·a_i` 与 `c_i` 分开。 -/
theorem sumSucc_eq (n : ℕ) :
    ∀ (cs : List ℕ) (a : ℕ),
      sumSucc n cs a = n * sumAcc n cs a + cs.sum
  | [], a => by
    show (0 : ℕ) = n * 0 + ([] : List ℕ).sum
    simp
  | c :: cs, a => by
    show (a * n + c) + sumSucc n cs (a * n + c)
      = n * (a + sumAcc n cs (a * n + c)) + (c :: cs).sum
    rw [sumSucc_eq n cs (a * n + c), List.sum_cons]
    ring

/-- **`cntFKExp'_eq_affine`**（终态闭式）：`n·Σ a_i + Σ c_i + K·(n+2)`。 -/
theorem cntFKExp'_eq_affine (n : ℕ) (cs : List ℕ) (a : ℕ) :
    cntFKExp' n cs a = n * sumAcc n cs a + cs.sum + cs.length * (n + 2) := by
  rw [cntFKExp'_eq_sumSucc, sumSucc_eq]

/-- 推论：求和式版的整趟。 -/
theorem cntFull_final_sumSucc (n : ℕ) (cs : List ℕ) (a : ℕ) (L' : List ΓH) :
    cntFull n cs a L'
      = (sumSucc n cs a + cs.length * (n + 2))
        + cnt StreamEnd.streamEnd (CoeffPerRound.accFK n cs a + n + 3)
            (CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' [])) := by
  rw [cntFull_final, cntFKExp'_eq_sumSucc]

/-! ## 5. 接口自检 -/

#check @cntFKExp'_nil
#check @cntFK_final
#check @cntFull_final
#check @seamThenEval_count_final
#check @sumSucc_cons
#check @cntFKExp'_eq_sumSucc
#check @cntFull_final_sumSucc
#check @sumAcc_cons
#check @sumSucc_eq
#check @cntFKExp'_eq_affine
#print axioms cntFK_final
#print axioms cntFull_final
#print axioms seamThenEval_count_final
#print axioms cntFKExp'_eq_sumSucc
#print axioms sumSucc_eq
#print axioms cntFKExp'_eq_affine

end CntFullFinal
end PvsNP
