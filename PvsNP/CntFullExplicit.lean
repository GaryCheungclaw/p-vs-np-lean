import PvsNP.PadCountMulU
import PvsNP.MulUCnt

/-!
# E29 · `cntFull` 的显式重述（不动旧文件）

`PvsNP/PadCountMulU.lean` 里 `cntFull = cntFK + (streamEnd 段)` 是全绿的两段式，
但 `cntFK` 只有递归定义（逐拍 `Eiter` 相加）。本文件**不改任何已存在文件**，
在新命名空间里把 `cntFK` 重述成「每拍 `a*n` 求和」的显式算术形式 `cntFKExp`：

* `Erest` / `Eiter_eq_mulU_add_rest`：一拍的四段拆成 `mulU` 段 + 其余三段；
* `cntFKExp`：显式算术递归（只需 `a`，不需配置）；
* `cntFK_explicit`：**给定**「一拍 `Eiter a n c X = a*n`」这一条逐拍义务，
  `cntFK n cs a X = cntFKExp n cs a`（归纳，零 sorry）；
* `cntFull_explicit`：`cntFull = cntFKExp + (streamEnd 段)`；
* `seamThenEval_count_explicit`：`seamThenEval_count_run` 的 `j` 写成显式式。

剩下的唯一义务（本文件**不**假装解决）：`Eiter a n c X = a*n`，即
`cnt MulU.mulU (mulSteps a n) X = a*n`（`MulUCnt.mulU_cnt` 已给，
但需 `X = roundIn a n L` 形状）**且** 其余三段 `cnt = 0`
（`roundMove` / `addU` / 模板重发都不是危险步 —— 需逐机读右带形状，属体力活）。
见 `NOTES_E29_CNTFULL.md`。

零 sorry / 零 admit；未改任何已存在 `.lean`。
-/

namespace PvsNP
namespace CntFullExplicit

open Classical
open PvsNP.HeadTM3
open PvsNP.PadCount
open PvsNP.PadCountMulU

set_option synthInstance.maxSize 4000

variable {Q Γ : Type} [DecidableEq Q]

/-! ## 1. 一拍四段的拆分 -/

/-- 一拍里 `mulU` 之外的三段计数（轮间搬运 + 加法 + 模板重发）。 -/
noncomputable def Erest (a n c : ℕ) (X : Cfg ℕ ΓH) : ℕ :=
  cnt (RoundMove.roundMove c) (RoundMove.roundMoveSteps (a * n) c)
      (MulU.mulU.run (MulU.mulSteps a n) X)
  + cnt AddU.addU (AddU.addSteps (a * n) c)
      ((RoundMove.roundMove c).run (RoundMove.roundMoveSteps (a * n) c)
        (MulU.mulU.run (MulU.mulSteps a n) X))
  + cnt (TmplReemit.tmplReemit n) (RoundMove.roundMoveSteps (a * n + c) n)
      (AddU.addU.run (AddU.addSteps (a * n) c)
        ((RoundMove.roundMove c).run (RoundMove.roundMoveSteps (a * n) c)
          (MulU.mulU.run (MulU.mulSteps a n) X)))

/-- `Eiter = (mulU 段) + Erest`（只是结合律重排）。 -/
theorem Eiter_eq_mulU_add_rest (a n c : ℕ) (X : Cfg ℕ ΓH) :
    Eiter a n c X = cnt MulU.mulU (MulU.mulSteps a n) X + Erest a n c X := by
  unfold Eiter Erest
  omega

/-! ## 2. 显式算术形式 -/

/-- `cntFK` 的显式重述：每拍 `a*n`，`a` 按 `a ↦ a*n + c` 递推。 -/
noncomputable def cntFKExp (n : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, a => a * n + cntFKExp n cs (a * n + c)

theorem cntFKExp_nil (n a : ℕ) : cntFKExp n [] a = 0 := rfl

/-- 一拍：`cntFKExp n [c] a = a*n`。 -/
theorem cntFKExp_single (n c a : ℕ) : cntFKExp n [c] a = a * n := by
  show a * n + cntFKExp n [] (a * n + c) = a * n
  rw [cntFKExp_nil, Nat.add_zero]

/-- 空表：`cntFK` 也不数任何东西（无条件）。 -/
theorem cntFK_nil (n a : ℕ) (X : Cfg ℕ ΓH) : cntFK n [] a X = 0 := rfl

/-- **`cntFK_explicit`**：给定逐拍义务「`Eiter a n c X = a*n`」，
`cntFK` 就等于显式算术式 `cntFKExp`。逐拍归纳。 -/
theorem cntFK_explicit (n : ℕ)
    (h : ∀ (c a : ℕ) (X : Cfg ℕ ΓH), Eiter a n c X = a * n) :
    ∀ (cs : List ℕ) (a : ℕ) (X : Cfg ℕ ΓH), cntFK n cs a X = cntFKExp n cs a
  | [], a, _ => rfl
  | c :: cs, a, X => by
    show Eiter a n c X + cntFK n cs (a * n + c) (HornerIter.iterStep a n c X)
      = a * n + cntFKExp n cs (a * n + c)
    rw [h c a X,
      cntFK_explicit n h cs (a * n + c) (HornerIter.iterStep a n c X)]

/-! ## 3. `cntFull` 两段式 → 显式 -/

/-- **`cntFull_explicit`**：整趟计数 = 显式迭代段 + `streamEnd` 段。 -/
theorem cntFull_explicit (n : ℕ)
    (h : ∀ (c a : ℕ) (X : Cfg ℕ ΓH), Eiter a n c X = a * n)
    (cs : List ℕ) (a : ℕ) (L' : List ΓH) :
    cntFull n cs a L'
      = cntFKExp n cs a
        + cnt StreamEnd.streamEnd (CoeffPerRound.accFK n cs a + n + 3)
            (CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' [])) := by
  unfold cntFull
  rw [cntFK_explicit n h cs a (EvalTail.roundInT a n L' [])]

/-- **`seamThenEval_count_explicit`**：`seamThenEval_count_run` 的 `j` 写成显式式。 -/
theorem seamThenEval_count_explicit (n : ℕ)
    (h : ∀ (c a : ℕ) (X : Cfg ℕ ΓH), Eiter a n c X = a * n)
    (cs : List ℕ) (a : ℕ) (L' : List ΓH) (k : ℕ) :
    ∃ j ≤ k,
      StreamEnd.streamEnd.run (CoeffPerRound.accFK n cs a + n + 3)
          (CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' (List.replicate k hz)))
        = TailForms.pad (List.replicate j hz) (BlankContract.evalOut n cs a L')
      ∧ j = k - (cntFKExp n cs a
            + cnt StreamEnd.streamEnd (CoeffPerRound.accFK n cs a + n + 3)
                (CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' []))) := by
  obtain ⟨j, hj, hrun, hje⟩ := seamThenEval_count_run n cs a L' k
  exact ⟨j, hj, hrun, by rw [hje, cntFull_explicit n h cs a L']⟩

/-- 空系数表：整趟计数只剩 `streamEnd` 段（无条件）。 -/
theorem cntFull_nil (n a : ℕ) (L' : List ΓH) :
    cntFull n [] a L'
      = cnt StreamEnd.streamEnd (CoeffPerRound.accFK n [] a + n + 3)
          (CoeffPerRound.runFK n [] a (EvalTail.roundInT a n L' [])) := by
  unfold cntFull
  rw [cntFK_nil, Nat.zero_add]

/-! ## 4. 接口自检 -/

#check @Eiter_eq_mulU_add_rest
#check @cntFKExp_single
#check @cntFK_explicit
#check @cntFull_explicit
#check @seamThenEval_count_explicit
#print axioms cntFK_explicit
#print axioms cntFull_explicit
#print axioms seamThenEval_count_explicit

end CntFullExplicit
end PvsNP
