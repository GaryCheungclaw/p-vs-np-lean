import PvsNP.CntFullExplicit

/-!
# E30 · 把 `h : ∀ c a X, Eiter a n c X = a*n` 拆成两条可攻义务

`PvsNP/CntFullExplicit.lean` 把 `cntFull` 显式化成「每拍 `a*n` 之和」的算术骨架，
但留了一条逐拍义务 `h`。本文件（不改任何已存在文件）：

1. **形状引理**（引现成）：`HornerIter.hornerIterStep_run` ——
   `iterStep a n c (roundIn a n L) = roundIn (a*n+c) n (hz :: …)`；
   配 `MulUCnt.mulU_cnt` 得 `cnt mulU (mulSteps a n) (roundIn a n L) = a*n`（无条件）。
2. `Eiter_roundIn_eq`：`Eiter a n c (roundIn a n L) = a*n`，**唯一剩余前提**是
   `hrest : ∀ c a L, Erest a n c (roundIn a n L) = 0`（即三段非危险步）。
3. `cntFK_roundIn` / `cntFull_uncond` / `seamThenEval_count_uncond`：
   在上述 `hrest` 下，`cntFK = cntFKExp`、`cntFull = 显式式`、`j = k - 显式式`（**无条件于旧 `h`**）。
4. `cnt_eq_zero_of_no_danger`：把 `cnt = 0` 归约为「跑程内每步都非危险」的通用引理，
   下一步只需对 `roundMove` / `addU` / `tmplReemit` 逐段读右带形状。

零 sorry / 零 admit；未改任何已存在 `.lean`。
-/

namespace PvsNP
namespace CntFullUncond

open Classical
open PvsNP.HeadTM3
open PvsNP.PadCount
open PvsNP.PadCountMulU
open PvsNP.CntFullExplicit

set_option synthInstance.maxSize 4000

variable {Q Γ : Type} [DecidableEq Q]

/-! ## 1. 形状引理 + `mulU` 段计数（都是现成引理） -/

/-- 形状引理：一拍照 `roundIn` 进、按下一轮 `roundIn` 出（`HornerIter` 已证）。 -/
theorem iterStep_roundIn (a n c : ℕ) (L : List ΓH) :
    HornerIter.iterStep a n c (HornerPoly.roundIn a n L)
      = HornerPoly.roundIn (a * n + c) n
          (hz :: (List.replicate (a + n + 1) hz ++ L)) :=
  HornerIter.hornerIterStep_run a n c L

/-- `mulU` 段在 `roundIn` 入口上恰数 `a*n`（`MulUCnt.mulU_cnt`）。 -/
theorem mulU_cnt_roundIn (a n : ℕ) (L : List ΓH) :
    cnt MulU.mulU (MulU.mulSteps a n) (HornerPoly.roundIn a n L) = a * n :=
  MulUCnt.mulU_cnt a n L

/-! ## 2. 一拍：只剩 `Erest = 0` -/

/-- **`Eiter_roundIn_eq`**：给定「`roundIn` 入口上三段计数为 0」，
一拍恰数 `a*n`。`mulU` 段用 `mulU_cnt`，其余三段整块丢掉。 -/
theorem Eiter_roundIn_eq (n : ℕ)
    (hrest : ∀ (c a : ℕ) (L : List ΓH), Erest a n c (HornerPoly.roundIn a n L) = 0)
    (a c : ℕ) (L : List ΓH) :
    Eiter a n c (HornerPoly.roundIn a n L) = a * n := by
  rw [Eiter_eq_mulU_add_rest, mulU_cnt_roundIn, hrest c a L, Nat.add_zero]

/-- `Erest = 0` 的三段分解（下一步逐段读右带形状时直接用）。 -/
theorem Erest_eq_zero_of_parts (a n c : ℕ) (X : Cfg ℕ ΓH)
    (h1 : cnt (RoundMove.roundMove c) (RoundMove.roundMoveSteps (a * n) c)
            (MulU.mulU.run (MulU.mulSteps a n) X) = 0)
    (h2 : cnt AddU.addU (AddU.addSteps (a * n) c)
            ((RoundMove.roundMove c).run (RoundMove.roundMoveSteps (a * n) c)
              (MulU.mulU.run (MulU.mulSteps a n) X)) = 0)
    (h3 : cnt (TmplReemit.tmplReemit n) (RoundMove.roundMoveSteps (a * n + c) n)
            (AddU.addU.run (AddU.addSteps (a * n) c)
              ((RoundMove.roundMove c).run (RoundMove.roundMoveSteps (a * n) c)
                (MulU.mulU.run (MulU.mulSteps a n) X))) = 0) :
    Erest a n c X = 0 := by
  unfold Erest
  rw [h1, h2, h3]

/-- **`cnt_eq_zero_of_no_danger`**：跑程内每步都非危险 ⇒ 计数为 0。
把 `Erest = 0` 归约成「逐段证明危险步不存在」。 -/
theorem cnt_eq_zero_of_no_danger (M : TM Q Γ) :
    ∀ (n : ℕ) (c : Cfg Q Γ), (∀ i < n, ¬ danger M (M.run i c)) → cnt M n c = 0
  | 0, _, _ => rfl
  | n + 1, c, h => by
    rw [cnt_succ]
    have hd : drop M c = 0 := by
      have h0 : ¬ danger M (M.run 0 c) := h 0 (Nat.succ_pos n)
      unfold drop
      exact if_neg h0
    rw [hd, Nat.add_zero]
    exact cnt_eq_zero_of_no_danger M n (M.step c) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))

/-! ## 3. 沿 `runFK` 折叠成显式式（不再需要旧的 `h`） -/

/-- **`cntFK_roundIn`**：`roundIn` 入口上，`cntFK = cntFKExp`（`hrest` 下无条件于旧 `h`）。 -/
theorem cntFK_roundIn (n : ℕ)
    (hrest : ∀ (c a : ℕ) (L : List ΓH), Erest a n c (HornerPoly.roundIn a n L) = 0) :
    ∀ (cs : List ℕ) (a : ℕ) (L : List ΓH),
      cntFK n cs a (HornerPoly.roundIn a n L) = cntFKExp n cs a
  | [], a, L => rfl
  | c :: cs, a, L => by
    show Eiter a n c (HornerPoly.roundIn a n L)
        + cntFK n cs (a * n + c)
            (HornerIter.iterStep a n c (HornerPoly.roundIn a n L))
      = a * n + cntFKExp n cs (a * n + c)
    rw [Eiter_roundIn_eq n hrest a c L, iterStep_roundIn,
      cntFK_roundIn n hrest cs (a * n + c) _]

/-- **`cntFull_uncond`**：`cntFull = 显式式`（`hrest` 下，无条件于旧 `h`）。 -/
theorem cntFull_uncond (n : ℕ)
    (hrest : ∀ (c a : ℕ) (L : List ΓH), Erest a n c (HornerPoly.roundIn a n L) = 0)
    (cs : List ℕ) (a : ℕ) (L' : List ΓH) :
    cntFull n cs a L'
      = cntFKExp n cs a
        + cnt StreamEnd.streamEnd (CoeffPerRound.accFK n cs a + n + 3)
            (CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' [])) := by
  unfold cntFull
  rw [show EvalTail.roundInT a n L' [] = HornerPoly.roundIn a n L'
      from EvalTail.roundInT_nil a n L',
    cntFK_roundIn n hrest cs a L']

/-- **`seamThenEval_count_uncond`**：`j = k - 显式式`（`hrest` 下，无条件于旧 `h`）。 -/
theorem seamThenEval_count_uncond (n : ℕ)
    (hrest : ∀ (c a : ℕ) (L : List ΓH), Erest a n c (HornerPoly.roundIn a n L) = 0)
    (cs : List ℕ) (a : ℕ) (L' : List ΓH) (k : ℕ) :
    ∃ j ≤ k,
      StreamEnd.streamEnd.run (CoeffPerRound.accFK n cs a + n + 3)
          (CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' (List.replicate k hz)))
        = TailForms.pad (List.replicate j hz) (BlankContract.evalOut n cs a L')
      ∧ j = k - (cntFKExp n cs a
            + cnt StreamEnd.streamEnd (CoeffPerRound.accFK n cs a + n + 3)
                (CoeffPerRound.runFK n cs a (EvalTail.roundInT a n L' []))) := by
  obtain ⟨j, hj, hrun, hje⟩ := seamThenEval_count_run n cs a L' k
  exact ⟨j, hj, hrun, by rw [hje, cntFull_uncond n hrest cs a L']⟩

/-! ## 4. 接口自检 -/

#check @iterStep_roundIn
#check @mulU_cnt_roundIn
#check @Eiter_roundIn_eq
#check @Erest_eq_zero_of_parts
#check @cnt_eq_zero_of_no_danger
#check @cntFK_roundIn
#check @cntFull_uncond
#check @seamThenEval_count_uncond
#print axioms Eiter_roundIn_eq
#print axioms cntFK_roundIn
#print axioms cntFull_uncond
#print axioms seamThenEval_count_uncond

end CntFullUncond
end PvsNP
