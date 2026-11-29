import PvsNP.TmplReemit

/-!
# D10：`polyEval` 迭代骨架 —— 一拍 = 一轮 + 模板重发

D9 的 `hornerRound_full_run` 把「`mulU → roundMove → addU`」串成一拍；
本文件把「一拍 + `n` 模板重发」串成**迭代的一拍** `iterStep`，并给

* `hornerIterStep_run`：前提只在入口形 `roundIn a n L`，出口是下一轮的
  `roundIn (a*n+c) n (hz :: hz^{a+n+1} ++ L)`（左带 `hz` 前缀**参数化**，不硬编码）；
* `runK_run`（有余量才做）：`K` 轮闭式接口，`hz` 前缀按 `accK`/`hzPrefixK`
  递归累积。

## 一拍

```
roundIn a n L
  -- mulU (mulSteps a n)
  → mulOut a n L
  -- roundMove c (roundMoveSteps (a*n) c)
  → addIn a n c L
  -- addU (addSteps (a*n) c)
  → roundOut a n c L
  -- tmplReemit n (roundMoveSteps (a*n+c) n)
  → roundIn (a*n+c) n (hz :: hz^{a+n+1} ++ L)
```

一拍步数 `iterStepSteps a n c = mulSteps a n + roundMoveSteps (a*n) c
+ addSteps (a*n) c + roundMoveSteps (a*n+c) n`（仍由乘法段二次方主导）。

## 判据

零 sorry、零 admit；公理 ⊆ `[propext, Quot.sound]`（`Classical.choice` 沿用 `mulU_run`）。
-/

namespace PvsNP
namespace HornerIter

open PvsNP.HeadTM3
open PvsNP.HornerPoly (roundIn roundOut addIn mulOut)

/-- 一拍的名义步数（四段直线相加）。 -/
def iterStepSteps (a n c : ℕ) : ℕ :=
  MulU.mulSteps a n + RoundMove.roundMoveSteps (a*n) c
    + AddU.addSteps (a*n) c + RoundMove.roundMoveSteps (a*n+c) n

/-- 迭代的一拍：输入按 `roundIn` 形解释，输出按下一轮 `roundIn` 形给出。 -/
def iterStep (a n c : ℕ) (X : Cfg ℕ ΓH) : Cfg ℕ ΓH :=
  (TmplReemit.tmplReemit n).run (RoundMove.roundMoveSteps (a*n+c) n)
    (AddU.addU.run (AddU.addSteps (a*n) c)
      ((RoundMove.roundMove c).run (RoundMove.roundMoveSteps (a*n) c)
        (MulU.mulU.run (MulU.mulSteps a n) X)))

/-- **`hornerIterStep_run`**：一拍把 `roundIn a n L` 送到下一轮的入口形。 -/
theorem hornerIterStep_run (a n c : ℕ) (L : List ΓH) :
    iterStep a n c (roundIn a n L)
      = roundIn (a*n+c) n (hz :: (List.replicate (a+n+1) hz ++ L)) := by
  unfold iterStep
  rw [RoundMove.hornerRound_full_run]
  exact TmplReemit.tmplReemit_roundOut a n c L

/-! ## `K` 轮接口（累计形，参数化累积） -/

/-- 第 `k` 轮之后的 acc（`a_{j+1} = a_j * n + c`）。 -/
def accK (n c : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a => accK n c k (a*n+c)

/-- 第 `k` 轮之后的左带 `hz` 前缀（相对原左带 `L`），最近一轮的层在最外面。 -/
def hzPrefixK (n c : ℕ) : ℕ → ℕ → List ΓH
  | 0, _ => []
  | k+1, a =>
      hz :: (List.replicate (accK n c k a + n + 1) hz ++ hzPrefixK n c k a)

/-- `K` 拍串联。 -/
def runK (n c : ℕ) : ℕ → ℕ → Cfg ℕ ΓH → Cfg ℕ ΓH
  | 0, _, X => X
  | k+1, a, X => runK n c k (a*n+c) (iterStep a n c X)

/-- `K` 拍的名义总步数。 -/
def iterStepsK (n c : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, a => iterStepSteps a n c + iterStepsK n c k (a*n+c)

/-- 层拼接：`k` 轮前缀（从 `a*n+c` 起）再接上第一轮的 `hz` 层 = `k+1` 轮前缀。 -/
theorem hzPrefixK_layer (n c : ℕ) (k a : ℕ) :
    hzPrefixK n c k (a*n+c) ++ (hz :: List.replicate (a+n+1) hz)
      = hzPrefixK n c (k+1) a := by
  induction k generalizing a with
  | zero => simp [hzPrefixK, accK]
  | succ k ih =>
    simp only [hzPrefixK, List.cons_append, List.append_assoc]
    rw [ih]
    rfl

/-- **`runK_run`**：`K` 轮从 `roundIn a n L` 出发，落在
`roundIn (accK K a) n (hzPrefixK K a ++ L)`——入口前提只有入口形，左带前缀全参数化。 -/
theorem runK_run (K a n c : ℕ) (L : List ΓH) :
    runK n c K a (roundIn a n L)
      = roundIn (accK n c K a) n (hzPrefixK n c K a ++ L) := by
  induction K generalizing a L with
  | zero => simp [runK, accK, hzPrefixK]
  | succ k ih =>
    show runK n c k (a*n+c) (iterStep a n c (roundIn a n L))
      = roundIn (accK n c (k+1) a) n (hzPrefixK n c (k+1) a ++ L)
    rw [hornerIterStep_run]
    rw [ih (a*n+c) (hz :: (List.replicate (a+n+1) hz ++ L))]
    rw [← List.cons_append, ← List.append_assoc]
    rw [hzPrefixK_layer]
    rfl

end HornerIter
end PvsNP
