import PvsNP.RoundMove

/-!
# D10：`n` 模板重发机 `tmplReemit`

D9 的 `hornerRound_full_run` 把一轮算完，终点是 `roundOut`：

```
cfH 9 (hz :: hz^{a+n+1} ++ L) (hw^{a*n+c} ++ [hz])
```

下一轮 `roundIn (a*n+c) n L'` 需要右边是

```
hw^{a*n+c} ++ hx :: hw^n ++ [hz]
```

`addU` 的出口恰好把「块尾 `hz` 之后」全截掉了（`addU_run` 的右带**正好**是
`hw^{p+q} ++ [hz]`），所以模板**不能**留在产物右边，必须在两轮之间补回来：
把块尾空白改写成 `hx`、再吐 `n` 格 `hw`、左行回到块首、状态置 `0`。

这和 D9 的 `roundMove` 是同一台机（`c` 位换成模板宽度 `n`），本文件把它
起个名字并证「`roundOut` → 下一轮 `roundIn`」这条转接引理。

## 形状（钉死）

* 入口（`roundOut` 的右带形）：`cfH 9 (hz :: P') (hw^m ++ [hz])`；
* 出口（下一轮 `roundIn` 的右带形）：`cfH 0 (hz :: P') (hw^m ++ (hx :: hw^n ++ [hz]))`。

## 步数

`tmplReemitSteps m n = 2*(m + n) + 4`（同 `roundMoveSteps`，线性）。

## 判据

零 sorry、零 admit；公理 ⊆ `[propext, Quot.sound]`。
-/

namespace PvsNP
namespace TmplReemit

open PvsNP.HeadTM3

/-- `n` 模板重发机：一轮算完后把模板 `hx :: hw^n` 重新插回块尾。 -/
def tmplReemit (n : ℕ) : TM ℕ ΓH := RoundMove.roundMove n

/-- 步数：`2*(m + n) + 4`（`m` = 当前 acc 块宽度）。 -/
def tmplReemitSteps (m n : ℕ) : ℕ := RoundMove.roundMoveSteps m n

theorem tmplReemitSteps_eq (m n : ℕ) : tmplReemitSteps m n = 2 * (m + n) + 4 := rfl

/-- **`tmplReemit_run`**（逐字）：`hw^m ++ [hz]` → `hw^m ++ hx :: hw^n ++ [hz]`。 -/
theorem tmplReemit_run (m n : ℕ) (P' : List ΓH) :
    (tmplReemit n).run (tmplReemitSteps m n)
        (cfH 9 (hz :: P') (List.replicate m hw ++ [hz]))
      = cfH 0 (hz :: P')
          (List.replicate m hw ++ (hx :: (List.replicate n hw ++ [hz]))) :=
  RoundMove.roundMove_run m n P'

/-- **两轮转接**：`roundOut a n c L` 经模板重发 = 下一轮 `roundIn (a*n+c) n L'`。 -/
theorem tmplReemit_roundOut (a n c : ℕ) (L : List ΓH) :
    (tmplReemit n).run (tmplReemitSteps (a*n+c) n)
        (HornerPoly.roundOut a n c L)
      = HornerPoly.roundIn (a*n+c) n
          (hz :: (List.replicate (a+n+1) hz ++ L)) := by
  simp [HornerPoly.roundOut, HornerPoly.roundIn, tmplReemit, tmplReemitSteps,
    RoundMove.roundMove_run]

/-! ## `decide` 小例（真跑） -/

theorem tmplReemit_run_0_0 :
    (tmplReemit 0).run (tmplReemitSteps 0 0) (cfH 9 [hz] [hz])
      = cfH 0 [hz] [hx, hz] := by decide

theorem tmplReemit_run_1_1 :
    (tmplReemit 1).run (tmplReemitSteps 1 1) (cfH 9 [hz] [hw, hz])
      = cfH 0 [hz] [hw, hx, hw, hz] := by decide

theorem tmplReemit_run_2_2 :
    (tmplReemit 2).run (tmplReemitSteps 2 2) (cfH 9 [hz] [hw, hw, hz])
      = cfH 0 [hz] [hw, hw, hx, hw, hw, hz] := by decide

end TmplReemit
end PvsNP
