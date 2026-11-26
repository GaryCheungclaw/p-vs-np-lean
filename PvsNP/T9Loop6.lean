import PvsNP.T9Loop5

/-!
# T9 · 总装第六批：搬段机 `segMove` —— `oneStep ▸ roundTM` 那一缝

## 缝在哪（量过的，不是照注释写的）

`PvsNP/T9Loop4.lean` 的 `oneStepOut_right_shape` 与 `roundIn_right` 并排放：

```
oneStep 出口： X │ s │ ⟨cell m⟩ │ B │ s │ src │ R6        （B = 格块，src = encU k）
roundIn 入口： X │ s │ ⟨cell m⟩ │      s │ src │ R₂
```

`X = roundMid W m`，`cell m = encCellW W m`，`B = encCellsW W A'`（`A' = A ++ [(a,false);(k,true)]`），
`src = encU k = o^(k+1) z`。

`oneStepOut_ne_roundIn_right` 说这两条带子**全参数全称**拼不上：`B` 夹在镜像格与 `s` 之间。
本文件造一台机器把 `s │ src` 这一段搬到镜像格右边（= 把 `B` 与 `s│src` **对调**）。

## 关键实测：这一缝**不需要空白**，是纯置换（`#eval` 见下）

* `W = 5, q = 1, m = 2, k = 1, a = 3, v = 2, A = []`，`oneStepOut.right` 长 **24**：
  `o z w w │ s │ o o o z w │ o o o o z │ o o x w w │ s │ o o z`
  （`|B| = 10 = W·2`，`|s::src| = 4 = k+3`）
* 目标 `roundIn 5 2 1 [] []` 长 **14**，`R₂` 取 `B` 后总长 **24** —— **一模一样**。
* 所以搬段机是**置换**：符号一个不多、一个不少、带长逐字不变（**空白需求 = 0**）。
  ⚠ 这与「重复利用右边已有的空白」的设想不同：右边是 `R6`（任意内容），**不能**当草稿纸；
  把 `B` 往右挪也挪不动（会压 `R6`）。唯一出路是**原地对调**（循环移位）。

* `A = [(0,false)]` 时 `W = 6, k = 3`：`oneStepOut.right` 长 **36**，`|B| = 18 = W·3`，`|s::src| = 6`。

## 做法：原地左旋（只需要一个临时记号，用 7 号字母表里没用到的 `y`）

`y = 5`、`t = 6` 在这片带子上一个都没有（`encCellsW` 只出 `o/z/w/x`，`encU` 只出 `o/z`），
所以 `y` 可以当临时记号，跑完擦掉（写成原来的 `z` / `o`）。

1. 槽 0 首格写 `y`（回程地标），右走 `2W+1` 到区首（`B` 的第一格）；
2. 右走 `|B|` 到 `src` 的 `s`，跨过去，右走 `k+1` 到 `src` 的终止 `z`，写成 `y`（区尾地标）；
3. 左走 `n`（`n = |B| + k + 2`，= 区里除终止 `z` 外的格子数）回区首；
4. 重复 `|B|` 次「区左旋一格」（区 = `B ++ [s] ++ o^(k+1)`，`n` 格，`y` 永远在区外）：
   右走 `n-1`（读首符号）、左走 `n`（边走边写）；
   左旋 `|B|` 次后区 = `s :: o^(k+1) :: B`；
5. 右走 `n` 回到 `y`，写回 `z`；左走 `2W+1+n` 回槽 0，写回 `o`，接受。

出口逐字 = 入口把 `B` 与 `s│src` 对调，**带长逐字不变**。

判据：零 sorry、零 `admit`、零新公理（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace T9E

open PvsNP Lookup Lookup.CfgCodec

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 100000

/-! ## 0. 实测（先把形状量清楚） -/

-- `oneStep` 出口带子（`W=5,q=1,m=2,k=1,a=3,v=2,A=[]`）：长 24，
-- `o z w w │ s │ o o o z w │ o o o o z │ o o x w w │ s │ o o z`
#eval (PvsNP.StepB.oneStepOut 5 1 2 1 3 2 [] [] []).right
-- 目标 `roundIn 5 2 1 [] []`：长 14（`R₂` 取格块后总长 24 = 与上面逐字相同）
#eval (PvsNP.T9C.roundIn 5 2 1 [] []).right.length
#eval ((PvsNP.StepB.oneStepOut 5 1 2 1 3 2 [] [] []).right.length,
       ((PvsNP.T9C.roundIn 5 2 1 [] []).right ++
          (PvsNP.Lookup.CfgCodec.encCellsW 5 [(3, false), (1, true)])).length)
-- `A = [(0,false)]`、`W = 6`、`k = 3`：长 36，格块 18（3 格）
#eval ((PvsNP.StepB.oneStepOut 6 1 2 3 4 2 [(0,false)] [] []).right.length,
       (PvsNP.Lookup.CfgCodec.encCellsW 6 [(0, false), (4, false), (3, true)]).length)
-- 这片带子上有没有 `y`（`y = 5`）？
#eval (((PvsNP.StepB.oneStepOut 5 1 2 1 3 2 [] [] []).right).filter (· = 5),
       ((PvsNP.StepB.oneStepOut 6 1 2 3 4 2 [(0,false)] [] []).right).filter (· = 5))

end T9E
end PvsNP
