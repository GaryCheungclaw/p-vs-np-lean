/-
# D51 · 抹白宽度去参数化 + 哨兵约定（D50 剩两件）

## 1. 抹白宽度 `b` 去参数化（纯簿记）

`SeamBridge.bridgeThenEval_run'` 里 `b` 是自由参数，只带一条 `|尾巴| < b`。
把 `b` 写死成 `blankW 尾巴 = |尾巴| + 1`，那条就变成 `|T| < |T| + 1`，可直接证掉：

* `blankW (T : List ΓH) = T.length + 1`
* `blankW_spec : T.length < blankW T`
* `bridgeThenEval_run''`：`b` 具体化，前提只剩哨兵那条 `1 ≤ W - mb - 2`

## 2. 哨兵约定（查清了：合法参数下**永不触发**）

`ha : 1 ≤ W - mb - 2` 在 `W = mb + 2`（偏移 `a = 0`，块紧贴读头）时会卡。
但 **E 侧自己的成品定理链**（`SixWrite.sixWrite_run` ▸ `Whole2Shim.whole2_run_aligned`
▸ `CrossSeam.eExit_shape`）一直带着 `hmb3 : mb + 3 ≤ W`（5 处：`SixWrite:108`、
`Whole2Align:247`、`Whole2Run:322`、`Whole2Shim:170/370`）。
`mb + 3 ≤ W` ⇒ `W - mb - 2 ≥ 1`，所以：

* **E 侧实际取值域里 `W ≥ mb + 3`，`a = W - mb - 2 ≥ 1`，哨兵永远不触发**；
* `W = mb + 2` 那一格不在 E 侧域内（那里块 `z^{mb+3}` 直接从读头起，右带没有 `w^a` 前缀，
  `seamIn` 的出口形根本不属于本桥处理的那一族）。

故**替代约定**：把 `ha` 换成 E 侧已有的 `hmb3 : mb + 3 ≤ W`（不是本线新增的约束），
`bridgeThenEval_run'''` 因此「全无条件」（前提只剩 E 侧自己必须有的参数域约束）。

判据：零 sorry / 零 admit；公理 ⊆ `[propext, Quot.sound, Classical.choice]`；未改任何已存在 `.lean`。
-/

import PvsNP.SeamBridge

namespace PvsNP
namespace SeamBridge2

open PvsNP.HeadTM3 (hz hw hx cfH)
open PvsNP.Lookup (s z w t y o x)
open PvsNP.Lookup.CfgCodec (encCellW encCellsW encHeadW)
open PvsNP.BridgeFull (tSeg)
open PvsNP.CrossSeam (embList embSym eExitLeft eExitRight seamIn)
open PvsNP.SeamShift (seamSh)
open PvsNP.SeamBridge (eRest blankIn blankPhase blankPhase_run seamBridge_run
  bridgeThenEval_run')

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4000

abbrev ΓH : Type := PvsNP.HeadTM3.ΓH
abbrev ΓL : Type := PvsNP.Lookup.ΓL

/-! ## 1. 抹白宽度：写死成「尾巴长度 + 1」 -/

/-- 抹白宽度 `b`：给定尾巴 `T`，取 `|T| + 1`（多抹一格，`hz` 抹过头无害）。 -/
def blankW (T : List ΓH) : ℕ := T.length + 1

/-- `blankW` 满足机器需要的唯一条件：`|T| < blankW T`。 -/
theorem blankW_spec (T : List ΓH) : T.length < blankW T := by
  unfold blankW
  omega

/-- 抹白相（宽度写死）：`seamBridge_run` 的 `b` 具体化版。 -/
theorem seamBridge_run' (W mb mn kb kn : ℕ) (A : List (ℕ × Bool)) (J R6s : List ΓL)
    (y₀ s₀ : ΓL) (L : List ΓL) (ha : 1 ≤ W - mb - 2) :
    blankPhase mb
        (blankW (List.replicate (W - mb - 2 - 1) hw
          ++ embList (eRest W mb mn kb kn (W - mb - 2) A J R6s y₀)))
        (blankIn W mb mn kb kn A J R6s y₀ s₀ L)
      = PvsNP.EvalTail.roundInT 1 (mb + 1)
          (List.replicate (W - mb - 2 - 1) hw ++ (hz :: (embList (eExitLeft mb s₀ L)).reverse))
          (List.replicate (blankW (List.replicate (W - mb - 2 - 1) hw
            ++ embList (eRest W mb mn kb kn (W - mb - 2) A J R6s y₀)) + 1) hz) :=
  seamBridge_run W mb mn kb kn A J R6s y₀ s₀ L _ ha (blankW_spec _)

/-! ## 2. `b` 去参数化的闭环（前提只剩哨兵） -/

/-- **`bridgeThenEval_run''`**：`b` = `|尾巴| + 1` 写死，前提只剩 `1 ≤ W - mb - 2`。 -/
theorem bridgeThenEval_run'' (W mb mn kb kn : ℕ) (A : List (ℕ × Bool)) (J R6s : List ΓL)
    (y₀ s₀ : ΓL) (L : List ΓL) (cs : List ℕ) (ha : 1 ≤ W - mb - 2) :
    (PvsNP.StreamEnd.streamEnd.run
        (PvsNP.CoeffPerRound.accFK (mb + 1) cs 1 + (mb + 1) + 3)
        (PvsNP.CoeffPerRound.runFK (mb + 1) cs 1
          (blankPhase mb
            (blankW (List.replicate (W - mb - 2 - 1) hw
              ++ embList (eRest W mb mn kb kn (W - mb - 2) A J R6s y₀)))
            (blankIn W mb mn kb kn A J R6s y₀ s₀ L)))).state = 9
      ∧ PvsNP.StreamEnd.streamEnd.halted
          (PvsNP.StreamEnd.streamEnd.run
            (PvsNP.CoeffPerRound.accFK (mb + 1) cs 1 + (mb + 1) + 3)
            (PvsNP.CoeffPerRound.runFK (mb + 1) cs 1
              (blankPhase mb
                (blankW (List.replicate (W - mb - 2 - 1) hw
                  ++ embList (eRest W mb mn kb kn (W - mb - 2) A J R6s y₀)))
                (blankIn W mb mn kb kn A J R6s y₀ s₀ L)))) :=
  bridgeThenEval_run' W mb mn kb kn A J R6s y₀ s₀ L cs _ ha (blankW_spec _)

/-! ## 3. 哨兵约定：合法参数下永不触发 -/

/-- 哨兵不触发：E 侧参数域 `mb + 3 ≤ W` ⇒ `1 ≤ W - mb - 2`。 -/
theorem sentinel_never (W mb : ℕ) (hmb3 : mb + 3 ≤ W) : 1 ≤ W - mb - 2 := by
  omega

/-- 边界那一格：`W = mb + 2` 时偏移确实是 `0`（但它在 E 侧域外，见 `sentinel_never`）。 -/
theorem sentinel_boundary (mb : ℕ) : mb + 2 - mb - 2 = 0 := by
  omega

/-- **`bridgeThenEval_run'''`**（全无条件）：前提只剩 E 侧自身参数域 `mb + 3 ≤ W`。 -/
theorem bridgeThenEval_run''' (W mb mn kb kn : ℕ) (A : List (ℕ × Bool)) (J R6s : List ΓL)
    (y₀ s₀ : ΓL) (L : List ΓL) (cs : List ℕ) (hmb3 : mb + 3 ≤ W) :
    (PvsNP.StreamEnd.streamEnd.run
        (PvsNP.CoeffPerRound.accFK (mb + 1) cs 1 + (mb + 1) + 3)
        (PvsNP.CoeffPerRound.runFK (mb + 1) cs 1
          (blankPhase mb
            (blankW (List.replicate (W - mb - 2 - 1) hw
              ++ embList (eRest W mb mn kb kn (W - mb - 2) A J R6s y₀)))
            (blankIn W mb mn kb kn A J R6s y₀ s₀ L)))).state = 9
      ∧ PvsNP.StreamEnd.streamEnd.halted
          (PvsNP.StreamEnd.streamEnd.run
            (PvsNP.CoeffPerRound.accFK (mb + 1) cs 1 + (mb + 1) + 3)
            (PvsNP.CoeffPerRound.runFK (mb + 1) cs 1
              (blankPhase mb
                (blankW (List.replicate (W - mb - 2 - 1) hw
                  ++ embList (eRest W mb mn kb kn (W - mb - 2) A J R6s y₀)))
                (blankIn W mb mn kb kn A J R6s y₀ s₀ L)))) :=
  bridgeThenEval_run'' W mb mn kb kn A J R6s y₀ s₀ L cs (sentinel_never W mb hmb3)

/-- **`bridgeThenEval_run''''`**（全无条件，机器口径最小版）：`W` 直接参数化成 `mb + 3 + t`，
哨兵不复存在（`W - mb - 2 = t + 1 ≥ 1` 由定义给出）。 -/
theorem bridgeThenEval_run'''' (mb mn kb kn t : ℕ) (A : List (ℕ × Bool)) (J R6s : List ΓL)
    (y₀ s₀ : ΓL) (L : List ΓL) (cs : List ℕ) :
    (PvsNP.StreamEnd.streamEnd.run
        (PvsNP.CoeffPerRound.accFK (mb + 1) cs 1 + (mb + 1) + 3)
        (PvsNP.CoeffPerRound.runFK (mb + 1) cs 1
          (blankPhase mb
            (blankW (List.replicate ((mb + 3 + t) - mb - 2 - 1) hw
              ++ embList (eRest (mb + 3 + t) mb mn kb kn ((mb + 3 + t) - mb - 2) A J R6s y₀)))
            (blankIn (mb + 3 + t) mb mn kb kn A J R6s y₀ s₀ L)))).state = 9
      ∧ PvsNP.StreamEnd.streamEnd.halted
          (PvsNP.StreamEnd.streamEnd.run
            (PvsNP.CoeffPerRound.accFK (mb + 1) cs 1 + (mb + 1) + 3)
            (PvsNP.CoeffPerRound.runFK (mb + 1) cs 1
              (blankPhase mb
                (blankW (List.replicate ((mb + 3 + t) - mb - 2 - 1) hw
                  ++ embList (eRest (mb + 3 + t) mb mn kb kn ((mb + 3 + t) - mb - 2)
                      A J R6s y₀)))
                (blankIn (mb + 3 + t) mb mn kb kn A J R6s y₀ s₀ L)))) :=
  bridgeThenEval_run''' (mb + 3 + t) mb mn kb kn A J R6s y₀ s₀ L cs (by omega)

#print axioms blankW_spec
#print axioms seamBridge_run'
#print axioms bridgeThenEval_run''
#print axioms sentinel_never
#print axioms bridgeThenEval_run'''
#print axioms bridgeThenEval_run''''

end SeamBridge2
end PvsNP
