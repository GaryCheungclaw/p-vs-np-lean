import PvsNP.RoundDrv
import PvsNP.RearmCount

/-!
# 一整圈（`RoundFull`）：`patchSymFrom → setStateFrom → resetTM → rearm^(q')`

起点 `c7d8bba`（只**新增**，不动任何已绿件）。

## 一条整圈，四段的接缝

```
入口（读头在 `hs`，左带 = 状态段，右带 = 模拟区 ++ hm :: 参数区 ++ hz :: rest）

① patchSymFrom        t1 步   PS.pre  ─► PS.halt
   改模拟区符号（`v/u` 头格 → `g'/u`），左带 `stateIn n q q'` 逐字不动
② setStateFrom        t2 步   SSt.s0  ─► SSt.done
   状态段 `stateIn n q q' ─► stateOut n q q'`，右带（模拟区 + 参数区）逐字不动
③ resetTM（复位）      1 步    RSt.arm ─► RSt.done
   纯状态改名，带子一格不动
④ rearmTM `q'` 程 + 1 程   chainSteps 0 q' q' + (2q' + 2q' + 9) 步
   `stateOut n q q' ─► stateIn (n+q-q') q' q'`，右带逐字不动
```

## 出口 = 入口同形（`roundFull_shape`）

出口左带是 `stateIn (n+q-q') q' q'`，**逐字**是同一族：

```
stateIn (n+q-q') q' q' = hz :: hw^q' ++ hz :: ho^(q'+1) ++ hz^(n+q-q')
```

带长也相等（`(n+q-q') + q' + q' + 3 = n + q + q' + 3`，`stateIn_length`）。
右带 = ① 之后的模拟区 + 参数区，②③④ 全程**逐字不动**（`roundFull_right_stable`）。
也就是说：**下一回合照同一布局读，只需要把状态段换成新索引**。

## 未覆盖（下一棒的活，写清楚）

* **真一台机器**：`TM.seq` 只接得动「前段沿途不停机」的两台机（`seq_run_accept_from'`）。
  本文件给了 ①② 的真串接（`roundFull_patch_stateTM`，把 noHalt 当参数收进来如实标注），
  ①②③ 与 ④ 还差两件：
  1. **沿途 noHalt 的传递**：①→② 复合机沿途「不落 `Sum.inl PS.halt`、不落 `Sum.inr SSt.done`」
     要由 `seq_run_inl_from` / `seq_run_inr` 把两段的 noHalt 拆到每一步去证（机械活，本文件没做）；
  2. **重排环的真机器**：`RearmCount.chainCfg` 是「`run` 的嵌套 + 程间零步复位」的记账，
     不是一个 `TM`；真要一台机要么把 `RS.halt` 加一个「原地回 `RS.arm`」（每程多 1 步），
     要么把 `markTM` 那套读数环接成主控（`RearmCount` 文末的配方）。
     步数差也就正好是每程那 `+1`。
* 参数区 `g' / d` 的生成（查表产物）仍不在这里；本文件只证明它整圈不变。

零 sorry、零 admit。
-/

set_option autoImplicit false

namespace PvsNP
namespace RoundFull

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.StepUniformH
open PvsNP.UniformStep
open PvsNP.UniformState
open PvsNP.UniformState.SetStateFrom
open PvsNP.RoundDrv
open PvsNP.RearmCount

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-! ## 1. 一整圈：四段的接续（一条合取，接缝逐字） -/

/-- **一整圈**（四段各给等式，接缝上的带子逐字相同）：

* ① `patchSymFrom`：`t1 = 2|模拟区| + 2(W+g'+q'+5) + 2|vsL| + 2W + 10`
* ② `setStateFrom`：`t2 = 2q' + 2q + 12`
* ③ `resetTM`：`1`
* ④ `rearmTM` 连程：`q'` 次 `hw` 程 + 1 次 `hz` 程（程间复位记账见 `chainCfg`）

入口左带 `stateIn n q q'`、右带 `模拟区(v,u) ++ hm :: 参数区 ++ hz :: rest`；
出口左带 `stateIn (n+q-q') q' q'`，右带只有 ① 改过（模拟区两格换符号），②③④ 逐字不动。 -/
theorem roundFull_run (W g' q q' v u : ℕ) (vsL vsR : List ℕ) (n : ℕ) (rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g') (hq1 : 1 ≤ q')
    (hn : 1 ≤ n) (hc : q' ≤ n + q) :
    (patchSymFrom.run
        (2 * (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
          + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10)
      ⟨PS.pre, stateIn n q q', hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
      = ⟨PS.halt, stateIn n q q', hs,
        cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩)
    ∧ (setStateFrom.run (2*q' + 2*q + 12)
      ⟨SSt.s0, stateIn n q q', hs,
        cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
      = ⟨SSt.done, stateOut n q q', hs,
        cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩)
    ∧ (resetTM.run 1
        ⟨RSt.arm, stateOut n q q', hs,
          cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
            ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
      = ⟨RSt.done, stateOut n q q', hs,
          cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
            ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩)
    ∧ ((PvsNP.RearmH.rearmTM hz).run (2*q' + 2*q' + 9)
        (chainCfg 0 q' (n + q)
          (cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
            ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)) q')
      = ⟨PvsNP.RearmH.RS.halt, stateIn (n+q-q') q' q', hs,
          cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
            ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩) :=
  ⟨round_patch W g' q q' v u vsL vsR n rest hW hWg hv hg1 hq1,
   round_state W g' q q' v u vsL vsR n rest hn hq1,
   resetTM_run _ _ _,
   rearmFromParam_run W g' q' q' n q Dir.right _ rest hq1 hc⟩

/-! ## 2. 出口 = 入口同形 -/

/-- **同形**：出口左带 `stateIn (n+q-q') q' q'` 是入口同族（索引 `(n,q) ↦ (n+q-q', q'… )`
的写法见 `stateIn_nf`），且**带长不变**。 -/
theorem roundFull_shape (n q q' : ℕ) (hc : q' ≤ n + q) :
    stateIn (n+q-q') q' q'
        = hz :: (List.replicate q' hw ++ hz :: (List.replicate (q'+1) ho
            ++ List.replicate (n+q-q') hz))
      ∧ (stateIn (n+q-q') q' q').length = (stateIn n q q').length :=
  ⟨stateIn_nf _ _ _, by rw [stateIn_length, stateIn_length]; omega⟩

/-- **右带全程稳定**：②③④ 三段一格不碰（模拟区 + 参数区逐字）。 -/
theorem roundFull_right_stable (W g' q q' u : ℕ) (vsL vsR : List ℕ) (n : ℕ)
    (rest : List ΓH) (hn : 1 ≤ n) (hq1 : 1 ≤ q') :
    (setStateFrom.run (2*q' + 2*q + 12)
        ⟨SSt.s0, stateIn n q q', hs,
          cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
            ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩).right
      = cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)
    ∧ (resetTM.run 1
        ⟨RSt.arm, stateOut n q q', hs,
          cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
            ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩).right
      = cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest) := by
  refine ⟨?_, ?_⟩
  · rw [stateSeg_run (n := n) (q := q) (q' := q') hn hq1]
  · rw [resetTM_run]

/-! ## 3. 步数账 -/

/-- 一整圈的机器步数：`t1 + t2 + 1 + (Σ 前 q'' 程 + 末程)`。 -/
def roundSteps (W g' q q' v u : ℕ) (vsL vsR : List ℕ) (q'' : ℕ) : ℕ :=
  (2 * (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
      + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10)
    + (2*q' + 2*q + 12) + 1 + (chainSteps 0 q' q'' + (2*q'' + 2*q' + 9))

/-- **粗界**：整圈 ≤ `t1 + t2 + 1 + (q''+1) * (2q'' + 2q' + 9)`。 -/
theorem roundSteps_le (W g' q q' v u : ℕ) (vsL vsR : List ℕ) (q'' : ℕ) :
    roundSteps W g' q q' v u vsL vsR q''
      ≤ (2 * (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
          + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10)
        + (2*q' + 2*q + 12) + 1 + (q''+1) * (2*q'' + 2*q' + 9) := by
  have h := rearmMany_total_le 0 q'' q'
  rw [show 2*(0+q'') + 2*q' + 9 = 2*q'' + 2*q' + 9 from by omega] at h
  unfold roundSteps
  omega

/-! ## 4. 真串接（①② 两台机，`TM.seq`；noHalt 当参数如实收进来） -/

/-- **①② 真串接**：`patchSymFrom.seq setStateFrom`（状态空间 `PS ⊕ SSt`，空白都是 `hz`）。
前段 `t1` 步落在 `PS.halt`（`patchSymFrom.accept = reject = PS.halt`），
`seq` 花 **1 步**原地交接给 `SSt.s0`，后段 `t2` 步落在 `SSt.done`。

前提两条 noHalt（这就是真机器化唯一缺的料，本文件把它们**摆在明面上**当参数）：
① `patchSymFrom` 沿途不落 `PS.halt`；② `setStateFrom` 沿途不落 `SSt.done`。 -/
theorem roundFull_patch_stateTM (W g' q q' v u : ℕ) (vsL vsR : List ℕ) (n : ℕ)
    (rest : List ΓH)
    (h1nh : ∀ i < (2 * (cellsOf W vsL ++ headcell W v ++ cell W u
            ++ cellsOf W vsR).length
          + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10),
        (patchSymFrom.run i
          ⟨PS.pre, stateIn n q q', hs,
            cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
              ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩).state ≠ PS.halt)
    (h2nh : ∀ i < (2*q' + 2*q + 12),
        (setStateFrom.run i
          ⟨SSt.s0, stateIn n q q', hs,
            cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
              ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩).state ≠ SSt.done)
    (hn : 1 ≤ n) (hq1 : 1 ≤ q')
    (hrun1 : patchSymFrom.run
        (2 * (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
          + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10)
      ⟨PS.pre, stateIn n q q', hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
      = ⟨PS.halt, stateIn n q q', hs,
        cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩) :
    (patchSymFrom.seq setStateFrom).run
        ((2 * (cellsOf W vsL ++ headcell W v ++ cell W u
            ++ cellsOf W vsR).length
          + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10)
          + 1 + (2*q' + 2*q + 12))
      ⟨Sum.inl PS.pre, stateIn n q q', hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
      = ⟨Sum.inr SSt.done, stateOut n q q', hs,
        cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩ := by
  have hmain := TM.seq_run_accept_from' (M := patchSymFrom) (N := setStateFrom) rfl
    ⟨PS.pre, stateIn n q q', hs,
      cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
        ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
    ⟨PS.halt, stateIn n q q', hs,
      cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
        ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
    hrun1 (fun i hi => ⟨h1nh i hi, h1nh i hi⟩) rfl (2*q' + 2*q + 12)
    (fun i hi => ⟨h2nh i hi, h2nh i hi⟩)
  have hmain' :
      (patchSymFrom.seq setStateFrom).run
          ((2 * (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
            + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10)
            + 1 + (2*q' + 2*q + 12))
        ⟨Sum.inl PS.pre, stateIn n q q', hs,
          cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
            ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
        = ⟨Sum.inr (setStateFrom.run (2*q' + 2*q + 12)
              ⟨SSt.s0, stateIn n q q', hs,
                cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
                  ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩).state,
            (setStateFrom.run (2*q' + 2*q + 12)
              ⟨SSt.s0, stateIn n q q', hs,
                cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
                  ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩).left,
            (setStateFrom.run (2*q' + 2*q + 12)
              ⟨SSt.s0, stateIn n q q', hs,
                cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
                  ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩).head,
            (setStateFrom.run (2*q' + 2*q + 12)
              ⟨SSt.s0, stateIn n q q', hs,
                cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
                  ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩).right⟩ := hmain
  rw [stateSeg_run n q q' hn hq1] at hmain'
  exact hmain'

/-! ## 5. 缺口（下一棒的活，逐条） -/

/-- **复位步的账**：`chainCfg` 把程间的相位复位记成**零步**。真机器化（给 `RS.halt`
加一步「原地回 `RS.arm`」）后每程 +1，前 `q''` 程的步数 ≤ `q'' * (2q'' + 2q' + 10)`。 -/
theorem chainSteps_add_reset_le (q' q'' : ℕ) :
    chainSteps 0 q' q'' + q'' ≤ q'' * (2*q'' + 2*q' + 10) := by
  have h := chainSteps_le 0 q' q''
  rw [show 2*(0+q'') + 2*q' + 9 = 2*q'' + 2*q' + 9 from by omega] at h
  calc chainSteps 0 q' q'' + q''
      ≤ q'' * (2*q'' + 2*q' + 9) + q'' := Nat.add_le_add_right h _
    _ = q'' * (2*q'' + 2*q' + 10) := by ring

/-- **①③④ 的机器化缺口（写清楚）**：`chainCfg` 不是一台 `TM` —— 它把 `q''` 次
`rearmTM hw` 的 `run` 嵌套起来、程间复位零步。要一台真机器:
要么给 `RS.halt` 加一步「原地回 `RS.arm`」（每程 +1，账见 `chainSteps_add_reset_le`），
要么把 `markTM` 读数环接成主控（`RearmCount` 文末的配方）。 -/
theorem roundFull_machine_gap (q' q'' : ℕ) :
    chainSteps 0 q' q'' + q'' ≤ q'' * (2*q'' + 2*q' + 10) :=
  chainSteps_add_reset_le q' q''

/-! ## 6. 实例（`decide` 真跑的参数） -/

/-- 例（整圈，`W = 4, g' = 1, q = 0, q' = 1, v = u = 0, n = 1`；`vsL = vsR = rest = []`）：
① 补符号（56 步；参数区 `hw^4 ho hw ho hw ho hw ho` 逐字不动）。 -/
theorem demo_round_one_patch :
    patchSymFrom.run 56
      ⟨PS.pre, stateIn 1 0 1, hs,
        cellsOf 4 [] ++ headcell 4 0 ++ cell 4 0 ++ cellsOf 4 []
          ++ hm :: (pRegion 4 1 1 Dir.right ++ hz :: [])⟩
      = ⟨PS.halt, stateIn 1 0 1, hs,
        cellsOf 4 [] ++ cell 4 1 ++ headcell 4 0 ++ cellsOf 4 []
          ++ hm :: (pRegion 4 1 1 Dir.right ++ hz :: [])⟩ :=
  (roundFull_run 4 1 0 1 0 0 [] [] 1 [] (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)).1

/-- 例的出口（从上面那条合取的第四项取出来）：`stateOut 1 0 1` 经 `q'' = 1` 程后逐字
`stateIn 0 1 1`，右带 `[cell 1 4, headcell 0 4] ++ hm :: 参数区 ++ hz` 不动。 -/
theorem demo_round_one_out :
    ((PvsNP.RearmH.rearmTM hz).run (2*1 + 2*1 + 9)
      (chainCfg 0 1 (1 + 0)
        (cellsOf 4 [] ++ cell 4 1 ++ headcell 4 0 ++ cellsOf 4 []
          ++ hm :: (pRegion 4 1 1 Dir.right ++ hz :: [])) 1)).left
      = stateIn 0 1 1 := by
  rw [(roundFull_run 4 1 0 1 0 0 [] [] 1 [] (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)).2.2.2]

/-- 同形小例：`stateIn 0 1 1 = [hz, hw, hz, ho, ho]` 的具体形，带长与入口带同。 -/
theorem demo_shape_one :
    stateIn 0 1 1 = hz :: (hw :: (hz :: (ho :: (ho :: []))))
      ∧ (stateIn 0 1 1).length = (stateIn 1 0 1).length := by
  refine ⟨?_, (roundFull_shape 1 0 1 (by omega)).2⟩
  decide

end RoundFull
end PvsNP

#print axioms PvsNP.RoundFull.roundFull_run
#print axioms PvsNP.RoundFull.roundFull_shape
#print axioms PvsNP.RoundFull.roundFull_right_stable
#print axioms PvsNP.RoundFull.roundSteps_le
#print axioms PvsNP.RoundFull.roundFull_patch_stateTM
#print axioms PvsNP.RoundFull.chainSteps_add_reset_le
#print axioms PvsNP.RoundFull.roundFull_machine_gap
#print axioms PvsNP.RoundFull.demo_round_one_patch
#print axioms PvsNP.RoundFull.demo_round_one_out
#print axioms PvsNP.RoundFull.demo_shape_one
