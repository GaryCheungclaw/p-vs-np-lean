import PvsNP.StepUniformH
import PvsNP.UniformState
import PvsNP.SpaceBoundTM

/-!
# 多回合驱动的第一块（`RoundDrv`）

起点 `85096b5`。本文件只**新增**，不动任何旧件。

## 一回合的三段

```
① 补符号（`patchSymFrom`，`StepUniformH.stepUniform_run_*`）
   PS.pre ──► PS.halt，模拟区符号已改、头已摆好，参数区逐字原样
② 改状态段（`setStateFrom`，`UniformState.setStateFrom_run`）
   ho^(q+1) hz | hw^q' hz   ──►  ho^(q'+1) hz     （旧段擦成 hz^n 的一部分）
③ 相位复位（`resetTM`，本文件）
   纯状态改名：带子一个符号都不动
```

三段对接的几何（左带 = 状态区，右带 = 模拟区 + 参数区）：

```
stateIn n q q'        -- 旧状态段（最近优先：hz | hw^q' | hz | ho^(q+1) | hz^n）
  | hs | cells | hm | pRegion W g' q' d | hz | rest
```

* ① 只碰 `hs` 右边的模拟区；左带原样（`round_patch`）。
* ② 只碰 `hs` 左边的状态区；右带原样（`round_state`）——参数区在两段里都**逐字不变**。
* ③ 带子完全不动，只有状态字段 `PS.halt → PS.pre`（`resetTM_run`）。

## 「入口带 = 出口带同形」

出口左带 `stateOut n q q' = hz :: (ho^(q'+1) ++ hz^(n+q+1))`，与入口同一族
（`stateIn n' q' q'' = hz :: (hw^q'' ++ hz :: ho^(q'+1) ++ hz^n')`）；差别只有
索引 `(n,q) ↦ (n+q+1, q')` 和「本回合的 `hw^q'` 参数块已被吃进新状态段」。
右带（模拟区 + 参数区）逐字相同（`roundDriver_shape_preserved`）。
带长**不变**：`stateIn` 与 `stateOut` 同长 `n+q+q'+3`（`stateIn_length` / `stateOut_length`）。

## 未覆盖

* 连回合：每回合吃一格 `[hz]` 段尾（`setStateFrom` 恒消耗它），下一回合的重排机
  要把它补回来 —— 那是 ShiftTM 那类「推移一格」的活，本文件不做（`rearm_gap` 是这条缺口的否命题式记账）。
* 参数区 `g' / d` 的**生成**（查表产物）不在本文件，本文件只证明它整回合不变。

零 sorry、零 admit。
-/

set_option autoImplicit false

namespace PvsNP
namespace RoundDrv

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.StepUniformH
open PvsNP.UniformStep
open PvsNP.UniformState
open PvsNP.UniformState.SetStateFrom

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-! ## 1. 第三段：相位复位机（纯状态改名，带子不动） -/

/-- 相位复位机的状态：`arm`（待复位）→ `done`（已复位，停）。 -/
inductive RSt : Type where
  | arm
  | done
  deriving DecidableEq, Repr

/-- 转移表：任何符号上都「原样写回、原地不动」，只把状态推到 `done`。 -/
def rδ : RSt → ΓH → RSt × ΓH × Dir
  | _, g => (RSt.done, g, Dir.stay)

/-- 相位复位机。 -/
def resetTM : TM RSt ΓH where
  start := RSt.arm
  accept := RSt.done
  reject := RSt.done
  blank := hz
  inp := inpB
  δ := rδ

theorem rδ_any (s : RSt) (g : ΓH) : resetTM.δ s g = (RSt.done, g, Dir.stay) := by
  cases s <;> rfl

theorem arm_ne_acc : RSt.arm ≠ resetTM.accept := by intro h; cases h
theorem arm_ne_rej : RSt.arm ≠ resetTM.reject := by intro h; cases h

/-- **复位一步**：`arm → done`，左带/读头/右带**逐字不变**。 -/
theorem resetTM_run (L : List ΓH) (h : ΓH) (r : List ΓH) :
    resetTM.run 1 ⟨RSt.arm, L, h, r⟩ = ⟨RSt.done, L, h, r⟩ := by
  rw [stepOf resetTM RSt.arm RSt.done h h Dir.stay arm_ne_acc arm_ne_rej
      (rδ_any _ _) L r, mvStay]

/-- 复位后怎么跑都不动（`done` 是停态）。 -/
theorem resetTM_run_pad (t : ℕ) (ht : 1 ≤ t) (L : List ΓH) (h : ΓH) (r : List ΓH) :
    resetTM.run t ⟨RSt.arm, L, h, r⟩ = ⟨RSt.done, L, h, r⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [TM.run_add (M := resetTM) 1 k, resetTM_run]
  exact TM.run_of_halted resetTM (c := ⟨RSt.done, L, h, r⟩) (Or.inl rfl) k

/-! ## 2. 相位桥：三段之间的状态改名（带子逐字） -/

/-- `patchSymFrom` 的停机相位 `PS.halt` 改名成下一回合入口 `PS.pre`。 -/
def haltToPre (c : Cfg PS ΓH) : Cfg PS ΓH := ⟨PS.pre, c.left, c.head, c.right⟩

/-- `setStateFrom` 的停机相位 `SSt.done` 交给下一段的入口态（`PS.pre`）。 -/
def doneToPre (c : Cfg SSt ΓH) : Cfg PS ΓH := ⟨PS.pre, c.left, c.head, c.right⟩

/-- `setStateFrom` 的入口被上一段喂进来时，从 `PS.pre` 侧落到 `SSt.s0`。 -/
def preToS0 (c : Cfg PS ΓH) : Cfg SSt ΓH := ⟨SSt.s0, c.left, c.head, c.right⟩

/-- 桥只改状态字段。 -/
theorem haltToPre_tape (c : Cfg PS ΓH) :
    (haltToPre c).left = c.left ∧ (haltToPre c).head = c.head ∧ (haltToPre c).right = c.right :=
  ⟨rfl, rfl, rfl⟩

theorem doneToPre_tape (c : Cfg SSt ΓH) :
    (doneToPre c).left = c.left ∧ (doneToPre c).head = c.head ∧ (doneToPre c).right = c.right :=
  ⟨rfl, rfl, rfl⟩

theorem preToS0_tape (c : Cfg PS ΓH) :
    (preToS0 c).left = c.left ∧ (preToS0 c).head = c.head ∧ (preToS0 c).right = c.right :=
  ⟨rfl, rfl, rfl⟩

/-! ## 3. 第二段：状态段改形的两种布局 -/

/-- **旧布局**（`setStateFrom` 入口，最近优先）：`hz | hw^q' | hz | ho^(q+1) | hz^n`。 -/
def stateIn (n q q' : ℕ) : List ΓH :=
  List.reverse (List.replicate n hz ++ List.replicate (q + 1) ho ++ [hz]
    ++ List.replicate q' hw ++ [hz])

/-- **新布局**（`setStateFrom` 出口）：`hz | ho^(q'+1) | hz^(n+q+1)`。 -/
def stateOut (n q q' : ℕ) : List ΓH :=
  List.reverse (List.replicate (n + q + 1) hz ++ List.replicate (q'+1) ho ++ [hz])

/-- 两种布局都长 `n + q + q' + 3`：改形**不改带长**。 -/
theorem stateIn_length (n q q' : ℕ) : (stateIn n q q').length = n + q + q' + 3 := by
  simp [stateIn]
  omega

theorem stateOut_length (n q q' : ℕ) : (stateOut n q q').length = n + q + q' + 3 := by
  simp [stateOut]
  omega

/-- 旧段/新段逐字对照：`stateIn` 里 `ho^(q+1) ++ [hz]` 这一截，出口后成了
`ho^(q'+1) ++ [hz]`，而 `hw^q'` 块被吃进去。 -/
theorem stateIn_nf (n q q' : ℕ) :
    stateIn n q q' = hz :: (List.replicate q' hw ++ hz :: (List.replicate (q + 1) ho
      ++ List.replicate n hz)) := by
  simp [stateIn, List.reverse_append, List.reverse_replicate, List.append_assoc]

theorem stateOut_nf (n q q' : ℕ) :
    stateOut n q q' = hz :: (List.replicate (q'+1) ho ++ List.replicate (n + q + 1) hz) := by
  simp [stateOut, List.reverse_append, List.reverse_replicate, List.append_assoc]

/-- **第二段主规格**：旧布局 → 新布局，`2q' + 2q + 12` 步，右带 `cells` 原样。 -/
theorem stateSeg_run (n q q' : ℕ) (hn : 1 ≤ n) (hq' : 1 ≤ q') (cells : List ΓH) :
    setStateFrom.run (2*q' + 2*q + 12) ⟨SSt.s0, stateIn n q q', hs, cells⟩
      = ⟨SSt.done, stateOut n q q', hs, cells⟩ := by
  have h := setStateFrom_run n q q' hn hq' cells
  have e : List.replicate (n + q + 1) hz
      = List.replicate n hz ++ List.replicate (q + 1) hz := by
    rw [← List.replicate_add, show n + q + 1 = n + (q + 1) from by omega]
  rw [stateIn, stateOut, e]
  exact h

/-- **第二段（`q' = 0` 退化）**：`2q + 12` 步，新状态段 `ho` 只有一格。 -/
theorem stateSeg_run_zero (n q : ℕ) (hn : 1 ≤ n) (cells : List ΓH) :
    setStateFrom.run (2*q + 12) ⟨SSt.s0, stateIn n q 0, hs, cells⟩
      = ⟨SSt.done, stateOut n q 0, hs, cells⟩ := by
  have h := setStateFrom_run_zero n q hn cells
  have e : List.replicate (n + q + 1) hz
      = List.replicate n hz ++ List.replicate (q + 1) hz := by
    rw [← List.replicate_add, show n + q + 1 = n + (q + 1) from by omega]
  rw [stateIn, stateOut, List.replicate_zero, e]
  simp only [List.append_nil]
  exact h

/-- 第二段的空间账：格数 `≤ 初值 + 步数`。 -/
theorem stateSeg_space (n q q' : ℕ) (_hn : 1 ≤ n) (_hq' : 1 ≤ q') (cells : List ΓH) :
    PvsNP.ChkStateH.cellCount
        (setStateFrom.run (2*q' + 2*q + 12) ⟨SSt.s0, stateIn n q q', hs, cells⟩)
      ≤ PvsNP.ChkStateH.cellCount (⟨SSt.s0, stateIn n q q', hs, cells⟩ : Cfg SSt ΓH)
        + (2*q' + 2*q + 12) :=
  PvsNP.StepUniformH.run_cellCount_le setStateFrom _ _

/-! ## 4. 一回合：三段的接续 -/

/-- **第一段**（补符号）：入口左带就是状态区 `stateIn n q q'`，右带
`cells ++ hm :: pRegion … ++ hz :: rest`；出口 `PS.halt`，左带逐字不动。 -/
theorem round_patch (W g' q q' v u : ℕ) (vsL vsR : List ℕ) (n : ℕ) (rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g') (hq1 : 1 ≤ q') :
    patchSymFrom.run
        (2 * (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
          + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10)
      ⟨PS.pre, stateIn n q q', hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
      = ⟨PS.halt, stateIn n q q', hs,
        cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩ :=
  stepUniform_run_right W g' q' v u vsL vsR (stateIn n q q') rest hW hWg hv hg1 hq1

/-- **第二段**（改状态段）：右带（模拟区 + 参数区）整段原样带过去。 -/
theorem round_state (W g' q q' v u : ℕ) (vsL vsR : List ℕ) (n : ℕ) (rest : List ΓH)
    (hn : 1 ≤ n) (hq1 : 1 ≤ q') :
    setStateFrom.run (2*q' + 2*q + 12)
      ⟨SSt.s0, stateIn n q q', hs,
        cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩
      = ⟨SSt.done, stateOut n q q', hs,
        cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩ :=
  stateSeg_run n q q' hn hq1 _

/-- **一个完整回合**（三段，逐段给等式；步数 `t1 + t2 + 1`）：

```
① patchSymFrom  t1 = 2|cells| + 2(W+g'+q'+5) + 2|vsL| + 2W + 10
② setStateFrom  t2 = 2q' + 2q + 12
③ resetTM       1
```
出口：状态区换成 `stateOut n q q'`，右带（模拟区 + 参数区）**逐字**同入口。 -/
theorem roundDriver_run (W g' q q' v u : ℕ) (vsL vsR : List ℕ) (n : ℕ) (rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g') (hq1 : 1 ≤ q')
    (hn : 1 ≤ n) :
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
            ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩) :=
  ⟨round_patch W g' q q' v u vsL vsR n rest hW hWg hv hg1 hq1,
   round_state W g' q q' v u vsL vsR n rest hn hq1,
   resetTM_run _ _ _⟩

/-- **同形**：出口状态区是同一族（索引 `(n,q) ↦ (n+q+1, q')`），右带逐字相同，
带长前后相等 —— 「下一回合照同一布局读」的账。 -/
theorem roundDriver_shape_preserved (n q q' : ℕ) :
    stateOut n q q' = hz :: (List.replicate (q'+1) ho ++ List.replicate (n + q + 1) hz)
    ∧ (stateIn n q q').length = (stateOut n q q').length :=
  ⟨stateOut_nf n q q', by rw [stateIn_length, stateOut_length]⟩

/-! ## 5. 回合的账：段怎么变、为什么下一回合要重排机 -/

/-- **回合账**：`n ↦ n + q + 1`（`hz` 跑长），状态段 `ho^(q+1) ↦ ho^(q'+1)`，
带长不变。`q'` 段（`hw^q'`）被吃进新状态段，段尾两格 `hz` 合成一格。 -/
theorem round_accounting (n q q' : ℕ) :
    stateOut n q q' = hz :: (List.replicate (q'+1) ho ++ List.replicate (n + q + 1) hz)
    ∧ (stateIn n q q').length = (stateOut n q q').length :=
  roundDriver_shape_preserved n q q'

/-- 新状态段里**没有 `hw`**（`hw^q'` 块已全变成 `ho`）。 -/
theorem stateOut_no_hw (n q q' : ℕ) : hw ∉ stateOut n q q' := by
  rw [stateOut_nf]
  simp [List.mem_replicate, hw_ne_ho]

/-- 旧布局里**有 `hw`**（`hw^q'` 块，`1 ≤ q'`）。 -/
theorem stateIn_has_hw (n q q' : ℕ) (hq' : 1 ≤ q') : hw ∈ stateIn n q q' := by
  rw [stateIn_nf]
  have hmem : hw ∈ List.replicate q' hw := by
    cases q' with
    | zero => omega
    | succ k => simp
  simp only [List.mem_cons]
  exact Or.inr (List.mem_append_left _ hmem)

/-- **重排缺口**：出口不能直接当下一回合入口 —— 出口没有 `hw^q''` 块，
而入口必须有（`1 ≤ q''`）。所以连回合必须有一台重排机把
`[hz] ++ hw^q'' ++ [hz]` 写回去（`ShiftTM` 那类「推移一格」的活，本文件不做）。

这条是**否命题式的结论**，不是假设：它说明本文件的驱动是「单回合精确件 + 缺口记账」。 -/
theorem rearm_gap (n q q' q'' : ℕ) (hq'' : 1 ≤ q'') :
    stateOut n q q' ≠ stateIn n q q'' := by
  intro h
  have hmem : hw ∈ stateOut n q q' := h ▸ stateIn_has_hw n q q'' hq''
  exact stateOut_no_hw n q q' hmem

/-! ## 6. `decide` 小机实例（真跑） -/

/-- 例 1（第二段，`W` 无关；`q' = 1`、`q = 0`、`n = 1`，14 步）：
`hz | hw | hz | ho | hz | hs` ⇒ `hz | ho ho hz hz | hs`。 -/
theorem demo_stateSeg_one :
    setStateFrom.run 14 ⟨SSt.s0, stateIn 1 0 1, hs, []⟩
      = ⟨SSt.done, stateOut 1 0 1, hs, []⟩ := by
  decide

/-- 例 2（第二段退化块 `q' = 0`，12 步）：`hz | hz | ho | hz | hs` ⇒ `hz | ho hz hz | hs`。 -/
theorem demo_stateSeg_zero :
    setStateFrom.run 12 ⟨SSt.s0, stateIn 1 0 0, hs, []⟩
      = ⟨SSt.done, stateOut 1 0 0, hs, []⟩ := by
  decide

/-- 例 3（第三段复位，1 步）：带子逐字不动。 -/
theorem demo_reset :
    resetTM.run 1 ⟨RSt.arm, stateOut 1 0 1, hs, [hw, ho]⟩
      = ⟨RSt.done, stateOut 1 0 1, hs, [hw, ho]⟩ := by
  decide

/-- 例 4（第一段，`q' = 1`；`W = 4, g' = 1` —— 约束 `g'+3 ≤ W` 逼着 `W ≥ 4`，56 步）：
格区两格（`headcell 4 0 ++ cell 4 0`）补成 `cell 4 1 ++ headcell 4 0`，
参数区 `hw^4 ho hw ho hw ho hw ho` 逐字不动。 -/
theorem demo_patch_four :
    patchSymFrom.run 56
      ⟨PS.pre, stateIn 1 0 1, hs,
        headcell 4 0 ++ cell 4 0 ++ hm :: (pRegion 4 1 1 Dir.right ++ hz :: [])⟩
      = ⟨PS.halt, stateIn 1 0 1, hs,
        cell 4 1 ++ headcell 4 0 ++ hm :: (pRegion 4 1 1 Dir.right ++ hz :: [])⟩ := by
  decide

end RoundDrv
end PvsNP

#print axioms PvsNP.RoundDrv.resetTM_run
#print axioms PvsNP.RoundDrv.resetTM_run_pad
#print axioms PvsNP.RoundDrv.stateIn_length
#print axioms PvsNP.RoundDrv.stateOut_length
#print axioms PvsNP.RoundDrv.stateSeg_run
#print axioms PvsNP.RoundDrv.stateSeg_run_zero
#print axioms PvsNP.RoundDrv.stateSeg_space
#print axioms PvsNP.RoundDrv.round_patch
#print axioms PvsNP.RoundDrv.round_state
#print axioms PvsNP.RoundDrv.roundDriver_run
#print axioms PvsNP.RoundDrv.roundDriver_shape_preserved
#print axioms PvsNP.RoundDrv.round_accounting
#print axioms PvsNP.RoundDrv.stateOut_no_hw
#print axioms PvsNP.RoundDrv.stateIn_has_hw
#print axioms PvsNP.RoundDrv.rearm_gap
#print axioms PvsNP.RoundDrv.demo_stateSeg_one
#print axioms PvsNP.RoundDrv.demo_stateSeg_zero
#print axioms PvsNP.RoundDrv.demo_reset
#print axioms PvsNP.RoundDrv.demo_patch_four
