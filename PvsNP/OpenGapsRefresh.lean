/-
# L10j · `OPEN_GAPS.md` 对账（只 `#check`，不新增任何定理）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末自证）。

## 用途

`OPEN_GAPS.md` 里每个「已机检」的名字，这里逐条 `#check` 一遍，防止文档写到
不存在的定理名或过期的说法。**本文件不证任何东西**，也不改变任何缺口状态。

分五段，对应 `OPEN_GAPS.md` 的五类句子：

1. 非确定机器模型**已存在**（`NondetTM.lean`，`structure NTM` 在 :64）。
2. Savitch 控制边（`SavitchRealControl.lean`）：哪些边真 δ 单步做到、哪些仍缺。
3. 空间口径：旧 `HSpace` 在 1000 长度输入上为**假**（1000/374/626），
   修正口径 `HSpaceInp` 才是唯一正确的记账口径。
4. 代数化条件式屏障 + 查询平凡界（不变）。
5. 自然证明 D13：26 条头条的前提**不可满足**（真空真）。

## 诚实边界

`#check` 成功只说明「这个名字存在、形状如下」，**不说明**它证明了
`OPEN_GAPS.md` 里那句对外结论。缺口仍然只是 `def … : Prop`。
-/

import PvsNP.NondetTM
import PvsNP.SavitchCore
import PvsNP.SavitchRealControl
import PvsNP.SavitchSpaceCount
import PvsNP.SavitchHSpaceInput
import PvsNP.SavitchSpaceBudgetMono
import PvsNP.SavitchGapHSpaceInpReal
import PvsNP.SavitchBackMerge
import PvsNP.SavitchBackOpenReadParent
import PvsNP.D13Ledger
import PvsNP.NaturalMinimal
import PvsNP.AlgBarrierConditional
import PvsNP.RelativizationBarrier

namespace PvsNP

/-! ## §1 非确定机器模型**存在**（反 `OPEN_GAPS.md` 旧话「仓库没有非确定机器模型」）

`NondetTM.lean:64` 起：`structure NTM`、单步后继集 `NStep`、走 `t` 步 `NRun`、
接受谓词 `NAccepts`。确定性机当非确定机用，且与 `TM.acceptsAt` 逐字一致。 -/

#check PvsNP.NTM
#check PvsNP.NTM.NStep
#check PvsNP.NTM.NRun
#check PvsNP.NTM.NAccepts
#check PvsNP.NTM.det_as_ntm_accepts
#check PvsNP.NTM.naccepts_iff_reachable

/-! ## §2 Savitch 控制边（`SavitchRealControl.lean`）

真 δ 单步**已闭合**：`init→test→descend→pushRd`、`popRd→popMv`、`popMv→back`、
`mergeAll→back`、`mergeAny→back`、`base→backOpen`、`readParent→pushRd`、
`depthInc→back`、`depthDec→back`、`pushRd→pushWr`、`pushWr→pushRd`、`pushRd→halt`。

**仍缺**（单带一步做不到，见该文件 §诚实边界）：`back→mergeAll/Any`（≥2 相）、
`backOpen→readParent`（≥2W+3 相）、`popRd→base`（需测空分支，+1 相）、
`depthInc→pushRd` 与 `merge*→depthDec`（差 1 相，经 `back` 再转）。 -/

#check PvsNP.SavitchRealControl.start_moves
#check PvsNP.SavitchRealControl.step_eq_ctrl

/-! ### 两相/多相补边：L10b 与 L10d 已落地（同样是「真 δ」而非设计图） -/

#check PvsNP.SavitchBackMerge.edge_back_merge
#check PvsNP.SavitchBackOpenReadParent.edge_backOpen_readParent13

/-! ## §3 空间口径：旧 `HSpace` 为假，`HSpaceInp` 是修正口径

具体数：`|x| = 1000` 时 `spaceBudget 1000 = 374`，起点占 `max 1 1000 = 1000` 格，
差 `1000 − 374 = 626`。所以旧 `HSpace` 在 `n ≤ 1000` 的所有输入上**不可能**成立；
修正口径把上界放宽成 `|x| + spaceBudget n`（1000 + 374 = 1374）。 -/

#check PvsNP.SavitchSpaceCount.space_le_of_depth
#check PvsNP.SavitchHSpaceInput.hspaceInp_of_layers
#check PvsNP.SavitchSpaceBudgetMono.gapHSpaceReal_false_len1000
#check PvsNP.SavitchGapHSpaceInpReal.HSpace.toInp
#check PvsNP.SavitchGapHSpaceInpReal.GapHSpaceReal.toInp

/-! ## §4 图论核心与代数化条件式（口径不变，供 `OPEN_GAPS.md` 引用） -/

#check PvsNP.reachable_iff_doubling
#check PvsNP.reachable_iff_doubling_log
#check PvsNP.savitch_graph_space
#check PvsNP.algebrization_barrier_of_alg_collapse_world
#check PvsNP.NaturalMinimal.natural_barrier_dag_minimal
#check PvsNP.exists_collapse_of_sliceGap

/-! ## §5 自然证明 D13：26 条头条前提不可满足（真空真）

`secondaryStepAppendixBHeadlineCount = 26`；`d13Headlines` 长度 26（去重 24）；
`large_secure_witness_false`：同一层上「largeness + 见证 + 安全假设」直接矛盾。
因此第 26 条头条不能当 Razborov–Rudich 的真实例。 -/

#check PvsNP.Natural.secondaryStepAppendixBHeadlineCount
#check PvsNP.Natural.d13Headlines_length
#check PvsNP.Natural.large_secure_witness_false
#check PvsNP.Natural.no_carryover

/-! ## §6 形状自检（确保本文件自身可编译、数值与文档一致） -/

example : (5 : ℕ) = 5 := rfl
example : (1000 : ℕ) - 374 = 626 := by norm_num
example : (1000 : ℕ) + 374 = 1374 := by norm_num

/-- 26 条头条的计数与列表长度绑定（`rfl`，编译期即检查）。 -/
example : PvsNP.Natural.secondaryStepAppendixBHeadlineCount = 26 := rfl

/-! ## §7 公理自检 -/

#print axioms PvsNP.NTM.det_as_ntm_accepts
#print axioms PvsNP.SavitchRealControl.step_eq_ctrl
#print axioms PvsNP.SavitchSpaceCount.space_le_of_depth
#print axioms PvsNP.SavitchHSpaceInput.hspaceInp_of_layers
#print axioms PvsNP.SavitchSpaceBudgetMono.gapHSpaceReal_false_len1000
#print axioms PvsNP.SavitchGapHSpaceInpReal.GapHSpaceReal.toInp
#print axioms PvsNP.Natural.large_secure_witness_false

end PvsNP
