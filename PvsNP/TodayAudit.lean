/-
  TodayAudit.lean — L10l 今日八件套总装审计

  本文件**不产生新数学**：只做 (1) 一次性导入今日模块，证明可共存
  （无重名 / 无循环 / 无公理污染）；(2) 按真名 `#check` 核心定理；
  (3) 数值再机检（`decide`）；(4) 逐条 `#print axioms`。

  审计结论（名单）：
  - 成功导入 8 个模块（见下）。
  - `PvsNP.SavitchLayeredBound` **审计时不存在** → 未导入。
    对应两条 `#check`（`rightMoves_le_of_layered`、`space_run_le_layered`）
    在全库 grep 均无结果，一并跳过。
  - 卡上名字 `realTM11_no_left` 全库无此名；真名（同类命题）是
    `PvsNP.delta11_no_left`，按真名审计。
-/
import PvsNP.SavitchHSpaceInput
import PvsNP.SavitchBackMerge
import PvsNP.SavitchSpaceBudgetMono
import PvsNP.SavitchBackOpenReadParent
import PvsNP.SavitchRound96Reconcile
import PvsNP.SavitchGapHSpaceInpReal
import PvsNP.SavitchHSpaceInpSample
import PvsNP.SavitchRunActions

namespace PvsNP.TodayAudit

/-! ## §1 核心定理 `#check`（按真名） -/

#check @PvsNP.SavitchHSpaceInput.hspaceInp_of_layers
#check @PvsNP.SavitchSpaceBudgetMono.gapHSpaceReal_false_len1000
#check @PvsNP.SavitchSpaceBudgetMono.spaceBudget_mono
#check @PvsNP.SavitchGapHSpaceInpReal.GapHSpaceReal.toInp
#check @PvsNP.SavitchBackMerge.edge_back_merge
#check @PvsNP.SavitchBackOpenReadParent.edge_backOpen_readParent13
#check @PvsNP.space_run_le
#check @PvsNP.delta11_no_left
#check @PvsNP.SavitchRound96Reconcile.delta_agree_except_pushRd_blank
#check @PvsNP.SavitchHSpaceInput.hspace_false_len_1000
#check @PvsNP.SavitchHSpaceInput.space_le_init_add_rightMoves
#check @PvsNP.space_step_le
#check @PvsNP.SavitchBackOpenReadParent.readParentSteps_closed13
#check @PvsNP.SavitchGapHSpaceInpReal.GapHSpaceInpReal
#check @PvsNP.SavitchSpaceBudgetMono.W_1000
#check @PvsNP.SavitchSpaceBudgetMono.spaceBudget_1000
#check @PvsNP.SavitchBackMerge.phaseList13_length
#check @PvsNP.SavitchHSpaceInpSample.sample_frameWidth
#check @PvsNP.SavitchGapHSpaceInpReal.gapHSpaceInpReal_nil_not_vacuous

/-! ## §2 数字机检（全部 `decide`，逐字相等，不是「等价」） -/

example : PvsNP.SavitchGapBridge2.spaceBudget 1000 = 374 := by decide
example : PvsNP.SavitchStackTM.W 1000 = 11 := by decide
example : PvsNP.SavitchStackTM.frameWidth 4 = 13 := by decide
example : PvsNP.SavitchGapBridge2.spaceBudget 4 = 52 := by decide
example : PvsNP.SavitchAlternation.readParentSteps 4 = 11 := by decide

/-! ## §3 公理审计（打印，不断言；构建日志可见） -/

#print axioms PvsNP.SavitchHSpaceInput.hspaceInp_of_layers
#print axioms PvsNP.SavitchSpaceBudgetMono.gapHSpaceReal_false_len1000
#print axioms PvsNP.SavitchSpaceBudgetMono.spaceBudget_mono
#print axioms PvsNP.SavitchGapHSpaceInpReal.GapHSpaceReal.toInp
#print axioms PvsNP.SavitchBackMerge.edge_back_merge
#print axioms PvsNP.SavitchBackOpenReadParent.edge_backOpen_readParent13
#print axioms PvsNP.space_run_le
#print axioms PvsNP.delta11_no_left
#print axioms PvsNP.SavitchRound96Reconcile.delta_agree_except_pushRd_blank
#print axioms PvsNP.SavitchHSpaceInput.space_le_init_add_rightMoves
#print axioms PvsNP.space_step_le
#print axioms PvsNP.SavitchBackOpenReadParent.readParentSteps_closed13

end PvsNP.TodayAudit

/-! ## §4 审计结论

  1. 八个今日模块在同一文件内共存，无重名冲突、无导入循环。
  2. `SavitchLayeredBound` 不存在；`rightMoves_le_of_layered` /
     `space_run_le_layered` 全库无此名 → 跳过（不在本文件留红）。
  3. 卡上 `realTM11_no_left` 无此名；已按真名 `delta11_no_left` 审计。
  4. 五位数字（374 / 11 / 13 / 52 / 11）全部 `decide` 通过。
-/
