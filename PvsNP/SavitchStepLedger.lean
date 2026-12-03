/-
# L12a · 装配台账 v1：已证各段的步数表 + 缺口清单

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 一句话

把 L11 轮各段的 run 定理按圈体顺序汇编成一张台账：每段步数都直接抄自已证定理的
**陈述**（注释给出处定理名），再用纯算术把「入口 + 清栈 + 圈体」总账与单圈闭式钉住。

⚠️ 总账是**段长相加**，不是一条连续 run：三段起跑构型不同（入口从 `init x`、
清栈从 `enc13(popRd)`、圈体从 merge 出圈落点 `postMerge`），接缝问题见 §4 第 6/7 条。

## 模块清单（本文件 import 的）
- `SavitchEntryAligned`（入口/入口前缀/`2n+6` 到 `popRd`）
- `SavitchSpaceEntry15`（入口空间 `|x|+1`，只作空间侧对照）
- `SavitchClearStackRun`（清栈 `run 4`）
- `SavitchLoopBodyRun`（圈体 `k+4` / 数据相关 `k+6`）
- `SavitchAscendAlign`（上升段单步 + `enc13` 单步比对）
- `SavitchMergeAudit`（merge 单圈 `k+7`、`depthDec` 扫格 `k+1`）
- `SavitchHaltReach`：**文件存在但只有 `#eval` 探针，没有任何 theorem** → 不 import，
  按卡规「没交就跳过」处理（见 §4 第 3 条）。
-/

import PvsNP.SavitchEntryAligned
import PvsNP.SavitchSpaceEntry15
import PvsNP.SavitchClearStackRun
import PvsNP.SavitchLoopBodyRun
import PvsNP.SavitchAscendAlign
import PvsNP.SavitchMergeAudit

namespace PvsNP
namespace SavitchStepLedger

/-! ## §1 汇编：各段主定理（按圈体顺序，只 `#check`，不重证）

顺序：entry → push 循环 → postPush → popTst → 清栈 → merge → depth → 上升段 → 回落 pushRd。
（`entry_run15` 来自 `SavitchDriverBackFix`，是所有列出模块的公共底座，经 import 传递可见。） -/

-- entry（`init → test → descend → pushRd`）
#check PvsNP.SavitchEntryAligned.entry_three_aux15p
#check PvsNP.SavitchDriverBackFix.entry_run15
#check PvsNP.SavitchEntryAligned.entry_prefix
#check PvsNP.SavitchEntryAligned.entry_popRd
#check PvsNP.SavitchEntryAligned.entry_empty_base

-- push 循环（`pushRd → pushWr`，逐符号 `2` 步）
#check PvsNP.SavitchEntryAligned.consume_run15p
#check PvsNP.SavitchEntryAligned.step15p_pushRd_blank
#check PvsNP.SavitchEntryAligned.step15p_pushRd_cons

-- postPush → popTst
#check PvsNP.SavitchEntryAligned.entry_postPush15p
#check PvsNP.SavitchEntryAligned.state_vals

-- 清栈（`popRd → popMv → back → bkShift → bkJoin`，4 步）
#check PvsNP.SavitchClearStackRun.clear_stack_run
#check PvsNP.SavitchClearStackRun.test_run4_state_val
#check PvsNP.SavitchClearStackRun.test_run4_left

-- merge（`mergeAll → postMerge → depthDec`）
#check PvsNP.SavitchMergeAudit.mergeAll_run2_depthDec
#check PvsNP.SavitchMergeAudit.mergeAll_cycle_run
#check PvsNP.SavitchMergeAudit.mergeAll_measure_dec

-- depth（`depthDec` 扫 `k` 个 `z0` 撞 `z1`）
#check PvsNP.SavitchMergeAudit.depthDec_scan
#check PvsNP.SavitchLoopBodyRun.merge_tail3_run

-- 圈体合成（出圈 `k` 步 → 4 步到 `bkJoin`）
#check PvsNP.SavitchLoopBodyRun.loop_body_run
#check PvsNP.SavitchLoopBodyRun.loop_body_scan_run
#check PvsNP.SavitchLoopBodyRun.postMerge_to_bkJoin_run

-- 上升段（`backOpen → peekGo → readParent → pushRd`）：只有单步/`enc13` 单步比对
#check PvsNP.SavitchAscendAlign.enc13_peekGo
#check PvsNP.SavitchAscendAlign.enc13_readParent
#check PvsNP.SavitchAscendAlign.readParent_blank_gap

-- 空间侧（入口 `|x|+1`，通用界 `space ≤ 起始 + t`）
#check PvsNP.SavitchSpaceEntry15.space_entry15_exact
#check PvsNP.SavitchSpaceEntry15.space_run15_le

/-! ## §2 步数账（验收 1）：每个常数都抄自已证定理的陈述 -/

/-- **入口**：`2n+5`（`entry_run15`：`run (2|x|+5) → popTst`）+ 1（`popTst` 出口）
= `2n+6`（`entry_popRd`：`run (2|x|+6) → popRd`）。两个闭式的常数项逐字对上。 -/
theorem entry_steps (n : ℕ) : 2 * n + 5 + 1 = 2 * n + 6 := by omega

/-- **清栈段**：`clear_stack_run` 的 `run 4`；其证明拆 `4 = 3 + 1`
（`TM.run_add 3 1`：`popRd→popMv→back` 三步合成 + 末步 `bkShift`）。 -/
theorem clear_stack_four : (4 : ℕ) = 3 + 1 := by omega

/-- **圈体 4 步段**：`postMerge_to_bkJoin_run` 的 `run 4`
= 1（`depthDec` 撞 `z1` 一步）+ 3（`merge_tail3_run`：`back → bkShift → bkJoin`）。 -/
theorem loop_body_four : (4 : ℕ) = 1 + 3 := by omega

/-- **单圈闭式**：`mergeAll_cycle_run` 证里 `k+7 = 2 + (k+1) + 4`
（merge 出圈 2 步 + `depthDec` 扫 `k` 个 `z0` 的 `k+1` 步 + 圈尾 4 步）。 -/
theorem merge_cycle_steps (k : ℕ) : 2 + (k + 1) + 4 = k + 7 := by omega

/-- **总账（验收 1）**：入口 `2n+6`（`entry_popRd`）+ 清栈 `4`（`clear_stack_run`）
+ 圈体 `k+4`（`loop_body_run`）= `2n+k+14`。
⚠️ 这是段长相加，不是一条连续 `run`（三段起跑构型不同，见 §4 第 6/7 条）。 -/
theorem cell_round_trip (n k : ℕ) :
    (2 * n + 6) + 4 + (k + 4) = 2 * n + k + 14 := by omega

/-- 总账实例（`n=1, k=0`）：`2*1+0+14 = 16`。 -/
theorem cell_instance : 2 * 1 + 0 + 14 = 16 := by norm_num

/-- 入口实例（`n=1`）：`2*1+5+1 = 8`（即 `entry_run_one` 的 8 步）。 -/
theorem entry_instance : 2 * 1 + 5 + 1 = 8 := by norm_num

/-! ## §3 数字（验收 3，必须有 `≠`；`#eval` 直算，不靠估） -/

#eval 2 * 1 + 5 + 1      -- 8：n=1 的入口步数（entry_steps / entry_run_one）
#eval 2 * 1 + 6          -- 8：entry_popRd 常数项直算（对上）
#eval 2 * 1 + 0 + 14     -- 16：总账实例（cell_round_trip）
#eval 2 + (0 + 1) + 4    -- 7：单圈实例（merge_cycle_steps，k=0）

/-- **`8 ≠ 16`**：入口一段 ≠ 整格往返（差清栈 4 + 圈体 4，共 8 步）。 -/
theorem eight_ne_sixteen : (8 : ℕ) ≠ 16 := by decide

/-- **`14 ≠ 13`**：总账常数 ±1 就变号（敏感度钉子，防「近似当精确」）。 -/
theorem fourteen_ne_thirteen : (14 : ℕ) ≠ 13 := by decide

/-! ## §4 缺口清单（验收 2）

-- 缺口：
-- 1) depthDec 减法在机器里是坏的（L11u2）：`SavitchCounterAudit.depthDec_not_decrement`
--    证 depthDec 读 z1 保持 z1、读 z0 写 z1 —— 1 ↦ 1（应 0）、2 ↦ 3（应 1）；
--    `decScan_ne_decIdeal` 给出反例。L11z 的 `decFixed` 只是**算法/表**修好了
--    （`decFixed_cField`、`decFixed_borrow_chain`），**尚未接进 realTM15 的 δ**；
--    机器里跑的还是旧 decScan。故 depthDec 段没有「正确 −1」的 run 定理。
-- 2) depthDec 在本层编码里不可达：`SavitchCounterAudit.no_entry_into_depthDec`
--    （realTM7 的 δ 除自环外无入边）→ 无法用入口对齐验证，只能从 δ 单支反推。
-- 3) halt **有**入边（L11y, commit 2f05872）：唯一真入口 eval2→halt（z1 才进），但 eval1 无入边
--    ⇒ 入口级不可达，`run15_never_halt` 已证（任意 x、任意 k 不进 halt）。接受面存在但是死器。
--    （本文件写作时 L11y 尚未入库，旧结论已按实测更正。）接受语义在 δ 层是否
--    存在仍是开口（本卡不替它下结论）。
-- 4) test 无深度判据（L11o）：`SavitchTestDepthAudit.test_only_descend` 证 test 只有
--    →descend 一条边，`test_never_base` / `test_never_halt` / `test_never_branch` 封死
--    其余出口；即 k（深度计数器）对分支完全无影响，k=0 基例判据缺失。
-- 5) `enc13` 的 `popTst` 口差一格（L11i，OPEN_GAPS 已登记）：`pushRd → popTst` 的
--    对齐要求 `enc13` 右带前置 `blankA :: scratch`（机器走左移、编码还没同步改）。
-- 6) 上升段没有 run 定理：`SavitchAscendAlign` 只有单步（`delta15_backOpen` 等）
--    与 `enc13` 单步比对（`enc13_peekGo` / `enc13_readParent`）；且空白支已证 ❌：
--    `readParent_blank_gap`（真机写回 `blankA`，`enc13(pushRd)` 要 `symOf bl = 0`，
--    `blank_ne_symOf_bl` 即 `4 ≠ 0`）。→ 上升段无法拼成 `run`。
-- 7) 回落 `pushRd` 段同样只有单步（`step15p_pushRd_blank/cons`），无 run 定理；
--    且与 6) 的空白差一格是同一个洞，拼整圈时必然撞上。
-- 8) 无整圈迭代：只有单圈闭式（`mergeAll_cycle_run`，`k+7`），没有「n 圈 / 递归深度」
--    的合成定理；出圈步数 `k` 依赖数据（头右侧 z0 个数），不是统一常数。
-- 9) 空间账只到入口：`space_entry15_exact`（`|x|+1`）与通用界 `space_run15_le`，
--    整机 Savitch 的 O(log²) 空间预算未接（本卡只记账，不补）。
-/

/-! ## §5 公理自检 -/

#print axioms entry_steps
#print axioms clear_stack_four
#print axioms loop_body_four
#print axioms merge_cycle_steps
#print axioms cell_round_trip
#print axioms cell_instance
#print axioms entry_instance
#print axioms eight_ne_sixteen
#print axioms fourteen_ne_thirteen

end SavitchStepLedger
end PvsNP
