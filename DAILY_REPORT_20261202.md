# 日报 · 2026-12-02（L4 全库复核）· 全部数字为本线实跑

> 时点：HEAD `e5f3549` + 本线 commit `7312149`（只动 Audit.lean 新增登记段）。
> 唯一跑 `lake build` 的线；下面每个数字都出自本轮 `/tmp/l4_build.log`、`/tmp/l4_audit.log`。

## 1. 全库状态

- `lake build`（全库）：**4027 jobs，EXIT=0，error 0**。warning 行 **4809 条**，无一来自 `sorry`：
  `if_neg` 弃用 1659 · 未使用 simp 参数 1539 · `if_pos` 弃用 447 · `<;>` linter 133 ·
  `dif_pos` 84 · 永不执行的 tactic 81 · `tac1 <;> tac2` 写法 75 · `if_true` 68 · mathlib module 提示 101。
- 真 `sorry`（剥掉行注释/块注释后 token 级扫描 `PvsNP/` + `PvsNP.lean`）：**1 处**——
  `PvsNP/Main.lean:12` `theorem P_ne_NP : P ≠ NP := sorry`。无 `admit`，无 `native_decide`。
- 公理分布（build 日志内 `#print axioms` 共 4782 条）：
  `[propext, Classical.choice, Quot.sound]` 2218 · `[propext, Quot.sound]` 1693 ·
  `[propext]` 802 · `[propext, choice, Quot.sound]` 64 · `[Quot.sound]` 5。
- `Audit.lean`（本线扩展后）`lake env lean Audit.lean`：**EXIT=0，error 0，warning 0**，
  登记定理 1404 条：628 / 528 / 247 分属上述三类，**唯一带 `sorryAx` 的仍是 `PvsNP.P_ne_NP`**
  （`[propext, sorryAx, Classical.choice, Quot.sound]`）。

## 2. 三条屏障今天的真实口径（照 `SECOND_STEP_STATUS.md` 原文）

> **三道屏障的「分离/矛盾」头条都已机检；但没有任何一条是无条件的屏障定理——**
> **相对化的分离方向无条件、塌缩方向缺 Savitch；自然证明与代数化都还是「假设 ⇒ 矛盾」。**

- 相对化：`bgs_separation`（无条件，∃ oracle 分离）＋ `exists_collapse_of_sliceGap`（条件式）。
- 自然证明：26 条头条**真空真**（`large_secure_witness_false` 机检：旧 `SecureAgainstSmallDag`
  在 `c ≥ 1` 且有见证时不可满足）。**形式陈述已机检，前提不可满足 ⇒ 不构成 RR 的实例化。**
- 代数化：只有条件式 `algebrization_barrier_of_one_alg_world`（吃「代数世界坍缩」前提）；
  无条件 AW 屏障在库里不存在。

## 3. 第一步：条件式闭合到哪

- 封面：`PvsNP.bgs_collapse : UpspaceSliceGap → ∃ A, OracleP A = OracleNP A`（前提是显式 `def`）。
- **无条件**部分：`pspace_subset_OracleP_unconditional_final : PSPACE ⊆ OracleP codeOracle2`。
- 缺口（具名）：`SliceGapFor codeOracle2`，已机检等价于「每个切片语言 ∈ PSPACE」，
  即主格 `NP^PSPACE ⊆ PSPACE` = **Savitch**。

## 4. 机器链三条线（本报告时点的树内事实，不预测）

- **L1（D13 止血）**：`PvsNP/D13Ledger.lean` 134 行、6 条定理，已在本次 build 内编译并输出公理；
  内容：`d13Headlines`（26 名 → `eraseDups` 24）、`d13Headlines_registered`、
  `empty_not_secureAgainstSmallDag`、`exists_indist_not_secure`、`no_carryover`。零 `sorryAx`。
- **L2（机器链收口）**：`PvsNP/InlineSimInstance.lean` 226 行、15 条定理，worktree 仍为**未提交修改**
  （08:03 还在写）。已落 `tabOK_true` / `tabOK_of_forall` / `WF_tabAt_bounds` / `WF_chunk3_bounds`
  与 tblTM 仿真脚手架（`start_phase` 等）；**`tblTM_spec` 本体尚未出现**（仅文件头注释提到）。
- **L3（Savitch 接线）**：`PvsNP/SavitchLift.lean` 328 行、16 条定理。交付：`reachDecide`
  ＋ `reachabilityDecider`（函数级 `ReachabilityDecider`）、`reachDecide_iff_reachable`、
  `acceptScan_iff_naccepts`（完整 `↔`，真机语义）、空间 `log²` 常数 4/5 两条显式界；
  机器层缺口写成语义 `def SavitchLiftMachineOpen`，并证一致性桥
  `machine_agrees_with_reachDecide`（**不是**把缺口证掉了）。

## 5. 对外口径铁律（两行，照抄）

1. 只能说：**用 Lean 4 机检了一个复杂度塌缩定理（BGS 方向）**；不能说「证明了 P ≠ NP」。
2. 不能说「本库机检了自然证明屏障」（旧前提不可满足，26 条是真空真，不承载 RR 内容）。

## 6. 口径体检（只列，不改；给 Gary 判断）

扫描口径：`PvsNP/**/*.lean` 中「屏障 ∧ 机检」同现的行、「已证明/证明了」的行、「无条件屏障」的行。
命中 **13 行**，**虚假声称 0 条**；12 条是显式否认或对「假命题/反例」的陈述，**2 条措辞值得过目**：

- `PvsNP/NaturalMinimal.lean:309`「这就机检了『一层数据』不是空话……§1 的最小屏障确实还需要」
  —— 被截断引用时容易读成「屏障已核」。
- `PvsNP/SliceGapCert.lean:417`「本文件的 §3 证明了『空间不会挡住 `SliceGapFor codeOracle2`』」
  —— 范围限于空间记账，但字面强。

其余为正当披露：`D13Ledger.lean:17`、`SecondStepLedger.lean:11/14/192`、`OpenGaps.lean:12/101`、
`AlgBarrierConditional.lean:7`、`AlgStatement.lean:96`、`NaturalHeart.lean:593`、`SavitchLift.lean:14`、
`InterpCost.lean:17`、`InterpBEncInvariant.lean:7`、`CarryTradeoff.lean:13`。

## 7. 本轮对 `Audit.lean` 的改动

新增 import 四件（`SecureDagUnsat` / `NaturalRepair` / `TableDeckTM` / `NondetTM`），
末尾加 7 行 `#print axioms`：`large_secure_witness_false`、`secureAgainstSmallDag_all_univ`
（均 `[propext, Classical.choice, Quot.sound]`）；`repair_satisfiable`、
`indistSmallDag_implies_nearly_all`（同上）；`tblTM_support`、`item3`、
`naccepts_iff_reachable`（均 `[propext, Quot.sound]`）。
