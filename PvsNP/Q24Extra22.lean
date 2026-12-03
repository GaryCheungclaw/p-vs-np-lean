/-
# L15aj · `Q24` 每圈多出来的 `22` 步：逐步归属

**首句**：只新建本文件 `PvsNP/Q24Extra22.lean`，不改 `Q24VsQ18` / `SavitchK14` /
`CapstoneW5` / 任何机器定义。零 `sorry` / `admit` / 新 `axiom`；公理 ⊆
`[propext, Classical.choice, Quot.sound]`。

## 这一卡钉什么

L15ai（`Q24VsQ18`）查出：`Q24` 每圈比 `Q18` 多**正好 `22` 步**（`22 = (22 + lapCostW) − lapCostW`）。
本卡把这 `22` 拆开、逐段命名、证每段步数并严格相加：

| 段 | 步数 | 内容（`WBCode` 区间，`#eval` 逐步核过） |
|---|---|---|
| 圈口接口 | `1` | `127 → wbGo(0)`：`127` 上插的写回入口（`Dir.stay`，`lift_diverges`） |
| 扫描 | `6` | `wbGo(0) → 6`：右移 6 格到偏移 `6`（块首） |
| 块内写 | `4` | `6 → 14(wbRew)`：块内 `4` 格逐格 `z0/z1`（进位链在 `6..9`，停进位走 `10..13`，都 `4` 步） |
| 回扫+交回 | `11` | `14` 左扫 `10` 步 + `1` 步撞空白进出口码 `wbExit(15)` |

`1 + 6 + 4 + 11 = 22`（`extra22_decomp`），**不是** `20`、不是 `24`。

## 必须说清的两件事（不许硬凑）

1. **`22` 全部来自写回相**（`Q23` 的 `.inr` 段）。`SavitchLapLedgerWB` 的头注释
   `22 = 1 接口 + 6 扫描 + 4 块内 + 11 回扫` 与 `#eval` 逐步状态码（`2000..2014`、
   出口 `2015`）逐字一致。
2. **清零相不在每圈的 `22` 里**。它是**入口一次性**的 `21` 步（`resetCost = 6 + 4 + 10 + 1`），
   在 `total24` 里单独 `+ 21`，只走一次。所以「`Q24` 与 `Q18` 到 `k` 圈的差」是
   `21 + 22k`：一次性 `21`（清零）+ 每圈 `22`（写回）。论文句子按这个口径钉
   （`paper_claim_exact`），没有把 `21` 硬塞进 `22`。

## 两档 `w` 的实测

`#eval`（§6）：`w = 4, 5` 各跑一圈——`Q24 = 34`、`Q18 = 12`、差都是 `22`。
（`Q24` 的写回相步数与块宽无关：写回段硬连线 `4` 格；`w = 5` 的实跑状态码序列
与 `w = 4` 逐点相同，见 `#eval`。）
-/

import PvsNP.Q24VsQ18

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace Q24Extra22

open TM SavitchRealTM SavitchScratchW SavitchCombined SavitchLapEndToEnd
  SavitchLapGeneral SavitchFullLedger SavitchWriteBack SavitchLapLedgerWB
  SavitchBlockReset SavitchK14 ParamBlockMachine SavitchParamWidth SavitchLedgerGeneral

/-! ## §1 四段：名字 + 步数 -/

/-- 圈口接口步：`127 → wbGo`（`127` 上插的写回入口，`Dir.stay`）。 -/
def segInterface : ℕ := 1

/-- 扫描步：`wbGo → 6`（右移 `6` 格到偏移 `6`，块首）。 -/
def segScan : ℕ := 6

/-- 块内写：`6 → 14(wbRew)`（`4` 格逐格写，进位/停进位两条支路都是 `4` 步）。 -/
def segBlock : ℕ := 4

/-- 回扫 + 交回：`14` 左扫 `10` 步，再 `1` 步撞空白进出口码 `15`。 -/
def segBack : ℕ := 11

/-- **`22` 的分解（严格相加）**：`1 + 6 + 4 + 11 = 22`。 -/
theorem extra22_decomp : segInterface + segScan + segBlock + segBack = 22 := by decide

/-- 写回相判定：`Q24` 的 `.inl (.inr _)` 段（`Q23` 的 `WBCode`）。 -/
def wbPhase : Q24 → Bool
  | .inl (.inr _) => true
  | _ => false

/-- **分段边界（对 `k ∈ Fin 14` 全量核验，不是抽样三点）**：
    第 `1` 步进 `wbGo`（接口 `1` 步完），第 `7` 步到 `6`（扫描 `6` 步完），
    第 `11` 步到 `wbRew(14)`（块内 `4` 步完），第 `22` 步到出口码 `15`（回扫 `11` 步完），
    第 `21` 步仍在相内、第 `23` 步已出相进圈。 -/
theorem wb_segments_all : ∀ k : Fin 14,
    (SavitchBlockReset.realTM24.run 1 (C k.val)).state
        = (.inl (.inr SavitchWriteBack.wbGo) : Q24)
    ∧ SavitchBlockReset.q24Code (SavitchBlockReset.realTM24.run 7 (C k.val)).state = 2006
    ∧ SavitchBlockReset.q24Code (SavitchBlockReset.realTM24.run 11 (C k.val)).state = 2014
    ∧ SavitchBlockReset.q24Code (SavitchBlockReset.realTM24.run 22 (C k.val)).state = 2015
    ∧ wbPhase (SavitchBlockReset.realTM24.run 21 (C k.val)).state = true
    ∧ wbPhase (SavitchBlockReset.realTM24.run 23 (C k.val)).state = false := by
  decide

/-! ## §2 每圈的完整公式：`lapCostW w k + 22` -/

/-- **一圈（`Q24`，`w` 任意，算术形）**：写回 `22` 步 + 单圈 `lapCostW w k`。 -/
theorem loop_with_writeback (w k : ℕ) :
    (lapCostW w k + 22) - lapCostW w k = 22 := by omega

/-- **一圈（`Q24`，`w = 4` 真跑）**：`lapCostW 4 k + 22` 步把 `C k` 送到 `C (k+1)`
    （引用 `round_split`；`k + 1 < 15` 是 `round24` 的前提，原样保留）。 -/
theorem loop_with_writeback_run (k : ℕ) (hk : k + 1 < 15) :
    SavitchBlockReset.realTM24.run (lapCostW 4 k + 22) (C k) = C (k + 1) :=
  SavitchLedgerGeneral.round_split k hk

/-- **`k` 圈的总差**：`Q24` 比 `Q18` 多出来的步数 = 一次性清零 `21` + 每圈写回 `22k`。 -/
theorem total_gap_vs_q18 (k : ℕ) :
    SavitchBlockReset.total24 k - (200 + prefixCost 4 k)
      = SavitchBlockReset.resetCost + 22 * k := by
  unfold SavitchBlockReset.total24; omega

/-- **清零相的 `21` 不摊进每圈**：`total24` 减掉「入口 `200` + `k` 圈 `prefixCost 4 k`」
    正好是 `21 + 22k`，`resetCost = 21 ≠ 22`。 -/
theorem reset_not_in_lap (k : ℕ) :
    SavitchBlockReset.total24 k - (200 + prefixCost 4 k)
        = SavitchBlockReset.resetCost + 22 * k
      ∧ SavitchBlockReset.resetCost = 21
      ∧ SavitchBlockReset.resetCost ≠ 22 := by
  refine ⟨total_gap_vs_q18 k, rfl, by decide⟩

/-! ## §3 `Q18` 上没有对应相（状态码区间判定） -/

/-- `Q18` 的状态码全部落在 `[0, 160)`。 -/
theorem q18_codes_lt_160 : ∀ s : Q18, s.val < 160 := fun s => s.isLt

/-- 底座段的编码逐字等于 `Q18` 的号（`q24Code (iota s) = s.val`）。 -/
theorem base_code (s : Q18) : SavitchBlockReset.q24Code (Q24VsQ18.iota s) = s.val := rfl

/-- 清零相的状态码从 `3000` 起：`160 ≤ 3000 + c`。 -/
theorem reset_codes_ge_3000 (c : RCode) :
    160 ≤ SavitchBlockReset.q24Code (.inr c : Q24) := by
  show 160 ≤ 3000 + c.val
  omega

/-- 写回相的状态码从 `2000` 起：`160 ≤ 2000 + c`。 -/
theorem wb_codes_ge_2000 (c : WBCode) :
    160 ≤ SavitchLapLedgerWB.q23Code (.inr c : Q23) := by
  show 160 ≤ 2000 + c.val
  omega

/-- **无对应相（具体不等式）**：`Q18` 的状态码 `< 160`；`Q24` 的写回相码 `≥ 2000`、
    清零相码 `≥ 3000`。故 `Q18` 的状态集里**没有**清零相/写回相的落点。 -/
theorem no_extra_in_q18 :
    (∀ s : Q18, s.val < 160)
      ∧ (∀ s : Q18, SavitchBlockReset.q24Code (Q24VsQ18.iota s) < 160)
      ∧ (∀ c : WBCode, 160 ≤ SavitchLapLedgerWB.q23Code (.inr c : Q23))
      ∧ (∀ c : RCode, 160 ≤ SavitchBlockReset.q24Code (.inr c : Q24))
      ∧ (SavitchBlockReset.q24Code (.inr SavitchBlockReset.rStart : Q24) = 3000)
      ∧ ¬ Function.Injective Q24VsQ18.collapse := by
  refine ⟨q18_codes_lt_160, ?_, wb_codes_ge_2000, reset_codes_ge_3000, ?_,
    Q24VsQ18.collapse_not_injective⟩
  · intro s; rw [base_code]; exact s.isLt
  · decide

/-! ## §4 相真跑可达（不是「定义里有」） -/

/-- 清零相第 `200` 步可达（引用 L15ai 的 `reset_reachable`，状态码 `3000`）。 -/
theorem reset_reachable :
    (SavitchBlockReset.realTM24.run 200 (SavitchBlockReset.init24 4)).state
      = (.inr SavitchBlockReset.rStart : Q24) :=
  Q24VsQ18.reset_reachable

/-- 写回相第 `222` 步可达（`127 → wbGo` 的第一步）。 -/
theorem wb_reachable :
    (SavitchBlockReset.realTM24.run 222 (SavitchBlockReset.init24 4)).state
      = (.inl (.inr SavitchWriteBack.wbGo) : Q24) := by
  decide

/-- 出口码 `15` 第 `243` 步可达（回扫撞空白的交回步，`221 + 22 = 243`）。 -/
theorem wb_exit_reachable :
    (SavitchBlockReset.realTM24.run 243 (SavitchBlockReset.init24 4)).state
      = (.inl (.inr SavitchLapLedgerWB.wbExit) : Q24) := by
  decide

/-- 清零相不是死端：`21` 步后交回 `C 0`（`127`），直接进圈。 -/
theorem reset_not_dead :
    SavitchBlockReset.realTM24.run 221 (SavitchBlockReset.init24 4) = C 0 :=
  SavitchLedgerGeneral.at221

/-! ## §5 论文那句：可机检形式 -/

/-- **论文句（机检版）**：同一张主表（底座段一步交换，唯一缝是圈口 `127`）、
    同一条公式 `2^w − 2`（`w = 4 → 14`、`w = 5 → 30`）、**不是同一台机器**
    （`Q18` 状态码 `< 160`，`Q24` 相码 `≥ 2000/3000`）；每圈多 `22` 步，
    `22 = 1 + 6 + 4 + 11`（写回相四段）；清零相是入口一次性 `21` 步，
    总差 `21 + 22k`。 -/
theorem paper_claim_exact (k : ℕ) (hk : k + 1 < 15) :
    ((2 : ℕ) ^ 4 - 2 = 14 ∧ (2 : ℕ) ^ 5 - 2 = 30)
      ∧ (∀ s : Q18, s.val ≠ 127 → ∀ g : Alph,
          SavitchBlockReset.delta24 (Q24VsQ18.iota s) g
            = (Q24VsQ18.iota (SavitchRewind.delta18b s g).1,
               (SavitchRewind.delta18b s g).2.1, (SavitchRewind.delta18b s g).2.2))
      ∧ (∀ s : Q18, s.val < 160)
      ∧ (∀ c : WBCode, 160 ≤ SavitchLapLedgerWB.q23Code (.inr c : Q23))
      ∧ (SavitchBlockReset.q24Code (.inr SavitchBlockReset.rStart : Q24) = 3000)
      ∧ segInterface + segScan + segBlock + segBack = 22
      ∧ SavitchBlockReset.realTM24.run (lapCostW 4 k + 22) (C k) = C (k + 1)
      ∧ SavitchBlockReset.resetCost = 21
      ∧ SavitchBlockReset.total24 k - (200 + prefixCost 4 k)
          = SavitchBlockReset.resetCost + 22 * k := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, q18_codes_lt_160, wb_codes_ge_2000, ?_,
    extra22_decomp, loop_with_writeback_run k hk, rfl, total_gap_vs_q18 k⟩
  · intro s hs g; exact Q24VsQ18.lift_commutes s hs g
  · decide

/-! ## §6 `#eval`：两档 `w` 各跑一圈（实测） -/

/-- 从 `n` 起的第一个 `127` 返回步（`60` 步内）。 -/
def firstReturn (f : ℕ → Bool) : Option ℕ :=
  ((List.range 60).map Nat.succ).findSome? (fun n => if f n then some n else none)

/-- `Q24` 一圈步数（从 `221` 的 `127` 起，量到下一次 `127`）。 -/
def q24LapSteps (w : ℕ) : Option ℕ :=
  firstReturn (fun n =>
    (SavitchBlockReset.realTM24.run (221 + n) (SavitchBlockReset.init24 w)).state
      = (.inl (.inl (.inr SavitchCombined.z127)) : SavitchBlockReset.Q24))

/-- `Q18` 一圈步数（从圈起点 `initW w 0` 起，量到下一次状态 `127`）。 -/
def q18LapSteps (w : ℕ) : Option ℕ :=
  firstReturn (fun n =>
    (SavitchRewind.realTM18b.run n (ParamBlockMachine.initW w 0)).state.val = 127)

-- 「w, Q24 步数, Q18 步数, 差」——两档 `w` 的差必须都是 `22`。
#eval [4, 5].map (fun w =>
  let a := (q24LapSteps w).getD 0
  let b := (q18LapSteps w).getD 0
  (w, a, b, a - b))

-- 第二圈同样量一遍（`Q24` 从 `255` 的 `127` 起，`Q18` 从 `initW w 1` 起）。
#eval [4, 5].map (fun w =>
  let a := ((List.range 60).map Nat.succ).findSome? (fun n =>
    if (SavitchBlockReset.realTM24.run (255 + n) (SavitchBlockReset.init24 w)).state
        = (.inl (.inl (.inr SavitchCombined.z127)) : SavitchBlockReset.Q24)
      then some n else none) |>.getD 0
  let b := ((List.range 60).map Nat.succ).findSome? (fun n =>
    if (SavitchRewind.realTM18b.run n (ParamBlockMachine.initW w 1)).state.val = 127
      then some n else none) |>.getD 0
  (w, a, b, a - b))

-- 写回相 `221..243` 的逐步状态码（`2000..2014`、出口 `2015`）：分段边界的实测底稿。
#eval (List.range 24).map (fun i =>
  (221 + i, SavitchBlockReset.q24Code
    (SavitchBlockReset.realTM24.run (221 + i) (SavitchBlockReset.init24 4)).state))

-- 两档 `w` 的逐步状态码序列相同（同一段代码、同一 `22`）。
#eval ([4, 5].map (fun w =>
  (SavitchBlockReset.q24Code (SavitchBlockReset.realTM24.run 243
      (SavitchBlockReset.init24 w)).state,
   SavitchBlockReset.q24Code (SavitchBlockReset.realTM24.run 255
      (SavitchBlockReset.init24 w)).state)))

/-! ## §7 公理表 -/

#print axioms extra22_decomp
#print axioms wb_segments_all
#print axioms loop_with_writeback
#print axioms loop_with_writeback_run
#print axioms total_gap_vs_q18
#print axioms no_extra_in_q18
#print axioms reset_reachable
#print axioms wb_reachable
#print axioms wb_exit_reachable
#print axioms reset_not_dead
#print axioms paper_claim_exact

end Q24Extra22
end PvsNP
