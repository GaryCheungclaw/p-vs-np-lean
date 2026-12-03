/-
# A49 · 两条线的语义桥（Q18 线 vs Q24 线）

只新建本文件 `PvsNP/TwoLinesBridge.lean`，不改任何已有文件。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 这张卡做什么

`paper_v1.md` §4 曾被审计抓过：拿 Q18 的 `14` 圈给 Q24 capstone 背书。P6 把措辞改成
「数值同、机器不同」——但那是两个数字的巧合，不是定理。本卡把它落成一条桥：

* **Q18 侧**（`PvsNP/ParamBlockMachine.lean`，机器 `realTM18b : TM Q18 Alph`）：
  `initW` / `lapW` / `blkW`，单圈 `lap_exact_w4`（`SavitchParamWidth`）。
* **Q24 侧**（`PvsNP/SavitchLedgerGeneral.lean` 的 `C k` + `realTM24`，
  `PvsNP/Round15Stuck.lean` 的 `RealLap` / `realLap_14`）：`round24` 单圈。

> 注：卡面写 `RealLap`/`realLap_14` 在 `Q24VsQ18.lean`，实际落在
> `PvsNP/Round15Stuck.lean`（`RealLap` 定义在 `Round15Stuck` 命名空间）；
> 本文件按实际位置引用，未改任何上游文件。

**只对齐三件**：块读数、圈数、步数。**状态码不对齐**（两端具体码见 §3，数值/类型都摆出来）。

定理结论里能说的只有这三件一致；论文不能由此说「两台机器相同」——机器项的类型都不同
（`Q18 = Fin 160 ≠ Q24 = Sum Q23 RCode`）。

## 结论数字（带 ≠）

* 块读数：两端都 `= some (k+1)`（`k = 13` 时 `some 14`），逐字相等（`some` 层面 `=`）。
* 圈数：跑 `m` 圈两端计数都 `= m`（`m ≤ 14`），同一个 `m`。
* 步数：Q18 一圈 `lapCostW 4 k`，Q24 一圈 `22 + lapCostW 4 k`，**恒差 `22 ≠ 0`**
  （`k = 13`：`12` vs `34`；`k = 5`：`12` vs `34`，差都是 `22`）。
-/

import PvsNP.ParamBlockMachine
import PvsNP.Round15Stuck
import PvsNP.SavitchK14

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace TwoLinesBridge

open TM SavitchRealTM SavitchRewind SavitchScratchW SavitchParamWidth SavitchLapGeneral
  SavitchLapClosed SavitchLedgerGeneral SavitchBlockReset SavitchCombined SavitchFullLedger

/-! ## §0 两端各自的「块读数」与状态编码（只引用，不重定义语义） -/

/-- Q18 侧的块读数 = `ParamBlockMachine.blkW`（单个 `w` 位计数字段，偏移 1）。 -/
abbrev q18Block (w : ℕ) (c : Cfg Q18 Alph) : Option ℕ := ParamBlockMachine.blkW w c

/-- Q24 侧的块读数 = `Round15Stuck.blk24`（**写回块**，偏移 6；与 Q18 的计数字段不是同一个字段）。 -/
abbrev q24Block (c : Cfg Q24 Alph) : Option ℕ := Round15Stuck.blk24 c

/-- Q24 状态编码（`SavitchBlockReset.q24Code`，`#eval` 与定理两用）。 -/
abbrev q24StateCode (s : Q24) : ℕ := SavitchBlockReset.q24Code s

/-! ## §1 单圈：两端各自把自己那一圈走完（块读数到 `k+1`） -/

/-- **Q18 单圈**：`k ≤ 13` 时，`lapCostW 4 k` 步把 `initW 4 k` 送到 `initW 4 (k+1)`。
    直接引用 `SavitchParamWidth.lap_exact_w4`（`decide` 覆盖 `k ∈ Fin 14` 全段）。 -/
theorem q18_one_lap (k : ℕ) (hk : k ≤ 13) :
    realTM18b.run (lapCostW 4 k) (ParamBlockMachine.initW 4 k)
      = ParamBlockMachine.initW 4 (k + 1) := by
  have h := SavitchParamWidth.lap_exact_w4 ⟨k, by omega⟩
  simpa [ParamBlockMachine.initW] using h

/-- **Q18 块读数**：`initW 4 k` 的计数字段读回 `some k`（`k ≤ 14`）。 -/
theorem q18_block_at (k : ℕ) (hk : k ≤ 14) :
    q18Block 4 (ParamBlockMachine.initW 4 k) = some k := by
  unfold q18Block ParamBlockMachine.blkW ParamBlockMachine.initW
  exact SavitchParamWidth.startKw_read 4 k (by norm_num; omega)

/-- **Q24 块读数（全段 `decide`）**：`k ∈ Fin 15` 全段，`C k` 的写回块读回 `some k`。 -/
theorem q24_block_all : ∀ k : Fin 15,
    q24Block (SavitchLedgerGeneral.C k.val) = some k.val := by
  decide

/-- **Q24 块读数**：`C k` 的写回块读回 `some k`（`k ≤ 14`）。 -/
theorem q24_block_at (k : ℕ) (hk : k ≤ 14) :
    q24Block (SavitchLedgerGeneral.C k) = some k :=
  q24_block_all ⟨k, by omega⟩

/-- **Q24 单圈**：`k ≤ 13` 时，`22 + lapCostW 4 k` 步把 `C k` 送到 `C (k+1)`
    （`round24` 的写回相 = 多出的 `22` 步）。 -/
theorem q24_one_lap (k : ℕ) (hk : k ≤ 13) :
    SavitchBlockReset.realTM24.run (22 + lapCostW 4 k) (SavitchLedgerGeneral.C k)
      = SavitchLedgerGeneral.C (k + 1) :=
  SavitchLedgerGeneral.round24 k (by omega)

/-! ## §2 主定理：同一 `(w,k)` 上「块读数 + 圈数 + 步数」三件对齐 -/

/-- **两线语义桥（`w = 4, k = 13`）**：同一 `(w,k)` 上各跑一圈后

1. **块读数逐字相等**：`q18Block = q24Block`；
2. 两端都 `= some (k+1)`（`k = 13` 即 `some 14`）。

状态码**不在**结论里——见 §3，两端码不同（`127 : Q18` vs `127` 编码在 `Q24` 的另一层），
所以这条定理只支持论文说「块读数一致」，不支持「两台机器相同」。 -/
theorem two_lines_agree (w k : ℕ) (hw : w = 4) (hk : k = 13) :
    q18Block w (realTM18b.run (lapCostW w k) (ParamBlockMachine.initW w k))
        = q24Block (SavitchBlockReset.realTM24.run (22 + lapCostW 4 k)
            (SavitchLedgerGeneral.C k))
      ∧ q18Block w (realTM18b.run (lapCostW w k) (ParamBlockMachine.initW w k))
          = some (k + 1)
      ∧ q24Block (SavitchBlockReset.realTM24.run (22 + lapCostW 4 k)
            (SavitchLedgerGeneral.C k)) = some (k + 1) := by
  subst hw
  subst hk
  have h18 : q18Block 4 (realTM18b.run (lapCostW 4 13) (ParamBlockMachine.initW 4 13))
      = some (13 + 1) := by
    rw [q18_one_lap 13 (by norm_num)]
    exact q18_block_at 14 (by norm_num)
  have h24 : q24Block (SavitchBlockReset.realTM24.run (22 + lapCostW 4 13)
        (SavitchLedgerGeneral.C 13)) = some (13 + 1) := by
    rw [q24_one_lap 13 (by norm_num)]
    exact q24_block_at 14 (by norm_num)
  exact ⟨h18.trans h24.symm, h18, h24⟩

/-- **圈数对齐（一般 `m ≤ 14`）**：两端各跑 `m` 圈后，圈计数都 `= m`——是同一个 `m`，
    不是「一边 14 一边 30」那种错位。 -/
theorem lap_counts_agree (m : ℕ) (hm : m ≤ 14) :
    q18Block 4 (realTM18b.run (ParamBlockMachine.lapsW 4 m)
        (ParamBlockMachine.initW 4 0)) = some m
      ∧ q24Block (SavitchBlockReset.realTM24.run
          (200 + 21 + prefixCost 4 m + 22 * m) (SavitchBlockReset.init24 4)) = some m := by
  refine ⟨?_, ?_⟩
  · have h4 : m ≤ 2 ^ 4 - 2 := by norm_num; omega
    exact (ParamBlockMachine.one_lap_w 4 m (by norm_num) h4).2
  · exact (SavitchK14.total_general_le m hm).2

/-! ## §3 状态码：两端的具体码（可以不同，必须写出来） -/

/-- **Q18 端点状态码**：`initW 4 k` 的状态是 `z127 : Q18`，数值 `127`。 -/
theorem q18_state_val (k : ℕ) : (ParamBlockMachine.initW 4 k).state.val = 127 := rfl

/-- **Q24 端点状态**：`C k` 的状态是 `Q24` 里的嵌套项 `.inl (.inl (.inr z127))`
    （`z127` 从 `Q18` 经 `iota` 嵌入），它的编码见 `q24_state_code_at`。 -/
theorem q24_state_at (k : ℕ) :
    (SavitchLedgerGeneral.C k).state = (.inl (.inl (.inr SavitchCombined.z127)) : Q24) := rfl

/-- **两端状态码的具体数字**（`#eval` 同值）：Q18 是 `127`，Q24 经 `q24Code` 后是 `127`。
    数字同，但 Lean 项不同型（`Q18` vs `Q24`）——这就是「数值同、机器不同」的精确形态。 -/
theorem q24_state_code_at (k : ℕ) :
    q24StateCode (SavitchLedgerGeneral.C k).state = 127 := rfl

/-- **两端的具体代码**：单圈第 1 步，Q18 在 `128`（回扫入口），Q24 在 `2000`（`q23Code`
    的写回相 `2000 + c`，此处 `c = 0`）。两个数字 `128 ≠ 2000`。 -/
theorem state_codes_first_step_vals :
    (realTM18b.run 1 (ParamBlockMachine.initW 4 13)).state.val = 128
      ∧ q24StateCode (SavitchBlockReset.realTM24.run 1 (SavitchLedgerGeneral.C 13)).state = 2000 :=
  ⟨by decide, by decide⟩

/-- **两端「不同」的那一面（具体步上给具体码）**：单圈第 1 步的码 `128 ≠ 2000`。
    这不是「大概不同」，是两个具体数字。 -/
theorem state_codes_differ_first_step :
    (realTM18b.run 1 (ParamBlockMachine.initW 4 13)).state.val ≠
      q24StateCode (SavitchBlockReset.realTM24.run 1 (SavitchLedgerGeneral.C 13)).state := by
  rw [state_codes_first_step_vals.1, state_codes_first_step_vals.2]
  decide

/-! ## §4 步数：差是具体数字 `22`（带 `≠`） -/

/-- **一圈步数差恒为 `22`**（Q24 的写回相），对任意 `k`。 -/
theorem step_gap (k : ℕ) : (22 + lapCostW 4 k) - lapCostW 4 k = 22 := by omega

/-- **`k = 13` 的具体步数**：Q18 `12` 步、Q24 `34` 步（`10 + 2*(1+0)` 与 `+22`）。 -/
theorem steps_13 : lapCostW 4 13 = 12 ∧ 22 + lapCostW 4 13 = 34 := by
  constructor <;> decide

/-- **步数确实不同**：`34 ≠ 12`（不是「约等于」）。 -/
theorem steps_ne_13 : (22 + lapCostW 4 13) ≠ lapCostW 4 13 := by decide

/-- **`k = 5` 的具体步数**：Q18 `12` 步、Q24 `34` 步（`5 = 101` 与 `6 = 110` 的尾 1 数同为 `1` 与 `0`）。 -/
theorem steps_5 : lapCostW 4 5 = 12 ∧ 22 + lapCostW 4 5 = 34 := by
  constructor <;> decide

/-- **`k = 5` 的步数差**：`34 - 12 = 22`。 -/
theorem gap_5 : (22 + lapCostW 4 5) - lapCostW 4 5 = 22 := step_gap 5

/-! ## §5 `#eval`：`k = 5` 与 `k = 13` 三件逐项对照（必须全 `true`） -/

/-- 一行报告：`(k, Q18块, Q24块, 块相等, Q18=some(k+1), Q24=some(k+1), Q18步, Q24步, 步差)`. -/
def lineReport (k : ℕ) : ℕ × Option ℕ × Option ℕ × Bool × Bool × Bool × ℕ × ℕ × ℕ :=
  let c18 := realTM18b.run (lapCostW 4 k) (ParamBlockMachine.initW 4 k)
  let c24 := SavitchBlockReset.realTM24.run (22 + lapCostW 4 k) (SavitchLedgerGeneral.C k)
  let b18 := q18Block 4 c18
  let b24 := q24Block c24
  (k, b18, b24, b18 == b24, b18 == some (k + 1), b24 == some (k + 1),
   lapCostW 4 k, 22 + lapCostW 4 k, (22 + lapCostW 4 k) - lapCostW 4 k)

#eval lineReport 5
#eval lineReport 13

/-- 三件检查：块相等 ∧ 两端都 `= some (k+1)`。 -/
def tripleOk (k : ℕ) : Bool :=
  let c18 := realTM18b.run (lapCostW 4 k) (ParamBlockMachine.initW 4 k)
  let c24 := SavitchBlockReset.realTM24.run (22 + lapCostW 4 k) (SavitchLedgerGeneral.C k)
  let b18 := q18Block 4 c18
  let b24 := q24Block c24
  (b18 == b24) && (b18 == some (k + 1)) && (b24 == some (k + 1))

-- 两个 k 上三件全 true
#eval [(5 : ℕ), 13].map (fun k => (k, tripleOk k))
#eval [(5 : ℕ), 13].all tripleOk

-- 两端第 1 步的具体状态码（`128` vs `2000`）
#eval ((realTM18b.run 1 (ParamBlockMachine.initW 4 13)).state.val,
  q24StateCode (SavitchBlockReset.realTM24.run 1 (SavitchLedgerGeneral.C 13)).state)

/-! ## §6 公理审计 -/

#print axioms two_lines_agree
#print axioms lap_counts_agree
#print axioms state_codes_differ_first_step
#print axioms state_codes_first_step_vals
#print axioms steps_13

end TwoLinesBridge
end PvsNP
