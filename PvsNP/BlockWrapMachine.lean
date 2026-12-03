/-
# L15v · 把「块宽绕回」接到整机上（任意 `w`）

只新建本文件 `PvsNP/BlockWrapMachine.lean`，不改任何已有文件。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 这一卡做了什么

L15s（`PvsNP/BlockWrap.lean`）证的是**纯算术**：`wrap w (2^w) = 0`、`wrap w (2^w+j) = j % 2^w`、
顶到 `2^w-1` 后下一步归零。L15o 已把 `2^w-1 → 0` 的差一格缺口补掉。
本卡只做一件事：**把那些算术结论接到真机的块读数上**，不重证任何 34 步细节。

1. `decVal_wField_mod`：`w` 位字段解码出来就是 `k % 2^w`（`wField` 就是 `k` 的低 `w` 位）。
2. `readout_of_block`：块内容只要是 `scratchW w k ++ rest`，读 `w` 位就得 `wrap w k`。
3. `readout_eq_wrap`（验收 1，任意 `w`）：真机 `realTM18b` 从 `startKw w 0` 跑
   `prefixCost w m` 步（`m + 1 < 2^w`）落到 `startKw w m`，块读数 = `wrap w m`
   ——直接引用 `SavitchFullLedger.run_prefix` 与 `startKw` 的带面结构。
4. `machine_at_cap`（验收 2，任意 `w`）：`0 < w` 时第 `2^w` 圈的块读数 = `0`
   （引用 `readout_of_block` + `BlockWrap.wrap_at_cap`）。
5. `machine_after_cap`（验收 3，任意 `w`、任意 `j`）：第 `2^w + j` 圈读数 = `j % 2^w`。
6. `machine_not_saturating`（验收 4，任意 `w`）：第 `2^w-1` 圈读满值、第 `2^w` 圈读 `0`。
7. 真机 `realTM24`（`w = 4`，实跑）：`readout_eq_wrap_w4`（`k < 16` 全 16 点）、
   `machine_at_cap_w4`（`readout 16 = some 0`）、`machine_not_saturating_w4`、
   `machine_after_cap_w4`（`j < 8` 逐点 `decide`）、`#eval` 三圈 `15 / 0 / 1`。

## 边界（如实，不糊）

* 验收 2–4 的「任意 `w`」是**块层面**：机器跑到第 `k` 圈时块里就是 `k` 的低 `w` 位，
  这一层对任意 `w` 成立（`readout_of_block`）。**真机上真正跨越第 `2^w` 圈的那一圈**，
  现有库里只有 `w = 4` 的实证（`wb15_wraps` / `premise_needed`）与 `w = 5` 的端点
  （`readback_full`），**没有**对任意 `w` 的 `lap_closed` 到 `m = 2^w` 的定理
  （`run_prefix` 只到 `m ≤ 2^w - 2`）。本卡不假装补上它。
* 同理 `realTM24` 绕回之后（`k > 16`）整机配置**不闭合**（`round15_stuck` 明说），
  所以 `readout (16+j) = j % 16` 的「任意 `j`」只能是块层面；
  `realTM24` 上只 `decide` 了有限的 `j < 8`。
-/

import PvsNP.SavitchK14
import PvsNP.BlockWrap
import PvsNP.Code

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace BlockWrapMachine

open TM SavitchRealTM SavitchScratchW SavitchCombined SavitchStackTM
  SavitchLedgerGeneral SavitchLapGeneral SavitchFullLedger SavitchBlockReset
  SavitchBlockCapacity SavitchCapstone SavitchK14 SavitchParamWidth SavitchRewind

/-! ## §1 解码：`w` 位字段读出来就是取模 -/

/-- **解码即取模**：`wField w k` 是 `k` 的低 `w` 位，逐位解码得 `k % 2^w`。
    归纳一步用 `Code.mod_two_pow_succ`（低位接高位），不重证位拼装。 -/
theorem decVal_wField_mod (w k : ℕ) :
    SavitchFrameDepth.decVal ((SavitchWField.wField w k).map symOf)
      = some (k % 2 ^ w) := by
  induction w generalizing k with
  | zero =>
      simp [SavitchWField.wField_zero, SavitchFrameDepth.decVal, Nat.mod_one]
  | succ w ih =>
      rw [SavitchWField.wField_succ, List.map_cons]
      simp only [SavitchFrameDepth.decVal, SavitchFrameDepth.bitOfA_bitAt, ih (k / 2)]
      have h2 : k % 2 + 2 * (k / 2 % 2 ^ w) = k % 2 ^ (w + 1) := by
        have h := PvsNP.Code.mod_two_pow_succ k w
        rw [Nat.mul_comm, Nat.add_comm] at h
        exact h
      simp only [Option.bind_some, Option.map_some, h2]

/-- **验收 1 的基础砖**：块里写着 `k` 的低 `w` 位（`scratchW w k`）时，
    读 `w` 位得到 `wrap w k`——对**任意** `k`（不要求 `k < 2^w`，高位被丢）。 -/
theorem readout_of_block (w k : ℕ) (rest : List Alph) :
    readScratchW (scratchW w k ++ rest) w = some (BlockWrap.wrap w k) := by
  have hlen : (scratchW w k ++ rest).length = w + rest.length := by
    simp [scratchW_len]
  have hcond : ¬ ((scratchW w k ++ rest).length < w) := by omega
  have htake : (scratchW w k ++ rest).take w = scratchW w k := by
    simp [scratchW_len]
  rw [SavitchScratchW.readScratchW, ite_eq_right hcond, htake]
  exact decVal_wField_mod w k

/-! ## §2 验收 1：真机一圈结束的块读数 = `wrap w m`（任意 `w`） -/

/-- **验收 1（任意 `w`）**：`realTM18b` 从 `startKw w 0` 跑完 `m` 圈（`prefixCost w m` 步，
    `m + 1 < 2^w`）后落到 `startKw w m`，块读 `w` 位 = `wrap w m`。
    跑程直接引用 `SavitchFullLedger.run_prefix`（不重证 34 步）。 -/
theorem readout_eq_wrap (w m : ℕ) (hm : m + 1 < 2 ^ w) :
    readScratchW
        ((SavitchCombined.tapeOf (realTM18b.run (prefixCost w m) (startKw w 0))).drop 1) w
      = some (BlockWrap.wrap w m) := by
  have hm' : m ≤ 2 ^ w - 2 := by
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    omega
  rw [SavitchFullLedger.run_prefix w m hm']
  have htape : SavitchCombined.tapeOf (startKw w m) = blankA :: scratchW w m := rfl
  rw [htape]
  simpa using readout_of_block w m []

/-! ## §3 验收 2/3/4：到顶归零、绕回后按模走、不是饱和（任意 `w`） -/

/-- **验收 2（任意 `w`）**：`0 < w` 时，第 `2^w` 圈的块读数 = `0`（不是最大值）。
    引用 `readout_of_block` + `BlockWrap.wrap_at_cap`。 -/
theorem machine_at_cap (w : ℕ) (hw : 0 < w) (rest : List Alph) :
    readScratchW (scratchW w (2 ^ w) ++ rest) w = some 0 := by
  rw [readout_of_block, BlockWrap.wrap_at_cap w hw]

/-- **验收 3（任意 `w`、任意 `j`）**：绕回之后照常按模走，
    第 `2^w + j` 圈读数 = `j % 2^w`（既没卡在 `0`，也没卡在最大值）。 -/
theorem machine_after_cap (w j : ℕ) (hw : 0 < w) (rest : List Alph) :
    readScratchW (scratchW w (2 ^ w + j) ++ rest) w = some (j % 2 ^ w) := by
  rw [readout_of_block, BlockWrap.wrap_after_cap w j hw]

/-- **验收 4（任意 `w`，饱和的否定）**：第 `2^w - 1` 圈读回满值 `2^w - 1`，
    紧接着第 `2^w` 圈读回 `0`——真机层面复述 `BlockWrap.not_saturating`。 -/
theorem machine_not_saturating (w : ℕ) (hw : 0 < w) (rest : List Alph) :
    readScratchW (scratchW w (2 ^ w - 1) ++ rest) w = some (2 ^ w - 1)
      ∧ readScratchW (scratchW w (2 ^ w) ++ rest) w = some 0 := by
  refine ⟨?_, ?_⟩
  · rw [readout_of_block]
    show some (BlockWrap.wrap w (2 ^ w - 1)) = some (2 ^ w - 1)
    show some ((2 ^ w - 1) % 2 ^ w) = some (2 ^ w - 1)
    rw [Nat.mod_eq_of_lt (by have := Nat.two_pow_pos w; omega)]
  · rw [readout_of_block, BlockWrap.wrap_at_cap w hw]

/-! ## §4 真机 `realTM24`（`w = 4`）实跑 -/

/-- 真机块读数：第 `k` 圈跑完（`total24 k` 步）后，带面偏移 `6` 的 4 位块。 -/
def readout (k : ℕ) : Option ℕ :=
  readScratchW ((band24 (realTM24.run (total24 k) (init24 4))).drop 6) 4

/-- **验收 1（`w = 4`，真跑全 16 点）**：`k = 0..15` 每一点真机读数都等于 `wrap 4 k`。 -/
theorem readout_eq_wrap_w4 :
    ∀ k : Fin 16, readout k.1 = some (BlockWrap.wrap 4 k.1) := by
  decide

/-- **验收 2（`w = 4`，真机）**：第 `2^4 = 16` 圈跑完读回 `0`。 -/
theorem machine_at_cap_w4 : readout 16 = some 0 := by decide

/-- 同一件事写成 `wrap` 形：`readout 16 = some (wrap 4 16)`。 -/
theorem machine_at_cap_w4_wrap : readout 16 = some (BlockWrap.wrap 4 16) := by decide

/-- **验收 3（`w = 4`，真机逐点）**：绕回后 `j = 0..7` 每一点读数 = `j % 16`
    （`17 → 1`、`18 → 2`……）。整机在 `k > 16` 不闭合（`round15_stuck`），
    故这里只 `decide` 有限个 `j`，任意 `j` 的版本见 §3 的块层面 `machine_after_cap`。 -/
theorem machine_after_cap_w4 :
    ∀ j : Fin 8, readout (16 + j.1) = some (j.1 % 16) := by
  decide

/-- **验收 4（`w = 4`，真机）**：第 `15` 圈满值、第 `16` 圈归零，
    且 `15 ≠ 16`（读数掉下去是真掉，不是数字混）。 -/
theorem machine_not_saturating_w4 :
    readout 15 = some 15 ∧ readout 16 = some 0 ∧ (15 : ℕ) ≠ 16 := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## §5 `#eval` 实测：第 15 / 16 / 17 圈，与 `wrap 4 k` 逐项对照 -/

-- 三圈真实块读数：(15, some 15, 15)、(16, some 0, 0)、(17, some 1, 1)
#eval [15, 16, 17].map (fun k => (k, readout k, BlockWrap.wrap 4 k))

-- 逐项对照：读数 == some (wrap 4 k)，全应打印 true
#eval [15, 16, 17].map (fun k => readout k == some (BlockWrap.wrap 4 k))

-- 读数确实掉下去了（满值 15 之后是 0，不是停在 15）：15 ≠ 16
#eval decide ((15 : ℕ) ≠ 16)

-- 16 圈的读数是 0，而 16 本身不是 0
#eval (readout 16, decide ((16 : ℕ) ≠ 0))

/-! ## §6 数字不许混 -/

/-- 满值 `15 ≠ 16`：4 位块写不出 `16`。 -/
theorem fifteen_ne_sixteen : (15 : ℕ) ≠ 16 := by decide

/-- 16 的读数是 `0`，但 `16` 本身不是 `0`——两件事并存、互不矛盾。 -/
theorem sixteen_readout_zero_not_self :
    readout 16 = some 0 ∧ (16 : ℕ) ≠ 0 :=
  ⟨by decide, by decide⟩

/-! ## §7 公理表 -/

#print axioms decVal_wField_mod
#print axioms readout_of_block
#print axioms readout_eq_wrap
#print axioms machine_at_cap
#print axioms machine_after_cap
#print axioms machine_not_saturating
#print axioms readout_eq_wrap_w4
#print axioms machine_at_cap_w4
#print axioms machine_at_cap_w4_wrap
#print axioms machine_after_cap_w4
#print axioms machine_not_saturating_w4
#print axioms fifteen_ne_sixteen
#print axioms sixteen_readout_zero_not_self

end BlockWrapMachine
end PvsNP
