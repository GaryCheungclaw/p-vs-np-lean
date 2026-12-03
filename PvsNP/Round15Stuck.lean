/-
# L15y · 第 17 圈“卡住”卡在哪：不是 17，是 15（4 位写回进位溢出）

只新建本文件 `PvsNP/Round15Stuck.lean`，不改任何已有文件。零 `sorry` / `admit` / 新 `axiom`。

## 结论（先给答案）

1. **`k = 17` 那一圈没有异常步**：`C 17` 与 `C 1` **逐字相等**，第 17 圈的整条轨迹
   与第 1 圈**逐步相同**（`t ≤ 34` 全等），并且照常落到 `C 18`（`#eval` + `decide`）。
   所以“第 17 圈卡住”这个说法不准确——17 不是卡点，它只是 1 的别名。
2. **真断点在 `k = 15`**：整机跑 `C 15` 的一圈，写回相第 `11` 步块读数从 `8` 掉到 `0`
   （`15 + 1 = 16` 冲出 4 位，进位被丢），之后所有步都在这条错轨上；`40` 步回到 `127`、
   块读 `some 0`，但带面第 `5` 格残留 `z1`，**逐字 ≠ `C 0`**（= 既有 `round15_stuck`）。
   与 `k = 14` 对照：同一相位块从 `14` 走到 `15` 就停（3 次进位），第 `40` 步正好是 `C 15`。
3. **判定 = A（编码限制）**：断因是 `4` 位字段装不下 `16`。带面层面 `readScratchW` 对任何
   装不进 `w` 位的 `k` 都**永远读不出 `k`**（只读出 `k % 2^w`，`block_bits_limit`）。
   加宽到 `w = 5`：同族机器前 `30` 圈逐圈闭合、逐圈读数 = `wrap 5 k`（`#eval` 全 `true`），
   第 `31` 圈交账读出 `some 31 = 2^5 - 1`。所以加宽就把天花板从 `15` 抬到 `31`。
4. **“回扫撞空白”不是断因**（对照 B）：`w = 4` 和 `w = 5` **都有**这一手——到顶那圈
   （`k = 2^w - 2`）回扫撞到块后的 `z0` 分隔格后从 `135` 交账到 `116`；这是设计出口，
   两个宽度都在同一处交账，`w = 5` 交账后照样读出 `31`。它限制的是“交账那圈不按常圈闭合”，
   不是“`k > 16` 不闭合”的原因。

## 假设（显式标注）

- `cap_lap_fails_general`：一般 `w` 的端圈 `¬ LapCloseable w (2^w - 1)` **未证**。
  本文件只 `decide` 了 `w = 4`（`15`）与 `w = 5`（`31`）两个实例，并把一般版作为
  `stuck_if` 的**显式假设**参数传入（不新增 axiom，只是定理前提）。
- `w = 5` 的“整机”实证落在 `SavitchFullLedger` 的前缀账机器 `realTM18b` 上
  （`full_ledger` / `readback_w5` 已证 `417` 步读出 `31`）；`realTM24` 是 4 位硬连线的
  写回整机，没有 `w` 参数，本文件**不**假装它已参数化。
-/

import PvsNP.BlockWrapMachine
import PvsNP.SavitchBlockCapacity
import PvsNP.SavitchFullLedger
import PvsNP.SavitchLapClosed

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace Round15Stuck

open TM SavitchRealTM SavitchScratchW SavitchParamWidth SavitchLapGeneral
  SavitchLedgerGeneral SavitchBlockReset SavitchSimRel24 SavitchCombined
  SavitchRewind SavitchFullLedger SavitchWField SavitchCounterAudit
  SavitchLapClosed BlockWrapMachine

/-! ## §0 观测工具 -/

/-- 真机带面偏移 `6` 的 4 位写回块读数。 -/
def blk24 (c : Cfg Q24 Alph) : Option ℕ :=
  readScratchW ((SavitchBlockReset.band24 c).drop 6) 4

/-- 带面逐格字母码（`#eval` 用）。 -/
def bandCodes (c : Cfg Q24 Alph) : List ℕ :=
  (SavitchBlockReset.band24 c).map (fun a => a.val)

/-- **常圈可闭合**（带 `w` 参数）：`lapCostW w k` 步把圈起点 `k` 送到圈起点 `k+1`。 -/
abbrev LapCloseable (w k : ℕ) : Prop :=
  realTM18b.run (lapCostW w k) (startKw w k) = startKw w (k + 1)

/-- **整机（写回）一圈可闭合**（`realTM24`，4 位硬连线）。 -/
abbrev RealLap (k : ℕ) : Prop :=
  realTM24.run (22 + lapCostW 4 k) (C k) = C (k + 1)

/-! ## §1 别名：`C 16 = C 0`、`C 17 = C 1`（`#eval` 与定理） -/

/-- `k = 16` 与 `k = 0` 在整机配置上逐字相等（4 位计数器分不出这两圈）。 -/
theorem C_16_eq_C_0 : C 16 = C 0 := by decide

/-- **`C 17 = C 1`**：第 17 圈的起点就是第 1 圈的起点，逐字相等。 -/
theorem C_17_eq_C_1 : C 17 = C 1 := by decide

/-- `C 18 = C 2`（17 的后继也是 2 的后继）。 -/
theorem C_18_eq_C_2 : C 18 = C 2 := by decide

/-- `C 32 = C 0`（整整两圈之后仍是 0）。 -/
theorem C_32_eq_C_0 : C 32 = C 0 := by decide

/-- `C 15 ≠ C 0`：断点那一圈与 0 圈**不是**同一个配置（真实回读也是 `some 15`）。 -/
theorem C_15_ne_C_0 : C 15 ≠ C 0 := by decide

/-! ## §2 `k = 17` 没有异常步：轨迹与第 1 圈逐步相同 -/

/-- **`k = 17` 那一圈的前 `35` 步与 `k = 1` 逐步逐字相等**（不是“大概一样”，是全等）。 -/
theorem lap17_eq_lap1 : ∀ t : Fin 35,
    realTM24.run t.1 (C 17) = realTM24.run t.1 (C 1) := by
  decide

/-- **`k = 17` 这一圈照常闭合到 `C 18`**（`22 + lapCostW 4 17 = 34` 步）。 -/
theorem lap17_ends_C18 :
    realTM24.run (22 + lapCostW 4 17) (C 17) = C 18 := by
  decide

/-- 由此 `RealLap 17` 成立：17 不是卡点，它是 1 的别名。 -/
theorem realLap_17 : RealLap 17 := lap17_ends_C18

/-- `RealLap 16` 也成立：16 是 0 的别名，跑的是第 0 圈。 -/
theorem realLap_16 : RealLap 16 := by decide

/-! ## §3 真断点：`k = 15` 的写回第 `11` 步（进位冲出 4 位） -/

/-- `k = 14`（对照）：写回把块从 `14` 加到 `15`，**3** 次进位就停在满值。 -/
theorem k14_block_trace :
    blk24 (realTM24.run 7 (C 14)) = some 14
      ∧ blk24 (realTM24.run 8 (C 14)) = some 15 := by
  decide

/-- `k = 15`：块 `15 → 14 → 12 → 8 → 0`，第 **4** 次进位把 `16` 冲出 4 位、丢成 `0`。 -/
theorem k15_block_trace :
    blk24 (realTM24.run 8 (C 15)) = some 14
      ∧ blk24 (realTM24.run 9 (C 15)) = some 12
      ∧ blk24 (realTM24.run 10 (C 15)) = some 8
      ∧ blk24 (realTM24.run 11 (C 15)) = some 0 := by
  decide

/-- **定位“第一个”异常步**：`t < 11` 块读数从不为 `0`（`k = 15` 的前 11 步都还对）。
    第 `11` 步才第一次读到 `0`（`k15_block_trace` 第 4 项）。 -/
theorem k15_no_zero_before : ∀ t : Fin 11,
    blk24 (realTM24.run t.1 (C 15)) ≠ some 0 := by
  decide

/-- `k = 15` 这一圈 `40` 步后回到 `127`、块读 `some 0`，但**逐字 ≠ `C 0`**。 -/
theorem k15_40_ne_C0 : realTM24.run (22 + lapCostW 4 15) (C 15) ≠ C 0 := by
  decide

/-- 残留物在带面第 `5` 格：断轨后是 `z1`（码 `3`），而 `C 0` 那里是 `z0`（码 `2`）。 -/
theorem k15_residue :
    (bandCodes (realTM24.run 40 (C 15))).getD 5 0 = 3
      ∧ (bandCodes (C 0)).getD 5 0 = 2 := by
  decide

/-- `RealLap 14` 成立（`round14_ok` 的同一事实），但 `RealLap 15` 失败——
    **断口在 `14 → 15` 之后、`15 → 16` 之前，不在 16/17**。 -/
theorem realLap_14 : RealLap 14 := by decide

theorem realLap_15_false : ¬ RealLap 15 := by
  intro h
  have h' : realTM24.run (22 + lapCostW 4 15) (C 15) ≠ C 0 := k15_40_ne_C0
  exact h' (h.trans C_16_eq_C_0)

/-! ## §4 编码限制定理：`w` 位字段永远读不出 `k ≥ 2^w` -/

/-- 读出的值永远小于 `2^w`。 -/
theorem wrap_lt (w k : ℕ) : BlockWrap.wrap w k < 2 ^ w := by
  unfold BlockWrap.wrap
  exact Nat.mod_lt _ (Nat.two_pow_pos w)

/-- **`block_bits_limit`（验收核心）**：块里写 `k` 的低 `w` 位时，读回的是 `k % 2^w`
    且它 ≠ `k`——只要 `2^w ≤ k`，信息已经被丢掉了。 -/
theorem block_bits_limit (w k : ℕ) (hk : 2 ^ w ≤ k) (rest : List Alph) :
    readScratchW (scratchW w k ++ rest) w = some (BlockWrap.wrap w k)
      ∧ BlockWrap.wrap w k ≠ k := by
  refine ⟨readout_of_block w k rest, ?_⟩
  have h1 : BlockWrap.wrap w k < 2 ^ w := wrap_lt w k
  omega

/-- **更强的说法**：`k ≥ 2^w` 时，任何“块里写 `k`”的带面都读不出 `k`。
    这是 A 判定（编码限制）的正式形式：不是机器坏，是字段位数不够。 -/
theorem readout_never_k (w k : ℕ) (hk : 2 ^ w ≤ k) (rest : List Alph) :
    readScratchW (scratchW w k ++ rest) w ≠ some k := by
  intro h
  have h1 := (block_bits_limit w k hk rest).1
  rw [h1] at h
  have h2 := (block_bits_limit w k hk rest).2
  exact h2 (Option.some.inj h)

/-- 具体一格：`w = 4` 时 `16` 读不出来（读回 `0`）。 -/
theorem sixteen_unreadable_w4 (rest : List Alph) :
    readScratchW (scratchW 4 16 ++ rest) 4 = some 0
      ∧ readScratchW (scratchW 4 16 ++ rest) 4 ≠ some 16 := by
  refine ⟨?_, ?_⟩
  · rw [readout_of_block]; decide
  · exact readout_never_k 4 16 (by decide) rest

/-! ## §5 `w = 5`：到第 `31` 圈，逐圈对 `wrap 5 k` -/

/-- **任意 `w`、任意 `m` 圈后的读数**（走 `run_prefix`，不是抽样）：
    `prefixCost w m` 步后块读回 `wrap w m`。 -/
theorem readout_after_laps (w m : ℕ) (hm : m ≤ 2 ^ w - 2) :
    readScratchW ((tapeOf (realTM18b.run (prefixCost w m) (startKw w 0))).drop 1) w
      = some (BlockWrap.wrap w m) := by
  rw [run_prefix w m hm, startKw_tape]
  simpa using readout_of_block w m []

/-- **`w5_check`（定理版）**：`w = 5` 时 `k = 0..30` 每一圈跑完的读数都 = `wrap 5 k`。 -/
theorem w5_all_thirty_laps : ∀ m : Fin 31,
    readScratchW ((tapeOf (realTM18b.run (prefixCost 5 m.1) (startKw 5 0))).drop 1) 5
      = some (BlockWrap.wrap 5 m.1) := by
  intro m
  exact readout_after_laps 5 m.1 (by omega)

/-- `w = 5` 交账那圈：`prefixCost 5 30 + 13 = 417` 步后落在交账态 `116`。 -/
theorem w5_top_state :
    (realTM18b.run (prefixCost 5 30 + 13) (startKw 5 0)).state.val = 116 := by
  decide

/-- **加宽后的天花板**：`w = 5` 跑到第 `31` 圈，读回 `some 31`（= `2^5 - 1`）。 -/
theorem w5_top_read :
    readScratchW
        ((tapeOf (realTM18b.run (prefixCost 5 30 + 13) (startKw 5 0))).drop 1) 5
      = some 31 := by
  decide

/-- 读回值就是满值 `2^5 - 1`，且 `31 ≠ 32`（差一格，不是饱和到 32）。 -/
theorem w5_top_is_cap : (31 : ℕ) = 2 ^ 5 - 1 ∧ (31 : ℕ) ≠ 2 ^ 5 := by
  refine ⟨by norm_num, by norm_num⟩

/-- **`w = 4` 前 `14` 圈（`k ≤ 13`）逐圈闭合**（`lap_closed` 的直接实例）。 -/
theorem w4_normal_laps : ∀ k : Fin 14, LapCloseable 4 k.1 := by
  intro k
  exact lap_closed 4 k.1 (by omega)

/-- **`w = 5` 前 `30` 圈（`k ≤ 29`）逐圈闭合**——加宽后能正常数到 `30`。 -/
theorem w5_normal_laps : ∀ k : Fin 30, LapCloseable 5 k.1 := by
  intro k
  exact lap_closed 5 k.1 (by omega)

/-- 到顶前一圈（`k = 2^w - 2`）不按常圈闭合：`w = 4` 的 `14` 交账到 `116`。 -/
theorem w4_penultimate_handoff :
    (realTM18b.run 12 (startKw 4 14)).state.val = 116 := by
  decide

/-- 同一件事 `w = 5`：`k = 30` 第 `13` 步交账到 `116`（两个宽度同一处交账）。 -/
theorem w5_penultimate_handoff :
    (realTM18b.run 13 (startKw 5 30)).state.val = 116 := by
  decide

/-- `w = 4` 的 `k = 14` 常圈失败（撞 `z0` 交账）；`w = 5` 的 `k = 30` 同理。 -/
theorem penultimate_laps_fail :
    ¬ LapCloseable 4 14 ∧ ¬ LapCloseable 5 30 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- 对照数字：`w = 4` 天花板 `15`、`w = 5` 天花板 `31`——`15 ≠ 31`。 -/
theorem caps_differ : (2 : ℕ) ^ 4 - 1 ≠ 2 ^ 5 - 1 := by norm_num

/-! ## §6 `stuck_if`：端圈失败 ⇒ 所有落在端残基上的 `k` 都失败 -/

/-- 块编码的周期：`k + 2^w` 与 `k` 的低 `w` 位逐位相同。 -/
theorem div_two_pow_period (w i k : ℕ) (hi : i ≤ w) :
    (k + 2 ^ w) / 2 ^ i = k / 2 ^ i + 2 ^ (w - i) := by
  have hw : 2 ^ w = 2 ^ i * 2 ^ (w - i) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hw]
  exact Nat.add_mul_div_left k (2 ^ (w - i)) (Nat.two_pow_pos i)

/-- `2^n % 2 = 0`（`n > 0`）。 -/
theorem two_pow_mod_two (n : ℕ) (hn : 0 < n) : 2 ^ n % 2 = 0 := by
  cases n with
  | zero => omega
  | succ m =>
      rw [Nat.pow_succ]
      simp [Nat.mul_comm]

/-- 取模后的“第 `i` 位”以 `2^w` 为周期。 -/
theorem mod_bit_period (w i k : ℕ) (hi : i < w) :
    (k + 2 ^ w) / 2 ^ i % 2 = k / 2 ^ i % 2 := by
  rw [div_two_pow_period w i k (by omega), Nat.add_mod,
    two_pow_mod_two (w - i) (by omega), Nat.add_zero, Nat.mod_mod]

/-- `wField` 以 `2^w` 为周期（逐位相同）。 -/
theorem wField_period (w k : ℕ) : wField w (k + 2 ^ w) = wField w k := by
  induction w generalizing k with
  | zero => rfl
  | succ w ih =>
      rw [wField_succ, wField_succ]
      have hbit : bitAt (k + 2 ^ (w + 1)) 0 = bitAt k 0 := by
        unfold bitAt
        rw [mod_bit_period (w + 1) 0 k (by omega)]
      have hdiv : (k + 2 ^ (w + 1)) / 2 = k / 2 + 2 ^ w := by
        have hw : 2 ^ (w + 1) = 2 * 2 ^ w := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hw]
        exact Nat.add_mul_div_left k (2 ^ w) (by norm_num)
      rw [hbit, hdiv, ih]

/-- `scratchW` 以 `2^w` 为周期。 -/
theorem scratchW_period (w k : ℕ) : scratchW w (k + 2 ^ w) = scratchW w k := by
  unfold scratchW
  rw [wField_period]

/-- 圈起点 `startKw` 以 `2^w` 为周期：第 `k + 2^w` 圈的起点就是第 `k` 圈的起点。 -/
theorem startKw_period (w k : ℕ) : startKw w (k + 2 ^ w) = startKw w k := by
  unfold startKw
  rw [scratchW_period]

/-- `takeWhile` 在同长逐点相等的谓词下相等。 -/
theorem takeWhile_congr_list : ∀ (l : List ℕ) (f g : ℕ → Bool),
    (∀ a ∈ l, f a = g a) → l.takeWhile f = l.takeWhile g
  | [], _, _, _ => rfl
  | a :: t, f, g, h => by
      have ha : f a = g a := h a (by simp)
      simp only [List.takeWhile_cons, ha]
      cases hga : g a with
      | false => rfl
      | true =>
          simpa [hga] using takeWhile_congr_list t f g (fun b hb => h b (by simp [hb]))

/-- `trailOnesW` 以 `2^w` 为周期（低位窗口逐位相同，扫描停在同一处）。 -/
theorem trailOnesW_period (w k : ℕ) : trailOnesW w (k + 2 ^ w) = trailOnesW w k := by
  unfold trailOnesW
  congr 1
  apply takeWhile_congr_list
  intro i hi
  rw [mod_bit_period w i k (List.mem_range.mp hi)]

/-- 圈长以 `2^w` 为周期。 -/
theorem lapCostW_period (w k : ℕ) : lapCostW w (k + 2 ^ w) = lapCostW w k := by
  unfold lapCostW
  have h2 : trailOnesW w ((k + 2 ^ w) + 1) = trailOnesW w (k + 1) := by
    rw [show k + 2 ^ w + 1 = (k + 1) + 2 ^ w by omega, trailOnesW_period]
  rw [trailOnesW_period, h2]

/-- **常圈的周期**：`LapCloseable w (k + 2^w) ↔ LapCloseable w k`。 -/
theorem LapCloseable_period (w k : ℕ) :
    LapCloseable w (k + 2 ^ w) ↔ LapCloseable w k := by
  unfold LapCloseable
  rw [startKw_period, lapCostW_period,
    show k + 2 ^ w + 1 = (k + 1) + 2 ^ w by omega, startKw_period]

/-- **`stuck_if`（带 `w` 参数）**：若端圈 `2^w - 1` 不闭合，则任何与它同余的 `k`
    （低 `w` 位全 `1`）也不闭合。 — 一般端圈失败是本定理的**显式假设** `hcap`。 -/
theorem stuck_if (w k : ℕ) (hk : k % 2 ^ w = 2 ^ w - 1)
    (hcap : ¬ LapCloseable w (2 ^ w - 1)) : ¬ LapCloseable w k := by
  have hdecomp : k = k % 2 ^ w + 2 ^ w * (k / 2 ^ w) :=
    (Nat.mod_add_div k (2 ^ w)).symm
  have key : ∀ q : ℕ, LapCloseable w (k % 2 ^ w + 2 ^ w * q)
      ↔ LapCloseable w (k % 2 ^ w) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, LapCloseable_period, ih]
  rw [hdecomp, key, hk]
  exact hcap

/-- 端圈失败的 `w = 4` 实例（`15` 装不进 4 位后继 `16`）。 -/
theorem cap_fails_w4 : ¬ LapCloseable 4 15 := by decide

/-- 端圈失败的 `w = 5` 实例（`31` 装不进 5 位后继 `32`）。 -/
theorem cap_fails_w5 : ¬ LapCloseable 5 31 := by decide

/-- 实例化：`w = 4` 时所有 `k ≡ 15 (mod 16)` 的常圈都不闭合（`31`、`47`……）。 -/
theorem stuck_at_cap_w4 (k : ℕ) (hk : k % 2 ^ 4 = 15) :
    ¬ LapCloseable 4 k :=
  stuck_if 4 k (by simpa using hk) cap_fails_w4

/-- 实例化：`w = 5` 时所有 `k ≡ 31 (mod 32)` 的常圈都不闭合（`63`、`95`……）。 -/
theorem stuck_at_cap_w5 (k : ℕ) (hk : k % 2 ^ 5 = 31) :
    ¬ LapCloseable 5 k :=
  stuck_if 5 k (by simpa using hk) cap_fails_w5

/-! ## §7 整机 `realTM24` 的同一周期（4 位硬连线） -/

/-- 整机配置 `C` 以 `16` 为周期。 -/
theorem C_period (k : ℕ) : C (k + 16) = C k := by
  have h : k + 16 = k + 2 ^ 4 := by norm_num
  rw [h]
  unfold SavitchLedgerGeneral.C
  rw [scratchW_period]

/-- **整机一圈的周期**：`RealLap (k + 16) ↔ RealLap k`。 -/
theorem RealLap_period (k : ℕ) : RealLap (k + 16) ↔ RealLap k := by
  have hc : lapCostW 4 (k + 16) = lapCostW 4 k := by
    have h : k + 16 = k + 2 ^ 4 := by norm_num
    rw [h, lapCostW_period]
  unfold RealLap
  rw [C_period, hc,
    show k + 16 + 1 = (k + 1) + 16 by omega, C_period]

/-- **`real_stuck_if`**：整机上所有 `k ≡ 15 (mod 16)` 的“一圈”都失败——
    包含 `k = 15`（首个）、`31`、`47`……；而 `16`、`17` 不在其中（它们是 `0`、`1` 的别名）。 -/
theorem real_stuck_if (k : ℕ) (hk : k % 16 = 15) : ¬ RealLap k := by
  have key : ∀ q : ℕ, RealLap (k % 16 + 16 * q) ↔ RealLap (k % 16) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, RealLap_period, ih]
  have hdecomp : k = k % 16 + 16 * (k / 16) :=
    (Nat.mod_add_div k 16).symm
  rw [hdecomp, key, hk]
  exact realLap_15_false

/-- 数字：断点 `15` 不等于 `16`，也不同于“第 17 圈”的 `17`。 -/
theorem breakpoint_numbers : (15 : ℕ) ≠ 16 ∧ (15 : ℕ) ≠ 17 ∧ (16 : ℕ) ≠ 17 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- 第 `17` 圈闭合而第 `15` 圈失败——两个数字不许混。 -/
theorem seventeen_closes_fifteen_not : RealLap 17 ∧ ¬ RealLap 15 :=
  ⟨realLap_17, realLap_15_false⟩

/-! ## §8 `#eval` 实测 -/

-- 别名：C15≠C0，C16=C0，C17=C1，C18=C2，C32=C0，C33=C1
#eval (C 15 == C 0, C 16 == C 0, C 17 == C 1, C 18 == C 2, C 32 == C 0, C 33 == C 1)

-- k = 17 那一圈与 k = 1 那一圈：t ≤ 34 逐步全等（应打印 true）
#eval (List.range 35).all (fun t => realTM24.run t (C 17) == realTM24.run t (C 1))

-- k = 17 跑到第 34 步正好是 C 18（应打印 true）
#eval realTM24.run (22 + lapCostW 4 17) (C 17) == C 18

-- 一圈闭合性：k = 14 true、15 false、16 true、17 true
#eval (decide (RealLap 14), decide (RealLap 15), decide (RealLap 16), decide (RealLap 17))

-- k = 15 的写回轨迹：块 15 → 14 → 12 → 8 → 0（第 11 步冲出 4 位）
#eval (List.range 41).map (fun t =>
  let c := realTM24.run t (C 15)
  (t, q24Code c.state, blk24 c))

-- 断点后的带面 vs C 0 的带面（第 5 格：3 vs 2）
#eval (bandCodes (realTM24.run 40 (C 15)), bandCodes (C 0))

-- w = 5 逐圈对 wrap：k = 0..30 全 true（31 个点，跑真机前缀账）
#eval (List.range 31).all (fun k =>
  readScratchW ((tapeOf (realTM18b.run (prefixCost 5 k) (startKw 5 0))).drop 1) 5
    == some (BlockWrap.wrap 5 k))

-- w = 5 天花板：417 步到交账态 116，读回 some 31
#eval (realTM18b.run (prefixCost 5 30 + 13) (startKw 5 0)).state.val
#eval readScratchW ((tapeOf (realTM18b.run (prefixCost 5 30 + 13) (startKw 5 0))).drop 1) 5

-- w = 4 天花板 15 与 w = 5 天花板 31 不是一个数
#eval (2 ^ 4 - 1, 2 ^ 5 - 1, decide ((2 : ℕ) ^ 4 - 1 ≠ 2 ^ 5 - 1))

/-! ## §9 公理表 -/

#print axioms C_16_eq_C_0
#print axioms C_17_eq_C_1
#print axioms C_18_eq_C_2
#print axioms C_32_eq_C_0
#print axioms C_15_ne_C_0
#print axioms lap17_eq_lap1
#print axioms lap17_ends_C18
#print axioms realLap_17
#print axioms realLap_16
#print axioms k14_block_trace
#print axioms k15_block_trace
#print axioms k15_no_zero_before
#print axioms k15_40_ne_C0
#print axioms k15_residue
#print axioms realLap_14
#print axioms realLap_15_false
#print axioms wrap_lt
#print axioms block_bits_limit
#print axioms readout_never_k
#print axioms sixteen_unreadable_w4
#print axioms readout_after_laps
#print axioms w5_all_thirty_laps
#print axioms w5_top_state
#print axioms w5_top_read
#print axioms w5_top_is_cap
#print axioms w4_normal_laps
#print axioms w5_normal_laps
#print axioms w4_penultimate_handoff
#print axioms w5_penultimate_handoff
#print axioms penultimate_laps_fail
#print axioms caps_differ
#print axioms div_two_pow_period
#print axioms two_pow_mod_two
#print axioms mod_bit_period
#print axioms wField_period
#print axioms scratchW_period
#print axioms startKw_period
#print axioms takeWhile_congr_list
#print axioms trailOnesW_period
#print axioms lapCostW_period
#print axioms LapCloseable_period
#print axioms stuck_if
#print axioms cap_fails_w4
#print axioms cap_fails_w5
#print axioms stuck_at_cap_w4
#print axioms stuck_at_cap_w5
#print axioms C_period
#print axioms RealLap_period
#print axioms real_stuck_if
#print axioms breakpoint_numbers
#print axioms seventeen_closes_fifteen_not

end Round15Stuck
end PvsNP
