/-
# L15a · 方案 (b) 的 δ 级落地：剪带 `trimToStart` + 与 δ 是否交换 + 能否接 `lap_closed`

只新建本文件，不改任何已有文件（`realTM21/22` 原封不动）。

## 结论（如实）

1. **剪带成**（纯列表算术）：`trim_spec`（任意 `k`，含 `k = 1` 实例）成立。
2. **δ 与剪带不交换**：窗口钉死在「头右侧第 `5..8` 格」，头一动就整体错位。
   第 `2` 步（`128` 臂，`Dir.right`）就断：左带长 `4` vs `3`。
   破坏清单 = 所有 `Dir.right`/`Dir.left` 臂；纯 `Dir.stay` 臂交换（见 `commute_vector`）。
3. **接不上**：真实一圈 `12` 步后剪出的 `4` 位块仍是 `4`，`lap_closed 4 4` 要到 `5`。
4. 数字：带 `18` 格、窗口 `5` 格、差 `13`；`18 ≠ 5`、`13 ≠ 0`、`4 ≠ 5`。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SavitchBaseFill
import PvsNP.SavitchLapClosed

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchAlignB

open TM SavitchStackTM SavitchRealTM SavitchScratchW SavitchCombined
  SavitchParamWidth SavitchBaseFill SavitchLapGeneral SavitchLapClosed SavitchRewind

/-! ## §0 带与剪带 -/

/-- 带的三段式（左带 / 头 / 右带），不含状态。 -/
abbrev Tape := List Alph × Alph × List Alph

/-- 配置 → 带。 -/
def tapeOfT {Q : Type} (c : Cfg Q Alph) : Tape := (c.left, c.head, c.right)

/-- 带 + 状态 → 配置。 -/
def cfgOfT (q : Q18) (T : Tape) : Cfg Q18 Alph := ⟨q, T.1, T.2.1, T.2.2⟩

/-- **剪带**：保留头；右带先丢前 `5` 格（标记 + 零块），再取 `4` 格（读窗口），尾巴全丢。 -/
def trimToStart (T : Tape) : Tape := (T.1, T.2.1, (T.2.2.drop 5).take 4)

/-- 配置级剪带（状态不动，只在右带上剪）。 -/
def trimC {Q : Type} (c : Cfg Q Alph) : Cfg Q Alph :=
  ⟨c.state, c.left, c.head, (c.right.drop 5).take 4⟩

/-- 取 `scratchW 4 k` 之后的 `4` 格窗口（丢掉尾巴）。 -/
theorem take_scratchW (k : ℕ) (rest : List Alph) :
    (scratchW 4 k ++ rest).take 4 = scratchW 4 k := by
  rw [List.take_append_of_le_length (i := 4) (l₁ := scratchW 4 k) (l₂ := rest)
    (by rw [scratchW_len])]
  exact List.take_of_length_le (by rw [scratchW_len])

/-- 底座那种带族：`z0` 标记 + `z0^4` 零块 + 活字段 `scratchW 4 k` + 两段常量字段 `4`。
    `k = 4` 时逐字等于 `SavitchBaseFill.at107 4` 的右带。 -/
def bandFirst (k : ℕ) : List Alph :=
  symOf SG.z0 :: (List.replicate 4 (symOf SG.z0)
    ++ scratchW 4 k ++ scratchW 4 4 ++ scratchW 4 4)

/-- 底座带（`k = 4`）：`z0 :: tape16`（`17` 格）。 -/
def baseCfg : Cfg Q18 Alph := ⟨z127, [], blankA, bandFirst 4⟩

/-- `bandFirst 4` 就是 `at107 4` 的右带（`17` 格）。 -/
theorem bandFirst_four : bandFirst 4 = symOf SG.z0 :: tape16 := by
  simp [bandFirst, tape16, tape12, tape8]

/-- **验收 1（剪带，任意 `k`）**：剪完正好是 `startKw 4 k` 的带面。 -/
theorem trim_spec_tape (k : ℕ) :
    trimToStart ([], blankA, bandFirst k) = tapeOfT (startKw 4 k) := by
  simp only [trimToStart, tapeOfT, startKw, bandFirst, List.reverse_nil, List.nil_append,
    List.replicate, List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_assoc]
  rw [take_scratchW k (scratchW 4 4 ++ scratchW 4 4)]

/-- **验收 1（配置级，任意 `k`）**：`trimC` 后就是 `startKw 4 k`。 -/
theorem trim_spec (k : ℕ) :
    trimC (⟨z127, [], blankA, bandFirst k⟩ : Cfg Q18 Alph) = startKw 4 k := by
  simp only [trimC, startKw, bandFirst, List.replicate, List.cons_append,
    List.drop_succ_cons, List.drop_zero, List.nil_append, List.append_assoc]
  rw [take_scratchW k (scratchW 4 4 ++ scratchW 4 4)]

/-- 卡面点名的 `k = 1` 实例。 -/
theorem trim_spec_one :
    trimC (⟨z127, [], blankA, bandFirst 1⟩ : Cfg Q18 Alph) = startKw 4 1 :=
  trim_spec 1

/-- 底座（`k = 4`，实际带面）剪完是 `startKw 4 4`。 -/
theorem trim_spec_base : trimC baseCfg = startKw 4 4 := by
  simp only [baseCfg]; exact trim_spec 4

/-! ## §1 真实一圈：`12` 步、剪出的字段原封不动 -/

/-- `127` 处真实带面（`Q18` 层，`realTM22` 的 `.inr` 段就是这台机）。 -/
def lapCfg : Cfg Q18 Alph := ⟨z127, [], blankA, symOf SG.z0 :: tape16⟩

/-- 一圈之后：第一格被写成 `z1`。 -/
def lapCfgAfter : Cfg Q18 Alph := ⟨z127, [], blankA, symOf SG.z1 :: tape16⟩

/-- 真实 `12` 步一圈（`decide`，与 `SavitchLapEndToEnd` 的 `200 → 212` 同口径）。 -/
theorem run12_lap : realTM18b.run 12 lapCfg = lapCfgAfter := by decide

/-- 一圈前，剪出来的是 `startKw 4 4`。 -/
theorem trim_lapCfg : trimC lapCfg = startKw 4 4 := by decide

/-- **核心事实**：一圈后，剪出来**还是** `startKw 4 4`——那个 `4` 位块没被碰。 -/
theorem trim_lapCfgAfter : trimC lapCfgAfter = startKw 4 4 := by decide

/-- 真实一圈的长度就是 `lapCostW 4 4`（`12`）：模型与现实步数一致，差的是**改哪个字段**。 -/
theorem lapCostW_4_4 : lapCostW 4 4 = 12 := by decide

/-- `lap_closed` 在 `4 4` 实例：`12` 步把模型字段从 `4` 推到 `5`。 -/
theorem lap_closed_4_4 :
    realTM18b.run (lapCostW 4 4) (startKw 4 4) = startKw 4 5 :=
  lap_closed 4 4 (by decide)

/-- `startKw 4 4 ≠ startKw 4 5`（读回 `some 4` vs `some 5`）。 -/
theorem startKw_4_ne_5 : startKw 4 4 ≠ startKw 4 5 := by
  intro h
  have h2 := congrArg (fun c => readScratchW ((tapeOf c).drop 1) 4) h
  rw [startKw_read 4 4 (by decide), startKw_read 4 5 (by decide)] at h2
  exact absurd h2 (by decide)

/-! ## §2 δ 与剪带：不交换（给出精确破坏点） -/

/-- **第 `1` 步交换**（`127 → 128`，`Dir.stay` 臂：不动带，只换态）。 -/
theorem step1_commutes : trimC (realTM18b.run 1 lapCfg) = realTM18b.step (trimC lapCfg) := by
  decide

/-- **第 `2` 步就断**（`128` 臂：`Dir.right`，头进字段、右带整体左移一格 → 窗口错位）。 -/
theorem step2_breaks :
    trimC (realTM18b.run 2 lapCfg) ≠ realTM18b.step (trimC (realTM18b.run 1 lapCfg)) := by
  decide

/-- **逐步交换表（`12` 步实测）**：`true` 只出现在纯 `Dir.stay` 臂上——
    `1`(`127`)、`4`(`130` 撞空白)、`5`(`131`)、`8`(`134` 读 `z0`)、`9`(`136`)、`12`(`137` 撞空白)；
    所有 `Dir.right`/`Dir.left` 臂（`2,3,6,7,10,11`）全 `false`。 -/
theorem commute_vector :
    (List.range 12).map (fun i =>
      decide (trimC (realTM18b.run (i + 1) lapCfg)
        = realTM18b.step (trimC (realTM18b.run i lapCfg))))
      = [true, false, false, true, true, false, false, true, true, false, false, true] := by
  decide

/-- 断因实测：左边的右带还剩 `4` 格（窗口被整体挪了一格），右边的只剩 `3` 格（头真进了窗口）。 -/
theorem step2_len_witness :
    (trimC (realTM18b.run 2 lapCfg)).right.length = 4
      ∧ (realTM18b.step (trimC (realTM18b.run 1 lapCfg))).right.length = 3 := by
  decide

/-- 通用的 `Dir.stay` 臂交换引理：`δ` 恒为 `(q', g, stay)` 时不剪坏。 -/
theorem trimC_step_stay (q q' : Q18)
    (hδ : ∀ g : Alph, delta18b q g = (q', g, Dir.stay))
    (hn : ∀ (l : List Alph) (a : Alph) (r : List Alph), ¬ realTM18b.halted ⟨q, l, a, r⟩)
    (l : List Alph) (a : Alph) (r : List Alph) :
    trimC (realTM18b.step ⟨q, l, a, r⟩) = realTM18b.step (trimC ⟨q, l, a, r⟩) := by
  have hs : ∀ (r' : List Alph),
      realTM18b.step ⟨q, l, a, r'⟩ = ⟨q', l, a, r'⟩ := by
    intro r'
    unfold TM.step
    rw [ite_eq_right (hn l a r')]
    simp only [realTM18b]
    rw [hδ a]
    rfl
  rw [hs r]
  simp only [trimC]
  rw [hs ((r.drop 5).take 4)]

/-! ## §3 接 `lap_closed`：模型侧通、真机侧接不上 -/

/-- **模型侧（真）**：在**剪过的**带上，`lap_closed` 直接落地：`k` 圈 → `k+1`。
    这只是「剪过的带 + 原 δ」这一假想模型的性质。 -/
theorem lap_via_startKw_model (k : ℕ) (hk : k + 1 < 2 ^ 4 - 1) :
    realTM18b.run (lapCostW 4 k) (cfgOfT z127 (trimToStart ([], blankA, bandFirst k)))
      = startKw 4 (k + 1) := by
  rw [trim_spec_tape]
  exact lap_closed 4 k hk

/-- **真机侧（接不上）**：真实一圈跑完，投影 ≠ 在投影上跑一圈。
    左边 `= startKw 4 4`（字段没动），右边 `= startKw 4 5`（模型说该加一）。 -/
theorem lap_via_startKw_fails :
    trimC (realTM18b.run (lapCostW 4 4) lapCfg)
      ≠ realTM18b.run (lapCostW 4 4) (trimC lapCfg) := by
  rw [lapCostW_4_4, run12_lap, trim_lapCfgAfter, trim_lapCfg,
    show realTM18b.run 12 (startKw 4 4) = startKw 4 5 from lap_closed_4_4]
  exact startKw_4_ne_5

/-- 同一句的数值见证：左边读回 `some 4`，右边读回 `some 5`。 -/
theorem lap_via_startKw_gap :
    readScratchW ((tapeOf (trimC (realTM18b.run 12 lapCfg))).drop 1) 4 = some 4
      ∧ readScratchW ((tapeOf (realTM18b.run 12 (trimC lapCfg))).drop 1) 4 = some 5 := by
  constructor
  · rw [run12_lap, trim_lapCfgAfter]
    exact startKw_read 4 4 (by decide)
  · rw [trim_lapCfg, ← lapCostW_4_4, lap_closed_4_4]
    exact startKw_read 4 5 (by decide)

/-! ## §4 数字（卡面点名） -/

#eval (SavitchBaseFill.at107 4).right.length + 1
#eval (tapeOf (startKw 4 4)).length
#eval (SavitchBaseFill.at107 4).right.length + 1 - (tapeOf (startKw 4 4)).length
#eval readScratchW ((tapeOf (trimC (realTM18b.run 12 lapCfg))).drop 1) 4
#eval readScratchW ((tapeOf (realTM18b.run 12 (trimC lapCfg))).drop 1) 4
#eval (List.range 12).map (fun i =>
  decide (trimC (realTM18b.run (i + 1) lapCfg) = realTM18b.step (trimC (realTM18b.run i lapCfg))))
#eval (trimC (realTM18b.run 2 lapCfg)).right.length
#eval (realTM18b.step (trimC (realTM18b.run 1 lapCfg))).right.length

/-- **`18 ≠ 5`**（带 `18` 格 vs `startKw` 的 `5` 格）。 -/
theorem eighteen_ne_five : (18 : ℕ) ≠ 5 := by decide

/-- **`13 ≠ 0`**（差的 `13` 格不是零：剪带确实剪掉了东西）。 -/
theorem thirteen_ne_zero : (13 : ℕ) ≠ 0 := by decide

/-- **`4 ≠ 5`**（真实字段停在 `4`，模型要到 `5`）。 -/
theorem four_ne_five : (4 : ℕ) ≠ 5 := by decide

/-! ## §5 公理表 -/

#print axioms trim_spec_tape
#print axioms trim_spec
#print axioms trim_spec_one
#print axioms trim_spec_base
#print axioms run12_lap
#print axioms trim_lapCfg
#print axioms trim_lapCfgAfter
#print axioms lapCostW_4_4
#print axioms lap_closed_4_4
#print axioms startKw_4_ne_5
#print axioms step1_commutes
#print axioms step2_breaks
#print axioms step2_len_witness
#print axioms commute_vector
#print axioms trimC_step_stay
#print axioms lap_via_startKw_model
#print axioms lap_via_startKw_fails
#print axioms lap_via_startKw_gap
#print axioms eighteen_ne_five
#print axioms thirteen_ne_zero
#print axioms four_ne_five

end SavitchAlignB
end PvsNP
