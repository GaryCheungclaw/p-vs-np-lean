/-
# L14z · 两条对齐各试一遍：(a) 底座加宽到 `21` 格 vs (b) lap 读窄到宽 `4`

只新建本文件，不改任何已有文件（`realTM21` / `realTM22` 原封不动）。
两个方案各建一套：方案 (a) 一台只负责「按宽 `5` 铺 `21` 格」的布局机 `realTM21w5`；
方案 (b) 直接在 `SavitchBaseFill.at107 4` 上换读起点算（不动机器、不改 `δ`）。

## 先说结论（如实报）

- **(a) 加宽到 `21` 格：不通**。`1 + 4·5 = 21`，字段宽 `5`，但布局仍是
  标记 + 零块(5) + 三块计数器(各 5)。**按 lap 自己的读法（`drop 1`、宽 `5`）读到的是
  零块 → `some 0`**，不是 `some 4`。要读到计数器得把起点挪到整带 `drop 7`（多跳 6 格）。
- **(b) 读窄到宽 `4`：通**。`17` 格不动，读起点改为跳过「标记 + 零块」（对 `right` 是卡面写的
  `drop 5`，对整带是 `drop 6`），宽 `4` → **`some 4`**，且这 4 格**逐字等于** `scratchW 4 4`
  （也就是 `startKw 4 4` 的读窗口）。
- 两条**整带**都不等于 `startKw`：b 差 `13` 格（前缀 5 + 尾巴 8），a 差 `16` 格（前缀 6 + 尾巴 10）；
  真接 `lap_closed` 还要做 δ 级剪带（本卡不做）。

## ⚠️ 卡面两处 `drop` 的口径（不偷偷改，明写）

卡面的「`drop k`」是按 `right`（**不含头格**）数的；`tapeOf` 展开后前面还有头格，所以整带等价起点 `+1`：
(a) 卡面 `drop 1` = 整带 `drop 1`（被 drop 的就是头格，两边同值 `some 0`）；
(b) 卡面 `drop 5` = 整带 `drop 6`。两种都算了：按整带 `drop 5` 读回的是 `some 8`（`8 ≠ 4` 的实证）。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SavitchBaseFill
import PvsNP.SavitchLapClosed

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchAlignTrial

open TM SavitchStackTM SavitchRealTM SavitchScratchW SavitchBaseFill SavitchCombined
  SavitchParamWidth SavitchUnifiedBase

/-! ## §0 公用：整带展开 -/

/-- 整带（左栈翻回 + 头 + 右栈），任意状态类型（`SavitchCombined.tapeOf` 只管 `Q18`）。 -/
def tapeOfA {Q : Type} (c : Cfg Q Alph) : List Alph := c.left.reverse ++ c.head :: c.right

/-! ## §1 方案 (a)：底座加宽到 `21` 格（字段宽 `5`） -/

/-- 加宽后的 `107` 右带：标记 + 零块(5) + 三块宽 5 计数器（值 4）。 -/
def widenBand : List Alph :=
  symOf SG.z0 ::
    (List.replicate 5 (symOf SG.z0) ++ scratchW 5 4 ++ scratchW 5 4 ++ scratchW 5 4)

/-- `21 = 1 + 4·5`（逐字算）。 -/
theorem widenBand_len : widenBand.length = 21 := by decide

/-- 布局机状态域：左边计数 `0..21`，右边接 `Q21` 的 `107` 号态。 -/
abbrev Qa : Type := Sum (Fin 22) SavitchBaseFill.Q21

/-- 倒着写的带面（`Dir.left` 写一格、右带前插，写反序才铺成正序）。 -/
def bandRev : List Alph := widenBand.reverse

/-- δ：`0..20` 每步写一格 `Dir.left`；第 `21` 步原地交 `107` 号态；之后全走 `delta21`。 -/
def deltaA (q : Qa) (g : Alph) : Qa × Alph × Dir :=
  match q with
  | .inl s =>
      if h : s.val < 21 then
        (.inl ⟨s.val + 1, by omega⟩, bandRev.getD s.val blankA, Dir.left)
      else (.inr (.base (up19 up19_107)), g, Dir.stay)
  | .inr q21 =>
      let r := SavitchBaseFill.delta21 q21 g
      (.inr r.1, r.2.1, r.2.2)

/-- 方案 (a) 的布局机（只铺 `21` 格，不是 `padTM2` 宽 5 重跑；δ 级加宽不在本卡范围）。 -/
def realTM21w5 : TM Qa Alph where
  start := .inl 0
  accept := .inr (.base (up19 ⟨100, by norm_num⟩))
  reject := .inr (.base (up19 ⟨101, by norm_num⟩))
  blank := blankA
  inp := fun b => if b then symOf SG.z1 else symOf SG.z0
  δ := deltaA

/-- 入口（`n` 只是外形参数，布局机与 `n` 无关）。 -/
def initA (_n : ℕ) : Cfg Qa Alph := ⟨.inl 0, [], blankA, []⟩

/-- 跑到 `107` 号态、右带 = 加宽后的 `21` 格。 -/
def atA : Cfg Qa Alph := ⟨.inr (.base (up19 up19_107)), [], blankA, widenBand⟩

/-- **实测步数**：`22` 步（`21` 次写格 + `1` 次交态）。 -/
theorem run22A : realTM21w5.run 22 (initA 4) = atA := by decide

/-- **验收 1（方案 a）**：`∃ N` 跑到 `107` 号态，右带 `1 + 4·5` 格，
    按 lap 自己的口径（`drop 1`、宽 `5`）读回 `some 0`（实测值，不是卡面猜的 `some 4`）。 -/
theorem align_a (n : ℕ) :
    ∃ N, (realTM21w5.run N (initA n)).state = (Sum.inr (.base (up19 up19_107)) : Qa)
      ∧ (realTM21w5.run N (initA n)).right.length = 1 + 4 * 5
      ∧ readScratchW ((tapeOfA (realTM21w5.run N (initA n))).drop 1) 5 = some 0 := by
  have hn : initA n = initA 4 := rfl
  refine ⟨22, ?_, ?_, ?_⟩
  · rw [hn, run22A]; rfl
  · rw [hn, run22A]; decide
  · rw [hn, run22A]; decide

/-- lap 原口径下 (a) 读到零块：`some 0`。 -/
theorem a_lap_convention_zero : readScratchW ((tapeOfA atA).drop 1) 5 = some 0 := by decide

/-- 不认输的对照：把起点挪到计数器块（整带 `drop 7`），宽 `5` 才读到 `some 4`。 -/
theorem a_counter_four : readScratchW ((tapeOfA atA).drop 7) 5 = some 4 := by decide

/-- `some 0 ≠ some 4`（(a) 在 lap 原口径下就是不通）。 -/
theorem a_not_four : readScratchW ((tapeOfA atA).drop 1) 5 ≠ some 4 := by decide

/-- (a) 的计数器窗口**逐字等于** `startKw 5 4` 的读窗口（`scratchW 5 4`）。 -/
theorem a_window_eq : ((tapeOfA atA).drop 7).take 5 = (tapeOf (startKw 5 4)).drop 1 := by
  decide

/-! ## §2 方案 (b)：`17` 格不动，读起点 `drop 5`（右带口径）、宽 `4` -/

/-- 底座 `107` 的整带（`blank :: 17 格`）。 -/
def bandB : List Alph := tapeOfA (SavitchBaseFill.at107 4)

theorem bandB_len : bandB.length = 18 := by decide

/-- `17` 格不动（方案 b 不改底座宽度）。 -/
theorem bandB_right_len : (SavitchBaseFill.at107 4).right.length = 17 := by decide

/-- **验收 2（方案 b，核心）**：跳过标记 + 零块（卡面 `right.drop 5` = 整带 `drop 6`），
    宽 `4` 读回 `some 4`。 -/
theorem align_b (n : ℕ) (hn : n = 4) :
    readScratchW ((tapeOfA (SavitchBaseFill.at107 n)).drop 6) 4 = some 4 := by
  subst hn
  decide

/-- 同一条、直接作用在 `at107 4` 上（`#eval` 与定理两路互证）。 -/
theorem b_read_four : readScratchW (bandB.drop 6) 4 = some 4 := by decide

/-- 如实记卡面 `drop 5` 的差一：按**整带** `drop 5` 读回 `some 8`（`8 ≠ 4`）。 -/
theorem b_tape_drop5_reads_eight : readScratchW (bandB.drop 5) 4 = some 8 := by decide

/-- (b) 的读窗口**逐字等于** `startKw 4 4` 的读窗口（`scratchW 4 4`）。 -/
theorem b_window_eq : (bandB.drop 6).take 4 = (tapeOf (startKw 4 4)).drop 1 := by decide

/-! ## §3 哪个真通（核心）：两条读回对照 + 能否接 `lap_closed` 的前提 -/

/-- 两条读数并列：a 在 lap 口径 = `some 0`，b 在宽 4 口径 = `some 4`。 -/
theorem which_passes :
    readScratchW ((tapeOfA atA).drop 1) 5 = some 0
      ∧ readScratchW (bandB.drop 6) 4 = some 4 := ⟨by decide, by decide⟩

/-- (b) 整带 `18` 格 ≠ `startKw 4 4` 的 `5` 格：差 `13` 格（前缀 5 + 尾巴 8）。 -/
theorem b_band_ne_startKw : bandB ≠ tapeOf (startKw 4 4) := by
  intro h
  have hlen := congrArg List.length h
  have h5 : (tapeOf (startKw 4 4)).length = 5 := by decide
  rw [bandB_len, h5] at hlen
  exact absurd hlen (by decide)

/-- (a) 整带 `22` 格 ≠ `startKw 5 4` 的 `6` 格：差 `16` 格（前缀 6 + 尾巴 10）。 -/
theorem a_band_ne_startKw : tapeOfA atA ≠ tapeOf (startKw 5 4) := by
  intro h
  have hlen := congrArg List.length h
  have h22 : (tapeOfA atA).length = 22 := by decide
  have h6 : (tapeOf (startKw 5 4)).length = 6 := by decide
  rw [h22, h6] at hlen
  exact absurd hlen (by decide)

/-- **验收 3（真通的是 b，如实写成两条断言）**：
    b 的读窗口与 `startKw 4 4` 逐字相等（能接值口径）；a 在 lap 原口径下读 `some 0`（不通）。 -/
theorem verdict_b_wins :
    ((bandB.drop 6).take 4 = (tapeOf (startKw 4 4)).drop 1)
      ∧ readScratchW ((tapeOfA atA).drop 1) 5 = some 0 :=
  ⟨by decide, by decide⟩

/-! ## §4 数字（卡面点名） -/

#eval (widenBand.length : ℕ)
#eval ((SavitchBaseFill.at107 4).right.length : ℕ)
#eval 1 + 4 * 5
#eval readScratchW ((tapeOfA atA).drop 1) 5
#eval readScratchW ((tapeOfA atA).drop 7) 5
#eval readScratchW (bandB.drop 5) 4
#eval readScratchW (bandB.drop 6) 4
#eval (2 ^ 4 - 1 : ℕ)
#eval (2 ^ 5 - 1 : ℕ)

/-- **`17 ≠ 21`**（`17` 格底座 vs 加宽后的 `21` 格）。 -/
theorem seventeen_ne_twentyone : (17 : ℕ) ≠ 21 := by decide

/-- **`15 ≠ 31`**（4 位满值 vs 5 位满值）。 -/
theorem fifteen_ne_thirtyone : (15 : ℕ) ≠ 31 := by decide

/-! ## §5 公理表 -/

#print axioms widenBand_len
#print axioms run22A
#print axioms align_a
#print axioms a_lap_convention_zero
#print axioms a_counter_four
#print axioms a_not_four
#print axioms a_window_eq
#print axioms bandB_len
#print axioms bandB_right_len
#print axioms align_b
#print axioms b_read_four
#print axioms b_tape_drop5_reads_eight
#print axioms b_window_eq
#print axioms which_passes
#print axioms b_band_ne_startKw
#print axioms a_band_ne_startKw
#print axioms verdict_b_wins
#print axioms seventeen_ne_twentyone
#print axioms fifteen_ne_thirtyone

end SavitchAlignTrial
end PvsNP
