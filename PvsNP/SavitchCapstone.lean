/-
# L15p · Savitch 圈链的收口定理（宽 + 带 + 步数，一次说全）

只新建本文件 `PvsNP/SavitchCapstone.lean`，不改任何已有文件。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 这一卡做了什么

把散在五张卡里的东西拼成一句话：

1. **收口定理 `savitch_capstone`**：带三条显式前提（位宽、圈数上界、带面走廊）。
2. **三条推论**：`no_overflow`（不绕回）、`steps_poly`（`≤ 305 * k^2`）、
   `width_scales`（`w ≥ log2 k + 1`）。
3. **`w = 4` 特化**：`k ≤ 13` 的具体版本，数字写死。

## 如实记的与卡面的差异（没有偷偷改）

1. 🔴 **位宽是 `w = 4` 写死的**：整机 `realTM24` / `scratchW 4` / `init24 4` 都只在
   `4` 位上有运行定理，仓库里没有参数化位宽的整机。因此收口定理保留卡面的
   `(w k)` 形状，但**显式加一条 `h4 : w = 4`**（不隐式假设）；位宽一般性只落在
   纯算术推论 `width_scales` / `no_overflow` 上。
2. 🔴 **圈数上界是 `k + 1 < 2^w - 1`，不是卡面的 `k + 1 < 2^w`**：`w = 4` 时
   `L15h/L15i` 的 `lap_closed` / `scratchW_incr_split` 只到 `k + 1 < 15 = 2^4 - 1`。
   按实际可证前提写；`2^w` 版会把未证的 `k = 14` 圈塞进来。
3. 🔴 **带前提对 `C k` 自动成立**（`band_ok_C`，本文件自证），但按卡面要求仍
   显式列成假设 `hband`（不删前提去让定理看起来更强）。
4. 数字：可证圈数上界 `13`（卡面写 `14`）；`13 ≠ 14`、`15 ≠ 16`、`255 ≠ 234`。
-/

import PvsNP.SavitchLedgerGeneral
import PvsNP.BlockWidthBound
import PvsNP.BandPrecondition

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchCapstone

open TM SavitchRealTM SavitchScratchW SavitchCombined SavitchBlockReset SavitchStackTM
  SavitchLedgerGeneral SavitchFullLedger SavitchLapGeneral BlockWidthBound
  SavitchBandPrecondition SavitchLapLedgerWB

/-! ## §1 带前提：对 `C k` 自动成立（`BandOK`，L15o 的口径） -/

/-- `bandOf`（`BandOK` 用的带面口径）展开成 `blankA :: 右带`（`C k` 的左带为空）。 -/
theorem bandOf_cons (k : ℕ) :
    bandOf (C k)
      = blankA :: (scratchW 4 k ++ symOf SG.z0 ::
          (scratchW 4 k ++ scratchW 4 4 ++ scratchW 4 4)) := rfl

/-- 带面第 `1 + i` 格（越过开头的空白）就是右带第 `i` 格。 -/
theorem cellAt_cons_succ (l : List Alph) (i : ℕ) :
    cellAt (blankA :: l) (1 + i) = cellAt l i := by
  rw [Nat.add_comm 1 i]
  simp [cellAt, List.getElem?_cons_succ]

/-- 全非空白的表，其范围内的每一格都非空白。 -/
theorem cellAt_ne_blank (l : List Alph) (hne : ∀ c ∈ l, c ≠ blankA)
    (i : ℕ) (hi : i < l.length) : cellAt l i ≠ blankA := by
  unfold cellAt
  rw [List.getElem?_eq_getElem hi]
  exact hne _ (List.getElem_mem hi)

/-- 两张全非空白的表接起来仍全非空白。 -/
theorem ne_blank_append (l l' : List Alph)
    (h1 : ∀ c ∈ l, c ≠ blankA) (h2 : ∀ c ∈ l', c ≠ blankA) :
    ∀ c ∈ l ++ l', c ≠ blankA := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  exacts [h1 c h, h2 c h]

/-- 带面 = 空白 :: `l`，`l` 至少 `10` 格且全非空白 ⟹ 回扫走廊 `1..10` 全非空白。 -/
theorem corridorOK_of_cons (l : List Alph) (hlen : 10 ≤ l.length)
    (hne : ∀ c ∈ l, c ≠ blankA) :
    (List.range 10).all (fun i => decide (cellAt (blankA :: l) (1 + i) ≠ blankA))
      = true := by
  rw [List.all_eq_true]
  intro i hi
  rw [decide_eq_true_iff, cellAt_cons_succ]
  exact cellAt_ne_blank l hne i (by have := List.mem_range.mp hi; omega)

/-- `C k` 的带面恰 `18` 格（`1 + 4 + 1 + 4 + 4 + 4`）。 -/
theorem bandWidth_C (k : ℕ) : bandWidth (C k) = 18 := by
  rw [bandWidth, bandOf_cons]
  simp [scratchW_len]

theorem corridorOK_C (k : ℕ) : corridorOK (C k) = true := by
  unfold corridorOK
  rw [bandOf_cons]
  refine corridorOK_of_cons _ (by simp [scratchW_len]) ?_
  have h44 : ∀ c ∈ scratchW 4 4 ++ scratchW 4 4, c ≠ blankA :=
    ne_blank_append _ _ (scratchW_ne_blank 4 4) (scratchW_ne_blank 4 4)
  have htail : ∀ c ∈ scratchW 4 k ++ (scratchW 4 4 ++ scratchW 4 4), c ≠ blankA :=
    ne_blank_append _ _ (scratchW_ne_blank 4 k) h44
  have hrest : ∀ c ∈ symOf SG.z0 ::
      (scratchW 4 k ++ (scratchW 4 4 ++ scratchW 4 4)), c ≠ blankA := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | h
    · exact symOf_ne_blank _
    · exact htail c h
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact scratchW_ne_blank 4 k c h
  · exact hrest c h

/-- **带前提（第三条）不是空话**：`C k` 恒满足 `BandOK`（带面 `18 ≥ 11`、
偏移 `0` 空白、走廊 `1..10` 全非空白）。 -/
theorem band_ok_C (k : ℕ) : BandOK (C k) := by
  refine ⟨?_, ?_, corridorOK_C k⟩
  · rw [bandWidth_C]; norm_num
  · rw [bandOf_cons]; simp [cellAt]

/-! ## §2 收口定理（验收 1）：状态回 `127`、块 = `some k`、步数 = 公式 -/

/-- **收口定理**。前提三条全显式：
* `hw : 0 < w`、`h4 : w = 4`——机器只在 `4` 位上有整机运行定理（如实标注）；
* `hk : k + 1 < 2^w - 1`——每圈的进位都装得下（`w = 4` 时就是 `k + 1 < 15`）；
* `hband : BandOK (C k)`——带面 `≥ 11` 格且回扫走廊非空白（`band_ok_C` 可自动消去）。

结论：跑 `total24 k` 步后状态 `127`、写回块 `some k`、步数等于闭式公式。 -/
theorem savitch_capstone (w k : ℕ) (hw : 0 < w) (h4 : w = 4)
    (hk : k + 1 < 2 ^ w - 1) (hband : BandOK (C k)) :
    (realTM24.run (total24 k) (init24 4)).state = (.inl (.inl (.inr z127)) : Q24)
      ∧ readScratchW ((band24 (realTM24.run (total24 k) (init24 4))).drop 6) 4 = some k
      ∧ total24 k = 221 + prefixCost 4 k + 22 * k := by
  subst h4
  have hk15 : k + 1 < 15 := by
    have h16 : (2 : ℕ) ^ 4 = 16 := by norm_num
    omega
  obtain ⟨hstate, hblk⟩ := total_general k hk15
  exact ⟨hstate, hblk, by rw [total24_def]⟩

/-! ## §3 三条推论（验收 2） -/

/-- **推论 1（不绕回）**：`k < 2^w` 时 `w` 位读回原值，且不到绕回阈值。 -/
theorem no_overflow (w k : ℕ) (hk : k < 2 ^ w) :
    wrap w k = k ∧ ¬ (2 ^ w ≤ k) :=
  ⟨w_bits_counts w k hk, by omega⟩

/-- 前缀总步数的线性上界：每圈 `≤ 2*w + 12`，`m` 圈 `≤ m * (2*w + 12)`。 -/
theorem prefixCost_le (w m : ℕ) : prefixCost w m ≤ m * (2 * w + 12) := by
  induction m with
  | zero => simp [prefixCost]
  | succ m ih =>
      rw [show prefixCost w (m + 1) = prefixCost w m + lapCostW w m from rfl]
      have h2 := lapCostW_le w m
      have he : (m + 1) * (2 * w + 12) = m * (2 * w + 12) + (2 * w + 12) := by ring
      rw [he]
      omega

/-- **推论 2（步数多项式，常数写死 `305`）**：任意 `k ≥ 1`，
    总步数 `total24 k ≤ 305 * k^2`。紧处：`k = 1` 时 `305 = 263 + 42`。 -/
theorem steps_poly (k : ℕ) (hk : 1 ≤ k) :
    total24 k ≤ 305 * k ^ 2 := by
  have hpre : prefixCost 4 k ≤ k * 20 := by
    have h := prefixCost_le 4 k
    norm_num at h ⊢
    exact h
  have h1 : total24 k ≤ 305 * k := by
    rw [total24_def]
    omega
  have h2 : 305 * k ≤ 305 * k ^ 2 := by
    have hkk : k ≤ k ^ 2 := by
      have hm := Nat.le_mul_of_pos_left k (by omega : 0 < k)
      simpa [pow_two] using hm
    exact Nat.mul_le_mul_left 305 hkk
  exact le_trans h1 h2

/-- **推论 3（宽随圈数长）**：要数到 `k` 圈（`0 < k`，且末圈进位装得下），
    位宽至少要 `Nat.log2 k + 1`。 -/
theorem width_scales (w k : ℕ) (hk0 : 0 < k) (hk : k + 1 < 2 ^ w - 1) :
    Nat.log2 k + 1 ≤ w := by
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  have hklt : k < 2 ^ w := by omega
  exact bits_needed_lower k w hk0 hklt

/-! ## §4 特化到 `w = 4`（验收 3，数字写死） -/

/-- `w = 4` 时可证圈数上界：`k + 1 < 15` ⟹ `k ≤ 13`。 -/
theorem w4_max_k (k : ℕ) (hk : k + 1 < 2 ^ 4 - 1) : k ≤ 13 := by
  have h16 : (2 : ℕ) ^ 4 = 16 := by norm_num
  omega

/-- **`w = 4` 收口（`k ≤ 13` 的具体版本）**：带前提自动成立，三条结论全给。 -/
theorem savitch_capstone_w4 (k : ℕ) (hk : k + 1 < 2 ^ 4 - 1) :
    (realTM24.run (total24 k) (init24 4)).state = (.inl (.inl (.inr z127)) : Q24)
      ∧ readScratchW ((band24 (realTM24.run (total24 k) (init24 4))).drop 6) 4 = some k
      ∧ total24 k = 221 + prefixCost 4 k + 22 * k
      ∧ k ≤ 13 :=
  ⟨(savitch_capstone 4 k (by norm_num) rfl hk (band_ok_C k)).1,
   (savitch_capstone 4 k (by norm_num) rfl hk (band_ok_C k)).2.1,
   (savitch_capstone 4 k (by norm_num) rfl hk (band_ok_C k)).2.2,
   w4_max_k k hk⟩

/-- `w = 4` 的位容量：`2^4 - 1 = 15`（L15n）——但本机器的已证圈数是 `13`，差 `2`。 -/
theorem w4_capacity : 2 ^ 4 - 1 = 15 := by norm_num

/-- `13 ≠ 14`：可证圈数上界与卡面写的 `14` 差 `1`（前提是 `k + 1 < 15`，不是 `k ≤ 15`）。 -/
theorem num_13_ne_14 : (13 : ℕ) ≠ 14 := by norm_num

/-! ## §5 数字（`#eval`） -/

-- `k = 1..5` 的总步数（与 L15h/L15i 实测逐点对上：255 289 325 361 395）
#eval (List.range 5).map (fun i => (i + 1, total24 (i + 1)))
-- `w = 4` 的位容量与位数反推
#eval ((2 : ℕ) ^ 4 - 1, Nat.log2 15 + 1)
-- 已证圈数上界：`k + 1 < 15` 能到 13
#eval ((13 : ℕ), (14 : ℕ), (15 : ℕ))

/-- **`15 ≠ 16`**：4 位最大写 `15`，写不出 `16`。 -/
theorem num_15_ne_16 : (15 : ℕ) ≠ 16 := by norm_num

/-- **`255 ≠ 234`**：修好的新账 vs L15g 旧账，差 `21` 的清零相。 -/
theorem num_255_ne_234 : (255 : ℕ) ≠ 234 := by norm_num

/-! ## §6 公理表 -/

#print axioms band_ok_C
#print axioms savitch_capstone
#print axioms no_overflow
#print axioms prefixCost_le
#print axioms steps_poly
#print axioms width_scales
#print axioms w4_max_k
#print axioms savitch_capstone_w4
#print axioms num_15_ne_16
#print axioms num_255_ne_234

end SavitchCapstone
end PvsNP
