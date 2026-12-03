/-
# L15af · 5 位块线（`realTM18b` + `startKw`）的任意带长前提

只新建本文件 `PvsNP/BandW5.lean`，不改任何已有文件。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 这张卡补的是什么

L15w（`BandAnyWidth.lean`）给的是 **4 位块**那条线（`realTM24`，状态 `Q24`）的
「任意带长 `11 ≤ w` ⟹ `BandOK` + 任意圈闭合」。L15ab（`CapstoneW5.lean`）把 **5 位块**
那条线（`realTM18b` + `startKw 5 k`）收口到 `k ≤ 30`，但**没有**写带长前提。
本卡把它补上：`BandOK5` + 整圈 + `k` 圈，全部对任意带长 `11 ≤ W`，并实测 `W = 18/20/40`。

## 5 位线能不能复用 4 位线的 `sW` / `BandOK`？**不能，差在两处**

1. **状态类型不同**：4 位线是 `Cfg Q24 Alph`（`Q24 = Sum Q23 RCode`），5 位线是
   `Cfg Q18 Alph`（`Q18` 只有 18 个相位）。`SavitchBandPrecondition.BandOK` 的定义域
   被钉死成 `Cfg Q24 Alph`（它的 `bandOf` 就是 `SavitchSimRel24.band24`），
   **连类型都对不上**，无法直接套。故本文件给出 5 位线自己的镜像谓词 `BandOK5`
   （三条子句与 4 位版逐字同形：带长 `≥ 11`、偏移 `0` 空白、偏移 `1..10` 全非空白）。
2. **起跑带不同**：4 位线的 `sW w` 是把真机 `C 0` 的 18 格带面截/补到 `w` 格；
   5 位线的圈起点 `startKw 5 k` 只有 `1 + 5 = 6` 格（`blankA :: scratchW 5 k`），
   **本身带长 6 < 11，不满足前提**（`¬ BandOK5 (startKw 5 k)`，见 §2）。
   所以 5 位线自己的构造函数是 `sW5 W k`：把 `startKw 5 k` 的 6 格带面右端
   **补 `W - 6` 个非空白 `z0`**，补到恰好 `W` 格。

补法与 4 位线的 `sW` 同思路（右端补非空白、前 6 格一字不动），但带面起点与状态
类型都不同，故不能复用 `sW` 本身。

## 机器层为什么补零无害（本卡的真贡献）

`lap_closed`（L15e，`SavitchLapClosed.lean`）证的是 `startKw w k → startKw w (k+1)`，
右带**恰好** `scratchW w k`。本卡的 `lap_closed_pad` 把它推广到任意右尾 `P`：

> `run (lapCostW w k) ⟨z127, [], blankA, scratchW w k ++ P⟩`
> `= ⟨z127, [], blankA, scratchW w (k+1) ++ P⟩`

证明沿 `lap_closed` 的分段账（入口 / 进位归位 / 判满 / rewind）走，关键事实是
每一段引理（`carry_back_exit` / `scan_to_no` / `rewind_to_start`）本来就吃**任意右尾
`D`**，唯一要重做的是入口两步（`run2_cfgPad`）：127 → 128 原地不动，128 撞空白
右移进字段，尾部 `P` 原样带过去。**不需要** `agree` 那套逐格搬运。

## `#eval` 实测（文件末尾也有）

| `W` | 跑一圈后状态 | 块读数 |
|---|---|---|
| 18 | 127 | `some 1` |
| 20 | 127 | `some 1` |
| 40 | 127 | `some 1` |

带长确实不同：`bandWidth5 (sW5 18 0) = 18`、`= 20` 对 `20`，且 `(18:ℕ) ≠ 20`。
-/

import PvsNP.SavitchCapstone
import PvsNP.SavitchFullLedger
import PvsNP.SavitchLapClosed
import PvsNP.BandPrecondition

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 1600000

namespace PvsNP
namespace BandW5

open TM SavitchStackTM SavitchRealTM SavitchCombined SavitchScratchW SavitchWField
  SavitchRewind SavitchLapGeneral SavitchLapClosed SavitchFullLedger SavitchParamWidth
  SavitchLapSymbolic

/-! ## §1 5 位线的带面谓词（`BandOK` 的 `Q18` 镜像） -/

/-- 带面（绝对顺序）。与 4 位线 `band24` 同一布局，只是状态类型换成 `Q18`。 -/
def bandOf5 (c : Cfg Q18 Alph) : List Alph := c.left.reverse ++ c.head :: c.right

/-- 带面偏移 `i` 的格；越界按空白算。 -/
def cellAt5 (b : List Alph) (i : ℕ) : Alph := (b[i]?).getD blankA

/-- 带面长度（格数）。 -/
def bandWidth5 (c : Cfg Q18 Alph) : ℕ := (bandOf5 c).length

/-- **回扫走廊（5 位版）**：带面偏移 `1..10` 这 `10` 格全非空白。
    与 4 位版 `corridorOK` 同义，只是用切片 `(drop 1).take 10` 写。 -/
def corridorOK5 (c : Cfg Q18 Alph) : Bool :=
  ((bandOf5 c).drop 1).take 10 |>.all (fun a => decide (a ≠ blankA))

/-- **写回前提 `BandOK5`**（5 位块线的 `BandOK` 镜像，三条子句逐字同形）：
1. 带面至少 `11` 格；
2. 偏移 `0` 是空白（回扫刹车）；
3. 偏移 `1..10` 全非空白（10 步左移的走廊）。 -/
def BandOK5 (c : Cfg Q18 Alph) : Prop :=
  11 ≤ bandWidth5 c ∧ cellAt5 (bandOf5 c) 0 = blankA ∧ corridorOK5 c = true

instance (c : Cfg Q18 Alph) : Decidable (BandOK5 c) := by
  unfold BandOK5 bandWidth5 bandOf5 corridorOK5 cellAt5
  infer_instance

/-! ## §2 5 位线自己的构造：`sW5 W k`（右端补非空白到 `W` 格） -/

/-- 右端补的 `W - 6` 个非空白 `z0`（`z0 ≠ blankA`，正好当走廊用）。 -/
def padW5 (W : ℕ) : List Alph := List.replicate (W - 6) (symOf SG.z0)

/-- **`sW5 W k`**：把 `startKw 5 k` 的 6 格带面（`blankA :: scratchW 5 k`）
    右端补 `W - 6` 个 `z0`，带长恰为 `W`。前 6 格与 `startKw 5 k` 逐格相同。 -/
def sW5 (W k : ℕ) : Cfg Q18 Alph := ⟨z127, [], blankA, scratchW 5 k ++ padW5 W⟩

/-- `sW5 W k` 的带面就是 `blankA :: (scratchW 5 k ++ padW5 W)`。 -/
theorem bandOf5_sW5 (W k : ℕ) :
    bandOf5 (sW5 W k) = blankA :: (scratchW 5 k ++ padW5 W) := rfl

/-- `padW5 W` 的长度是 `W - 6`。 -/
theorem padW5_len (W : ℕ) : (padW5 W).length = W - 6 := by
  simp [padW5]

/-- **带长恰为 `W`**（`W ≥ 6`）。 -/
theorem bandWidth5_sW5 (W k : ℕ) (hW : 6 ≤ W) : bandWidth5 (sW5 W k) = W := by
  unfold bandWidth5 bandOf5 sW5
  simp [scratchW_len, padW5_len]
  omega

/-- `scratchW 5 k` 的每一格都非空白（都是 `symOf _`）。 -/
theorem scratchW_ne_blank (k : ℕ) : ∀ a ∈ scratchW 5 k, a ≠ blankA := by
  intro a ha
  rw [scratchW, List.mem_map] at ha
  obtain ⟨s, -, hs⟩ := ha
  rw [← hs]
  exact symOf_ne_blank s

/-- `padW5 W` 的每一格都非空白（都是 `symOf z0`）。 -/
theorem padW5_ne_blank (W : ℕ) : ∀ a ∈ padW5 W, a ≠ blankA := by
  intro a ha
  unfold padW5 at ha
  rw [List.eq_of_mem_replicate ha]
  exact symOf_ne_blank SG.z0

/-- `sW5 W k` 的走廊 `1..10` 全非空白（`W ≥ 11`：前 5 格是字段、后 5 格落在补的 `z0` 里）。 -/
theorem corridorOK5_sW5 (W k : ℕ) (hW : 11 ≤ W) : corridorOK5 (sW5 W k) = true := by
  unfold corridorOK5
  rw [bandOf5_sW5]
  simp only [List.drop_succ_cons, List.drop_zero]
  refine List.all_eq_true.mpr (fun a ha => ?_)
  rw [decide_eq_true_iff]
  have hmem : a ∈ scratchW 5 k ++ padW5 W := List.mem_of_mem_take ha
  rcases List.mem_append.mp hmem with h | h
  · exact scratchW_ne_blank k a h
  · exact padW5_ne_blank W a h

/-- **卡面 1（具体数）**：`W = 18` 的 5 位块带满足 `BandOK5`，带长就是 `18`。 -/
theorem bandOK_w5 :
    BandOK5 (sW5 18 0) ∧ bandWidth5 (sW5 18 0) = 18 ∧ corridorOK5 (sW5 18 0) = true := by
  refine ⟨?_, ?_, corridorOK5_sW5 18 0 (by norm_num)⟩
  · refine ⟨?_, ?_, corridorOK5_sW5 18 0 (by norm_num)⟩
    · rw [bandWidth5_sW5 18 0 (by norm_num)]; norm_num
    · simp [cellAt5, bandOf5_sW5]
  · rw [bandWidth5_sW5 18 0 (by norm_num)]

/-- **卡面 2**：5 位块线，任意带长 `11 ≤ W`、任意 `k`，都满足 `BandOK5`。 -/
theorem band_ok_all_widths_w5 (W k : ℕ) (hW : 11 ≤ W) : BandOK5 (sW5 W k) := by
  refine ⟨?_, ?_, corridorOK5_sW5 W k hW⟩
  · rw [bandWidth5_sW5 W k (by omega)]; exact hW
  · simp [cellAt5, bandOf5_sW5]

/-- 原始圈起点 `startKw 5 k` 的带长只有 `6`（**不是** `11`）。 -/
theorem bandWidth5_startKw (k : ℕ) : bandWidth5 (startKw 5 k) = 6 := by
  unfold bandWidth5 bandOf5
  simp [startKw, scratchW_len]

/-- **5 位线原样起跑不满足前提**：`6 < 11`。这就是必须补 `sW5` 的原因。 -/
theorem startKw_not_band_ok (k : ℕ) : ¬ BandOK5 (startKw 5 k) := by
  intro h
  have h1 := h.1
  rw [bandWidth5_startKw] at h1
  omega

/-- 补零真的把带长改了：`6 ≠ 18`。 -/
theorem six_ne_eighteen : (6 : ℕ) ≠ 18 := by norm_num

/-! ## §3 入口两步：带任意右尾也能走（`lap_closed` 补尾的关键） -/

/-- `127` 一步原地到 `128`，带子一字不动（任意右带）。 -/
theorem step_127_gen (r : List Alph) :
    realTM18b.step (⟨z127, [], blankA, r⟩ : Cfg Q18 Alph) = ⟨z128, [], blankA, r⟩ := by
  rw [TM.step, ite_eq_right ?_]
  · simp only [realTM18b]
    rw [delta18b_enter]
    rfl
  · simp only [TM.halted, realTM18b, realTM18, not_or]
    constructor <;> decide

/-- 带右尾 `P` 的圈起点。 -/
def cfgPad (w k : ℕ) (P : List Alph) : Cfg Q18 Alph :=
  ⟨z127, [], blankA, scratchW w k ++ P⟩

/-- **带尾入口两步**：`127 → 128 → 129`，头落到字段首格，尾部 `P` 原样带过去。 -/
theorem run2_cfgPad (w k : ℕ) (P : List Alph) (a : Alph) (t : List Alph)
    (h : scratchW w k = a :: t) :
    realTM18b.run 2 (cfgPad w k P) = ⟨z129, [blankA], a, t ++ P⟩ := by
  show realTM18b.step (realTM18b.step (cfgPad w k P)) = ⟨z129, [blankA], a, t ++ P⟩
  have hc : cfgPad w k P = ⟨z127, [], blankA, a :: (t ++ P)⟩ := by
    unfold cfgPad
    rw [h]
    rfl
  rw [hc, step_127_gen, step_cfg128]
  rfl

/-- `headD` 对右尾不敏感。 -/
theorem headD_append_cons (l : List Alph) (a : Alph) (D P : List Alph) :
    (l ++ a :: D).headD blankA = (l ++ a :: (D ++ P)).headD blankA := by
  cases l with
  | nil => rfl
  | cons b l => rfl

/-- `tail ++ P` 就是补尾后的 `tail`。 -/
theorem tail_append_cons (l : List Alph) (a : Alph) (D P : List Alph) :
    (l ++ a :: D).tail ++ P = (l ++ a :: (D ++ P)).tail := by
  cases l with
  | nil => rfl
  | cons b l => simp [List.tail_cons, List.append_assoc]

/-! ## §4 整圈带任意右尾（把 `lap_closed` 从「恰好字段」推广到「字段 ++ P」） -/

/-- **`lap_closed_pad`**：`lapCostW w k` 步后，带尾 `P` 的 `k` 圈起点精确落到
    带同样尾 `P` 的 `k+1` 圈起点。前提与 `lap_closed` 相同（`k + 1 < 2^w - 1`）。 -/
theorem lap_closed_pad (w k : ℕ) (P : List Alph) (hk : k + 1 < 2 ^ w - 1) :
    realTM18b.run (lapCostW w k) (cfgPad w k P) = cfgPad w (k + 1) P := by
  have hp : 1 ≤ (2 : ℕ) ^ w := Nat.one_le_two_pow
  have hk1 : k + 1 < 2 ^ w := by omega
  have hk2 : k + 2 < 2 ^ w := by omega
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h] at hk1; norm_num at hk1
    · exact h
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  set t := trailOnesW (w' + 1) k with ht
  set t' := trailOnesW (w' + 1) (k + 1) with ht'
  obtain ⟨D, hD, hDX⟩ := scratchW_incr_split (w' + 1) k hk1
  rw [← ht] at hD hDX
  obtain ⟨D', hD2, -⟩ := scratchW_incr_split (w' + 1) (k + 1) hk2
  rw [← ht'] at hD2
  -- 入口：两步落到 `129`，字段首格在头上，尾部 `P` 带过去
  have hEntry0 : realTM18b.run 2 (cfgPad (w' + 1) k P)
      = ⟨z129, [blankA], (scratchW (w' + 1) k).headD blankA,
          (scratchW (w' + 1) k).tail ++ P⟩ := by
    obtain ⟨a, t0, hF⟩ : ∃ a t0, scratchW (w' + 1) k = a :: t0 := by
      cases h : scratchW (w' + 1) k with
      | nil => rw [h] at hD; simp at hD
      | cons a t0 => exact ⟨a, t0, rfl⟩
    have hc : cfgPad (w' + 1) k P = ⟨z127, [], blankA, a :: (t0 ++ P)⟩ := by
      unfold cfgPad; rw [hF]; rfl
    rw [hc]
    show realTM18b.step (realTM18b.step ⟨z127, [], blankA, a :: (t0 ++ P)⟩)
      = ⟨z129, [blankA], (scratchW (w' + 1) k).headD blankA,
          (scratchW (w' + 1) k).tail ++ P⟩
    rw [step_127_gen, step_cfg128, hF]
    rfl
  have hEntry : realTM18b.run 2 (cfgPad (w' + 1) k P)
      = ⟨z129, [blankA],
          (List.replicate t (symOf SG.z1) ++ symOf SG.z0 :: (D ++ P)).headD blankA,
          (List.replicate t (symOf SG.z1) ++ symOf SG.z0 :: (D ++ P)).tail⟩ := by
    rw [hEntry0, hD]
    rw [headD_append_cons, tail_append_cons]
  -- 进位 + 归位 + 出口：`2t + 2` 步落到 `131`
  have hIncr : realTM18b.run (t + (1 + t) + 1)
      ⟨z129, [blankA],
        (List.replicate t (symOf SG.z1) ++ symOf SG.z0 :: (D ++ P)).headD blankA,
        (List.replicate t (symOf SG.z1) ++ symOf SG.z0 :: (D ++ P)).tail⟩
      = ⟨z131, [], blankA,
          List.replicate t (symOf SG.z0) ++ symOf SG.z1 :: (D ++ P)⟩ :=
    carry_back_exit (D ++ P) t
  -- 131 之后的字段 = `scratchW w (k+1)`，再按 `t'` 拆开（尾部仍是 `P`）
  have hX : List.replicate t (symOf SG.z0) ++ symOf SG.z1 :: (D ++ P)
      = List.replicate t' (symOf SG.z1) ++ symOf SG.z0 :: (D' ++ P) := by
    have h1 : List.replicate t (symOf SG.z0) ++ symOf SG.z1 :: (D ++ P)
        = (List.replicate t (symOf SG.z0) ++ symOf SG.z1 :: D) ++ P :=
      (List.append_assoc (List.replicate t (symOf SG.z0)) (symOf SG.z1 :: D) P).symm
    rw [h1, ← hDX, hD2]
    simp [List.append_assoc]
  rw [show lapCostW (w' + 1) k
      = 2 + ((t + (1 + t) + 1) + (2 + ((t' + 1) + (t' + 3)))) from by
    rw [lapCostW_parts, ← ht, ← ht']; omega]
  calc realTM18b.run (2 + ((t + (1 + t) + 1) + (2 + ((t' + 1) + (t' + 3)))))
          (cfgPad (w' + 1) k P)
      = realTM18b.run ((t + (1 + t) + 1) + (2 + ((t' + 1) + (t' + 3))))
          (realTM18b.run 2 (cfgPad (w' + 1) k P)) := by
        rw [TM.run_add]
    _ = realTM18b.run ((t + (1 + t) + 1) + (2 + ((t' + 1) + (t' + 3))))
          ⟨z129, [blankA],
            (List.replicate t (symOf SG.z1) ++ symOf SG.z0 :: (D ++ P)).headD blankA,
            (List.replicate t (symOf SG.z1) ++ symOf SG.z0 :: (D ++ P)).tail⟩ := by
        rw [hEntry]
    _ = realTM18b.run (2 + ((t' + 1) + (t' + 3)))
          (realTM18b.run (t + (1 + t) + 1)
            ⟨z129, [blankA],
              (List.replicate t (symOf SG.z1) ++ symOf SG.z0 :: (D ++ P)).headD blankA,
              (List.replicate t (symOf SG.z1) ++ symOf SG.z0 :: (D ++ P)).tail⟩) := by
        rw [TM.run_add]
    _ = realTM18b.run (2 + ((t' + 1) + (t' + 3)))
          ⟨z131, [], blankA,
            List.replicate t (symOf SG.z0) ++ symOf SG.z1 :: (D ++ P)⟩ := by
        rw [hIncr]
    _ = realTM18b.run (2 + ((t' + 1) + (t' + 3)))
          ⟨z131, [], blankA,
            List.replicate t' (symOf SG.z1) ++ symOf SG.z0 :: (D' ++ P)⟩ := by
        rw [hX]
    _ = realTM18b.run ((t' + 1) + (t' + 3))
          (realTM18b.run 2 ⟨z131, [], blankA,
            List.replicate t' (symOf SG.z1) ++ symOf SG.z0 :: (D' ++ P)⟩) := by
        rw [TM.run_add]
    _ = realTM18b.run ((t' + 1) + (t' + 3))
          ⟨z134, [blankA],
            (List.replicate t' (symOf SG.z1) ++ symOf SG.z0 :: (D' ++ P)).headD blankA,
            (List.replicate t' (symOf SG.z1) ++ symOf SG.z0 :: (D' ++ P)).tail⟩ := by
        rw [exit_to_scan]
    _ = realTM18b.run (t' + 3)
          (realTM18b.run (t' + 1)
            ⟨z134, [blankA],
              (List.replicate t' (symOf SG.z1) ++ symOf SG.z0 :: (D' ++ P)).headD blankA,
              (List.replicate t' (symOf SG.z1) ++ symOf SG.z0 :: (D' ++ P)).tail⟩) := by
        rw [TM.run_add]
    _ = realTM18b.run (t' + 3)
          ⟨z136, List.replicate t' (symOf SG.z1) ++ [blankA],
            symOf SG.z0, D' ++ P⟩ := by
        rw [scan_to_no]
    _ = ⟨z127, [], blankA,
          List.replicate t' (symOf SG.z1) ++ symOf SG.z0 :: (D' ++ P)⟩ :=
        rewind_to_start t' (D' ++ P)
    _ = cfgPad (w' + 1) (k + 1) P := by
        unfold cfgPad
        rw [hD2]
        simp [List.append_assoc]

/-! ## §5 整圈 / `k` 圈：对任意带长 `W ≥ 11` -/

/-- 块读数（5 位宽，与 `CapstoneW5.blk5` 同一定义）。 -/
def blk5W (c : Cfg Q18 Alph) : Option ℕ := readScratchW ((tapeOf c).drop 1) 5

/-- `sW5 W k` 读回 `some k`（`k < 32`）。 -/
theorem blk5W_read (W k : ℕ) (hk : k < 2 ^ 5) : blk5W (sW5 W k) = some k := by
  unfold blk5W
  have ht : tapeOf (sW5 W k) = blankA :: (scratchW 5 k ++ padW5 W) := rfl
  rw [ht]
  show readScratchW ((blankA :: (scratchW 5 k ++ padW5 W)).drop 1) 5 = some k
  rw [show (blankA :: (scratchW 5 k ++ padW5 W)).drop 1 = scratchW 5 k ++ padW5 W from rfl]
  exact readScratchW_read (padW5 W) 5 k hk

/-- 前缀账（带尾版）：`m ≤ 30` 圈后从 `sW5 W 0` 到 `sW5 W m`。 -/
theorem run_prefix_pad (W : ℕ) : ∀ m, m ≤ 30 →
    realTM18b.run (prefixCost 5 m) (sW5 W 0) = sW5 W m
  | 0, _ => rfl
  | m + 1, hm => by
      have hm' : m ≤ 30 := by omega
      have hk : m + 1 < 2 ^ 5 - 1 := by omega
      rw [show prefixCost 5 (m + 1) = prefixCost 5 m + lapCostW 5 m from rfl]
      rw [TM.run_add, run_prefix_pad W m hm']
      exact lap_closed_pad 5 m (padW5 W) hk

/-- **卡面 3**：任意带长 `11 ≤ W`，跑一圈（`lapCostW 5 0 = 12` 步）后状态回 `127`、块 `some 1`。 -/
theorem lap_any_width_w5 (W : ℕ) (hW : 11 ≤ W) :
    (realTM18b.run (lapCostW 5 0) (sW5 W 0)).state = z127
      ∧ blk5W (realTM18b.run (lapCostW 5 0) (sW5 W 0)) = some 1 := by
  have h : realTM18b.run (lapCostW 5 0) (sW5 W 0) = sW5 W 1 :=
    lap_closed_pad 5 0 (padW5 W) (by norm_num)
  rw [h]
  exact ⟨rfl, blk5W_read W 1 (by norm_num)⟩

/-- **卡面 4**：任意带长 `11 ≤ W`，跑 `k` 圈（`k ≤ 30`）后状态回 `127`、块 `some k`。 -/
theorem lap_chain_any_width_w5 (W k : ℕ) (hW : 11 ≤ W) (hk : k ≤ 30) :
    (realTM18b.run (prefixCost 5 k) (sW5 W 0)).state = z127
      ∧ blk5W (realTM18b.run (prefixCost 5 k) (sW5 W 0)) = some k := by
  rw [run_prefix_pad W k hk]
  exact ⟨rfl, blk5W_read W k (by omega)⟩

/-! ## §6 `#eval`：带长 `18 / 20 / 40` 各跑一圈 -/

#eval [18, 20, 40].map (fun W =>
  let c := realTM18b.run (lapCostW 5 0) (sW5 W 0)
  (W, c.state.val, blk5W c))

/-- 实测 `W = 18`：状态 `127`、块 `some 1`。 -/
theorem lap_width_18 :
    (realTM18b.run (lapCostW 5 0) (sW5 18 0)).state.val = 127
      ∧ blk5W (realTM18b.run (lapCostW 5 0) (sW5 18 0)) = some 1 := by decide

/-- 实测 `W = 20`：状态 `127`、块 `some 1`。 -/
theorem lap_width_20 :
    (realTM18b.run (lapCostW 5 0) (sW5 20 0)).state.val = 127
      ∧ blk5W (realTM18b.run (lapCostW 5 0) (sW5 20 0)) = some 1 := by decide

/-- 实测 `W = 40`：状态 `127`、块 `some 1`。 -/
theorem lap_width_40 :
    (realTM18b.run (lapCostW 5 0) (sW5 40 0)).state.val = 127
      ∧ blk5W (realTM18b.run (lapCostW 5 0) (sW5 40 0)) = some 1 := by decide

/-- 三条带长确实不同：`18 ≠ 20`（卡面点名的数字）。 -/
theorem eighteen_ne_twenty : (18 : ℕ) ≠ 20 := by norm_num

/-- 三条带长的具体值：`18 / 20 / 40`。 -/
theorem three_widths :
    bandWidth5 (sW5 18 0) = 18 ∧ bandWidth5 (sW5 20 0) = 20
      ∧ bandWidth5 (sW5 40 0) = 40 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [bandWidth5_sW5 _ 0 (by norm_num)]

/-- `k = 30` 圈在带长 `18` 上的读数（收口点，块 `some 30`）。 -/
theorem chain_thirty_width18 :
    (realTM18b.run (prefixCost 5 30) (sW5 18 0)).state.val = 127
      ∧ blk5W (realTM18b.run (prefixCost 5 30) (sW5 18 0)) = some 30 := by
  have h := lap_chain_any_width_w5 18 30 (by norm_num) (by norm_num)
  exact ⟨by rw [h.1]; rfl, h.2⟩

/-! ## §7 公理表 -/

#print axioms bandOK_w5
#print axioms band_ok_all_widths_w5
#print axioms startKw_not_band_ok
#print axioms lap_closed_pad
#print axioms lap_any_width_w5
#print axioms lap_chain_any_width_w5
#print axioms lap_width_18
#print axioms lap_width_20
#print axioms lap_width_40

end BandW5
end PvsNP
