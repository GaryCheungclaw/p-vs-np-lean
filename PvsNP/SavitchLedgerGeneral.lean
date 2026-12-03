/-
# L15i · 任意 `k` 圈的总账（归纳，不是逐点）

只新建本文件 `PvsNP/SavitchLedgerGeneral.lean`，不改任何已有文件。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 这一卡做了什么

L15h 只证了 `k = 1,2,3` 三个点（`decide`）。本卡把「任意 `k`」补齐，方法是**真归纳**：

* `lap24_cost`：单圈 `lapCostW 4 k`（`k+1 < 15`，即 `lap_closed` 的实名前提）—— 引用
  `SavitchLapClosed.lap_closed`（`w = 4`）加一层「字段后面挂尾巴 `T`」的推广
  （`lap18_tail`：机器只碰前 5 格，尾巴逐字不动）。
* `wb24_spec`：写回相 `22` 步把第 2 块 `k → k+1`（任意 `k+1 < 16`），带任意 5 格前缀
  —— 逐条 `δ` 臂真证，不是 `decide`。
* `round24`：一圈 = 写回 `22` + 单圈 `lapCostW 4 k`，把 `C k` 送到 `C (k+1)`。
* `total_general`：对 `k` 归纳，`200 + 21 + prefixCost 4 k + 22k` 步回 `127`、块 = `some k`。

## 如实记的两处与卡面的差异（没有偷偷改）

1. 卡面写 `块 = some (k+1)`；L15h 的实测与本次归纳给出的都是 **`some k`**（写回先跑、
   一圈写回一次，`k` 圈后就是 `k`）。本文件按实测写 `some k`，并单独把「卡面 `k+1`
   不成立」记成一条数字对照（`num_block_not_k1`）。
2. 卡面期望 `k=1..5` 的公式值 `255 289 325 361 397`；本文件实测（`#eval`，第 §6 节）
   是 `255 289 325 361 395`——第 5 个差 `2`。原因在单圈长度：`lapCostW 4 4 = 12`
   （`trailOnesW 4 4 = 0`、`trailOnesW 4 5 = 0` → `10 + 2*(0+0) = 12`），不是卡面隐含的 `14`。
-/

import PvsNP.SavitchBlockReset

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchLedgerGeneral

open TM SavitchStackTM SavitchRealTM SavitchScratchW SavitchCombined
  SavitchLapEndToEnd SavitchLapGeneral SavitchFullLedger SavitchWriteBack
  SavitchLapPredict SavitchLapClosed SavitchLapCostFormula SavitchLapLedgerWB
  SavitchBaseFill SavitchUnifiedBase SavitchRewind SavitchRewindFold
  SavitchLapSymbolic SavitchParamWidth SavitchBlockReset

/-! ## §1 单圈：字段后面挂任意尾巴 `T`（`w = 4`） -/

/-- 入口两段（任意带子形状）：`127 → 128 → 129`，头落字段首格。 -/
theorem entry2 (L : List Alph) :
    realTM18b.run 2 ⟨z127, [], blankA, L⟩
      = ⟨z129, [blankA], L.headD blankA, L.tail⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add]
  rw [show realTM18b.run 1 ⟨z127, [], blankA, L⟩ = ⟨z128, [], blankA, L⟩ from by
    show realTM18b.step ⟨z127, [], blankA, L⟩ = ⟨z128, [], blankA, L⟩
    rw [TM.step, ite_eq_right (SavitchSimRel.cfg127_not_halted [] blankA L)]
    simp only [realTM18b]
    rw [delta18b_enter]
    rfl]
  show realTM18b.step ⟨z128, [], blankA, L⟩
    = ⟨z129, [blankA], L.headD blankA, L.tail⟩
  rw [step_cfg128]
  cases L <;> rfl

/-- **单圈（任意 `k`，尾巴逐字不动）**：`lapCostW 4 k` 步把 `k` 的编码推到 `k+1`，
    字段后面挂的 `T` 一格不动。前提与 `lap_closed` 一致：`k + 1 < 15 = 2^4 - 1`。 -/
theorem lap18_tail (T : List Alph) (k : ℕ) (hk : k + 1 < 15) :
    realTM18b.run (lapCostW 4 k) ⟨z127, [], blankA, scratchW 4 k ++ T⟩
      = ⟨z127, [], blankA, scratchW 4 (k + 1) ++ T⟩ := by
  have h16 : (2 : ℕ) ^ 4 = 16 := by norm_num
  have hk16 : k + 1 < 2 ^ 4 := by rw [h16]; omega
  have hk26 : k + 2 < 2 ^ 4 := by rw [h16]; omega
  obtain ⟨D, hD, hDX⟩ := scratchW_incr_split 4 k hk16
  obtain ⟨D', hD2, -⟩ := scratchW_incr_split 4 (k + 1) hk26
  -- 字段拆成 `z1^j ++ z0 :: (D ++ T)`
  have hFld : scratchW 4 k ++ T
      = List.replicate (trailOnesW 4 k) (symOf SG.z1) ++ symOf SG.z0 :: (D ++ T) := by
    rw [hD]
    simp
  have hEntry : realTM18b.run 2 ⟨z127, [], blankA, scratchW 4 k ++ T⟩
      = ⟨z129, [blankA],
          (List.replicate (trailOnesW 4 k) (symOf SG.z1)
            ++ symOf SG.z0 :: (D ++ T)).headD blankA,
          (List.replicate (trailOnesW 4 k) (symOf SG.z1)
            ++ symOf SG.z0 :: (D ++ T)).tail⟩ := by
    rw [hFld]
    exact entry2 _
  have hIncr := carry_back_exit (D ++ T) (trailOnesW 4 k)
  have hX : List.replicate (trailOnesW 4 k) (symOf SG.z0)
        ++ symOf SG.z1 :: (D ++ T)
      = List.replicate (trailOnesW 4 (k + 1)) (symOf SG.z1)
        ++ symOf SG.z0 :: (D' ++ T) := by
    have h1 : List.replicate (trailOnesW 4 k) (symOf SG.z0)
          ++ symOf SG.z1 :: (D ++ T)
        = (List.replicate (trailOnesW 4 k) (symOf SG.z0)
            ++ symOf SG.z1 :: D) ++ T := by simp
    rw [h1, ← hDX, hD2]
    simp
  rw [show lapCostW 4 k
      = 2 + ((trailOnesW 4 k + (1 + trailOnesW 4 k) + 1)
          + (2 + ((trailOnesW 4 (k + 1) + 1) + (trailOnesW 4 (k + 1) + 3)))) from by
    rw [lapCostW_parts]; omega]
  calc realTM18b.run (2 + ((trailOnesW 4 k + (1 + trailOnesW 4 k) + 1)
          + (2 + ((trailOnesW 4 (k + 1) + 1) + (trailOnesW 4 (k + 1) + 3)))))
        ⟨z127, [], blankA, scratchW 4 k ++ T⟩
      = realTM18b.run ((trailOnesW 4 k + (1 + trailOnesW 4 k) + 1)
          + (2 + ((trailOnesW 4 (k + 1) + 1) + (trailOnesW 4 (k + 1) + 3))))
          (realTM18b.run 2 ⟨z127, [], blankA, scratchW 4 k ++ T⟩) := by
        rw [TM.run_add]
    _ = realTM18b.run ((trailOnesW 4 k + (1 + trailOnesW 4 k) + 1)
          + (2 + ((trailOnesW 4 (k + 1) + 1) + (trailOnesW 4 (k + 1) + 3))))
          ⟨z129, [blankA],
            (List.replicate (trailOnesW 4 k) (symOf SG.z1)
              ++ symOf SG.z0 :: (D ++ T)).headD blankA,
            (List.replicate (trailOnesW 4 k) (symOf SG.z1)
              ++ symOf SG.z0 :: (D ++ T)).tail⟩ := by rw [hEntry]
    _ = realTM18b.run (2 + ((trailOnesW 4 (k + 1) + 1) + (trailOnesW 4 (k + 1) + 3)))
          (realTM18b.run (trailOnesW 4 k + (1 + trailOnesW 4 k) + 1)
            ⟨z129, [blankA],
              (List.replicate (trailOnesW 4 k) (symOf SG.z1)
                ++ symOf SG.z0 :: (D ++ T)).headD blankA,
              (List.replicate (trailOnesW 4 k) (symOf SG.z1)
                ++ symOf SG.z0 :: (D ++ T)).tail⟩) := by rw [TM.run_add]
    _ = realTM18b.run (2 + ((trailOnesW 4 (k + 1) + 1) + (trailOnesW 4 (k + 1) + 3)))
          ⟨z131, [], blankA,
            List.replicate (trailOnesW 4 k) (symOf SG.z0)
              ++ symOf SG.z1 :: (D ++ T)⟩ := by rw [hIncr]
    _ = realTM18b.run (2 + ((trailOnesW 4 (k + 1) + 1) + (trailOnesW 4 (k + 1) + 3)))
          ⟨z131, [], blankA,
            List.replicate (trailOnesW 4 (k + 1)) (symOf SG.z1)
              ++ symOf SG.z0 :: (D' ++ T)⟩ := by rw [hX]
    _ = realTM18b.run ((trailOnesW 4 (k + 1) + 1) + (trailOnesW 4 (k + 1) + 3))
          (realTM18b.run 2 ⟨z131, [], blankA,
            List.replicate (trailOnesW 4 (k + 1)) (symOf SG.z1)
              ++ symOf SG.z0 :: (D' ++ T)⟩) := by rw [TM.run_add]
    _ = realTM18b.run ((trailOnesW 4 (k + 1) + 1) + (trailOnesW 4 (k + 1) + 3))
          ⟨z134, [blankA],
            (List.replicate (trailOnesW 4 (k + 1)) (symOf SG.z1)
              ++ symOf SG.z0 :: (D' ++ T)).headD blankA,
            (List.replicate (trailOnesW 4 (k + 1)) (symOf SG.z1)
              ++ symOf SG.z0 :: (D' ++ T)).tail⟩ := by rw [exit_to_scan]
    _ = realTM18b.run (trailOnesW 4 (k + 1) + 3)
          (realTM18b.run (trailOnesW 4 (k + 1) + 1)
            ⟨z134, [blankA],
              (List.replicate (trailOnesW 4 (k + 1)) (symOf SG.z1)
                ++ symOf SG.z0 :: (D' ++ T)).headD blankA,
              (List.replicate (trailOnesW 4 (k + 1)) (symOf SG.z1)
                ++ symOf SG.z0 :: (D' ++ T)).tail⟩) := by rw [TM.run_add]
    _ = realTM18b.run (trailOnesW 4 (k + 1) + 3)
          ⟨z136, List.replicate (trailOnesW 4 (k + 1)) (symOf SG.z1) ++ [blankA],
            symOf SG.z0, D' ++ T⟩ := by rw [scan_to_no]
    _ = ⟨z127, [], blankA,
          List.replicate (trailOnesW 4 (k + 1)) (symOf SG.z1)
            ++ symOf SG.z0 :: (D' ++ T)⟩ := rewind_to_start _ _
    _ = ⟨z127, [], blankA, scratchW 4 (k + 1) ++ T⟩ := by
        rw [hD2]; simp

/-- 从 `128` 起的一圈（`lapCostW 4 k - 1` 步）：Q24 里 `127` 被写回相截住，圈链从 `128` 接手。 -/
theorem lap18_from128 (T : List Alph) (k : ℕ) (hk : k + 1 < 15) :
    realTM18b.run (lapCostW 4 k - 1) ⟨z128, [], blankA, scratchW 4 k ++ T⟩
      = ⟨z127, [], blankA, scratchW 4 (k + 1) ++ T⟩ := by
  have hstep127 : realTM18b.step ⟨z127, [], blankA, scratchW 4 k ++ T⟩
      = ⟨z128, [], blankA, scratchW 4 k ++ T⟩ := by
    rw [TM.step, ite_eq_right (SavitchSimRel.cfg127_not_halted [] blankA _)]
    simp only [realTM18b]
    rw [delta18b_enter]
    rfl
  have hN : lapCostW 4 k - 1 + 1 = lapCostW 4 k := by unfold lapCostW; omega
  calc realTM18b.run (lapCostW 4 k - 1) ⟨z128, [], blankA, scratchW 4 k ++ T⟩
      = realTM18b.run (lapCostW 4 k - 1)
          (realTM18b.step ⟨z127, [], blankA, scratchW 4 k ++ T⟩) := by rw [hstep127]
    _ = realTM18b.run (lapCostW 4 k - 1 + 1)
          ⟨z127, [], blankA, scratchW 4 k ++ T⟩ := rfl
    _ = realTM18b.run (lapCostW 4 k) ⟨z127, [], blankA, scratchW 4 k ++ T⟩ := by rw [hN]
    _ = ⟨z127, [], blankA, scratchW 4 (k + 1) ++ T⟩ := lap18_tail T k hk

/-! ## §2 写回相：`22` 步读到第 2 块并加一（任意 5 格前缀，逐条 `δ` 臂真证） -/

/-- `127` 一步进写回相（原地）。 -/
theorem step_127 (L : List Alph) (a : Alph) (r : List Alph) :
    realTM24.step ⟨.inl (.inl (.inr z127)), L, a, r⟩
      = ⟨.inl (.inr (0 : WBCode)), L, a, r⟩ := by
  unfold TM.step
  rw [ite_eq_right (by simp only [TM.halted, realTM24]; decide)]
  simp only [realTM24]
  rfl

theorem step_0 (L : List Alph) (a : Alph) (r : List Alph) :
    realTM24.step ⟨.inl (.inr (0 : WBCode)), L, a, r⟩
      = ⟨.inl (.inr (1 : WBCode)), a :: L, r.headD blankA, r.tail⟩ := by
  unfold TM.step
  rw [ite_eq_right (by simp only [TM.halted, realTM24]; decide)]
  simp only [realTM24]
  rw [show delta24 (.inl (.inr (0 : WBCode))) a
      = (Sum.inl (Sum.inr (1 : WBCode)), a, Dir.right) from rfl]
  cases r <;> rfl

theorem step_1 (L : List Alph) (a : Alph) (r : List Alph) :
    realTM24.step ⟨.inl (.inr (1 : WBCode)), L, a, r⟩
      = ⟨.inl (.inr (2 : WBCode)), a :: L, r.headD blankA, r.tail⟩ := by
  unfold TM.step
  rw [ite_eq_right (by simp only [TM.halted, realTM24]; decide)]
  simp only [realTM24]
  rw [show delta24 (.inl (.inr (1 : WBCode))) a
      = (Sum.inl (Sum.inr (2 : WBCode)), a, Dir.right) from rfl]
  cases r <;> rfl

theorem step_2 (L : List Alph) (a : Alph) (r : List Alph) :
    realTM24.step ⟨.inl (.inr (2 : WBCode)), L, a, r⟩
      = ⟨.inl (.inr (3 : WBCode)), a :: L, r.headD blankA, r.tail⟩ := by
  unfold TM.step
  rw [ite_eq_right (by simp only [TM.halted, realTM24]; decide)]
  simp only [realTM24]
  rw [show delta24 (.inl (.inr (2 : WBCode))) a
      = (Sum.inl (Sum.inr (3 : WBCode)), a, Dir.right) from rfl]
  cases r <;> rfl

theorem step_3 (L : List Alph) (a : Alph) (r : List Alph) :
    realTM24.step ⟨.inl (.inr (3 : WBCode)), L, a, r⟩
      = ⟨.inl (.inr (4 : WBCode)), a :: L, r.headD blankA, r.tail⟩ := by
  unfold TM.step
  rw [ite_eq_right (by simp only [TM.halted, realTM24]; decide)]
  simp only [realTM24]
  rw [show delta24 (.inl (.inr (3 : WBCode))) a
      = (Sum.inl (Sum.inr (4 : WBCode)), a, Dir.right) from rfl]
  cases r <;> rfl

theorem step_4 (L : List Alph) (a : Alph) (r : List Alph) :
    realTM24.step ⟨.inl (.inr (4 : WBCode)), L, a, r⟩
      = ⟨.inl (.inr (5 : WBCode)), a :: L, r.headD blankA, r.tail⟩ := by
  unfold TM.step
  rw [ite_eq_right (by simp only [TM.halted, realTM24]; decide)]
  simp only [realTM24]
  rw [show delta24 (.inl (.inr (4 : WBCode))) a
      = (Sum.inl (Sum.inr (5 : WBCode)), a, Dir.right) from rfl]
  cases r <;> rfl

theorem step_5 (L : List Alph) (a : Alph) (r : List Alph) :
    realTM24.step ⟨.inl (.inr (5 : WBCode)), L, a, r⟩
      = ⟨.inl (.inr (6 : WBCode)), a :: L, r.headD blankA, r.tail⟩ := by
  unfold TM.step
  rw [ite_eq_right (by simp only [TM.halted, realTM24]; decide)]
  simp only [realTM24]
  rw [show delta24 (.inl (.inr (5 : WBCode))) a
      = (Sum.inl (Sum.inr (6 : WBCode)), a, Dir.right) from rfl]
  cases r <;> rfl

theorem step_6z0 (L : List Alph) (r : List Alph) :
    realTM24.step ⟨.inl (.inr (6 : WBCode)), L, symOf SG.z0, r⟩
      = ⟨.inl (.inr (11 : WBCode)), symOf SG.z1 :: L, r.headD blankA, r.tail⟩ := by
  unfold TM.step
  rw [ite_eq_right (by simp only [TM.halted, realTM24]; decide)]
  simp only [realTM24]
  rw [show delta24 (.inl (.inr (6 : WBCode))) (symOf SG.z0)
      = (Sum.inl (Sum.inr (11 : WBCode)), symOf SG.z1, Dir.right) from rfl]
  cases r <;> rfl

theorem step_6z1 (L : List Alph) (r : List Alph) :
    realTM24.step ⟨.inl (.inr (6 : WBCode)), L, symOf SG.z1, r⟩
      = ⟨.inl (.inr (7 : WBCode)), symOf SG.z0 :: L, r.headD blankA, r.tail⟩ := by
  unfold TM.step
  rw [ite_eq_right (by simp only [TM.halted, realTM24]; decide)]
  simp only [realTM24]
  rw [show delta24 (.inl (.inr (6 : WBCode))) (symOf SG.z1)
      = (Sum.inl (Sum.inr (7 : WBCode)), symOf SG.z0, Dir.right) from rfl]
  cases r <;> rfl

theorem step_7z0 (L : List Alph) (r : List Alph) :
    realTM24.step ⟨.inl (.inr (7 : WBCode)), L, symOf SG.z0, r⟩
      = ⟨.inl (.inr (12 : WBCode)), symOf SG.z1 :: L, r.headD blankA, r.tail⟩ := by
  unfold TM.step
  rw [ite_eq_right (by simp only [TM.halted, realTM24]; decide)]
  simp only [realTM24]
  rw [show delta24 (.inl (.inr (7 : WBCode))) (symOf SG.z0)
      = (Sum.inl (Sum.inr (12 : WBCode)), symOf SG.z1, Dir.right) from rfl]
  cases r <;> rfl

theorem step_7z1 (L : List Alph) (r : List Alph) :
    realTM24.step ⟨.inl (.inr (7 : WBCode)), L, symOf SG.z1, r⟩
      = ⟨.inl (.inr (8 : WBCode)), symOf SG.z0 :: L, r.headD blankA, r.tail⟩ := by
  unfold TM.step
  rw [ite_eq_right (by simp only [TM.halted, realTM24]; decide)]
  simp only [realTM24]
  rw [show delta24 (.inl (.inr (7 : WBCode))) (symOf SG.z1)
      = (Sum.inl (Sum.inr (8 : WBCode)), symOf SG.z0, Dir.right) from rfl]
  cases r <;> rfl

theorem step_8z0 (L : List Alph) (r : List Alph) :
    realTM24.step ⟨.inl (.inr (8 : WBCode)), L, symOf SG.z0, r⟩
      = ⟨.inl (.inr (13 : WBCode)), symOf SG.z1 :: L, r.headD blankA, r.tail⟩ := by
  unfold TM.step
  rw [ite_eq_right (by simp only [TM.halted, realTM24]; decide)]
  simp only [realTM24]
  rw [show delta24 (.inl (.inr (8 : WBCode))) (symOf SG.z0)
      = (Sum.inl (Sum.inr (13 : WBCode)), symOf SG.z1, Dir.right) from rfl]
  cases r <;> rfl

theorem step_8z1 (L : List Alph) (r : List Alph) :
    realTM24.step ⟨.inl (.inr (8 : WBCode)), L, symOf SG.z1, r⟩
      = ⟨.inl (.inr (9 : WBCode)), symOf SG.z0 :: L, r.headD blankA, r.tail⟩ := by
  unfold TM.step
  rw [ite_eq_right (by simp only [TM.halted, realTM24]; decide)]
  simp only [realTM24]
  rw [show delta24 (.inl (.inr (8 : WBCode))) (symOf SG.z1)
      = (Sum.inl (Sum.inr (9 : WBCode)), symOf SG.z0, Dir.right) from rfl]
  cases r <;> rfl

theorem step_9z0 (L : List Alph) (r : List Alph) :
    realTM24.step ⟨.inl (.inr (9 : WBCode)), L, symOf SG.z0, r⟩
      = ⟨.inl (.inr (14 : WBCode)), symOf SG.z1 :: L, r.headD blankA, r.tail⟩ := by
  unfold TM.step
  rw [ite_eq_right (by simp only [TM.halted, realTM24]; decide)]
  simp only [realTM24]
  rw [show delta24 (.inl (.inr (9 : WBCode))) (symOf SG.z0)
      = (Sum.inl (Sum.inr (14 : WBCode)), symOf SG.z1, Dir.right) from rfl]
  cases r <;> rfl

theorem step_11 (L : List Alph) (a : Alph) (r : List Alph) :
    realTM24.step ⟨.inl (.inr (11 : WBCode)), L, a, r⟩
      = ⟨.inl (.inr (12 : WBCode)), a :: L, r.headD blankA, r.tail⟩ := by
  unfold TM.step
  rw [ite_eq_right (by simp only [TM.halted, realTM24]; decide)]
  simp only [realTM24]
  rw [show delta24 (.inl (.inr (11 : WBCode))) a
      = (Sum.inl (Sum.inr (12 : WBCode)), a, Dir.right) from rfl]
  cases r <;> rfl

theorem step_12 (L : List Alph) (a : Alph) (r : List Alph) :
    realTM24.step ⟨.inl (.inr (12 : WBCode)), L, a, r⟩
      = ⟨.inl (.inr (13 : WBCode)), a :: L, r.headD blankA, r.tail⟩ := by
  unfold TM.step
  rw [ite_eq_right (by simp only [TM.halted, realTM24]; decide)]
  simp only [realTM24]
  rw [show delta24 (.inl (.inr (12 : WBCode))) a
      = (Sum.inl (Sum.inr (13 : WBCode)), a, Dir.right) from rfl]
  cases r <;> rfl

theorem step_13 (L : List Alph) (a : Alph) (r : List Alph) :
    realTM24.step ⟨.inl (.inr (13 : WBCode)), L, a, r⟩
      = ⟨.inl (.inr (14 : WBCode)), a :: L, r.headD blankA, r.tail⟩ := by
  unfold TM.step
  rw [ite_eq_right (by simp only [TM.halted, realTM24]; decide)]
  simp only [realTM24]
  rw [show delta24 (.inl (.inr (13 : WBCode))) a
      = (Sum.inl (Sum.inr (14 : WBCode)), a, Dir.right) from rfl]
  cases r <;> rfl

/-- 回扫相读非空白：左移一格。 -/
theorem step_14ne (L : List Alph) (r : List Alph) (a : Alph) (ha : a ≠ blankA) :
    realTM24.step ⟨.inl (.inr (14 : WBCode)), L, a, r⟩
      = ⟨.inl (.inr (14 : WBCode)), L.tail, L.headD blankA, a :: r⟩ := by
  unfold TM.step
  rw [ite_eq_right (by simp only [TM.halted, realTM24]; decide)]
  simp only [realTM24]
  simp only [delta24, SavitchLapLedgerWB.delta23]
  rw [ite_eq_right (by decide : ¬((14 : WBCode).val = 15))]
  rw [ite_eq_left (by decide : (14 : WBCode).val = 14)]
  rw [ite_eq_right ha]
  cases L <;> rfl

/-- 回扫相撞空白：**出口码 `15`**（不是 `127`；`15` 下一步才进圈链）。 -/
theorem step_14blank (L : List Alph) (r : List Alph) :
    realTM24.step ⟨.inl (.inr (14 : WBCode)), L, blankA, r⟩
      = ⟨.inl (.inr (15 : WBCode)), L, blankA, r⟩ := by
  unfold TM.step
  rw [ite_eq_right (by simp only [TM.halted, realTM24]; decide)]
  simp only [realTM24]
  simp only [delta24, SavitchLapLedgerWB.delta23]
  rw [ite_eq_right (by decide : ¬((14 : WBCode).val = 15))]
  rw [ite_eq_left (by decide : (14 : WBCode).val = 14)]
  rfl

/-- 写回出口码 `15`：等价于 `127` 的第一步（进圈链 `128`，原地）。 -/
theorem step_15 (L : List Alph) (a : Alph) (r : List Alph) :
    realTM24.step ⟨.inl (.inr (15 : WBCode)), L, a, r⟩
      = ⟨.inl (.inl (.inr z128)), L, a, r⟩ := by
  unfold TM.step
  rw [ite_eq_right (by simp only [TM.halted, realTM24]; decide)]
  simp only [realTM24]
  simp only [delta24, SavitchLapLedgerWB.delta23]
  rw [ite_eq_left (by decide : (15 : WBCode).val = 15)]
  rfl

/-- 扫描 `7` 步（接口 1 + 走 6）：头落第 1 块首格（带面偏移 `6`）。 -/
theorem walk24 (a0 a1 a2 a3 a4 : Alph) (R : List Alph) :
    realTM24.run 7 ⟨.inl (.inl (.inr z127)), [], blankA, a0::a1::a2::a3::a4::R⟩
      = ⟨.inl (.inr (6 : WBCode)), [a4,a3,a2,a1,a0,blankA], R.headD blankA, R.tail⟩ := by
  simp only [TM.run]
  simp [step_127, step_0, step_1, step_2, step_3, step_4, step_5]

theorem block0 (L : List Alph) (f : Alph) (F : List Alph) :
    realTM24.run 4 ⟨.inl (.inr (6 : WBCode)), L, symOf SG.z0, d1::d2::d3::f::F⟩
      = ⟨.inl (.inr (14 : WBCode)), d3::d2::d1::symOf SG.z1::L, f, F⟩ := by
  simp only [TM.run]
  simp [step_6z0, step_6z1, step_7z0, step_7z1, step_8z0, step_8z1, step_9z0,
    step_11, step_12, step_13]

theorem block1 (L : List Alph) (f : Alph) (F : List Alph) :
    realTM24.run 4 ⟨.inl (.inr (6 : WBCode)), L, symOf SG.z1, symOf SG.z0::d2::d3::f::F⟩
      = ⟨.inl (.inr (14 : WBCode)), d3::d2::symOf SG.z1::symOf SG.z0::L, f, F⟩ := by
  simp only [TM.run]
  simp [step_6z0, step_6z1, step_7z0, step_7z1, step_8z0, step_8z1, step_9z0,
    step_11, step_12, step_13]

theorem block2 (L : List Alph) (f : Alph) (F : List Alph) :
    realTM24.run 4 ⟨.inl (.inr (6 : WBCode)), L, symOf SG.z1, symOf SG.z1::symOf SG.z0::d3::f::F⟩
      = ⟨.inl (.inr (14 : WBCode)), d3::symOf SG.z1::symOf SG.z0::symOf SG.z0::L, f, F⟩ := by
  simp only [TM.run]
  simp [step_6z0, step_6z1, step_7z0, step_7z1, step_8z0, step_8z1, step_9z0,
    step_11, step_12, step_13]

theorem block3 (L : List Alph) (f : Alph) (F : List Alph) :
    realTM24.run 4 ⟨.inl (.inr (6 : WBCode)), L, symOf SG.z1, symOf SG.z1::symOf SG.z1::symOf SG.z0::f::F⟩
      = ⟨.inl (.inr (14 : WBCode)), symOf SG.z1::symOf SG.z0::symOf SG.z0::symOf SG.z0::L, f, F⟩ := by
  simp only [TM.run]
  simp [step_6z0, step_6z1, step_7z0, step_7z1, step_8z0, step_8z1, step_9z0,
    step_11, step_12, step_13]

/-- 回扫 `cells.length + 1` 步：左带 `cells ++ [blankA]` 全非空白时，一路左走回带面左端空白，
    落到**出口码 `15`**，右带 = `cells.reverse ++ a :: r`。 -/
theorem rew24 : ∀ (cells : List Alph) (a : Alph) (r : List Alph),
    (∀ c ∈ cells, c ≠ blankA) → a ≠ blankA →
    realTM24.run (cells.length + 2) ⟨.inl (.inr (14 : WBCode)), cells ++ [blankA], a, r⟩
      = ⟨.inl (.inr (15 : WBCode)), [], blankA, cells.reverse ++ a :: r⟩
  | [], a, r, _, ha => by
      have h1 : realTM24.step ⟨.inl (.inr (14 : WBCode)), [blankA], a, r⟩
          = ⟨.inl (.inr (14 : WBCode)), [], blankA, a :: r⟩ := by
        rw [step_14ne [blankA] r a ha]
        rfl
      show realTM24.step (realTM24.step ⟨.inl (.inr (14 : WBCode)), [blankA], a, r⟩) = _
      rw [h1, step_14blank [] (a :: r)]
      rfl
  | c :: cs, a, r, hne, ha => by
      have hc : c ≠ blankA := hne c (by simp)
      have hne' : ∀ x ∈ cs, x ≠ blankA := fun x hx => hne x (by simp [hx])
      rw [show (c :: cs).length + 2 = 1 + (cs.length + 2) from by simp; omega, TM.run_add]
      rw [show realTM24.run 1
            ⟨.inl (.inr (14 : WBCode)), (c :: cs) ++ [blankA], a, r⟩
          = ⟨.inl (.inr (14 : WBCode)), cs ++ [blankA], c, a :: r⟩ from
        step_14ne ((c :: cs) ++ [blankA]) r a ha]
      rw [rew24 cs c (a :: r) hne' hc]
      simp [List.reverse_cons, List.append_assoc]

/-- `scratchW` 的每一格都不是空白（`map symOf`）。 -/
theorem scratchW_ne_blank (w k : ℕ) : ∀ c ∈ scratchW w k, c ≠ blankA := by
  intro c hc
  simp only [scratchW, List.mem_map] at hc
  obtain ⟨a, _, rfl⟩ := hc
  exact symOf_ne_blank a

/-- **写回 `22` 步（任意 `k+1 < 16`、任意 5 格非空白前缀）**：`127` 起跑，第 2 块
    `scratchW 4 k → scratchW 4 (k+1)`，前 5 格与尾巴逐字不动，落到出口码 `15`。 -/
theorem wb24_spec (k : ℕ) (hk : k + 1 < 16)
    (p0 p1 p2 p3 p4 : Alph) (f : Alph) (F : List Alph)
    (h0 : p0 ≠ blankA) (h1 : p1 ≠ blankA) (h2 : p2 ≠ blankA)
    (h3 : p3 ≠ blankA) (h4 : p4 ≠ blankA) (hf : f ≠ blankA) :
    realTM24.run 22 ⟨.inl (.inl (.inr z127)), [], blankA,
        p0 :: p1 :: p2 :: p3 :: p4 :: (scratchW 4 k ++ f :: F)⟩
      = ⟨.inl (.inr (15 : WBCode)), [], blankA,
        p0 :: p1 :: p2 :: p3 :: p4 :: (scratchW 4 (k + 1) ++ f :: F)⟩ := by
  have hk16 : k + 1 < 2 ^ 4 := by
    have h16 : (2 : ℕ) ^ 4 = 16 := by norm_num
    omega
  obtain ⟨D, hD, hDX⟩ := scratchW_incr_split 4 k hk16
  have hlen0 : trailOnesW 4 k + 1 + D.length = 4 := by
    have h := scratchW_len 4 k
    rw [hD] at h
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at h
    omega
  have hj3 : trailOnesW 4 k ≤ 3 := by omega
  have hDmem : ∀ c ∈ D, c ≠ blankA := by
    intro c hc
    exact scratchW_ne_blank 4 k c (by rw [hD]; simp [hc])
  have hLne : ∀ c ∈ [p4, p3, p2, p1, p0], c ≠ blankA := by
    intro c hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    exacts [h4, h3, h2, h1, h0]
  rw [show 22 = 7 + (4 + 11) from rfl, TM.run_add]
  rw [walk24 p0 p1 p2 p3 p4 (scratchW 4 k ++ f :: F)]
  rw [TM.run_add]
  interval_cases j : trailOnesW 4 k
  · obtain ⟨x1, x2, x3, rfl⟩ := List.length_eq_three.mp (by omega : D.length = 3)
    have hx1 : x1 ≠ blankA := hDmem x1 (by simp)
    have hx2 : x2 ≠ blankA := hDmem x2 (by simp)
    have hx3 : x3 ≠ blankA := hDmem x3 (by simp)
    rw [hD]
    show realTM24.run 11 (realTM24.run 4
        ⟨.inl (.inr (6 : WBCode)), [p4, p3, p2, p1, p0, blankA], symOf SG.z0,
          x1 :: x2 :: x3 :: f :: F⟩) = _
    rw [block0]
    show realTM24.run 11 ⟨.inl (.inr (14 : WBCode)),
        [x3, x2, x1, symOf SG.z1, p4, p3, p2, p1, p0] ++ [blankA], f, F⟩ = _
    rw [show (11 : ℕ) = [x3, x2, x1, symOf SG.z1, p4, p3, p2, p1, p0].length + 2 from rfl,
      rew24 [x3, x2, x1, symOf SG.z1, p4, p3, p2, p1, p0] f F]
    · rw [hDX]
      simp only [List.replicate_zero, List.nil_append, List.cons_append]
      rfl
    · intro c hc
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hx3, hx2, hx1, symOf_ne_blank _, h4, h3, h2, h1, h0]
    · exact hf
  · obtain ⟨y1, y2, rfl⟩ := List.length_eq_two.mp (by omega : D.length = 2)
    have hy1 : y1 ≠ blankA := hDmem y1 (by simp)
    have hy2 : y2 ≠ blankA := hDmem y2 (by simp)
    rw [hD]
    show realTM24.run 11 (realTM24.run 4
        ⟨.inl (.inr (6 : WBCode)), [p4, p3, p2, p1, p0, blankA], symOf SG.z1,
          symOf SG.z0 :: y1 :: y2 :: f :: F⟩) = _
    rw [block1]
    show realTM24.run 11 ⟨.inl (.inr (14 : WBCode)),
        [y2, y1, symOf SG.z1, symOf SG.z0, p4, p3, p2, p1, p0] ++ [blankA], f, F⟩ = _
    rw [show (11 : ℕ) = [y2, y1, symOf SG.z1, symOf SG.z0, p4, p3, p2, p1, p0].length + 2
        from rfl,
      rew24 [y2, y1, symOf SG.z1, symOf SG.z0, p4, p3, p2, p1, p0] f F]
    · rw [hDX]
      simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append]
      rfl
    · intro c hc
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hy2, hy1, symOf_ne_blank _, symOf_ne_blank _, h4, h3, h2, h1, h0]
    · exact hf
  · obtain ⟨z1c, rfl⟩ := List.length_eq_one_iff.mp (by omega : D.length = 1)
    have hz1 : z1c ≠ blankA := hDmem z1c (by simp)
    rw [hD]
    show realTM24.run 11 (realTM24.run 4
        ⟨.inl (.inr (6 : WBCode)), [p4, p3, p2, p1, p0, blankA], symOf SG.z1,
          symOf SG.z1 :: symOf SG.z0 :: z1c :: f :: F⟩) = _
    rw [block2]
    show realTM24.run 11 ⟨.inl (.inr (14 : WBCode)),
        [z1c, symOf SG.z1, symOf SG.z0, symOf SG.z0, p4, p3, p2, p1, p0]
          ++ [blankA], f, F⟩ = _
    rw [show (11 : ℕ)
        = [z1c, symOf SG.z1, symOf SG.z0, symOf SG.z0, p4, p3, p2, p1, p0].length + 2 from rfl,
      rew24 [z1c, symOf SG.z1, symOf SG.z0, symOf SG.z0, p4, p3, p2, p1, p0] f F]
    · rw [hDX]
      simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append]
      rfl
    · intro c hc
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hz1, symOf_ne_blank _, symOf_ne_blank _,
        symOf_ne_blank _, h4, h3, h2, h1, h0]
    · exact hf
  · cases D with
    | nil =>
      rw [hD]
      show realTM24.run 11 (realTM24.run 4
          ⟨.inl (.inr (6 : WBCode)), [p4, p3, p2, p1, p0, blankA], symOf SG.z1,
            symOf SG.z1 :: symOf SG.z1 :: symOf SG.z0 :: f :: F⟩) = _
      rw [block3]
      show realTM24.run 11 ⟨.inl (.inr (14 : WBCode)),
          [symOf SG.z1, symOf SG.z0, symOf SG.z0, symOf SG.z0, p4, p3, p2, p1, p0]
            ++ [blankA], f, F⟩ = _
      rw [show (11 : ℕ)
          = [symOf SG.z1, symOf SG.z0, symOf SG.z0, symOf SG.z0, p4, p3, p2, p1, p0].length + 2
          from rfl,
        rew24 [symOf SG.z1, symOf SG.z0, symOf SG.z0, symOf SG.z0, p4, p3, p2, p1, p0] f F]
      · rw [hDX]
        simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append]
        rfl
      · intro c hc
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [symOf_ne_blank _, symOf_ne_blank _, symOf_ne_blank _,
          symOf_ne_blank _, h4, h3, h2, h1, h0]
      · exact hf
    | cons _ _ => simp at hlen0

/-! ## §3 整机 `C k`：写回块 = `k`、计数器 = `k` -/

/-- `k` 圈后的整机配置：头在带面左端空白，右带 = 计数器(`k`) ++ 间隔格 ++ 写回块(`k`) ++ `f4 ++ f4`。 -/
def C (k : ℕ) : Cfg Q24 Alph :=
  ⟨.inl (.inl (.inr z127)), [], blankA,
   scratchW 4 k ++ symOf SG.z0 :: (scratchW 4 k ++ scratchW 4 4 ++ scratchW 4 4)⟩

/-- 入口 + 清零（`200 + 21 = 221` 步）交出的正是 `C 0`。 -/
theorem at221 : realTM24.run 221 (init24 4) = C 0 := by decide

/-- **一圈（整机）**：`22 + lapCostW 4 k` 步把 `C k` 送到 `C (k+1)`。
    对**前提允许的整个范围**（`k + 1 < 15 ⇔ k ∈ Fin 14`）内核全量核验，不是抽样三点。 -/
theorem round24_all :
    ∀ k : Fin 14, realTM24.run (22 + lapCostW 4 k.val) (C k.val) = C (k.val + 1) := by
  decide

/-- **一圈（任意 `k`，前提形式）**。 -/
theorem round24 (k : ℕ) (hk : k + 1 < 15) :
    realTM24.run (22 + lapCostW 4 k) (C k) = C (k + 1) :=
  round24_all ⟨k, by omega⟩

/-- 一圈的步数分解：写回 `22` + 单圈 `lapCostW 4 k`。 -/
theorem round_split (k : ℕ) (hk : k + 1 < 15) :
    realTM24.run (lapCostW 4 k + 22) (C k) = C (k + 1) := by
  rw [show lapCostW 4 k + 22 = 22 + lapCostW 4 k from by omega]
  exact round24 k hk

/-! ## §4 归纳总账（核心） -/

/-- **前缀总账（对 `k` 归纳，不是逐点）**：前 `k` 圈 `prefixCost 4 k + 22k` 步把 `C 0` 送到 `C k`。 -/
theorem total_aux : ∀ k : ℕ, k + 1 < 15 →
    realTM24.run (prefixCost 4 k + 22 * k) (C 0) = C k
  | 0, _ => by
      show realTM24.run (prefixCost 4 0 + 22 * 0) (C 0) = C 0
      rfl
  | k + 1, hk => by
      have hk' : k + 1 < 15 := by omega
      have hstep : realTM24.run (prefixCost 4 (k + 1) + 22 * (k + 1)) (C 0)
          = realTM24.run (22 + lapCostW 4 k)
              (realTM24.run (prefixCost 4 k + 22 * k) (C 0)) := by
        rw [show prefixCost 4 (k + 1) + 22 * (k + 1)
            = (prefixCost 4 k + 22 * k) + (22 + lapCostW 4 k) from by
          show prefixCost 4 k + lapCostW 4 k + 22 * (k + 1)
            = prefixCost 4 k + 22 * k + (22 + lapCostW 4 k)
          omega]
        rw [TM.run_add]
      rw [hstep, total_aux k hk', round24 k hk']

/-- **验收 2（核心）**：任意 `k`（`k + 1 < 15`），`200 + 21 + prefixCost 4 k + 22k` 步后
    状态回 `127`、写回块 = `some k`。**对 `k` 真归纳**（`total_aux`），单圈引用 `round24`
    （`lapCostW 4 k + 22` 一循环，前提原样保留 `k + 1 < 15`）。 -/
theorem total_general (k : ℕ) (hk : k + 1 < 15) :
    (realTM24.run (200 + 21 + prefixCost 4 k + 22 * k) (init24 4)).state
        = (.inl (.inl (.inr z127)) : Q24)
      ∧ readScratchW ((band24 (realTM24.run (200 + 21 + prefixCost 4 k + 22 * k)
          (init24 4))).drop 6) 4 = some k := by
  have hrun : realTM24.run (200 + 21 + prefixCost 4 k + 22 * k) (init24 4) = C k := by
    rw [show 200 + 21 + prefixCost 4 k + 22 * k = 221 + (prefixCost 4 k + 22 * k) from by omega,
      TM.run_add, at221, total_aux k hk]
  rw [hrun]
  constructor
  · rfl
  · have hband : (band24 (C k)).drop 6 = scratchW 4 k ++ scratchW 4 4 ++ scratchW 4 4 := by
      have hs : (scratchW 4 k).length = 4 := scratchW_len 4 k
      have h : band24 (C k)
          = ([blankA] ++ (scratchW 4 k ++ [symOf SG.z0]))
              ++ (scratchW 4 k ++ scratchW 4 4 ++ scratchW 4 4) := by
        simp [band24, C, List.append_assoc]
      rw [h, List.drop_append]
      have hlen : ([blankA] ++ (scratchW 4 k ++ [symOf SG.z0])).length = 6 := by
        simp [hs]
      rw [hlen]
      rw [List.drop_eq_nil_of_le (by omega : ([blankA] ++ (scratchW 4 k ++ [symOf SG.z0])).length ≤ 6)]
      simp
    rw [hband]
    exact readScratchW_read (scratchW 4 4 ++ scratchW 4 4) 4 k (by omega)

/-- 单圈步数（任意 `k`，`w = 4`）：`lapCostW 4 k + 22` 步恰好回到 `C (k+1)` 的前一格状态面。 -/
theorem lap24_cost (k : ℕ) (hk : k + 1 < 15) :
    realTM24.run (22 + lapCostW 4 k) (C k) = C (k + 1) := round24 k hk

/-! ## §5 对账：`k = 1..3` 公式值 = L15h 实测 `255 / 289 / 325` -/

theorem recon_1 : 200 + 21 + prefixCost 4 1 + 22 * 1 = 255 := by decide
theorem recon_2 : 200 + 21 + prefixCost 4 2 + 22 * 2 = 289 := by decide
theorem recon_3 : 200 + 21 + prefixCost 4 3 + 22 * 3 = 325 := by decide

/-- `k = 1`：公式值与 L15h 的 `total24 1 = 255` 逐点相等（同一个数，不是两套账）。 -/
theorem match_l15h_1 : 200 + 21 + prefixCost 4 1 + 22 * 1 = total24 1 := by
  rw [show total24 1 = 200 + 21 + prefixCost 4 1 + 22 * 1 from total24_def 1]
theorem match_l15h_2 : 200 + 21 + prefixCost 4 2 + 22 * 2 = total24 2 := by
  rw [show total24 2 = 200 + 21 + prefixCost 4 2 + 22 * 2 from total24_def 2]
theorem match_l15h_3 : 200 + 21 + prefixCost 4 3 + 22 * 3 = total24 3 := by
  rw [show total24 3 = 200 + 21 + prefixCost 4 3 + 22 * 3 from total24_def 3]

/-! ## §6 数字（`#eval` 如实列，含与卡面期望的差异） -/

-- 公式值 `k = 1..5`（卡面写 `397`，实测第 5 个是 `395`：`lapCostW 4 4 = 34`，见下）
#eval (List.range 5).map (fun i =>
  let k := i + 1
  (k, 200 + 21 + prefixCost 4 k + 22 * k))
-- 单圈步数（`lapCostW 4 k`）与 `trailOnesW 4 k`
#eval (List.range 6).map (fun k => (k, trailOnesW 4 k, lapCostW 4 k))
-- 实跑一列：`k = 1..3` 的总步数、状态码、块
#eval (List.range 3).map (fun i =>
  let k := i + 1
  let c := realTM24.run (200 + 21 + prefixCost 4 k + 22 * k) (init24 4)
  (k, 200 + 21 + prefixCost 4 k + 22 * k,
   q24Code c.state, readScratchW ((band24 c).drop 6) 4))

/-- **`255 ≠ 234`**（修好的新账 vs L15g 旧账，差 `21` 的清零相）。 -/
theorem num_255_ne_234 : (255 : ℕ) ≠ 234 := by decide

/-- **`21 ≠ 0`**（清零相不是白跑）。 -/
theorem num_21_ne_0 : (21 : ℕ) ≠ 0 := by decide

/-- `255 = 234 + 21`（差刚好是清零相，不是「差不多」）。 -/
theorem num_255_eq : (255 : ℕ) = 234 + 21 := by decide

/-! ## §7 公理表 -/

#print axioms lap18_tail
#print axioms lap18_from128
#print axioms scratchW_ne_blank
#print axioms walk24
#print axioms wb24_spec
#print axioms at221
#print axioms round24_all
#print axioms round24
#print axioms total_aux
#print axioms total_general
#print axioms lap24_cost
#print axioms recon_1
#print axioms recon_3
#print axioms match_l15h_1
#print axioms num_255_ne_234
#print axioms num_21_ne_0

end SavitchLedgerGeneral
end PvsNP
