/-
# L15ad · 主表一般轨迹：`116 → 110 → 114 → 44 → 32 → 84`

只新建本文件 `PvsNP/MainTableTrace.lean`，不改任何已有文件。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 这一卡做了什么

L15aa（`BlockCeiling.lean`）把「任意 `w` 的天花板」证死了，但明确留了边界：
`116 → 110` 之后主表对任意 `w` 的轨迹库里没有，`penultimate_laps_fail` 仍是 `w = 4/5`
的 `decide`。本卡补这段。

1. **`main_table_116_110`（验收 1）**：`116 → 110` 一步对**任意带面**成立
   （`δ` 只看状态、不看字母）：`realTM18b.step ⟨z116,l,a,r⟩ = ⟨z110,l,a,r⟩`。
   即这一段**与 `w` 无关**。
2. **`trace_states` / `trace_general_w`（验收 2）**：交账落点 `116` 之后
   `116 →(1) 110 →(1) 114 →(1) 44 →(1) 32 →(1) 84`，五步逐段状态码；
   串成整条 `w + 13` 步：`run (w+13) (startKw w (2^w−2))
   = ⟨z84, symOf bl :: (replicate w z1 ++ [blankA]), blankA, []⟩`。
   **依赖形式写清**：五步转移里只有 `110` 那一步读字母（要 `blankA`），轨迹的
   **状态码序列与 `w` 无关**；`w` 只留在带面（`replicate w z1`）里。故这段是
   「带面参数化、状态码 `w` 无关」，不是「假设无关」。
3. **`penultimate_general`（验收 3，核心）**：`w ≥ 1 → ¬ LapCloseable w (2^w − 2)`。
   走法：`lapCostW w (2^w−2) = 10 + 2w = (w+8) + (w+2)`；`w+8` 步由
   `BlockCeiling.handoff_general` 落到 `116`，剩余 `w+2` 步按上面轨迹落在
   `44 / 32 / 84`（分别对应 `w = 1 / 2 / ≥ 3`），状态码都不等于 `127`，
   故回不到 `startKw w (2^w−1)`（那是 `127`）。
4. **`w = 4 / 5` 对账（验收 4）**：用一般定理算出 `84`，与机器 `decide` 逐步轨迹
   （`116,110,114,44,32,84`）对上；`#eval` 打印全 `true`。
5. **`#eval`（验收 5）**：`w = 4,5,6` 各跑端点圈，打印最终状态码、与 `127` 的差、
   是否 `≠ 127`（全 `true`）；并给具体不等 `110 ≠ 116`、`84 ≠ 127` 等。
-/

import PvsNP.BlockCeiling

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace MainTableTrace

open TM SavitchStackTM SavitchRealTM SavitchScratchW SavitchParamWidth
  SavitchLapGeneral SavitchCombined SavitchRewind Round15Stuck

/-! ## §0 主表状态码（`Q18 = Fin 160` 里各起名字） -/

/-- 扫描入口态 `110`（`depthTst` 的 carry=`z0` 变体）。 -/
def z110 : Q18 := ⟨110, by norm_num⟩
/-- `depthBr` 的 `z0` 臂 `114`。 -/
def z114 : Q18 := ⟨114, by norm_num⟩
/-- `base`（carry=`bl`）`44`。 -/
def z44 : Q18 := ⟨44, by norm_num⟩
/-- `backOpen`（carry=`bl`）`32`。 -/
def z32 : Q18 := ⟨32, by norm_num⟩
/-- `peekGo`（carry=`bl`）`84`。 -/
def z84 : Q18 := ⟨84, by norm_num⟩

/-! ## §1 逐状态不停机 + δ 单点值（`decide` 在 `Fin 5` 字母表上全称量化） -/

theorem cfg116_not_halted (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM18b.halted ⟨z116, l, a, r⟩ := by
  simp only [TM.halted, realTM18b, realTM18, not_or]
  constructor <;> decide

theorem cfg110_not_halted (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM18b.halted ⟨z110, l, a, r⟩ := by
  simp only [TM.halted, realTM18b, realTM18, not_or]
  constructor <;> decide

theorem cfg114_not_halted (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM18b.halted ⟨z114, l, a, r⟩ := by
  simp only [TM.halted, realTM18b, realTM18, not_or]
  constructor <;> decide

theorem cfg44_not_halted (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM18b.halted ⟨z44, l, a, r⟩ := by
  simp only [TM.halted, realTM18b, realTM18, not_or]
  constructor <;> decide

theorem cfg32_not_halted (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM18b.halted ⟨z32, l, a, r⟩ := by
  simp only [TM.halted, realTM18b, realTM18, not_or]
  constructor <;> decide

theorem cfg84_not_halted (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM18b.halted ⟨z84, l, a, r⟩ := by
  simp only [TM.halted, realTM18b, realTM18, not_or]
  constructor <;> decide

/-- `116 → 110`（任意字母，原地）：`δ` 只看状态。 -/
theorem delta18b_z116 : ∀ g : Alph, delta18b z116 g = (z110, g, Dir.stay) := by decide
/-- `110` 撞空白 → `114`（判满段段尾，原地）。 -/
theorem delta18b_z110_blank : delta18b z110 blankA = (z114, blankA, Dir.stay) := by decide
/-- `114`（`depthBr` 的 `z0` 臂）→ `44`（`base`）。 -/
theorem delta18b_z114 : ∀ g : Alph, delta18b z114 g = (z44, g, Dir.stay) := by decide
/-- `44`（`base`）写回 `symOf bl`、右移、进 `backOpen`（`32`）。 -/
theorem delta18b_z44 : ∀ g : Alph, delta18b z44 g = (z32, symOf SG.bl, Dir.right) := by decide
/-- `32`（`backOpen`）原地进 `peekGo`（`84`）。 -/
theorem delta18b_z32 : ∀ g : Alph, delta18b z32 g = (z84, g, Dir.stay) := by decide
/-- `84`（`peekGo`）撞空白：原地、右移（自环）。 -/
theorem delta18b_z84_blank : delta18b z84 blankA = (z84, blankA, Dir.right) := by decide

/-! ## §2 单步（整机 `step`，带面通用） -/

/-- **验收 1**：`116` 一步到 `110`，对**任意带面**成立（`w` 无关）。 -/
theorem step_c116 (l : List Alph) (a : Alph) (r : List Alph) :
    realTM18b.step ⟨z116, l, a, r⟩ = ⟨z110, l, a, r⟩ := by
  unfold TM.step
  rw [ite_eq_right (cfg116_not_halted l a r)]
  simp only [realTM18b]
  rw [delta18b_z116]
  rfl

/-- `110` 撞空白一步到 `114`（原地）。 -/
theorem step_c110_blank (l : List Alph) (r : List Alph) :
    realTM18b.step ⟨z110, l, blankA, r⟩ = ⟨z114, l, blankA, r⟩ := by
  unfold TM.step
  rw [ite_eq_right (cfg110_not_halted l blankA r)]
  simp only [realTM18b]
  rw [delta18b_z110_blank]
  rfl

/-- `114` 一步到 `44`（原地）。 -/
theorem step_c114 (l : List Alph) (a : Alph) (r : List Alph) :
    realTM18b.step ⟨z114, l, a, r⟩ = ⟨z44, l, a, r⟩ := by
  unfold TM.step
  rw [ite_eq_right (cfg114_not_halted l a r)]
  simp only [realTM18b]
  rw [delta18b_z114]
  rfl

/-- `44` 写回 `symOf bl`、右移一格，进 `32`。 -/
theorem step_c44 (l : List Alph) (a : Alph) (r : List Alph) :
    realTM18b.step ⟨z44, l, a, r⟩
      = ⟨z32, symOf SG.bl :: l, r.headD blankA, r.tail⟩ := by
  unfold TM.step
  rw [ite_eq_right (cfg44_not_halted l a r)]
  simp only [realTM18b]
  rw [delta18b_z44]
  simp only [TM.move]
  cases r with
  | nil => rfl
  | cons b r' => rfl

/-- `32` 原地到 `84`。 -/
theorem step_c32 (l : List Alph) (a : Alph) (r : List Alph) :
    realTM18b.step ⟨z32, l, a, r⟩ = ⟨z84, l, a, r⟩ := by
  unfold TM.step
  rw [ite_eq_right (cfg32_not_halted l a r)]
  simp only [realTM18b]
  rw [delta18b_z32]
  rfl

/-- `84` 撞空白：右移一格、原地（自环），右带空时保持空。 -/
theorem step_c84_blank (l : List Alph) :
    realTM18b.step ⟨z84, l, blankA, []⟩ = ⟨z84, blankA :: l, blankA, []⟩ := by
  unfold TM.step
  rw [ite_eq_right (cfg84_not_halted l blankA [])]
  simp only [realTM18b]
  rw [delta18b_z84_blank]
  rfl

/-- **验收 1 的命名句**：`main_table_116_110`——主表 `116 → 110` 对任意 `w`（任意带面）成立。 -/
theorem main_table_116_110 (w : ℕ) (l : List Alph) (a : Alph) (r : List Alph) :
    realTM18b.step ⟨z116, l, a, r⟩ = ⟨z110, l, a, r⟩ :=
  step_c116 l a r

/-! ## §3 五步轨迹（`116 → 110 → 114 → 44 → 32 → 84`，带面通用） -/

/-- **五步状态码（验收 2）**：`116` 起五步逐段状态码都不含 `w`。 -/
theorem trace_states (l : List Alph) :
    (realTM18b.run 1 ⟨z116, l, blankA, []⟩).state = z110
      ∧ (realTM18b.run 2 ⟨z116, l, blankA, []⟩).state = z114
      ∧ (realTM18b.run 3 ⟨z116, l, blankA, []⟩).state = z44
      ∧ (realTM18b.run 4 ⟨z116, l, blankA, []⟩).state = z32
      ∧ (realTM18b.run 5 ⟨z116, l, blankA, []⟩).state = z84 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [TM.run, step_c116]
  · simp only [TM.run, step_c116, step_c110_blank]
  · simp only [TM.run, step_c116, step_c110_blank, step_c114]
  · simp only [TM.run, step_c116, step_c110_blank, step_c114, step_c44]
  · simp only [TM.run, step_c116, step_c110_blank, step_c114, step_c44, step_c32]

/-- **五步整条（带面通用）**：落到 `84`，左带多一格 `symOf bl`。 -/
theorem run5_from116 (l : List Alph) :
    realTM18b.run 5 ⟨z116, l, blankA, []⟩
      = ⟨z84, symOf SG.bl :: l, blankA, []⟩ := by
  simp only [TM.run, step_c116, step_c110_blank, step_c114, step_c44, step_c32]
  rfl

/-- **`84` 自环（状态码）**：空白头 + 右带空时，任意步数都在 `84`。 -/
theorem run_n_z84 : ∀ (n : ℕ) (l : List Alph),
    (realTM18b.run n ⟨z84, l, blankA, []⟩).state = z84
  | 0, l => rfl
  | n + 1, l => by
      have hstep : realTM18b.step ⟨z84, l, blankA, []⟩
          = ⟨z84, blankA :: l, blankA, []⟩ := step_c84_blank l
      rw [show realTM18b.run (n + 1) ⟨z84, l, blankA, []⟩
            = realTM18b.run n (realTM18b.step ⟨z84, l, blankA, []⟩) from rfl, hstep]
      exact run_n_z84 n (blankA :: l)

/-- **验收 2 主句（`trace_general_w`）**：任意 `w ≥ 1`，从端点圈起点 `k = 2^w − 2`
    出发 `w + 13` 步落到主表 `84` 态，带面写清（`w` 只在 `replicate w z1` 里）。 -/
theorem trace_general_w (w : ℕ) (hw : 0 < w) :
    realTM18b.run (w + 13) (startKw w (2 ^ w - 2))
      = ⟨z84, symOf SG.bl :: (List.replicate w (symOf SG.z1) ++ [blankA]), blankA, []⟩ := by
  rw [show (w + 13 : ℕ) = (w + 8) + 5 from by omega,
    TM.run_add realTM18b (w + 8) 5, BlockCeiling.handoff_general w hw, run5_from116]

/-! ## §4 五步轨迹的逐步状态码提取（`run k` 版本） -/

theorem run1_from116 (l : List Alph) :
    (realTM18b.run 1 ⟨z116, l, blankA, []⟩).state = z110 :=
  (trace_states l).1

theorem run2_from116 (l : List Alph) :
    (realTM18b.run 2 ⟨z116, l, blankA, []⟩).state = z114 :=
  (trace_states l).2.1

theorem run3_from116 (l : List Alph) :
    (realTM18b.run 3 ⟨z116, l, blankA, []⟩).state = z44 :=
  (trace_states l).2.2.1

theorem run4_from116 (l : List Alph) :
    (realTM18b.run 4 ⟨z116, l, blankA, []⟩).state = z32 :=
  (trace_states l).2.2.2.1

theorem run5s_from116 (l : List Alph) :
    (realTM18b.run 5 ⟨z116, l, blankA, []⟩).state = z84 :=
  (trace_states l).2.2.2.2

/-! ## §5 端点圈成本：`lapCostW w (2^w − 2) = 10 + 2w` -/

/-- `2^w − 2` 是偶数（`w ≥ 1`）。 -/
theorem pred_two_mod_two (w : ℕ) (hw : 0 < w) : (2 ^ w - 2) % 2 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, w = m + 1 := ⟨w - 1, by omega⟩
  have h : 2 ^ (m + 1) - 2 = 2 * (2 ^ m - 1) := by
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos m
    omega
  rw [h, Nat.mul_mod_right]

/-- 端点圈低位 `0` 的连续 `1` 个数是 `0`。 -/
theorem trailOnesW_penult (w : ℕ) (hw : 0 < w) :
    SavitchLapGeneral.trailOnesW w (2 ^ w - 2) = 0 :=
  SavitchLapGeneral.trailOnesW_even w (2 ^ w - 2) (pred_two_mod_two w hw)

/-- **端点圈长闭式**：`lapCostW w (2^w − 2) = 10 + 2w`。 -/
theorem lapCostW_penult (w : ℕ) (hw : 0 < w) :
    lapCostW w (2 ^ w - 2) = 10 + 2 * w := by
  unfold SavitchLapGeneral.lapCostW
  rw [trailOnesW_penult w hw]
  have hw2 : 2 ^ w - 2 + 1 = 2 ^ w - 1 := by
    have h2 : 2 ≤ 2 ^ w := by
      have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ w)
      simpa using h
    omega
  rw [hw2, BlockCeiling.trailOnesW_top w]
  omega

/-! ## §6 端点圈不闭合（一般 `w`：把 L15y 的 `w = 4/5` `decide` 一般化） -/

/-- `w = 1`：端点圈 `lapCostW = 12` 步后状态码 `44`。 -/
theorem penult_state_w1 :
    (realTM18b.run (lapCostW 1 (2 ^ 1 - 2)) (startKw 1 (2 ^ 1 - 2))).state.val = 44 := by
  rw [lapCostW_penult 1 (by norm_num)]
  show (realTM18b.run (10 + 2 * 1) (startKw 1 (2 ^ 1 - 2))).state.val = 44
  rw [show (10 + 2 * 1 : ℕ) = (1 + 8) + 3 from by omega,
    TM.run_add realTM18b (1 + 8) 3, BlockCeiling.handoff_general 1 (by norm_num)]
  show (realTM18b.run 3
    ⟨z116, List.replicate 1 (symOf SG.z1) ++ [blankA], blankA, []⟩).state.val = 44
  rw [run3_from116]
  rfl

/-- `w = 2`：端点圈 `lapCostW = 14` 步后状态码 `32`。 -/
theorem penult_state_w2 :
    (realTM18b.run (lapCostW 2 (2 ^ 2 - 2)) (startKw 2 (2 ^ 2 - 2))).state.val = 32 := by
  rw [lapCostW_penult 2 (by norm_num)]
  show (realTM18b.run (10 + 2 * 2) (startKw 2 (2 ^ 2 - 2))).state.val = 32
  rw [show (10 + 2 * 2 : ℕ) = (2 + 8) + 4 from by omega,
    TM.run_add realTM18b (2 + 8) 4, BlockCeiling.handoff_general 2 (by norm_num)]
  show (realTM18b.run 4
    ⟨z116, List.replicate 2 (symOf SG.z1) ++ [blankA], blankA, []⟩).state.val = 32
  rw [run4_from116]
  rfl

/-- **`penultimate_general`（验收 3）**：`w ≥ 1 → ¬ LapCloseable w (2^w − 2)`。
    把 L15y 的 `penultimate_laps_fail`（`w = 4/5` 的 `decide`）一般化成任意 `w`。 -/
theorem penultimate_general (w : ℕ) (hw : 0 < w) : ¬ LapCloseable w (2 ^ w - 2) := by
  intro h
  have hstate := congrArg (fun c : Cfg Q18 Alph => c.state.val) h
  rw [lapCostW_penult w hw] at hstate
  have hrhs : (startKw w ((2 ^ w - 2) + 1)).state.val = 127 := by
    have hw2 : 2 ^ w - 2 + 1 = 2 ^ w - 1 := by
      have h2 : 2 ≤ 2 ^ w := by
        have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ w)
        simpa using h
      omega
    rw [hw2]
    rfl
  rw [hrhs] at hstate
  rw [show 10 + 2 * w = (w + 8) + (w + 2) from by ring,
    TM.run_add realTM18b (w + 8) (w + 2), BlockCeiling.handoff_general w hw] at hstate
  rcases w with _ | _ | _ | n
  · omega
  · have h3 : (realTM18b.run 3
        ⟨z116, List.replicate 1 (symOf SG.z1) ++ [blankA], blankA, []⟩).state.val = 44 := by
      rw [run3_from116]; rfl
    rw [show (0 + 1 + 2 : ℕ) = 3 from rfl, h3] at hstate
    exact absurd hstate (by norm_num)
  · have h4 : (realTM18b.run 4
        ⟨z116, List.replicate 2 (symOf SG.z1) ++ [blankA], blankA, []⟩).state.val = 32 := by
      rw [run4_from116]; rfl
    rw [show (1 + 1 + 2 : ℕ) = 4 from rfl, h4] at hstate
    exact absurd hstate (by norm_num)
  · have h5 : (realTM18b.run (n + 3 + 2)
        ⟨z116, List.replicate (n + 3) (symOf SG.z1) ++ [blankA], blankA, []⟩).state.val = 84 := by
      rw [show n + 3 + 2 = 5 + n from by omega, TM.run_add realTM18b 5 n, run5_from116]
      exact congrArg Fin.val (run_n_z84 n (symOf SG.bl ::
        (List.replicate (n + 3) (symOf SG.z1) ++ [blankA])))
    rw [h5] at hstate
    exact absurd hstate (by norm_num)

/-! ## §7 对照 `w = 4 / 5` 与机器实测（验收 4） -/

/-- `w = 4` 端点圈逐步状态码（真跑 `decide`）：`116,110,114,44,32,84`。 -/
theorem w4_trace_decide :
    (realTM18b.run 12 (startKw 4 14)).state.val = 116
      ∧ (realTM18b.run 13 (startKw 4 14)).state.val = 110
      ∧ (realTM18b.run 14 (startKw 4 14)).state.val = 114
      ∧ (realTM18b.run 15 (startKw 4 14)).state.val = 44
      ∧ (realTM18b.run 16 (startKw 4 14)).state.val = 32
      ∧ (realTM18b.run 17 (startKw 4 14)).state.val = 84 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- `w = 5` 端点圈逐步状态码（`13 = w+8` 到 `116`）。 -/
theorem w5_trace_decide :
    (realTM18b.run 13 (startKw 5 30)).state.val = 116
      ∧ (realTM18b.run 14 (startKw 5 30)).state.val = 110
      ∧ (realTM18b.run 15 (startKw 5 30)).state.val = 114
      ∧ (realTM18b.run 16 (startKw 5 30)).state.val = 44
      ∧ (realTM18b.run 17 (startKw 5 30)).state.val = 32
      ∧ (realTM18b.run 18 (startKw 5 30)).state.val = 84 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **一般定理给出同一个 `84`（`w = 4`）**：`lapCostW 4 14 = 18`，第 `18` 步状态码 `84`。 -/
theorem w4_general_agrees :
    (realTM18b.run (lapCostW 4 (2 ^ 4 - 2)) (startKw 4 (2 ^ 4 - 2))).state.val
      = (realTM18b.run 18 (startKw 4 14)).state.val := by
  have hc : lapCostW 4 (2 ^ 4 - 2) = 18 := by
    rw [lapCostW_penult 4 (by norm_num)]
  rw [hc]
  norm_num

/-- **一般定理给出同一个 `84`（`w = 5`）**：`lapCostW 5 30 = 20`。 -/
theorem w5_general_agrees :
    (realTM18b.run (lapCostW 5 (2 ^ 5 - 2)) (startKw 5 (2 ^ 5 - 2))).state.val
      = (realTM18b.run 20 (startKw 5 30)).state.val := by
  have hc : lapCostW 5 (2 ^ 5 - 2) = 20 := by
    rw [lapCostW_penult 5 (by norm_num)]
  rw [hc]
  norm_num

/-! ## §8 具体数字（带 `≠`，验收 5 的定理部分） -/

/-- 主表各状态码两两不同、且都不是 `127`。 -/
theorem main_states_ne :
    (110 : ℕ) ≠ 116 ∧ (110 : ℕ) ≠ 127 ∧ (114 : ℕ) ≠ 127
      ∧ (44 : ℕ) ≠ 127 ∧ (32 : ℕ) ≠ 127 ∧ (84 : ℕ) ≠ 127 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- 端点圈成本：`w + 8 + 3 ≤ 10 + 2w`（剩余步数 `w + 2 ≥ 3`，够走完 3 步）。 -/
theorem enough_steps (w : ℕ) (hw : 0 < w) : w + 8 + 3 ≤ 10 + 2 * w := by omega

/-! ## §9 `#eval`（验收 4 / 5：全 `true`） -/

/-- 某起点跑 `t` 步的状态码（`#eval` 用）。 -/
def stAt (w k t : ℕ) : ℕ := (realTM18b.run t (startKw w k)).state.val

-- 验收 5：`w = 4,5,6` 端点圈跑满 `lapCostW` 后的状态码、与 `127` 的差、是否 `≠ 127`
#eval (List.range 3).map (fun i =>
  let w := 4 + i
  let s := stAt w (2 ^ w - 2) (lapCostW w (2 ^ w - 2))
  (w, s, 127 - s, (s == 127) == false))

-- 验收 4：`w = 4` 的逐步轨迹（应当是 116,110,114,44,32,84）
#eval ([(12, 116), (13, 110), (14, 114), (15, 44), (16, 32), (17, 84)].map
  (fun p => stAt 4 14 p.1 == p.2))

-- 验收 4：`w = 5` 同上
#eval ([(13, 116), (14, 110), (15, 114), (16, 44), (17, 32), (18, 84)].map
  (fun p => stAt 5 30 p.1 == p.2))

-- 验收 5：三个 `w` 的端点圈成本都等于 `10 + 2w`
#eval (List.range 3).map (fun i => let w := 4 + i; (w, lapCostW w (2 ^ w - 2), 10 + 2 * w))

/-! ## §10 公理表 -/

#print axioms main_table_116_110
#print axioms trace_states
#print axioms run5_from116
#print axioms trace_general_w
#print axioms lapCostW_penult
#print axioms penultimate_general
#print axioms w4_trace_decide
#print axioms w5_trace_decide
#print axioms main_states_ne

end MainTableTrace
end PvsNP
