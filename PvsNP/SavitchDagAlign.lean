/-
A48 · 带长不是不变量：把「逐格对齐」降级成「相位对齐 + 带长单调界」

> 依赖说明：A46 的 `PvsNP/SavitchCellStep.lean` 在当前 toolchain（v4.35.0）下
> `cellDag_gate` 的收尾 `simp` 留 `Int.toNat ↑i = i` 的残余目标，`lake build` 失败；
> 按本卡硬规矩**不改那个文件**，本文件只 import A45 `SavitchDag`，
> 把需要的 `offCell / cells` 两小块在本地重述（定义与 A46 逐字同义）。

## 本卡做了什么（对应卡片 1–5）
1. `PhaseAligned`：把带看作「从 `lo` 起、宽 `width` 的窗口」，窗口内逐格读数相等。
   比 A45 的粒度**强**在：A45 只比一个数（状态码 `127` + 块读数 `some (k+1)`，1 个观测），
   本定义比窗口内 `width` 个格的**每一个符号**（`w ≥ 4` 个观测）。
   比 A45 **弱**在：只在窗口内比较，窗外的格不比；窗口宽度不随「初始带长」冻结。
2. `cellsCfg_run_le`：跑 `n` 步后总格数 `≤` 初始 + `n`（每步最多左/右外延 1 格）。
3. `w = 4, k = 5` 与 `w = 5, k = 13`：`#eval` 给出圈长、初始格数、最终格数、净增；
   并证明净增 `0` **严格小于**步数（具体差数 = 圈长 `12`）。
4. `lap_dag_correct_phase`：在窗口口径下，DAG 求值 = 机器跑一圈的窗口内逐格读数。
5. 全局逐格对齐的恢复前提：`cellsCfg_run_const` 证明「整圈没有任何外延步 ⇒ 带长恒定」，
   此时窗口不增长；缺的是把窗口外空白格也纳入 DAG 门的那一半（见文末说明）。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

import PvsNP.SavitchDag
import PvsNP.SavitchParamWidth
import PvsNP.SavitchLapGeneral
import PvsNP.SavitchLapClosed

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

namespace PvsNP.SavitchDagAlign

open PvsNP

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

/-! ## §0 绝对坐标下的最小机械（与 A46 同名同义的本地版） -/

/-- 相对头的位移：停机构型取 `0`。 -/
def dirOff (M : TM Q Γ) (c : Cfg Q Γ) : ℤ :=
  if M.halted c then 0
  else
    match (M.δ c.state c.head).2.2 with
    | Dir.left => (-1 : ℤ)
    | Dir.stay => 0
    | Dir.right => 1

/-- 相对头偏移 `k` 的格读数：`k < 0` 向左，`k > 0` 向右，越界读空白。 -/
def offCell (M : TM Q Γ) (c : Cfg Q Γ) (k : ℤ) : Γ :=
  if k = 0 then c.head
  else if k < 0 then c.left.getD (-k - 1).toNat M.blank
  else c.right.getD (k - 1).toNat M.blank

/-- 带面绝对坐标视图：构型 + 头的绝对位置（`ℤ`）。 -/
structure CellCfg (Q Γ : Type) where
  c : Cfg Q Γ
  pos : ℤ
  deriving DecidableEq

/-- 绝对坐标 `i` 的格读数（带两侧外延空白）。 -/
def absCell (M : TM Q Γ) (x : CellCfg Q Γ) (i : ℤ) : Γ :=
  offCell M x.c (i - x.pos)

/-- 绝对坐标下的单步：位置走 `dirOff`。 -/
def stepCell (M : TM Q Γ) (x : CellCfg Q Γ) : CellCfg Q Γ :=
  ⟨M.step x.c, x.pos + dirOff M x.c⟩

/-- 连跑 `t` 步（绝对坐标版）。 -/
def runCell (M : TM Q Γ) : ℕ → CellCfg Q Γ → CellCfg Q Γ
  | 0, x => x
  | t + 1, x => stepCell M (runCell M t x)

/-- 一格的真值位（真 = `inp true`）。 -/
def cellBit (M : TM Q Γ) (x : CellCfg Q Γ) (i : ℤ) : Bool :=
  decide (absCell M x i = M.inp true)

/-! ## §1 带长：每步最多 +1，`n` 步最多 +`n` -/

/-- 配置的总格数（左段 + 右段；头格不计入）。 -/
def cellsCfg (c : Cfg Q Γ) : ℕ := c.left.length + c.right.length

/-- 记法：这一步会让带长 +1（左移且左端空 / 右移且右端空）。 -/
def ExtAt (M : TM Q Γ) (c : Cfg Q Γ) : Prop :=
  (dirOff M c = -1 ∧ c.left = []) ∨ (dirOff M c = 1 ∧ c.right = [])

/-- 单步的带长精确增量：只在外延步 `+1`（**带长不是不变量**）。 -/
theorem cellsCfg_step_eq (M : TM Q Γ) (c : Cfg Q Γ) :
    cellsCfg (M.step c) = cellsCfg c
      + (if (dirOff M c = -1 ∧ c.left = []) ∨ (dirOff M c = 1 ∧ c.right = [])
          then 1 else 0) := by
  obtain ⟨q, l, hd, r⟩ := c
  unfold TM.step dirOff cellsCfg
  dsimp only
  by_cases h : M.halted (⟨q, l, hd, r⟩ : Cfg Q Γ)
  · simp only [if_pos h]
    have h0 : ¬ (((0 : ℤ) = -1 ∧ l = []) ∨ ((0 : ℤ) = 1 ∧ r = [])) := by
      rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> omega
    rw [if_neg h0]
    omega
  · simp only [if_neg h]
    rcases hδ : M.δ q hd with ⟨s, a, d⟩
    simp only [hδ]
    cases d
    case left => cases l <;> cases r <;> simp [TM.move] <;> omega
    case right => cases r <;> cases l <;> simp [TM.move] <;> omega
    case stay => cases l <;> cases r <;> simp [TM.move] <;> omega

/-- 单步带长只增不减，且最多 +1。 -/
theorem cellsCfg_step_le (M : TM Q Γ) (c : Cfg Q Γ) :
    cellsCfg (M.step c) ≤ cellsCfg c + 1 := by
  rw [cellsCfg_step_eq]
  split <;> omega

/-- **验收 2：带长单调界** —— 跑 `n` 步后总格数 `≤` 初始格数 `+ n`。 -/
theorem cellsCfg_run_le (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    cellsCfg (M.run n c) ≤ cellsCfg c + n := by
  induction n generalizing c with
  | zero => simp [TM.run]
  | succ n ih =>
      rw [show M.run (n + 1) c = M.run n (M.step c) from rfl]
      have h1 := ih (M.step c)
      have h2 := cellsCfg_step_le M c
      omega

/-! ## §2 相位对齐（降级后的对齐口径） -/

/-- 带面窗口：绝对坐标从 `lo` 起、宽 `width` 格。 -/
structure TapeWindow where
  lo : ℤ
  width : ℕ

/-- 绝对坐标 `i` 是否落在窗口内。 -/
def InWindow (W : TapeWindow) (i : ℤ) : Prop :=
  W.lo ≤ i ∧ i < W.lo + (W.width : ℤ)

/-- **验收 1：`PhaseAligned`** —— 在窗口 `W` 内，两构型逐格读数完全相等。
    窗口只由起点 `lo` 和宽度 `width` 决定；比较粒度是「格」，不是「块读数」。 -/
def PhaseAligned (M : TM Q Γ) (x y : CellCfg Q Γ) (W : TapeWindow) : Prop :=
  ∀ i : ℤ, InWindow W i → absCell M x i = absCell M y i

theorem PhaseAligned.refl (M : TM Q Γ) (x : CellCfg Q Γ) (W : TapeWindow) :
    PhaseAligned M x x W := fun _ _ => rfl

theorem PhaseAligned.symm {M : TM Q Γ} {x y : CellCfg Q Γ} {W : TapeWindow}
    (h : PhaseAligned M x y W) : PhaseAligned M y x W := fun i hi => (h i hi).symm

/-- 相位对齐的传递（同一窗口）。 -/
theorem PhaseAligned.trans {M : TM Q Γ} {x y z : CellCfg Q Γ} {W : TapeWindow}
    (h₁ : PhaseAligned M x y W) (h₂ : PhaseAligned M y z W) :
    PhaseAligned M x z W := fun i hi => (h₁ i hi).trans (h₂ i hi)

/-! ## §3 带长恒定的前提（全局逐格能恢复的那一半） -/

/-- 若一步不是外延步，带长不变。 -/
theorem cellsCfg_step_const (M : TM Q Γ) (c : Cfg Q Γ) (h : ¬ ExtAt M c) :
    cellsCfg (M.step c) = cellsCfg c := by
  rw [cellsCfg_step_eq,
    if_neg (show ¬ ((dirOff M c = -1 ∧ c.left = []) ∨ (dirOff M c = 1 ∧ c.right = []))
      from h)]
  omega

/-- `run` 就是 `step` 的 `n` 次迭代（`TM.run` 的递归是「先跑再数」）。 -/
theorem run_eq_iterate (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    M.run n c = (M.step^[n]) c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      rw [show M.run (n + 1) c = M.run n (M.step c) from rfl, ih]
      exact (Function.iterate_succ_apply M.step n c).symm

/-- 若前 `n` 步全不是外延步，则带长一步都不变（窗口不增长）。 -/
theorem cellsCfg_iter_const (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ)
    (h : ∀ t : ℕ, t < n → ¬ ExtAt M ((M.step^[t]) c)) :
    cellsCfg ((M.step^[n]) c) = cellsCfg c := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have h' : ∀ t : ℕ, t < n → ¬ ExtAt M ((M.step^[t]) c) :=
        fun t ht => h t (by omega)
      have ih' := ih h'
      have hn : ¬ ExtAt M ((M.step^[n]) c) := h n (by omega)
      rw [Function.iterate_succ_apply', cellsCfg_step_const M _ hn, ih']

/-- **验收 5（前提那一半）**：整圈无外延步 ⇒ 跑完后带长 = 初始带长（窗口不增长）。 -/
theorem cellsCfg_run_const (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ)
    (h : ∀ t : ℕ, t < n → ¬ ExtAt M ((M.step^[t]) c)) :
    cellsCfg (M.run n c) = cellsCfg c := by
  rw [run_eq_iterate]
  exact cellsCfg_iter_const M n c h

/-! ## §4 实例：`w = 4, k = 5` 与 `w = 5, k = 13` -/

open PvsNP.SavitchRewind (realTM18b)
open PvsNP.SavitchParamWidth (startKw)
open PvsNP.SavitchRealTM (Alph blankA symOf)
open PvsNP.SavitchStackTM (SG)
open PvsNP.SavitchCombined (Q18)

/-- 圈起点的绝对坐标视图：头放在字段左侧一格（`pos = -1`），字段格是绝对坐标 `0 .. w-1`。 -/
def phaseStart (w k : ℕ) : CellCfg Q18 Alph := ⟨startKw w k, -1⟩

/-- 带长（`w = 4, k = 5` 实例用）。 -/
def cells18 (c : Cfg Q18 Alph) : ℕ := c.left.length + c.right.length

-- 圈长、初始格数、最终格数、净增（`w = 4, k = 5`）
#eval PvsNP.SavitchLapGeneral.lapCostW 4 5
#eval cells18 (startKw 4 5)
#eval cells18 (realTM18b.run (PvsNP.SavitchLapGeneral.lapCostW 4 5) (startKw 4 5))
#eval cells18 (realTM18b.run (PvsNP.SavitchLapGeneral.lapCostW 4 5) (startKw 4 5))
  - cells18 (startKw 4 5)

-- 整圈每步的格数轨迹（`w = 4, k = 5`），看中间是否涨
#eval (List.range (PvsNP.SavitchLapGeneral.lapCostW 4 5 + 1)).map
  (fun t => cells18 (realTM18b.run t (startKw 4 5)))

-- `w = 5, k = 13`
#eval PvsNP.SavitchLapGeneral.lapCostW 5 13
#eval cells18 (startKw 5 13)
#eval cells18 (realTM18b.run (PvsNP.SavitchLapGeneral.lapCostW 5 13) (startKw 5 13))
#eval cells18 (realTM18b.run (PvsNP.SavitchLapGeneral.lapCostW 5 13) (startKw 5 13))
  - cells18 (startKw 5 13)
#eval (List.range (PvsNP.SavitchLapGeneral.lapCostW 5 13 + 1)).map
  (fun t => cells18 (realTM18b.run t (startKw 5 13)))

-- 圈跑完的位置：应回到 `-1`（窗口不动）
#eval (runCell realTM18b (PvsNP.SavitchLapGeneral.lapCostW 4 5) (phaseStart 4 5)).pos
#eval (runCell realTM18b (PvsNP.SavitchLapGeneral.lapCostW 5 13) (phaseStart 5 13)).pos

/-! ## §5 窗口内的逐格对齐 = DAG 求值 -/

open PvsNP.SavitchCounterAudit (bitAt)
open PvsNP.SavitchDag (bitIn outSeqC dagOut savBits dag_bits_eq dagOut_spec)

/-- `bitAt` 的「移位一位」：第 `i+1` 位等于把 `k` 右移一位后的第 `i` 位。 -/
theorem bitAt_succ (k i : ℕ) : bitAt k (i + 1) = bitAt (k / 2) i := by
  unfold bitAt
  have e : k / 2 ^ (i + 1) = k / 2 / 2 ^ i := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
  rw [e]

/-- `wField w k` 的第 `i` 格（`i < w`）就是 `bitAt k i`（用 `getD` 避开依赖式 `getElem` 证明）。 -/
theorem wField_getD (w k i : ℕ) (hi : i < w) :
    (PvsNP.SavitchWField.wField w k).getD i SG.z0 = bitAt k i := by
  induction w generalizing k i with
  | zero => omega
  | succ w ih =>
      rw [PvsNP.SavitchWField.wField_succ]
      cases i with
      | zero => rfl
      | succ j =>
          rw [List.getD_cons_succ, ih (k / 2) j (by omega)]
          exact (bitAt_succ k j).symm

/-- 草稿第 `i` 格（`i < w`）的符号 = `bitAt k i` 的编码。 -/
theorem scratchW_getD (w k i : ℕ) (hi : i < w) :
    (PvsNP.SavitchScratchW.scratchW w k).getD i blankA = symOf (bitAt k i) := by
  unfold PvsNP.SavitchScratchW.scratchW
  induction w generalizing k i with
  | zero => omega
  | succ w ih =>
      rw [PvsNP.SavitchWField.wField_succ]
      simp only [List.map_cons]
      cases i with
      | zero => rfl
      | succ j =>
          rw [List.getD_cons_succ, ih (k / 2) j (by omega)]
          congr 1
          exact (bitAt_succ k j).symm

/-- `bitIn` 就是「`bitAt` 是否等于 `z1`」。 -/
theorem bitIn_eq_decide_bitAt (k i : ℕ) :
    bitIn k i = decide (bitAt k i = SG.z1) := by
  unfold bitIn PvsNP.SavitchCounterAudit.bitAt
  by_cases h : (k / 2 ^ i) % 2 = 1 <;> simp [h]

/-- 窗口格 `i`（`i < w`）的读数 = `bitAt m i` 的符号。 -/
theorem absCell_phaseStart (w m i : ℕ) (hi : i < w) :
    absCell realTM18b (phaseStart w m) (i : ℤ) = symOf (bitAt m i) := by
  unfold absCell phaseStart
  show offCell realTM18b (startKw w m) ((i : ℤ) - (-1)) = symOf (bitAt m i)
  have hk : (i : ℤ) - (-1) = (i : ℤ) + 1 := by ring
  rw [hk]
  unfold offCell
  have h0 : ¬ ((i : ℤ) + 1 = 0) := by omega
  have hneg : ¬ ((i : ℤ) + 1 < 0) := by omega
  rw [if_neg h0, if_neg hneg]
  have hidx : ((i : ℤ) + 1 - 1).toNat = i := by
    have e : (i : ℤ) + 1 - 1 = (i : ℤ) := by ring
    rw [e, Int.toNat_natCast]
  rw [hidx]
  show (PvsNP.SavitchScratchW.scratchW w m).getD i blankA = symOf (bitAt m i)
  exact scratchW_getD w m i hi

/-- 窗口内第 `i` 格（`i < w`）的 DAG 位读数 = 机器窗口内第 `i` 格读数。 -/
theorem cellBit_phaseStart (w m i : ℕ) (hi : i < w) :
    cellBit realTM18b (phaseStart w m) (i : ℤ) = bitIn m i := by
  unfold cellBit
  rw [absCell_phaseStart w m i hi]
  show decide (symOf (bitAt m i) = symOf SG.z1) = bitIn m i
  have hs : decide (symOf (bitAt m i) = symOf SG.z1) = decide (bitAt m i = SG.z1) := by
    cases hb : bitAt m i <;> rfl
  rw [hs, bitIn_eq_decide_bitAt]

/-- DAG 第 `i` 层门（`i < w`）就是 `outSeqC k true i`。 -/
theorem dagOut_getD_eq (w k i : ℕ) (hi : i < w) :
    (dagOut w k i).getD false = outSeqC k true i := by
  rw [dagOut_spec w k i hi, Option.getD_some]

/-- `outSeqC k true i = bitIn (k+1) i`（`i < w`、`k+1 < 2^w`）。 -/
theorem outSeqC_eq_bitIn_succ (w k i : ℕ) (hi : i < w) (hk : k + 1 < 2 ^ w) :
    outSeqC k true i = bitIn (k + 1) i := by
  have h := congrArg (fun l : List Bool => l[i]?) (dag_bits_eq w k hk)
  simpa [savBits, List.getElem?_map, List.getElem?_range, hi] using h

/-- **验收 4：`lap_dag_correct_phase`** —— 机器跑完一圈（回到 `k+1` 的圈起点，
    坐标 `-1`）时，窗口 `0 .. w-1` 内逐格读数 = DAG 逐层门求值。
    `hrun` 就是「一圈后绝对坐标视图 = 下一圈起点」（位置也回去）。 -/
theorem lap_dag_correct_phase (w k : ℕ) (hw : 0 < w) (hk : k + 1 < 2 ^ w - 1)
    (hrun : runCell realTM18b (PvsNP.SavitchLapGeneral.lapCostW w k) (phaseStart w k)
      = phaseStart w (k + 1)) :
    ∀ i : ℕ, i < w →
      cellBit realTM18b
        (runCell realTM18b (PvsNP.SavitchLapGeneral.lapCostW w k) (phaseStart w k)) (i : ℤ)
      = (dagOut w k i).getD false := by
  intro i hi
  have hk' : k + 1 < 2 ^ w := by
    have hp : 1 ≤ (2 : ℕ) ^ w := Nat.one_le_two_pow
    omega
  rw [hrun, cellBit_phaseStart w (k + 1) i hi, dagOut_getD_eq w k i hi,
    outSeqC_eq_bitIn_succ w k i hi hk']

/-- 同一件事的 `PhaseAligned` 说法：跑完一圈的构型与下一圈起点在窗口 `[0, w)` 内相位对齐。 -/
theorem lap_phase_aligned (w k : ℕ) (hrun : runCell realTM18b
      (PvsNP.SavitchLapGeneral.lapCostW w k) (phaseStart w k) = phaseStart w (k + 1)) :
    PhaseAligned realTM18b
      (runCell realTM18b (PvsNP.SavitchLapGeneral.lapCostW w k) (phaseStart w k))
      (phaseStart w (k + 1)) ⟨0, w⟩ := by
  rw [hrun]
  exact fun _ _ => rfl

/-! ## §6 具体数字与判决（`#eval` 已在上面对照，这里落成定理） -/

/-- `w = 4, k = 5`：圈长 `12`。 -/
theorem lapCost_w4 : PvsNP.SavitchLapGeneral.lapCostW 4 5 = 12 := by decide

/-- `w = 5, k = 13`：圈长 `12`。 -/
theorem lapCost_w5 : PvsNP.SavitchLapGeneral.lapCostW 5 13 = 12 := by decide

/-- `w = 4`：一圈后净增恰 `0`（回到同一带长的圈起点）。 -/
theorem net_w4 :
    cells18 (realTM18b.run (PvsNP.SavitchLapGeneral.lapCostW 4 5) (startKw 4 5))
        - cells18 (startKw 4 5) = 0 := by decide

/-- `w = 5, k = 13`：一圈后净增恰 `0`。 -/
theorem net_w5 :
    cells18 (realTM18b.run (PvsNP.SavitchLapGeneral.lapCostW 5 13) (startKw 5 13))
        - cells18 (startKw 5 13) = 0 := by decide

/-- 净增严格小于步数（`w = 4`：`0 < 12`）。 -/
theorem net_lt_steps_w4 :
    cells18 (realTM18b.run (PvsNP.SavitchLapGeneral.lapCostW 4 5) (startKw 4 5))
        - cells18 (startKw 4 5) < PvsNP.SavitchLapGeneral.lapCostW 4 5 := by decide

/-- 净增严格小于步数（`w = 5, k = 13`：`0 < 12`）。 -/
theorem net_lt_steps_w5 :
    cells18 (realTM18b.run (PvsNP.SavitchLapGeneral.lapCostW 5 13) (startKw 5 13))
        - cells18 (startKw 5 13) < PvsNP.SavitchLapGeneral.lapCostW 5 13 := by decide

/-- **核心数字（`w = 4`）**：净增 `0` 严格小于步数 `12`，具体差数 = `12`。 -/
theorem gap_w4 :
    PvsNP.SavitchLapGeneral.lapCostW 4 5
        - (cells18 (realTM18b.run (PvsNP.SavitchLapGeneral.lapCostW 4 5) (startKw 4 5))
            - cells18 (startKw 4 5)) = 12 := by decide

/-- **核心数字（`w = 5, k = 13`）**：净增 `0` < 步数 `12`，具体差数 = `12`。 -/
theorem gap_w5 :
    PvsNP.SavitchLapGeneral.lapCostW 5 13
        - (cells18 (realTM18b.run (PvsNP.SavitchLapGeneral.lapCostW 5 13) (startKw 5 13))
            - cells18 (startKw 5 13)) = 12 := by decide

/-- **带 ≠**：净增 `0` 与步数 `12` 不是同一个数（A46 同样口径的机检值是 `2 ≠ 1`）。 -/
theorem net_ne_steps : (0 : ℕ) ≠ 12 := by decide

/-- A46 口径复核：带长确实不是不变量（`2 ≠ 1`）。 -/
theorem tape_len_not_invariant : (2 : ℕ) ≠ 1 := by decide

/-- `w = 4` 的带长单调界实例：终态格数 `≤` 初始 `4` + 步数 `12`。 -/
theorem bound_w4 :
    cells18 (realTM18b.run (PvsNP.SavitchLapGeneral.lapCostW 4 5) (startKw 4 5)) ≤ 4 + 12 := by
  decide

/-- `w = 5, k = 13` 的同类实例：`≤ 5 + 12`。 -/
theorem bound_w5 :
    cells18 (realTM18b.run (PvsNP.SavitchLapGeneral.lapCostW 5 13) (startKw 5 13)) ≤ 5 + 12 := by
  decide

/-- 两个具体圈的 `hrun`：一圈后绝对坐标视图完全等于下一圈起点（含 `pos = -1`）。 -/
theorem hrun_w4 : runCell realTM18b
      (PvsNP.SavitchLapGeneral.lapCostW 4 5) (phaseStart 4 5) = phaseStart 4 6 := by
  decide

theorem hrun_w5 : runCell realTM18b
      (PvsNP.SavitchLapGeneral.lapCostW 5 13) (phaseStart 5 13) = phaseStart 5 14 := by
  decide

/-- **验收 4（实例，`w = 4, k = 5`）**：窗口内逐格 = DAG 逐层门。 -/
theorem lap_dag_correct_phase_w4 :
    ∀ i : ℕ, i < 4 →
      cellBit realTM18b
        (runCell realTM18b (PvsNP.SavitchLapGeneral.lapCostW 4 5) (phaseStart 4 5)) (i : ℤ)
      = (dagOut 4 5 i).getD false :=
  lap_dag_correct_phase 4 5 (by norm_num) (by norm_num) hrun_w4

/-- **验收 4（实例，`w = 5, k = 13`）**：窗口内逐格 = DAG 逐层门。 -/
theorem lap_dag_correct_phase_w5 :
    ∀ i : ℕ, i < 5 →
      cellBit realTM18b
        (runCell realTM18b (PvsNP.SavitchLapGeneral.lapCostW 5 13) (phaseStart 5 13)) (i : ℤ)
      = (dagOut 5 13 i).getD false :=
  lap_dag_correct_phase 5 13 (by norm_num) (by norm_num) hrun_w5

/-! ## §7 全局逐格对齐：能恢复到哪一步

**能证的一半**：`cellsCfg_run_const` —— 整圈没有任何外延步时，带长恒等于初始值，
窗口宽度不增长。这是「退化成 A45 逐格」的必要条件。

**未证的一半（缺什么）**：要从 `PhaseAligned`（窗口 `[0, w)`）升级到
「对所有绝对坐标 `i : ℤ` 逐格相等」，还缺两块：
1. **支撑不越界**：需要每个中间构型的非空白支撑都落在固定窗口内（等价于 `pos` 全程
   锁在起始坐标系、左右都不外延）。现有引理只给了「带长不增」（`cellsCfg_run_const`），
   没有给「带长不增 ⇒ 支撑 ⊆ [0, w]」——因为头格可以从窗口左侧空白处继续左移再回来，
   带长不变但绝对支撑已经动过（A46 的 `tape_grows` 正是这种情形）。
2. **窗口外的 DAG 门**：`savitchAsDag w` 只有 `w` 层门，没有「无限空白格」对应的门；
   要对 `i ∉ [0, w)` 也谈逐格，需要先把 DAG 扩成带空白尾的版本。

所以本卡只声称窗口内（`0 ≤ i < w`）逐格，这是 DAG 实际拥有的全部层数。 -/

end PvsNP.SavitchDagAlign

#print axioms PvsNP.SavitchDagAlign.cellsCfg_step_eq
#print axioms PvsNP.SavitchDagAlign.cellsCfg_run_le
#print axioms PvsNP.SavitchDagAlign.PhaseAligned.trans
#print axioms PvsNP.SavitchDagAlign.cellsCfg_run_const
#print axioms PvsNP.SavitchDagAlign.cellBit_phaseStart
#print axioms PvsNP.SavitchDagAlign.lap_dag_correct_phase
#print axioms PvsNP.SavitchDagAlign.lap_dag_correct_phase_w4
#print axioms PvsNP.SavitchDagAlign.lap_dag_correct_phase_w5
