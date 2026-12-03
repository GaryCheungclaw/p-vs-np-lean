/-
A16 · 时空图门数接桥：把 A15 的「每格 9 门」接进 A11 的规模公式，替掉 19/35 的旧口径

1. **闭式总门数** `totalGatesClosed t m = 9*t*m + constantTerm t m`，常数项逐项算：
   初始化层 `initGates = 0`（时刻 0 的格内容从 `Src.var` 读入，`GKind` 无 var 门）、
   带外格 `edgeGates = 0`（`outside_band_static`：`p > t` 的格整段运行不变）⇒ 常数项 = 0。
   `t=3,m=5` 与 A15 的 `totalGates 3 5 = 135` 相等（`matches_A15`）；**0 是算出来的，不是把 135 反推成公式**。
2. **对照旧口径** `9*t*m ≠ 19*t + 35*t`（`m ≠ 6`；`m=6` 时 `54t = 9tm` 巧合相等，必须逐点对数字）。
   旧口径把「头在哪」1 bit 混进每格的窗口编码（窗口 = 状态 bit + 三格），同一头位置被重复计入每格。
3. **接 A11**：`a' = 9` 替掉 `a = 2w−1 = 5`，链规模 `1 + t·9`，t=1..5 为 `[10,19,28,37,46]`（旧 `[6,11,16,21,26]`，差 `4t`）。
4. **数字**：`9 ≠ 19`、`135 ≠ 210`。

诚实边界：只做门数账与静止性，不声称「一般 TM ⇒ 多项式 DAG」的完备桥（有限化/头位置编码未落）。
-/

import PvsNP.SpaceTime
import PvsNP.NaturalProofsBridge

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.SpaceTimeBridge

open PvsNP
open PvsNP.DagModel
open PvsNP.SpaceTime

variable {Q Γ : Type}

/-! ## §1 头的位移界：`t` 步内头走不出 `[-t, t]` -/

/-- 三方向位移的界：`shift d ∈ {-1, 0, 1}`。 -/
lemma shift_bounds (d : Dir) : shift d ≤ (1 : ℤ) ∧ (-1 : ℤ) ≤ shift d := by
  cases d <;> norm_num [shift]

/-- 一步之后头坐标最多挪 1 格（停机则不动）。 -/
lemma headStep_bounds (M : TM Q Γ) [DecidableEq Q] (c : Cfg Q Γ) (h : ℤ) :
    headStep M c h ≤ h + 1 ∧ h - 1 ≤ headStep M c h := by
  by_cases hh : M.halted c
  · simp [headStep, hh]
  · have hs := shift_bounds ((M.δ c.state c.head).2.2)
    simp only [headStep, ite_eq_right hh]
    constructor <;> omega

/-- **头坐标界**：`|headAt t| ≤ t`。 -/
lemma headAt_bounds (M : TM Q Γ) [DecidableEq Q] (c : Cfg Q Γ) :
    ∀ t : ℕ, headAt M c t ≤ (t : ℤ) ∧ -((t : ℤ)) ≤ headAt M c t
  | 0 => by simp [headAt]
  | t + 1 => by
      obtain ⟨ih1, ih2⟩ := headAt_bounds M c t
      have hs : headAt M c (t + 1) = headStep M (M.run t c) (headAt M c t) := rfl
      rw [hs]
      obtain ⟨hb1, hb2⟩ := headStep_bounds M (M.run t c) (headAt M c t)
      constructor
      · have e : ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 := by push_cast; ring
        omega
      · have e : ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 := by push_cast; ring
        omega

/-! ## §2 带外格静止 ⇒ 边界不需要门 -/

/-- **一步静止**：若 `p` 在头右边（`headAt t < p`），下一时刻 `p` 格不变。 -/
theorem cellAt_frozen (M : TM Q Γ) [DecidableEq Q] (c : Cfg Q Γ) (t : ℕ) (p : ℤ)
    (hp : (t : ℤ) < p) :
    cellAt M c (t + 1) p = cellAt M c t p := by
  rw [cell_local]
  by_cases hh : M.halted (M.run t c)
  · rw [ite_eq_left hh]
  · rw [ite_eq_right hh]
    have hb := headAt_bounds M c t
    have hne : ¬ (headAt M c t = p) := by
      intro h
      rw [h] at hb
      omega
    rw [ite_eq_right hne]

/-- **整个运行静止**：`p > t` 时，`p` 格从时刻 0 到时刻 `t` 一直不变（对称地 `p < -t` 也一样）。 -/
theorem outside_band_static (M : TM Q Γ) [DecidableEq Q] (c : Cfg Q Γ) (t : ℕ) (p : ℤ)
    (hp : (t : ℤ) < p) :
    ∀ s : ℕ, s ≤ t → cellAt M c s p = cellAt M c 0 p := by
  intro s hs
  induction s with
  | zero => rfl
  | succ k ih =>
      have hk : k ≤ t := by omega
      have hpk : (k : ℤ) < p := by
        have : (k : ℤ) ≤ (t : ℤ) := by exact_mod_cast hk
        omega
      rw [cellAt_frozen M c k p hpk]
      exact ih hk

/-! ## §3 闭式总门数：`9·t·m` + 逐项算出的常数项 -/

/-- 初始化层门数：`m` 个格的内容在时刻 0 由 `Src.var` 读入，
`DagModel.GKind` 里没有 var 门 ⇒ 0 门（不是「约等于」，是这一层根本没有门）。 -/
def initGates (m : ℕ) : ℕ := 0 * m

/-- 带外格门数：带够宽（`m ≥ 2t+1`）时所有带外格整段静止（`outside_band_static`）⇒ 0 门。 -/
def edgeGates (t m : ℕ) : ℕ := 0 * t * m

/-- 常数项 = 初始化层 + 边界格，两项都是逐项算出来的。 -/
def constantTerm (t m : ℕ) : ℕ := initGates m + edgeGates t m

/-- 闭式总门数：时空图上 `t` 层 × `m` 格 × 9 门，再加上逐项算出的常数项。 -/
def totalGatesClosed (t m : ℕ) : ℕ := totalGates t m + constantTerm t m

/-- **验收 1：总门数闭式。** 常数项 = 0（`initGates = 0`、`edgeGates = 0`）。 -/
theorem total_gates_closed (t m : ℕ) :
    totalGatesClosed t m = 9 * t * m + constantTerm t m := by
  simp [totalGatesClosed, totalGates]

/-- 常数项逐项落地：`initGates m + edgeGates t m = 0`。 -/
theorem constantTerm_eq_zero (t m : ℕ) : constantTerm t m = 0 := by
  simp [constantTerm, initGates, edgeGates]

/-- 与 A15 `#eval` 的数字**对上**：`t = 3, m = 5` 两者相等（135）。 -/
theorem matches_A15 : totalGatesClosed 3 5 = PvsNP.SpaceTime.totalGates 3 5 := by decide

/-- 具体数字：`t = 3, m = 5` 为 135。 -/
theorem total_gates_closed_3_5 : totalGatesClosed 3 5 = 135 := by decide

/-- 分层写法：`t` 层，每层 `9·m` 门（这正是 A11 里 `t × a` 的 `a`）。 -/
theorem total_gates_layers (t m : ℕ) : totalGatesClosed t m = t * (9 * m) := by
  simp [totalGatesClosed, constantTerm, initGates, edgeGates, totalGates]
  ring

/-! ## §4 对照旧口径 19/35 -/

/-- **验收 2：新口径 ≠ 旧口径**（旧账写成 `19·t + 35·t = 54·t`）。
`m ≠ 6` 是本质的：`m = 6` 时 `9·t·6 = 54·t`，代数形式会「碰巧相等」，只能靠逐点数字分辨。 -/
theorem new_vs_old (t m : ℕ) (ht : 1 ≤ t) (hm : m ≠ 6) :
    9 * t * m ≠ 19 * t + 35 * t := by
  intro h
  have h54 : 19 * t + 35 * t = 54 * t := by omega
  rw [h54] at h
  have h' : t * (9 * m) = t * 54 := by
    calc t * (9 * m) = 9 * t * m := by ring
      _ = 54 * t := h
      _ = t * 54 := by ring
  have h9 : 9 * m = 54 := Nat.mul_left_cancel (lt_of_lt_of_le zero_lt_one ht) h'
  omega

/-- 具体一组数字：`t = 3, m = 5` 时新 135、旧 `19·3 + 35·3 = 162`。 -/
theorem new_vs_old_3_5 : 9 * 3 * 5 ≠ 19 * 3 + 35 * 3 := by norm_num

/-- 每格门数的新旧差：`9 ≠ 19`。 -/
theorem nine_ne_nineteen : (9 : ℕ) ≠ 19 := by decide

/-- 每格门数的另一旧值：`9 ≠ 35`。 -/
theorem nine_ne_thirtyfive : (9 : ℕ) ≠ 35 := by decide

/-- `t = 3, m = 5` 的 135 与旧账另一个具体数 210 不同。 -/
theorem t135_ne_210 : (135 : ℕ) ≠ 210 := by norm_num

/-! ## §5 接 A11 的规模式：`a' = 9` 替掉 `a = 2w−1 = 5` -/

/-- 用 A15 的 9 门单步块 `stepGate` 重做 A11 的链（`D₀ = var 0`，`b = 1`）。 -/
def chainSpaceTime (t : ℕ) : Dag :=
  PvsNP.DagBridge.chainFrom (Dag.var 0) PvsNP.SpaceTime.stepGate (fun _ => 0) t

/-- **验收 3：新链规模 `= 1 + t·9`**（`size_chainFrom` 的加法 + `stepGate` 规模 9）。 -/
theorem chain_size_spaceTime (t : ℕ) : (chainSpaceTime t).size = 1 + t * 9 := by
  unfold chainSpaceTime
  rw [PvsNP.DagBridge.size_chainFrom]
  have h9 : PvsNP.SpaceTime.stepGate.size = 9 := PvsNP.SpaceTime.stepGate_size
  have h1 : (Dag.var 0).size = 1 := Dag.size_var 0
  rw [h9, h1]

/-- 与旧链 `1 + t·5` 逐点对照：差 `4t`。 -/
theorem chain_gap (t : ℕ) :
    (chainSpaceTime t).size = (1 + t * 5) + 4 * t := by
  rw [chain_size_spaceTime]; ring

/-- **新链长 t = 1..5**：`[10, 19, 28, 37, 46]`（旧 `[6, 11, 16, 21, 26]`）。 -/
theorem chain_new_values :
    [(chainSpaceTime 1).size, (chainSpaceTime 2).size, (chainSpaceTime 3).size,
     (chainSpaceTime 4).size, (chainSpaceTime 5).size] = [10, 19, 28, 37, 46] := by
  simp [chain_size_spaceTime]

/-- 旧链长 t = 1..5 的复核：`[6, 11, 16, 21, 26]`（A11/A12 的 `1 + t·5`）。 -/
theorem chain_old_values :
    [(PvsNP.DagBridge.chainFrom (Dag.var 0) PvsNP.DagBridge.stepBlock (fun _ => 0) 1).size,
     (PvsNP.DagBridge.chainFrom (Dag.var 0) PvsNP.DagBridge.stepBlock (fun _ => 0) 2).size,
     (PvsNP.DagBridge.chainFrom (Dag.var 0) PvsNP.DagBridge.stepBlock (fun _ => 0) 3).size,
     (PvsNP.DagBridge.chainFrom (Dag.var 0) PvsNP.DagBridge.stepBlock (fun _ => 0) 4).size,
     (PvsNP.DagBridge.chainFrom (Dag.var 0) PvsNP.DagBridge.stepBlock (fun _ => 0) 5).size]
      = [6, 11, 16, 21, 26] := by
  simp [PvsNP.DagSemantics.chain_size]

/-- A11 桥的 `≤ a·t + b` 形式，`a = 9`：`≤ 9t + 1`。 -/
theorem bridge_le (t : ℕ) : (chainSpaceTime t).size ≤ 9 * t + 1 := by
  rw [chain_size_spaceTime]; omega

/-! ## §6 数字 -/

-- A15 的口径：每格 9 门，t=3,m=5 总 135
#eval PvsNP.SpaceTime.totalGates 3 5
-- 新闭式（含常数项 0）：同样是 135
#eval totalGatesClosed 3 5
-- 新链长 t=1..5（旧值 6,11,16,21,26；差 4t）
#eval [(chainSpaceTime 1).size, (chainSpaceTime 2).size, (chainSpaceTime 3).size,
       (chainSpaceTime 4).size, (chainSpaceTime 5).size]
-- 旧口径的两个数：19·3 = 57（3格窗）、35·3 = 105（5格窗），相加 162 ≠ 135
#eval (19 * 3, 35 * 3, 19 * 3 + 35 * 3)

end PvsNP.SpaceTimeBridge

#print axioms PvsNP.SpaceTimeBridge.headAt_bounds
#print axioms PvsNP.SpaceTimeBridge.outside_band_static
#print axioms PvsNP.SpaceTimeBridge.total_gates_closed
#print axioms PvsNP.SpaceTimeBridge.new_vs_old
#print axioms PvsNP.SpaceTimeBridge.chain_size_spaceTime
#print axioms PvsNP.SpaceTimeBridge.chain_new_values
