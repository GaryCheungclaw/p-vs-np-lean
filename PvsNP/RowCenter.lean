import PvsNP.RowIO

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# S2-N32 · 窗中心版入口（头在 `T`，不是 `0`）

`RowIO.initRow` 把头发在 **`0` 格**，而 `StepsEval.eval_steps_center` 要求头发在**窗中心 `T`**
（窗口覆盖 `[-T, T]`，头的左右各留 `T` 格）。头在 `0` 时第一步左移就撞墙，两者对不上。

本文件**不改 `RowIO`**，而是照它的形状再给一套窗中心版：

* §1 `initRowC`（`toRowB T M ⟨T⟩ (M.init x)`）+ 三段取值引理；
* §2 `initRowCircC`：逐位输入电路（`x : Fin n → Bool` 的第 `p - T` 位喂窗口第 `p` 格），
  语义 `initRowCircC_eval`（**无前提**）、规模界 `≤ 10(T+1)(m+1)`；
* §3 `initFamC : DagFamily (RowW T k m)` + 语义 + 规模界；
* §4 出口：`RowIO.acceptBit` 与头位置无关，直接引用上游桥（不重证）。

零 `sorry` / `admit` / 新 `axiom`；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP.RowCenter

open PvsNP.CircuitOneHot
open PvsNP.CfgRowMove
open PvsNP.CircuitSim
open PvsNP.DagLayer
open PvsNP.DagBridge
open PvsNP.DagModel
open PvsNP.Natural
open PvsNP.RowIO

/-! ## §0 窗中心的格子取值 -/

/-- **窗中心初始配置的窗口格子值**：头在 `T`、左边为空（`M.init` 的 `left = []`）。

* `p < T`：空白（左边没有内容）；
* `p ≥ T`：第 `p - T` 个输入位（`p = T` 读 `x[0]`）；越界空白。 -/
theorem cfgCellB_init_center {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (x : List Bool)
    (p : Fin (2 * T + 1)) :
    cfgCellB T M ⟨T, by omega⟩ (M.init x) p
      = if p.val < T then M.blank
        else if p.val - T < x.length then M.inp (x.getD (p.val - T) false) else M.blank := by
  cases x with
  | nil =>
    have hinit : M.init ([] : List Bool) = ⟨M.start, [], M.blank, []⟩ := rfl
    rw [hinit]
    unfold cfgCellB
    by_cases hp : p.val < T
    · rw [if_pos hp, if_pos hp]; simp
    · rw [if_neg hp, if_neg hp]
      by_cases hpe : p.val = T
      · rw [if_pos hpe]; simp [hpe]
      · rw [if_neg hpe, if_neg (by simp)]
        simp
  | cons b bs =>
    have hinit : M.init (b :: bs) = ⟨M.start, [], M.inp b, bs.map M.inp⟩ := rfl
    rw [hinit]
    unfold cfgCellB
    by_cases hp : p.val < T
    · rw [if_pos hp, if_pos hp]; simp
    · rw [if_neg hp, if_neg hp]
      by_cases hpe : p.val = T
      · rw [if_pos hpe, if_pos (by simp [hpe])]
        simp [hpe]
      · rw [if_neg hpe]
        have hgt : T < p.val := by omega
        have hgetD : (b :: bs).getD (p.val - T) false = bs.getD (p.val - T - 1) false := by
          rw [show p.val - T = (p.val - T - 1) + 1 by omega]
          exact cons_getD_eq b bs false (by omega)
        rw [hgetD]
        by_cases hlt : p.val - T - 1 < bs.length
        · rw [if_pos (by simp only [List.length_cons]; omega),
              map_getD_of_lt M.inp bs M.blank hlt, get_eq_getD bs false hlt]
        · rw [if_neg (by simp only [List.length_cons]; omega)]
          rw [show (bs.map M.inp).getD (p.val - T - 1) M.blank = M.blank from by
            rw [List.getD]
            rw [List.getElem?_eq_none (by simpa [List.length_map] using (by omega : bs.length ≤ p.val - T - 1))]
            rfl]

/-- 窗中心初始配置的状态投影总是 `M.start`。 -/
theorem initCfg_center_state {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) :
    (initCfg M x).state = M.start :=
  init_state M x

/-! ## §1 初始行（头在窗中心 `T`） -/

/-- **窗中心初始行**（窗口坐标，头在 `T` 格 ⇒ 窗口覆盖 `[-T, T]`）。 -/
noncomputable def initRowC {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (x : List Bool) :
    Fin (RowW T k m) → Bool :=
  toRowB T M ⟨T, by omega⟩ (initCfg M x)

/-- `initRowC` 就是 `toRowB` 在 `M.init x`、头在 `⟨T⟩` 上的取值（定义展开）。 -/
theorem initRowC_eq_toRowB {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (x : List Bool) :
    initRowC T M x = toRowB T M ⟨T, by omega⟩ (M.init x) := rfl

/-- **窗中心初始行是一热行**（上游 `toRowB_isOneHot`，无需任何前提）。 -/
theorem initRowC_isOneHot {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (x : List Bool) :
    IsOneHotRow T k m (initRowC T M x) :=
  toRowB_isOneHot T M ⟨T, by omega⟩ (initCfg M x)

/-- **窗中心初始行第 `p` 格第 `j` 位**：`p < T` 是空白；`p ≥ T` 读第 `p - T` 个输入位
（越界空白）的一热位。 -/
theorem initRowC_cellAt {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (x : List Bool)
    (p : Fin (2 * T + 1)) (j : Fin (m + 1)) :
    initRowC T M x (cellAt T k m p j)
      = ((if p.val < T then M.blank
          else if p.val - T < x.length then M.inp (x.getD (p.val - T) false)
          else M.blank).val == j.val) := by
  rw [initRowC, initCfg, toRowB_cellAt, cfgCellB_init_center]

/-- 窗中心初始行的状态段：就是 `M.start` 的一热位。 -/
theorem initRowC_stateAt {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (x : List Bool)
    (q : Fin k) :
    initRowC T M x (stateAt T k m q) = (M.start.val == q.val) := by
  rw [initRowC, initCfg, toRowB_stateAt, init_state]

/-- 窗中心初始行的头位置段：只有 `p = T` 那位为真。 -/
theorem initRowC_headAt {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (x : List Bool)
    (p : Fin (2 * T + 1)) :
    initRowC T M x (headAt T k m p) = (T == p.val) := by
  rw [initRowC, initCfg, toRowB_headAt]

/-! ## §2 输入电路（窗中心版）：每一位一个 `Circuit n` -/

/-- **窗中心初始行第 `i` 位的电路**（输入 = `x` 的 `n` 位，`x : Fin n → Bool`）。

* 格子段（`i < (2T+1)(m+1)`）：`p = i/(m+1)`、`j = i%(m+1)`；
  `p ≥ T` 且 `p - T < n` 时用 `mux` 在 `M.inp true` / `M.inp false` 的第 `j` 位上读 `x[p-T]`，
  否则输出空白位 `(M.blank.val == j)`（`p < T` 与越界都是空白）。
* 状态段：输出「状态 = `M.start`」的第 `q` 位（常数）。
* 头位置段：输出「头位置 = `T`」的第 `p` 位（常数）。 -/
noncomputable def initRowCircC {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (n : ℕ)
    (i : Fin (RowW T k m)) : Circuit n :=
  if h1 : i.val < (2 * T + 1) * (m + 1) then
    (if hp : T ≤ i.val / (m + 1) ∧ i.val / (m + 1) - T < n then
      mux (.var ⟨i.val / (m + 1) - T, hp.2⟩)
        (.const ((M.inp true).val == i.val % (m + 1)))
        (.const ((M.inp false).val == i.val % (m + 1)))
    else .const (M.blank.val == i.val % (m + 1)))
  else if h2 : i.val < (2 * T + 1) * (m + 1) + k then
    .const (M.start.val == i.val - ((2 * T + 1) * (m + 1)))
  else
    .const (T == i.val - ((2 * T + 1) * (m + 1) + k))

/-- **语义对齐（窗中心版，无前提）**：`initRowCircC` 在 `x` 上求值 = 窗中心初始行在该位的值。 -/
theorem initRowCircC_eval {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (n : ℕ)
    (x : Fin n → Bool) (i : Fin (RowW T k m)) :
    (initRowCircC T M n i).eval x = initRowC T M (List.ofFn x) i := by
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  simp only [initRowCircC]
  rw [initRowC, initCfg, toRowB]
  by_cases h1 : i.val < (2 * T + 1) * (m + 1)
  · rw [dif_pos h1, dif_pos h1, cfgCellB_init_center, hlen]
    by_cases hp : T ≤ i.val / (m + 1) ∧ i.val / (m + 1) - T < n
    · have hT : ¬ i.val / (m + 1) < T := by omega
      have hn : i.val / (m + 1) - T < n := hp.2
      rw [dif_pos hp, if_neg hT, if_pos hn, getD_ofFn_lt x hp.2,
          eval_mux, Circuit.eval]
      cases hx : x ⟨i.val / (m + 1) - T, hp.2⟩ <;> simp [Circuit.eval]
    · rw [dif_neg hp]
      by_cases hlt : i.val / (m + 1) < T
      · have hT : i.val / (m + 1) < T := hlt
        rw [if_pos hT]; rfl
      · have hT : ¬ i.val / (m + 1) < T := hlt
        have hn : ¬ i.val / (m + 1) - T < n := by omega
        rw [if_neg hT, if_neg hn]
        rfl
  · rw [dif_neg h1, dif_neg h1]
    by_cases h2 : i.val < (2 * T + 1) * (m + 1) + k
    · rw [dif_pos h2, dif_pos h2, init_state]
      rfl
    · rw [dif_neg h2, dif_neg h2]
      rfl

/-- **规模界（窗中心版）**：每一位的输入电路 `≤ 10(T+1)(m+1)`（格子段 `mux` 8 门，其余常数 1 门）。 -/
theorem initRowCircC_size_le {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (n : ℕ)
    (i : Fin (RowW T k m)) :
    (initRowCircC T M n i).size ≤ 10 * (T + 1) * (m + 1) := by
  have hbound : 8 ≤ 10 * (T + 1) * (m + 1) := by
    have h1 : 1 ≤ (T + 1) * (m + 1) := Nat.mul_pos (by omega) (by omega)
    have h2 : 8 ≤ 10 * ((T + 1) * (m + 1)) := by
      calc 8 ≤ 10 * 1 := by omega
        _ ≤ 10 * ((T + 1) * (m + 1)) := Nat.mul_le_mul_left 10 h1
    have h3 : 10 * (T + 1) * (m + 1) = 10 * ((T + 1) * (m + 1)) := by ring
    omega
  simp only [initRowCircC]
  split_ifs <;> simp only [size_mux, Circuit.size] <;> omega

/-! ## §3 打包成 `DagFamily`（窗中心版） -/

/-- **入口（窗中心版）**：`n` 位输入 → `RowW T k m` 位行（每输出位一个 `Dag`）。 -/
noncomputable def initFamC {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (n : ℕ) :
    DagFamily (RowW T k m) where
  bits i := ofCircuit (initRowCircC T M n i)

/-- 入口 DAG（窗中心版）每一位的语义：求值 = 窗中心初始行在该位的值。 -/
theorem initFamC_evalBit {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (n : ℕ)
    (x : Fin n → Bool) (i : Fin (RowW T k m)) :
    ((initFamC T M n).bits i).evalFin x = some (initRowC T M (List.ofFn x) i) := by
  show (ofCircuit (initRowCircC T M n i)).evalFin x = _
  rw [eval_ofCircuit, initRowCircC_eval]

/-- 入口 DAG（窗中心版）的总规模界：位数 × 单位电路界。 -/
theorem initFamC_size_le {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (n : ℕ) :
    (initFamC T M n).size ≤ RowW T k m * (10 * (T + 1) * (m + 1)) := by
  rw [DagFamily.size]
  calc ∑ i : Fin (RowW T k m), ((initFamC T M n).bits i).size
      ≤ ∑ _i : Fin (RowW T k m), (10 * (T + 1) * (m + 1)) := by
        apply Finset.sum_le_sum
        intro i _
        show (ofCircuit (initRowCircC T M n i)).size ≤ 10 * (T + 1) * (m + 1)
        rw [size_ofCircuit]
        exact initRowCircC_size_le T M n i
    _ = RowW T k m * (10 * (T + 1) * (m + 1)) := PvsNP.CircuitLayer.sum_const_fin _

/-! ## §4 出口桥（与头位置无关，直接引用上游） -/

/-- **出口桥**：任意头位置 `h` 的编码行上，`acceptBit` 的求值 = 「`c.state == M.accept`」。
`acceptBit` 只读状态段，所以与窗中心/头在 `0` 无关（直接引用 `RowIO`，不重证）。 -/
theorem acceptBit_eval_rowC {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (h : Fin (2 * T + 1)) :
    (acceptBit T M).eval (toRowB T M h c) = (c.state == M.accept) :=
  acceptBit_eval_toRowB_bool T M h c

/-- 出口 `Dag` 版桥（`Option` 版；`some` 是 `Dag` 求值的形状）。 -/
theorem acceptDag_eval_rowC {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (h : Fin (2 * T + 1)) :
    (acceptDag T M).evalFin (toRowB T M h c) = some (c.state == M.accept) :=
  acceptDag_eval_toRowB T M h c

/-! ## §5 公理审计 -/

#print axioms PvsNP.RowCenter.cfgCellB_init_center
#print axioms PvsNP.RowCenter.initRowC_isOneHot
#print axioms PvsNP.RowCenter.initRowC_cellAt
#print axioms PvsNP.RowCenter.initRowC_stateAt
#print axioms PvsNP.RowCenter.initRowC_headAt
#print axioms PvsNP.RowCenter.initRowCircC_eval
#print axioms PvsNP.RowCenter.initRowCircC_size_le
#print axioms PvsNP.RowCenter.initFamC_evalBit
#print axioms PvsNP.RowCenter.initFamC_size_le
#print axioms PvsNP.RowCenter.acceptBit_eval_rowC
#print axioms PvsNP.RowCenter.acceptDag_eval_rowC

end PvsNP.RowCenter
