import PvsNP.CfgRowMove
import PvsNP.CircuitOneHot
import PvsNP.DagLayer
import PvsNP.DagBridge

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# S2-N29 · 入口与出口：`x ↦ 初始行` 与 `最终行 ↦ 接受/拒绝`

P ⊆ P/poly 桥的两端（中间那层（`T` 层一步电路）由别的卡负责，本文件不碰）：

* **入口** §1–§2：输入串 `x : List Bool` → 初始配置 `M.init x` → 一行 one-hot 位串
  `initRow`；再给出**逐位的输入电路** `initRowCirc`（输入 = `x` 的 `n` 位，输出 = 行的第 `i` 位），
  语义对齐 `initRowCirc_eval`、规模界 `initRowCirc_size_le ≤ 10(T+1)(m+1)`。
* **出口** §3：最终行 → 一位「状态是接受态」的判定电路 `acceptBit`
  （状态段的接受位 `or`），语义 `acceptBit_eval`、规模界 `acceptBit_size_le ≤ 10(k+1)`。
* §4：用 `DagBridge.ofCircuit` 把两者嵌成 `DagFamily (RowW T k m)` / `Dag`，并搬规模界。

## 编码口径（照抄上游，不新造）

* `TM Q Γ` 的字段：`start` / `accept` / `reject` / `blank` / `inp : Bool → Γ` / `δ`
  （`PvsNP/TuringMachine.lean`）；初始配置就是 `M.init x`（头在第一个输入符号上，
  空输入则头下是 `M.blank`）。初始状态是 `M.start`，接受态是 `M.accept`，
  输入符号映射是 `M.inp`。
* 行的编码用 `CfgRowMove.toRowB`（绝对位置窗口、显式头位置 `h`、窗口内每格是真符号
  `Fin m`、窗外填 `M.blank`）；本文件的初始行取 `h = 0`。
* 行的位段划分（`CircuitOneHot`）：格子段 `cellAt` / 状态段 `stateAt` / 头位置段 `headAt`。

## 边界约定

`initRowCirc` 只读 `x` 的前 `n` 位（`n` 由调用方指定，输出位 `i` 的第 `p = i/(m+1)` 格读
`x[p]`，`p ≥ n` 则读 `M.blank`）——**没有把初始行当凭空给定的函数**：每一位都有电路。
`acceptBit` 读「状态段 = 接受态」；它不假设窗口/头位置，只读状态段。

零 `sorry` / `admit` / 新 `axiom`；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP.RowIO

open PvsNP.CircuitOneHot
open PvsNP.CfgRowMove
open PvsNP.CircuitSim
open PvsNP.DagLayer
open PvsNP.DagBridge
open PvsNP.DagModel
open PvsNP.Natural

/-! ## §0 `List.getD` 小工具（本 GitHub 的 Mathlib 未导入 `List.GetD` 模块，故自备） -/

/-- `List.ofFn f` 的 `getD`（下标在范围内）。 -/
theorem getD_ofFn_lt {n : ℕ} (f : Fin n → Bool) {p : ℕ} (h : p < n) :
    (List.ofFn f).getD p false = f ⟨p, h⟩ := by
  rw [List.getD, List.getElem?_ofFn, dif_pos h]
  rfl

/-- `List.ofFn f` 的 `getD`（下标在范围外）。 -/
theorem getD_ofFn_le {n : ℕ} (f : Fin n → Bool) {p : ℕ} (h : n ≤ p) :
    (List.ofFn f).getD p false = false := by
  rw [List.getD, List.getElem?_ofFn, dif_neg (by omega)]
  rfl

/-- `List.get` 与 `List.getD` 在范围内的一致性。 -/
theorem get_eq_getD {α : Type*} (l : List α) (d : α) :
    ∀ {n : ℕ} (h : n < l.length), l.get ⟨n, h⟩ = l.getD n d := by
  induction l with
  | nil => intro n h; simp at h
  | cons a l ih =>
    intro n h
    cases n with
    | zero => simp
    | succ n =>
      have h' : n < l.length := by simpa using h
      simp only [List.getD_cons_succ]
      exact ih h'

/-- `(a :: l).getD n` 与 `l.getD (n-1)`（`n > 0`）一致。 -/
theorem cons_getD_eq {α : Type*} (a : α) (l : List α) (d : α) :
    ∀ {n : ℕ} (h : 0 < n), (a :: l).getD n d = l.getD (n - 1) d := by
  intro n h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp

/-- 映射后的 `getD`（下标在范围内）。 -/
theorem map_getD_of_lt {α β : Type*} (f : α → β) (l : List α) (d : β) :
    ∀ {n : ℕ} (h : n < l.length), (l.map f).getD n d = f (l.get ⟨n, h⟩) := by
  induction l with
  | nil => intro n h; simp at h
  | cons a l ih =>
    intro n h
    cases n with
    | zero => simp
    | succ n =>
      have h' : n < l.length := by simpa using h
      simp only [List.map_cons, List.getD_cons_succ]
      rw [ih h']
      congr 1

/-- 头在 `0` 格时 `cfgCellB` 的展开：第 0 格取 `c.head`，其余取 `c.right`。 -/
theorem cfgCellB_head_zero {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (p : Fin (2 * T + 1)) :
    cfgCellB T M ⟨0, by omega⟩ c p
      = if p.val = 0 then c.head else c.right.getD (p.val - 1) M.blank := by
  have hz : (⟨0, by omega⟩ : Fin (2 * T + 1)).val = 0 := rfl
  unfold cfgCellB
  rw [hz]
  by_cases h0 : p.val = 0
  · rw [if_neg (by omega), if_pos h0, if_pos h0]
  · rw [if_neg (by omega), if_neg h0, if_neg h0, Nat.sub_zero]

/-- **初始配置的窗口格子值**：`cfgCellB` 在 `M.init x` 上就是「`p < |x|` 读 `x[p]`，否则空白」。 -/
theorem cfgCellB_init {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (x : List Bool)
    (p : Fin (2 * T + 1)) :
    cfgCellB T M ⟨0, by omega⟩ (M.init x) p
      = if p.val < x.length then M.inp (x.getD p.val false) else M.blank := by
  rw [cfgCellB_head_zero]
  cases x with
  | nil => simp [TM.init]
  | cons b bs =>
    have hinit : M.init (b :: bs) = ⟨M.start, [], M.inp b, bs.map M.inp⟩ := rfl
    rw [hinit]
    by_cases hp0 : p.val = 0
    · rw [if_pos hp0, if_pos (by simp [hp0])]
      simp [hp0]
    · rw [if_neg hp0]
      by_cases hp : p.val < bs.length + 1
      · rw [if_pos (by simpa using hp)]
        rw [cons_getD_eq b bs false (by omega)]
        have hlt : p.val - 1 < bs.length := by omega
        rw [map_getD_of_lt M.inp bs M.blank hlt, get_eq_getD bs false hlt]
      · rw [if_neg (by simpa using hp)]
        have hle : bs.length ≤ p.val - 1 := by omega
        rw [show (bs.map M.inp).getD (p.val - 1) M.blank = M.blank from by
          rw [List.getD]
          rw [List.getElem?_eq_none (by simpa [List.length_map] using hle)]
          rfl]

/-- `M.init` 的状态投影总是 `M.start`。 -/
theorem init_state {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) :
    (M.init x).state = M.start := by
  cases x <;> rfl

/-! ## §1 初始配置 / 初始行 -/

/-- 由输入串造初始配置：就是上游的 `TM.init`（头在第一个输入符号上；空输入头下是空白）。 -/
def initCfg {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) : Cfg (Fin k) (Fin m) :=
  M.init x

/-- **初始行**（窗口坐标，头在 `0` 格 ⇒ 窗口取 `[0, 2T]`）。 -/
noncomputable def initRow {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (x : List Bool) :
    Fin (RowW T k m) → Bool :=
  toRowB T M ⟨0, by omega⟩ (initCfg M x)

/-- `initRow` 就是 `toRowB` 在 `M.init x`、头在 `0` 上的取值（定义展开）。 -/
theorem initRow_eq_toRowB {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (x : List Bool) :
    initRow T M x = toRowB T M ⟨0, by omega⟩ (M.init x) := rfl

/-- **初始行是一热行**（上游 `toRowB_isOneHot`，无需任何前提）。 -/
theorem initRow_isOneHot {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (x : List Bool) :
    IsOneHotRow T k m (initRow T M x) :=
  toRowB_isOneHot T M ⟨0, by omega⟩ (initCfg M x)

/-- 初始行第 `p` 格第 `j` 位：`p < |x|` 时读 `x[p]` 的一热位，否则是空白的一热位。 -/
theorem initRow_cellAt {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (x : List Bool)
    (p : Fin (2 * T + 1)) (j : Fin (m + 1)) :
    initRow T M x (cellAt T k m p j)
      = ((if p.val < x.length then M.inp (x.getD p.val false) else M.blank).val == j.val) := by
  rw [initRow, initCfg, toRowB_cellAt, cfgCellB_init]

/-- 初始行的状态段：就是 `M.start` 的一热位。 -/
theorem initRow_stateAt {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (x : List Bool)
    (q : Fin k) :
    initRow T M x (stateAt T k m q) = (M.start.val == q.val) := by
  rw [initRow, initCfg, toRowB_stateAt, init_state]

/-- 初始行的头位置段：就是 `0` 的一热位。 -/
theorem initRow_headAt {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (x : List Bool)
    (p : Fin (2 * T + 1)) :
    initRow T M x (headAt T k m p) = ((0 : ℕ) == p.val) := by
  rw [initRow, initCfg, toRowB_headAt]

/-! ## §2 输入电路（核心交付 1）：每一位一个 `Circuit n` -/

/-- **初始行第 `i` 位的电路**（输入 = `x` 的 `n` 位，`x : Fin n → Bool`）。

* 格子段（`i < (2T+1)(m+1)`）：`p = i/(m+1)`、`j = i%(m+1)`；`p < n` 时用 `mux` 在
  `M.inp true` / `M.inp false` 的第 `j` 位上读 `x[p]`，否则输出空白位 `(M.blank.val == j)`。
* 状态段：输出「状态 = `M.start`」的第 `q` 位（常数）。
* 头位置段：输出「头位置 = 0」的第 `p` 位（常数）。 -/
noncomputable def initRowCirc {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (n : ℕ)
    (i : Fin (RowW T k m)) : Circuit n :=
  if h1 : i.val < (2 * T + 1) * (m + 1) then
    (if hp : i.val / (m + 1) < n then
      mux (.var ⟨i.val / (m + 1), hp⟩)
        (.const ((M.inp true).val == i.val % (m + 1)))
        (.const ((M.inp false).val == i.val % (m + 1)))
    else .const (M.blank.val == i.val % (m + 1)))
  else if h2 : i.val < (2 * T + 1) * (m + 1) + k then
    .const (M.start.val == i.val - ((2 * T + 1) * (m + 1)))
  else
    .const ((0 : ℕ) == i.val - ((2 * T + 1) * (m + 1) + k))

/-- **语义对齐**：`initRowCirc` 在 `x` 上求值 = 初始行在该位的值（`x` 按 `List.ofFn` 阅读）。 -/
theorem initRowCirc_eval {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (n : ℕ)
    (x : Fin n → Bool) (i : Fin (RowW T k m)) :
    (initRowCirc T M n i).eval x = initRow T M (List.ofFn x) i := by
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  simp only [initRowCirc]
  rw [initRow, initCfg, toRowB]
  by_cases h1 : i.val < (2 * T + 1) * (m + 1)
  · rw [dif_pos h1, dif_pos h1, cfgCellB_init]
    rw [hlen]
    by_cases hp : i.val / (m + 1) < n
    · rw [dif_pos hp, if_pos hp, eval_mux, Circuit.eval]
      rw [getD_ofFn_lt x hp]
      cases hx : x ⟨i.val / (m + 1), hp⟩ <;> simp [Circuit.eval]
    · rw [dif_neg hp, if_neg hp]
      rfl
  · rw [dif_neg h1, dif_neg h1]
    by_cases h2 : i.val < (2 * T + 1) * (m + 1) + k
    · rw [dif_pos h2, dif_pos h2, init_state]
      rfl
    · rw [dif_neg h2, dif_neg h2]
      rfl

/-- **规模界**：每一位的输入电路 `≤ 10(T+1)(m+1)`（格子段 `mux` 8 门，其余常数 1 门）。 -/
theorem initRowCirc_size_le {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (n : ℕ)
    (i : Fin (RowW T k m)) :
    (initRowCirc T M n i).size ≤ 10 * (T + 1) * (m + 1) := by
  have hbound : 8 ≤ 10 * (T + 1) * (m + 1) := by
    have h1 : 1 ≤ (T + 1) * (m + 1) := Nat.mul_pos (by omega) (by omega)
    have h2 : 8 ≤ 10 * ((T + 1) * (m + 1)) := by
      calc 8 ≤ 10 * 1 := by omega
        _ ≤ 10 * ((T + 1) * (m + 1)) := Nat.mul_le_mul_left 10 h1
    have h3 : 10 * (T + 1) * (m + 1) = 10 * ((T + 1) * (m + 1)) := by ring
    omega
  simp only [initRowCirc]
  split_ifs <;> simp only [size_mux, Circuit.size] <;> omega

/-! ## §3 出口（核心交付 2）：最终行 → 接受/拒绝一位 -/

/-- **出口电路**：状态段里「`q = M.accept`」那些位的大 `or`。
在 one-hot 行上，这就是「行里的状态是接受态」。 -/
noncomputable def acceptBit {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) :
    Circuit (RowW T k m) :=
  bigOr (List.ofFn (fun q : Fin k =>
    if q = M.accept then (.var (stateAt T k m q) : Circuit (RowW T k m)) else .const false))

/-- `acceptBit` 的展开：求值为真 ⟺ 状态段里存在一个等于 `M.accept` 的 1。 -/
theorem acceptBit_eval_iff {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (x : Fin (RowW T k m) → Bool) :
    (acceptBit T M).eval x = true ↔
      ∃ q : Fin k, q = M.accept ∧ x (stateAt T k m q) = true := by
  simp only [acceptBit, eval_bigOr_ofFn_eq_true]
  constructor
  · rintro ⟨q, hq⟩
    by_cases h : q = M.accept
    · exact ⟨q, h, by simpa [Circuit.eval, h] using hq⟩
    · simp [Circuit.eval, h] at hq
  · rintro ⟨q, rfl, hq⟩
    exact ⟨M.accept, by simpa [Circuit.eval] using hq⟩

/-- **语义对齐（出口）**：one-hot 行上，`acceptBit` 为真 ⟺ 状态段的接受位是 1。 -/
theorem acceptBit_eval {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (x : Fin (RowW T k m) → Bool) (hx : IsOneHotRow T k m x) :
    (acceptBit T M).eval x = true ↔ x (stateAt T k m M.accept) = true := by
  constructor
  · intro h
    obtain ⟨q, rfl, hq⟩ := (acceptBit_eval_iff T M x).mp h
    exact hq
  · intro h
    exact (acceptBit_eval_iff T M x).mpr ⟨M.accept, rfl, h⟩

/-- **读出状态（出口）**：若行的唯一状态是 `q`（`hq` 给出它在状态段的 1），
则 `acceptBit` 为真 ⟺ `q` 是接受态。 -/
theorem acceptBit_eval_of_rowState {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (x : Fin (RowW T k m) → Bool) (hx : IsOneHotRow T k m x) {q : Fin k}
    (hq : x (stateAt T k m q) = true) :
    ((acceptBit T M).eval x = true ↔ q = M.accept) := by
  obtain ⟨qs, hqs, huniq⟩ := hx.2.1
  constructor
  · intro h
    have hacc : x (stateAt T k m M.accept) = true := (acceptBit_eval T M x hx).mp h
    exact (huniq q hq).trans (huniq M.accept hacc).symm
  · intro h
    subst h
    exact (acceptBit_eval T M x hx).mpr hq

/-- **出口接到真机**：对任意配置 `c` 的编码行，`acceptBit` 为真 ⟺ `c.state = M.accept`
（即 `TM.acceptsAt` 的判据）。 -/
theorem acceptBit_eval_toRowB {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (h : Fin (2 * T + 1)) (c : Cfg (Fin k) (Fin m)) :
    (acceptBit T M).eval (toRowB T M h c) = true ↔ c.state = M.accept := by
  rw [acceptBit_eval T M (toRowB T M h c) (toRowB_isOneHot T M h c)]
  rw [toRowB_stateAt_eq_true]
  exact eq_comm

/-- **规模界**：`acceptBit` 的规模 `≤ 10(k+1)`（`k` 个「要么 `var`、要么 `const false`」的项）。 -/
theorem acceptBit_size_le {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) :
    (acceptBit T M).size ≤ 10 * (k + 1) := by
  simp only [acceptBit]
  have hbit : ∀ q : Fin k,
      (if q = M.accept then (.var (stateAt T k m q) : Circuit (RowW T k m))
        else .const false).size ≤ 1 := by
    intro q
    split_ifs <;> simp [Circuit.size]
  have hmain := size_bigOr_ofFn
    (fun q : Fin k =>
      if q = M.accept then (.var (stateAt T k m q) : Circuit (RowW T k m)) else .const false)
    1 (by omega) hbit
  omega

/-! ## §4 打包成 `DagFamily` / `Dag` 接口 -/

/-- **入口**：`n` 位输入 → `RowW T k m` 位行（每输出位一个 `Dag`，公式直接逐门嵌入）。 -/
noncomputable def initFam {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (n : ℕ) :
    DagFamily (RowW T k m) where
  bits i := ofCircuit (initRowCirc T M n i)

/-- 入口 DAG 每一位的语义：求值 = 初始行在该位的值。 -/
theorem initFam_evalBit {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (n : ℕ)
    (x : Fin n → Bool) (i : Fin (RowW T k m)) :
    ((initFam T M n).bits i).evalFin x = some (initRow T M (List.ofFn x) i) := by
  show (ofCircuit (initRowCirc T M n i)).evalFin x = _
  rw [eval_ofCircuit, initRowCirc_eval]

/-- 入口 DAG 的总规模界：位数 × 单位电路界，`≤ RowW (10(T+1)(m+1))`。 -/
theorem initFam_size_le {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) (n : ℕ) :
    (initFam T M n).size ≤ RowW T k m * (10 * (T + 1) * (m + 1)) := by
  rw [DagFamily.size]
  calc ∑ i : Fin (RowW T k m), ((initFam T M n).bits i).size
      ≤ ∑ _i : Fin (RowW T k m), (10 * (T + 1) * (m + 1)) := by
        apply Finset.sum_le_sum
        intro i _
        show (ofCircuit (initRowCirc T M n i)).size ≤ 10 * (T + 1) * (m + 1)
        rw [size_ofCircuit]
        exact initRowCirc_size_le T M n i
    _ = RowW T k m * (10 * (T + 1) * (m + 1)) := PvsNP.CircuitLayer.sum_const_fin _

/-- **出口**：最终行 → 接受/拒绝一位的 `Dag`。 -/
noncomputable def acceptDag {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) : Dag :=
  ofCircuit (acceptBit T M)

/-- 出口 `Dag` 的语义：求值 = `acceptBit` 的求值。 -/
theorem acceptDag_eval {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (x : Fin (RowW T k m) → Bool) :
    (acceptDag T M).evalFin x = some ((acceptBit T M).eval x) :=
  eval_ofCircuit (acceptBit T M) x

/-- 出口 `Dag` 的规模界：`≤ 10(k+1)`（嵌入不改规模）。 -/
theorem acceptDag_size_le {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m)) :
    (acceptDag T M).size ≤ 10 * (k + 1) := by
  rw [acceptDag, size_ofCircuit]
  exact acceptBit_size_le T M

/-- 出口的 Bool 版真值：编码行上 `acceptBit` 求值 = 「`c.state == M.accept`」。 -/
theorem acceptBit_eval_toRowB_bool {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (h : Fin (2 * T + 1)) (c : Cfg (Fin k) (Fin m)) :
    (acceptBit T M).eval (toRowB T M h c) = (c.state == M.accept) := by
  have hiff := acceptBit_eval_toRowB T M h c
  by_cases hc : c.state = M.accept
  · rw [hiff.mpr hc]; simp [hc]
  · cases hb : (acceptBit T M).eval (toRowB T M h c)
    · simp [hc]
    · exact absurd (hiff.mp hb) hc

/-- 出口 `Dag` 接到真机：编码行的 `Dag` 求值 = 「状态是接受态」。 -/
theorem acceptDag_eval_toRowB {k m : ℕ} (T : ℕ) (M : TM (Fin k) (Fin m))
    (h : Fin (2 * T + 1)) (c : Cfg (Fin k) (Fin m)) :
    (acceptDag T M).evalFin (toRowB T M h c) = some (c.state == M.accept) := by
  rw [acceptDag_eval, acceptBit_eval_toRowB_bool]

/-! ## §5 公理审计 -/

#print axioms PvsNP.RowIO.getD_ofFn_lt
#print axioms PvsNP.RowIO.getD_ofFn_le
#print axioms PvsNP.RowIO.get_eq_getD
#print axioms PvsNP.RowIO.cons_getD_eq
#print axioms PvsNP.RowIO.map_getD_of_lt
#print axioms PvsNP.RowIO.cfgCellB_head_zero
#print axioms PvsNP.RowIO.cfgCellB_init
#print axioms PvsNP.RowIO.initRow_eq_toRowB
#print axioms PvsNP.RowIO.initRow_isOneHot
#print axioms PvsNP.RowIO.initRow_cellAt
#print axioms PvsNP.RowIO.initRow_stateAt
#print axioms PvsNP.RowIO.initRow_headAt
#print axioms PvsNP.RowIO.initRowCirc_eval
#print axioms PvsNP.RowIO.initRowCirc_size_le
#print axioms PvsNP.RowIO.acceptBit_eval_iff
#print axioms PvsNP.RowIO.acceptBit_eval
#print axioms PvsNP.RowIO.acceptBit_eval_of_rowState
#print axioms PvsNP.RowIO.acceptBit_eval_toRowB
#print axioms PvsNP.RowIO.acceptBit_eval_toRowB_bool
#print axioms PvsNP.RowIO.acceptBit_size_le
#print axioms PvsNP.RowIO.initFam_evalBit
#print axioms PvsNP.RowIO.initFam_size_le
#print axioms PvsNP.RowIO.acceptDag_eval
#print axioms PvsNP.RowIO.acceptDag_size_le
#print axioms PvsNP.RowIO.acceptDag_eval_toRowB

end PvsNP.RowIO
