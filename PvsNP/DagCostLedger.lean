/-
A50 · `318·t²` 的常数账：把 A43 的规模界拆到每一项都可核

## 本卡做了什么（5 行）
1. **账本口径**：`dagCost f t = (fullDagGen f t).gates.length`，逐字 `= 106·t·(2t+1)`
   （`dagCost_exact`，直接引用 A41 的 `fullDagGen_size`），且 `= 106·t·width t`
   —— 图里**没有**任何块外附加门（`dagCost_no_hidden_overhead`）。
2. **每格 106 拆成可核两项**（`GeneralLocalRule.sizeBound` 的真实递归）：
   16 个 Shannon 常量叶子 + 15 个选择节点 × 6 门 = 90；`16 + 90 = 106`（`decide` 证死），
   并给一般递归恒等式 `sizeBound n + 6 = 7·2^n`（叶子 `2^n`、选择门 `6(2^n − 1)`）。
3. **318 的两张账都逐项 decide**：
   主账（按门型）：`C_main = 270`（选择/接线门 3×90） + `C_wire = 48`（常量叶子门 3×16）
   + `C_entry = 0`（入口层读 `.var`、重编号是 `List.map`，不占门） = **318**；
   附账（按列×块）：`212 + 106 + 0 = 318`（前者对应 2t 列、后者对应 +1 列，见边界）。
4. **主定理** `cost_decomposition`：任意 `f, t`，`dagCost f t ≤ (270+48+0)·t²`；并把 48/270
   真正用上：`ledger_route`（`t ≥ 1`）给出 `≤ 270·t² + 48·t²`（走 `2t+1 ≤ 3t` 这一步）。
5. **数字（带 ≠）**：`t=1..4` 门数 `318 / 1060 / 2226 / 3816`，界 `318 / 1272 / 2862 / 5088`，
   差 `0 / 212 / 636 / 1272`（= `106·t·(t−1)`，严格递增）；`dagCost f 2 ≠ 318·2²`（1060 ≠ 1272）。

## 🔴 诚实边界（必读）
- **`C_entry = 0` 不是凑数，是真空缺**：入口层 `prevSrcGen t 0 i = .var i` 是源引用不是门；
  接线 `rewireGate` 只是 `List.map` 重编号（`rewire_adds_no_gates`：长度不变）。
  「输出/入口固定开销」在 Lean 构造里**没有可拆常数**，只能给界 0，此处如实写 0。
- 附账 `212 + 106`：`width t = 2t + 1` 拆 `2t` 列 + `1` 列；这不是「停机列」——停机位是
  每格第三输入的变量（`haltVar`），**不占格**。这 1 列仅是 `2t+1` 的奇数尾巴，
  所以主账按门型（270+48）拆更贴构造；212/106 只作为同一 318 的另一种一致性核对。
- `318` 只在 `t = 1` 处取等（`cost_one`）；余量 `106·t·(t−1)` 随 `t` 增长（不是紧界）。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.DagEndToEnd

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace PvsNP.DagCostLedger

open PvsNP
open PvsNP.DagModel
open PvsNP.SpaceTimeDagFull
open PvsNP.SpaceTimeDagGen (fullDagGen fullDagGen_size cellBlockGen cellBlockGen_length
  prevSrcGen)
open PvsNP.DagEndToEnd (dag_poly_size poly_size_slack)
open PvsNP.GeneralLocalRule (sizeBound)

/-! ## §1 账本口径：门数与「无块外附加门」 -/

/-- 门数（账本口径）。 -/
def dagCost (f : Bool → Bool → Bool → Bool → Bool) (t : ℕ) : ℕ :=
  (fullDagGen f t).gates.length

/-- **逐字公式**（A41）：`106·t·(2t+1)`。 -/
theorem dagCost_exact (f : Bool → Bool → Bool → Bool → Bool) (t : ℕ) :
    dagCost f t = 106 * t * (2 * t + 1) := by
  simp [dagCost, fullDagGen_size]

/-- 用 `width` 写：`106·t·width t` —— 说明没有块外固定开销（否则会有 `+ C`）。 -/
theorem dagCost_no_hidden_overhead (f : Bool → Bool → Bool → Bool → Bool) (t : ℕ) :
    dagCost f t = 106 * t * width t := by
  rw [dagCost_exact, width]

/-- 入口层（`ℓ = 0`）的「同格上一刻」直接读输入变量：源引用，不产生门。 -/
theorem entry_reads_var (t i : ℕ) : prevSrcGen t 0 i = .var i := by
  simp [prevSrcGen]

/-- 接线/重编号 `rewireGate` 是 `List.map`：门数一个不加。 -/
theorem rewire_adds_no_gates (l : List DGate) (off : ℕ) (s0 s1 s2 : Src) :
    (l.map (rewireGate off s0 s1 s2)).length = l.length :=
  List.length_map ..

/-! ## §2 账本常数（每项都对应构造里的真实部件） -/

/-- 每格 106 门（`anyRuleDag_size`）。 -/
def C_block : ℕ := 106

/-- 每格里的 Shannon 常量叶子门：`2^4 = 16`。 -/
def C_leaf : ℕ := 16

/-- 每格里的选择门：15 个内部节点 × 6 门 = 90。 -/
def C_sel : ℕ := 90

/-- 主项：选择/接线门，按 `2t+1 ≤ 3t` 放大 3 倍 → `3 × 90`。 -/
def C_main : ℕ := 270

/-- 接线/常数门项：常量叶子门，放大 3 倍 → `3 × 16`。 -/
def C_wire : ℕ := 48

/-- 入口/输出固定开销：构造里没有（见 §1），如实 0。 -/
def C_entry : ℕ := 0

/-- 每格账：`106 = 16 + 90`，逐项 decide。 -/
theorem block_ledger : C_block = C_leaf + C_sel := by decide

/-- 这两项就是 A40 `anyRuleDag` 的真实递归值（`sizeBound 4`），不是估出来的。 -/
theorem block_ledger_is_sizeBound : sizeBound 4 = C_leaf + C_sel := by decide

/-- 叶子真是 `2^4`，选择门真是 `6·(2^4 − 1)`。 -/
theorem leaf_sel_definitions :
    C_leaf = 2 ^ 4 ∧ C_sel = 6 * (2 ^ 4 - 1) := by decide

/-- 一般递归恒等式：`sizeBound n + 6 = 7·2^n`
（⇒ 总门数 = 叶子 `2^n` + 选择门 `6(2^n − 1)`）。 -/
theorem sizeBound_closed (n : ℕ) : sizeBound n + 6 = 7 * 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
      show 2 * sizeBound n + 6 + 6 = 7 * 2 ^ (n + 1)
      calc 2 * sizeBound n + 6 + 6 = 2 * (sizeBound n + 6) := by ring
        _ = 2 * (7 * 2 ^ n) := by rw [ih]
        _ = 7 * 2 ^ (n + 1) := by
            rw [pow_succ]
            ring

/-- 主账：`270 + 48 + 0 = 318`，逐项 decide。 -/
theorem const_sum : C_main + C_wire + C_entry = 318 := by decide

/-- 主账与每格账一致：`3·16 + 3·90 = 318`（放大 3 倍来自 `2t+1 ≤ 3t`）。 -/
theorem const_sum_from_block : 3 * C_leaf + 3 * C_sel = 318 := by decide

/-- 附账（列×块）一致性核对：`212 + 106 + 0 = 318`。 -/
theorem const_sum_columns : 212 + 106 + 0 = 318 := by decide

/-! ## §3 精确拆分与账本路线 -/

/-- 精确拆分（无放大）：门数 `= 106·t·(2t+1)`。 -/
theorem dagCost_block_form (f : Bool → Bool → Bool → Bool → Bool) (t : ℕ) :
    dagCost f t = C_block * t * (2 * t + 1) := by
  rw [dagCost_exact]; rfl

/-- **账本路线**（`t ≥ 1`）：`dagCost ≤ 270·t² + 48·t²`，
即 `C_main`、`C_wire` 真正吃满了「`2t+1 ≤ 3t` 放大 3 倍」这一步。 -/
theorem ledger_route (f : Bool → Bool → Bool → Bool → Bool) (t : ℕ) (ht : 1 ≤ t) :
    dagCost f t ≤ C_main * t ^ 2 + C_wire * t ^ 2 := by
  rw [dagCost_exact]
  have hle : 2 * t + 1 ≤ 3 * t := by omega
  have h1 : 106 * t * (2 * t + 1) ≤ 106 * t * (3 * t) :=
    Nat.mul_le_mul_left (106 * t) hle
  calc 106 * t * (2 * t + 1) ≤ 106 * t * (3 * t) := h1
    _ = C_main * t ^ 2 + C_wire * t ^ 2 := by
        simp only [C_main, C_wire]; ring

/-- **主定理：`dagCost ≤ (C_main + C_wire + C_entry)·t²`，常数为拆出来的真实值。** -/
theorem cost_decomposition (f : Bool → Bool → Bool → Bool → Bool) (t : ℕ) :
    dagCost f t ≤ (C_main + C_wire + C_entry) * t ^ 2 := by
  have h : C_main + C_wire + C_entry = 318 := const_sum
  rw [h]
  simpa [dagCost] using dag_poly_size f t

/-- 余量逐字公式（`t ≥ 1`）：`318·t² − 106·t·(2t+1) = 106·t·(t−1)`（引用 A43）。 -/
theorem slack_formula (t : ℕ) (ht : 1 ≤ t) :
    318 * t ^ 2 - 106 * t * (2 * t + 1) = 106 * t * (t - 1) :=
  poly_size_slack t ht

/-! ## §4 数字（带 ≠）：`t = 1..4` 实测 -/

/-- 实测用的具体规则（常 true；门数与 `f` 无关，`dagCost_exact` 证过）。 -/
def fAny : Bool → Bool → Bool → Bool → Bool :=
  fun (_ : Bool) (_ : Bool) (_ : Bool) (_ : Bool) => true

/-- `t = 1` 处界是紧的：门数恰为 `318`。 -/
theorem cost_one (f : Bool → Bool → Bool → Bool → Bool) : dagCost f 1 = 318 := by
  rw [dagCost_exact]

/-- `t = 2`：实际 `1060 ≠ 1272 = 318·2²`。 -/
theorem cost_two_ne_bound (f : Bool → Bool → Bool → Bool → Bool) :
    dagCost f 2 ≠ 318 * 2 ^ 2 := by
  rw [dagCost_exact]; decide

/-- 差（余量）逐点值：`0 / 212 / 636 / 1272`。 -/
theorem diffs_values :
    318 * 1 ^ 2 - dagCost fAny 1 = 0 ∧
    318 * 2 ^ 2 - dagCost fAny 2 = 212 ∧
    318 * 3 ^ 2 - dagCost fAny 3 = 636 ∧
    318 * 4 ^ 2 - dagCost fAny 4 = 1272 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [dagCost_exact]; decide)

/-- 差严格单调：`0 < 212 < 636 < 1272`（不是「不降」，是真增）。 -/
theorem diffs_strict_mono : (0 : ℕ) < 212 ∧ 212 < 636 ∧ 636 < 1272 := by decide

/-! ## §5 `#eval`：账本表与 `t = 1..4` 的「实际 / 界 / 差」 -/

-- 账本：每格 106 = 16 叶子 + 90 选择门；放大 3 倍：48 + 270 = 318
#eval [C_block, C_leaf, C_sel, C_main, C_wire, C_entry, 3 * C_leaf + 3 * C_sel]

-- t = 1..4：门数 / 318·t² / 差（应为 0, 212, 636, 1272）
#eval [(dagCost fAny 1, 318 * 1 ^ 2, 318 * 1 ^ 2 - dagCost fAny 1),
       (dagCost fAny 2, 318 * 2 ^ 2, 318 * 2 ^ 2 - dagCost fAny 2),
       (dagCost fAny 3, 318 * 3 ^ 2, 318 * 3 ^ 2 - dagCost fAny 3),
       (dagCost fAny 4, 318 * 4 ^ 2, 318 * 4 ^ 2 - dagCost fAny 4)]

end PvsNP.DagCostLedger
