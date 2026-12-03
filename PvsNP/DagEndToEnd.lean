/-
A43 · DAG 路线端到端：任意 `f` 的「多项式规模」与「语义对齐」合并成一条

## 本卡做了什么（5 行）
1. **规模上界（`dag_poly_size`）**：`fullDagGen f t` 门数 `= 106·t·(2t+1)`（A41 逐字公式），
   并证 `≤ 318·t²`。算法：对 `t ≥ 1` 有 `2t+1 ≤ 3t`，故
   `106·t·(2t+1) ≤ 106·t·(3t) = 318·t²`（取 `c = 318`）；`t = 0` 时两边皆 0。
2. **逐格语义（`dag_eval_agrees`）**：任意 `f`、任意 `t`、任意时刻 `ℓ`（`1 ≤ ℓ ≤ t`）、任意格
   `i < 2t+1`，整图求值后在第 `(ℓ-1)` 层第 `i` 格 105 号门处读数 `= cellValGen f t ℓ i`
   —— 即 A42 的 `gen_row_general` 从只覆盖最后一行推广到**每一行**。
3. **端到端（`dag_end_to_end`）**：一条定理同时给出「良构 ∧ 规模 ≤ 318·t² ∧ 每格 = 模型值」。
4. **非特例（`demo_not_general`）**：另取 `fConstTrue`（常 bool true），证它 `≠ fDemo`，
   却同样良构、同样规模上界、门表规模与 `fDemo` 逐字相等、且整行逐格 = 模型值
   —— 说明结论不是只对 demo 那条规则成立。
5. **数字**：`#eval` 打印 `t = 1,2,3` 的门数与 `318·t²`（及余量 `318t² − 106t(2t+1) = 106t(t-1)`：
   `0 / 212 / 636`）；证 `318 ≠ 106`。

诚实边界：`cellValGen` 是本卡采用的整图语义（每格 `= f 上一刻 头位 停机位 上一刻`）；读数指向
第 `105` 号输出门。不声称 106 门块与 A33 的 9 门 `cellAt` 逐值相等（不同构造，见 A41 边界）。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SpaceTimeDagGenEval

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace PvsNP.DagEndToEnd

open PvsNP
open PvsNP.DagModel
open PvsNP.CellDag (dagEdgesOK)
open PvsNP.SpaceTimeDagFull
open PvsNP.SpaceTimeDagGen
open PvsNP.SpaceTimeDagGenEval
open PvsNP.SpaceTimeLayerInv (getElem?_flatMap_blocks)

/-! ## §1 良构谓词与逐格读数 -/

/-- 「良构」= 整图门表逐门向后（与 A41 的验收口径一致）。 -/
def WellFormed (D : Dag) : Prop := dagEdgesOK D.gates = true

/-- 整图求值后，读第 `ℓ` 层（`1 ≤ ℓ`）第 `i` 格的输出门（105 号）之值。 -/
def cellReadGen (f : Bool → Bool → Bool → Bool → Bool) (t ℓ i : ℕ) : Option Bool :=
  (DagModel.evalList (inpAt t) [] (fullDagGen f t).gates).bind
    (fun vs => vs[(ℓ - 1) * (106 * width t) + i * 106 + 105]?)

/-! ## §2 规模上界：`106·t·(2t+1) ≤ 318·t²` -/

/-- **验收 1：多项式规模上界（任意 `f, t`），常数 `c = 318`。** -/
theorem dag_poly_size (f : Bool → Bool → Bool → Bool → Bool) (t : ℕ) :
    (fullDagGen f t).gates.length ≤ 318 * t ^ 2 := by
  rw [fullDagGen_size]
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht; simp
  · have hle : 2 * t + 1 ≤ 3 * t := by omega
    calc 106 * t * (2 * t + 1) ≤ 106 * t * (3 * t) := Nat.mul_le_mul_left (106 * t) hle
      _ = 318 * t ^ 2 := by ring

/-- 余量逐字公式（`t ≥ 1`）：`318·t² − 106·t·(2t+1) = 106·t·(t-1)`。 -/
theorem poly_size_slack (t : ℕ) (ht : 1 ≤ t) :
    318 * t ^ 2 - 106 * t * (2 * t + 1) = 106 * t * (t - 1) := by
  have hmain : 318 * t ^ 2 = 106 * t * (t - 1) + 106 * t * (2 * t + 1) := by
    have h : (t - 1) + (2 * t + 1) = 3 * t := by omega
    calc 318 * t ^ 2 = 106 * t * (3 * t) := by ring
      _ = 106 * t * ((t - 1) + (2 * t + 1)) := by rw [h]
      _ = 106 * t * (t - 1) + 106 * t * (2 * t + 1) := by ring
  rw [hmain]
  omega

/-! ## §3 逐格语义：任意 `ℓ ∈ [1, t]`、任意格 -/

/-- `第 i 格输出门在层内的偏移 < 层宽`。 -/
theorem cell_out_lt (t i : ℕ) (hi : i < width t) : i * 106 + 105 < 106 * width t := by
  have h1 : i * 106 + 105 < (i + 1) * 106 := by rw [Nat.mul_succ]; omega
  have h2 : (i + 1) * 106 ≤ width t * 106 := Nat.mul_le_mul_right 106 (by omega)
  calc i * 106 + 105 < (i + 1) * 106 := h1
    _ ≤ width t * 106 := h2
    _ = 106 * width t := by rw [Nat.mul_comm]

/-- **验收 2：任意 `f`、任意 `t`、任意时刻 `ℓ`（`1 ≤ ℓ ≤ t`）、任意格 `i < 2t+1`，
    整图读数 `= cellValGen f t ℓ i`。**（把 A42 的 `gen_row_general` 从最后一行推广到每行。） -/
theorem dag_eval_agrees (f : Bool → Bool → Bool → Bool → Bool) (t ℓ i : ℕ)
    (hℓ1 : 1 ≤ ℓ) (hℓt : ℓ ≤ t) (hi : i < width t) :
    cellReadGen f t ℓ i = some (cellValGen f t ℓ i) := by
  unfold cellReadGen
  rw [show (fullDagGen f t).gates = (List.range t).flatMap (layerGatesGen f t) from rfl,
      gen_prefix_eval f t t]
  simp only [opt_some_bind]
  have hn : ℓ - 1 < t := by omega
  have hoff : i * 106 + 105 < 106 * width t := cell_out_lt t i hi
  rw [show (ℓ - 1) * (106 * width t) + i * 106 + 105
        = (ℓ - 1) * (106 * width t) + (i * 106 + 105) by ring]
  rw [getElem?_flatMap_blocks (List.range t) (layerValsGen f t) (106 * width t)
        (layerValsGen_length f t) (ℓ - 1) (i * 106 + 105) (by simpa using hn) hoff]
  rw [List.getElem?_range hn, opt_some_bind,
      read_layerValsGen f t (ℓ - 1) i hi, Nat.sub_add_cancel hℓ1]

/-! ## §4 端到端：良构 ∧ 规模 ∧ 语义 -/

/-- **验收 3：一条定理同时给出「良构 ∧ 多项式规模 ∧ 逐格 = 模型值」**（任意 `f, t`）。 -/
theorem dag_end_to_end (f : Bool → Bool → Bool → Bool → Bool) (t : ℕ) :
    WellFormed (fullDagGen f t) ∧
    (fullDagGen f t).gates.length ≤ 318 * t ^ 2 ∧
    (∀ ℓ i, 1 ≤ ℓ → ℓ ≤ t → i < width t →
      cellReadGen f t ℓ i = some (cellValGen f t ℓ i)) := by
  refine ⟨?_, dag_poly_size f t, ?_⟩
  · unfold WellFormed; exact fullDagGen_wellformed f t
  · intro ℓ i h1 h2 hi; exact dag_eval_agrees f t ℓ i h1 h2 hi

/-! ## §5 非特例：另一条 `f` 也满足，且它 ≠ demo -/

/-- 另一条具体规则：常 `true`（与 `fDemo` 不同，门表规模却逐字相同）。 -/
def fConstTrue : Bool → Bool → Bool → Bool → Bool := fun _ _ _ _ => true

theorem constTrue_ne_fDemo : fConstTrue ≠ fDemo := by
  intro h
  have h' : (true : Bool) = false := by
    simpa [fConstTrue, fDemo] using congrArg (fun g => g false false false false) h
  exact absurd h' (by decide)

/-- **验收 4：`fDemo` 只是特例。** `fConstTrue ≠ fDemo`，却同样
    「良构 ∧ 规模 ≤ 318·2² ∧ 门表规模与 `fDemo` 相等 ∧ 整行逐格 = 模型值」。 -/
theorem demo_not_general :
    fConstTrue ≠ fDemo ∧
    WellFormed (fullDagGen fConstTrue 2) ∧
    (fullDagGen fConstTrue 2).gates.length ≤ 318 * 2 ^ 2 ∧
    (fullDagGen fConstTrue 2).gates.length = (fullDagGen fDemo 2).gates.length ∧
    (∀ i, i < width 2 → cellReadGen fConstTrue 2 2 i = some (cellValGen fConstTrue 2 2 i)) := by
  refine ⟨constTrue_ne_fDemo, ?_, ?_, ?_, ?_⟩
  · unfold WellFormed; exact fullDagGen_wellformed fConstTrue 2
  · exact dag_poly_size fConstTrue 2
  · rw [fullDagGen_size, fullDagGen_size]
  · intro i hi
    exact dag_eval_agrees fConstTrue 2 2 i (by omega) (le_refl 2) hi

/-! ## §6 数字 -/

-- 门数 vs 318·t²：t = 1,2,3 → (318,318) (1060,1272) (2226,2862)
#eval [(fullDagGen fDemo 1).gates.length, 318 * 1 ^ 2,
       (fullDagGen fDemo 2).gates.length, 318 * 2 ^ 2,
       (fullDagGen fDemo 3).gates.length, 318 * 3 ^ 2]
-- 余量 318·t² − 门数：t = 1,2,3 → 0 / 212 / 636（= 106·t·(t-1)）
#eval [318 * 1 ^ 2 - (fullDagGen fDemo 1).gates.length,
       318 * 2 ^ 2 - (fullDagGen fDemo 2).gates.length,
       318 * 3 ^ 2 - (fullDagGen fDemo 3).gates.length]
-- 每格恒 106 门（与 f 无关）：t = 1,2,3 的层内格数 × 106 也一致
#eval [(fullDagGen fConstTrue 2).gates.length, (fullDagGen fDemo 2).gates.length]
-- 机检：t = 1,2,3 时门数确实 ≤ 318·t²
#eval [decide ((fullDagGen fDemo 1).gates.length ≤ 318 * 1 ^ 2),
       decide ((fullDagGen fDemo 2).gates.length ≤ 318 * 2 ^ 2),
       decide ((fullDagGen fDemo 3).gates.length ≤ 318 * 3 ^ 2)]

/-- 关键常数确实不同：`318 ≠ 106`（`318` 是平方上界系数，`106` 是每格门数）。 -/
theorem threeOneEight_ne_oneTwoSix : (318 : ℕ) ≠ 106 := by decide

end PvsNP.DagEndToEnd

#print axioms PvsNP.DagEndToEnd.dag_poly_size
#print axioms PvsNP.DagEndToEnd.dag_eval_agrees
#print axioms PvsNP.DagEndToEnd.dag_end_to_end
#print axioms PvsNP.DagEndToEnd.demo_not_general
