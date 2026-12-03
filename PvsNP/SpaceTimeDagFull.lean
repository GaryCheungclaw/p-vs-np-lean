/-
A30 · 整张时空图 DAG（不是单格）

## 本卡做了什么（4 行）
1. **整图构造（验收 1）**：`fullDag t` = `t` 层 × `width t = 2t+1` 格 × 每格 A24 的 9 门 `cellDag`。
   第 `ℓ` 层第 `i` 格（位置 `-t+i`）的 9 门占据门下标 `ℓ(2t+1)9 + 9i .. +8`；
   第 `ℓ>0` 层的「同格输入」是 `.gate ((ℓ-1)(2t+1)9 + 9i + 8)` —— **真的指向前一层**，
   不是常值门。位置集合用 `List.range (2t+1)` 映射到 `-t+i`，不用 `Finset`。
2. **规模（验收 2）**：`fullDag_size : (fullDag t).gates.length = 9*t*(2t+1)`，
   并与 A20 对齐 `fullDag_size_eq : = spaceTimeSize t`。
3. **整行求值（验收 3，具体点）**：`t=1`（3 格）与 `t=2`（5 格）逐格读出
   `cellAt demo demoCfg t (-t+j)`，由 `decide` 在具体机 `demo` 上机检。
4. **数字**：`t=1,2,3` 门数 `27/90/189`，`9t(2t+1)` 同值；`27 ≠ 9`、`189 ≠ 90`。

## 🔴 诚实边界（必读）
- **头的 one-hot 与停机位是输入变量**（`headVarBase` / `haltVar`），不是门算出来的：
  本卡把「时刻 `t` 的带面符号」当成由 9 门连线算出的部分，把「头轨迹 / 停机信号」当成
  DAG 的输入边界数据（与 A24 `cellDag` 的 `var 1 / var 2` 同一口径）。因此整行求值只在
  **喂入正确轨迹**时等于 `cellAt`；`fullDag_row_*` 里的输入 `inpAt` 就是 `demo` 的真实轨迹。
- **任意 `t` 的整行求值没证**：`t ≥ 3` 的归纳（层不变式：第 ℓ 层 9(2t+1) 个门输出恰为
  `cellAt (ℓ+1)` 在这一行的值）没做完；本卡只机检了 `t=1,2` 两个具体点，不冒充一般。
- 签名不带 `M`/`c`：9 门子图是 A24 针对 `demo` 的 δ 造死的，加机器参数会是假参数。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.CellDag
import PvsNP.DagCompile
import PvsNP.SpaceTimeCompact

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.SpaceTimeDagFull

open PvsNP
open PvsNP.DagModel
open PvsNP.SpaceTime
open PvsNP.SpaceTimeCompact

/-! ## §1 位置、变量编号、层内偏移 -/

/-- 每层格数 `2t+1`。 -/
def width (t : ℕ) : ℕ := 2 * t + 1

/-- 第 `i` 格（`i < 2t+1`）的绝对位置。 -/
def posAt (t i : ℕ) : ℤ := -(t : ℤ) + i

/-- 第 `ℓ` 层头 one-hot 的起始变量编号（时刻 0 带占 `0 .. 2t`）。 -/
def headVarBase (t ℓ : ℕ) : ℕ := width t + ℓ * (width t + 1)

/-- 第 `ℓ` 层停机位的变量编号。 -/
def haltVar (t ℓ : ℕ) : ℕ := headVarBase t ℓ + width t

/-- 第 `ℓ` 层第 `i` 格 9 门的首门下标。 -/
def layerOffset (t ℓ i : ℕ) : ℕ := ℓ * width t * 9 + i * 9

/-- 「同格上一时刻」的来源：第 0 层是输入变量 `i`，其余层是上一层第 `i` 格的第 8 号门。 -/
def prevSrc (t ℓ i : ℕ) : Src :=
  if ℓ = 0 then .var i else .gate ((ℓ - 1) * width t * 9 + i * 9 + 8)

/-! ## §2 把 A24 的 9 门重接到新编号上 -/

/-- 三个输入槽替换：`var 0 ↦ s0`、`var 1 ↦ s1`、`var 2 ↦ s2`。 -/
def varSel (s0 s1 s2 : Src) : ℕ → Src
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | _ => s0

/-- 源的重新编号：变量换成给定源，`gate j` 整体后移 `off`。 -/
def rewireSrc (off : ℕ) (s0 s1 s2 : Src) : Src → Src
  | .var i => varSel s0 s1 s2 i
  | .gate j => .gate (off + j)

/-- 单门重新编号（门型不变）。 -/
def rewireGate (off : ℕ) (s0 s1 s2 : Src) (g : DGate) : DGate :=
  { kind := g.kind, l := rewireSrc off s0 s1 s2 g.l, r := rewireSrc off s0 s1 s2 g.r }

/-- 一格 = A24 的 9 门重新编号后的门表。 -/
def cellBlock (off : ℕ) (s0 s1 s2 : Src) : List DGate :=
  PvsNP.CellDag.cellDag.gates.map (rewireGate off s0 s1 s2)

/-- 第 `ℓ` 层的全部门（`2t+1` 格 × 9 门）。 -/
def layerGates (t ℓ : ℕ) : List DGate :=
  (List.range (width t)).flatMap fun i =>
    cellBlock (layerOffset t ℓ i) (prevSrc t ℓ i)
      (.var (headVarBase t ℓ + i)) (.var (haltVar t ℓ))

/-- **验收 1：整张时空图 DAG**（`t` 层 × `2t+1` 格 × 9 门）。 -/
def fullDag (t : ℕ) : Dag :=
  ⟨(List.range t).flatMap (layerGates t)⟩

/-! ## §3 规模 -/

theorem cellBlock_length (off : ℕ) (s0 s1 s2 : Src) :
    (cellBlock off s0 s1 s2).length = 9 := by
  simp [cellBlock, PvsNP.CellDag.cellDag_size]

theorem layerGates_length (t ℓ : ℕ) : (layerGates t ℓ).length = 9 * width t := by
  simp [layerGates, cellBlock_length, List.length_flatMap,
    List.sum_replicate, width, Nat.mul_comm]

/-- **验收 2（核心）：门数 = `9 · t · (2t+1)`。** -/
theorem fullDag_size (t : ℕ) : (fullDag t).gates.length = 9 * t * (2 * t + 1) := by
  simp [fullDag, List.length_flatMap, layerGates_length,
    List.sum_replicate, width, Nat.mul_comm, Nat.mul_left_comm]

/-- **与 A20 的 `spaceTimeSize` 对齐**（逐字相等，不是「约等于」）。 -/
theorem fullDag_size_eq (t : ℕ) : (fullDag t).gates.length = spaceTimeSize t := by
  rw [fullDag_size, spaceTimeSize_closed]

/-! ## §4 硬规则：一格都没有常值门 -/

theorem cellBlock_kind (off : ℕ) (s0 s1 s2 : Src) (g : DGate) :
    (rewireGate off s0 s1 s2 g).kind = g.kind := rfl

theorem cellBlock_no_const (off : ℕ) (s0 s1 s2 : Src) :
    (cellBlock off s0 s1 s2).all (fun g => !PvsNP.CellDag.isConst g.kind) = true := by
  rw [cellBlock, List.all_map]
  simpa [cellBlock_kind] using PvsNP.CellDag.cellDag_no_const

theorem all_flatMap_of {α : Type} {p : DGate → Bool} {l : List α} {f : α → List DGate}
    (h : ∀ x ∈ l, (f x).all p = true) : (l.flatMap f).all p = true := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [List.flatMap_cons, List.all_append, h x (by simp),
        ih (fun y hy => h y (by simp [hy]))]
      rfl

theorem layerGates_no_const (t ℓ : ℕ) :
    (layerGates t ℓ).all (fun g => !PvsNP.CellDag.isConst g.kind) = true :=
  all_flatMap_of (fun i _ => cellBlock_no_const _ _ _ _)

/-- **没有常值门**：整张图一道 `const` 都没有（`cellAt` 不可能被钉进常值门）。 -/
theorem fullDag_no_const (t : ℕ) :
    (fullDag t).gates.all (fun g => !PvsNP.CellDag.isConst g.kind) = true :=
  all_flatMap_of (fun ℓ _ => layerGates_no_const t ℓ)

/-! ## §5 布线：门源严格向后（`t=1,2` 逐门机检） -/

/-- `t=1`：27 门逐门核对，每条 `gate j` 都 `j < 自身下标`。 -/
theorem fullDag_edges_ok_one :
    PvsNP.CellDag.dagEdgesOK (fullDag 1).gates = true := by decide

/-- `t=2`：90 门逐门核对。 -/
theorem fullDag_edges_ok_two :
    PvsNP.CellDag.dagEdgesOK (fullDag 2).gates = true := by decide

/-! ## §6 输入：`demo` 的真实时空边界数据 -/

/-- 输入编号 `i` 处的位：
`i < 2t+1` → 时刻 0 的第 `i` 格；否则该层（`2t+2` 位：`2t+1` 位头 one-hot + 1 位停机）。 -/
def inpAt (t : ℕ) (i : ℕ) : Bool :=
  if i < width t then cellAt demo demoCfg 0 (posAt t i)
  else
    let k := i - width t
    let ℓ := k / (width t + 1)
    let r := k % (width t + 1)
    if r < width t then decide (headAt demo demoCfg ℓ = posAt t r)
    else decide (demo.halted (demo.run ℓ demoCfg))

/-- 第 `t` 层第 `j` 格的输出门下标。 -/
def cellOutIdx (t j : ℕ) : ℕ := (t - 1) * width t * 9 + j * 9 + 8

/-- 投影：整图求值后在第 `t` 层第 `j` 格的输出门处读数。 -/
def rowOut (t j : ℕ) : Option Bool :=
  (DagModel.evalList (inpAt t) [] (fullDag t).gates).bind
    (fun vs => vs[cellOutIdx t j]?)

/-! ## §7 验收 3：整行求值（`t=1`、`t=2` 具体点） -/

/-- **验收 3a（`t=1`，3 格整行）**：第 1 层三格 = `cellAt 1 (-1), cellAt 1 0, cellAt 1 1`。 -/
theorem fullDag_row_one :
    rowOut 1 0 = some (cellAt demo demoCfg 1 (-1)) ∧
    rowOut 1 1 = some (cellAt demo demoCfg 1 0) ∧
    rowOut 1 2 = some (cellAt demo demoCfg 1 1) := by decide

/-- **验收 3b（`t=2`，5 格整行）**：第 2 层五格 = `cellAt 2 (-2) .. cellAt 2 2`。 -/
theorem fullDag_row_two :
    rowOut 2 0 = some (cellAt demo demoCfg 2 (-2)) ∧
    rowOut 2 1 = some (cellAt demo demoCfg 2 (-1)) ∧
    rowOut 2 2 = some (cellAt demo demoCfg 2 0) ∧
    rowOut 2 3 = some (cellAt demo demoCfg 2 1) ∧
    rowOut 2 4 = some (cellAt demo demoCfg 2 2) := by decide

/-! ## §8 数字 -/

-- 门数：27 / 90 / 189，与 9t(2t+1) 逐列相等
#eval [(fullDag 1).gates.length, (fullDag 2).gates.length, (fullDag 3).gates.length]
#eval [9 * 1 * (2 * 1 + 1), 9 * 2 * (2 * 2 + 1), 9 * 3 * (2 * 3 + 1)]
-- 每格 9 门 × 每层格数 × 层数 = 总门数（t = 2 逐项）
#eval (9 * width 2, 9 * width 2 * 2, (fullDag 2).gates.length)
-- 整行读数（t = 1 三格、t = 2 五格）对照 cellAt
#eval [rowOut 1 0, rowOut 1 1, rowOut 1 2]
#eval [cellAt demo demoCfg 1 (-1), cellAt demo demoCfg 1 0, cellAt demo demoCfg 1 1]
#eval [rowOut 2 0, rowOut 2 1, rowOut 2 2, rowOut 2 3, rowOut 2 4]
#eval [cellAt demo demoCfg 2 (-2), cellAt demo demoCfg 2 (-1), cellAt demo demoCfg 2 0,
        cellAt demo demoCfg 2 1, cellAt demo demoCfg 2 2]

theorem twentyseven_ne_nine : (27 : ℕ) ≠ 9 := by decide
theorem oneeightyine_ne_ninety : (189 : ℕ) ≠ 90 := by decide
theorem sizes_123 : [(fullDag 1).gates.length, (fullDag 2).gates.length,
    (fullDag 3).gates.length] = [27, 90, 189] := by
  rw [fullDag_size 1, fullDag_size 2, fullDag_size 3]

end PvsNP.SpaceTimeDagFull

#print axioms PvsNP.SpaceTimeDagFull.fullDag_size
#print axioms PvsNP.SpaceTimeDagFull.fullDag_size_eq
#print axioms PvsNP.SpaceTimeDagFull.fullDag_no_const
#print axioms PvsNP.SpaceTimeDagFull.fullDag_edges_ok_one
#print axioms PvsNP.SpaceTimeDagFull.fullDag_edges_ok_two
#print axioms PvsNP.SpaceTimeDagFull.fullDag_row_one
#print axioms PvsNP.SpaceTimeDagFull.fullDag_row_two
#print axioms PvsNP.SpaceTimeDagFull.sizes_123
