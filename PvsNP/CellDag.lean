/-
A24 · 把 9 门真造出来：单格的 `cellDag`（有输入位，不是查找表）

## 本卡做了什么（5 行）
1. **造表（验收 1）**：`cellDag` 是 9 门 DAG，门型序列恰为
   `[not, not, and, and, or, not, and, and, or]`（`cellDag_kinds`，与 A22 的 `perCellGates` 逐门相等），
   规模 9（`cellDag_size`）。
2. **没有常值门（硬规则）**：`cellDag.gates` 里**一个 `const` 门都没有**（`cellDag_no_const`）；
   所有输入都是 `Src.var 0/1/2`（上一时刻：同格符号 `c`、头在本格 `heq`、停机 `halt`）
   或 `Src.gate j` 且 `j < i`（`cellDag_edges_ok`，逐门 `decide`）。**没有任何门看到当前时刻的值。**
3. **算得对（验收 2）**：`cellDag_eval`：对任意三位输入，输出
   `if halt then c else if heq then ¬c else c`；再证
   `cellAt_succ_demo`（`demo` 机 δ 写 `¬头格`）与 `cellDag_value`：
   把 `t` 时刻的 `(cellAt t p, headAt t = p, halted)` 喂进去，输出**恰是** `cellAt (t+1) p`。
   对**任意 `t`、任意 `p`** 成立（不是只 t=1）。
4. **规模/步数数字**：9 门 ⇒ `eval_time_le` 的 `n+1` 给出 10 步；
   `dagEval_nine_ten` 在 `DagEval` 上对 9 门表 `run 10` 落到 `done (value)`；证 `9 ≠ 10`、`10 ≠ 19`。
5. **诚实边界（重要）**：`DagEval.Dag`（A21 的求值机所用的结构）**没有输入变量槽**：
   门的输入只能是更小下标的门，最小下标门的 `arity = 0` ⇒ 必是常值门 ⇒ 任何 9 门
   `DagEval.Dag` 只能算一个常数。要照字面把 `value (cellDag t p) = cellAt t p` 塞进
   `DagEval`，就必须让第 0/1/2 门当 `cellAt`/`heq`/`halt` 的常值输入位——正是 A23 被禁的
   「常值门查找表」。所以本卡的 9 门真布线放在**有 `Src.var` 输入的 `DagModel.Dag`** 里，
   `DagEval` 那侧只保留「9 门 ⇒ 10 步」的机器数字（用无输入的 9 门常量表，明示其值只能是常数，
   `cellAt_not_const` 说明这样的常数表不可能等于 `cellAt`）。
   一句话：**不是「某门需要当前时刻的值」，而是 `DagEval.Dag` 根本没有输入槽；有输入槽的
   模型（`DagModel.Dag`）里 9 门布线已经做出来了。**

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SpaceTimeBridge
import PvsNP.GateAlphabet
import PvsNP.DagEval

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.CellDag

open PvsNP
open PvsNP.DagModel
open PvsNP.SpaceTime
open PvsNP.GateAlphabet

/-! ## §1 9 门表：输入 = 上一时刻的三位（同格 / 头在本格 / 停机） -/

/-- 三位输入：`0 ↦ 上一刻同格符号 c`，`1 ↦ 头是否在本格 heq`，`2 ↦ 停机 halt`。
    **只有这三个名字，没有任何常数位。** -/
def prevBits (c heq halt : Bool) : Fin 3 → Bool
  | ⟨0, _⟩ => c
  | ⟨1, _⟩ => heq
  | ⟨2, _⟩ => halt
  | _ => false

/-- 单格 DAG：9 门，门型 `not, not, and, and, or, not, and, and, or`。
    第 0 门 `w = ¬c`；第 1–4 门是 `inner = (heq ∧ w) ∨ (¬heq ∧ c)`；
    第 5–8 门是 `out = (halt ∧ c) ∨ (¬halt ∧ inner)`。
    所有 `gate j` 引用都满足 `j < 自身下标`；无 `const` 门。 -/
def cellDag : Dag where
  gates :=
    [ { kind := .not, l := .var 0, r := .var 0 }        -- 0: w = ¬c
    , { kind := .not, l := .var 1, r := .var 1 }        -- 1: ¬heq
    , { kind := .and, l := .var 1, r := .gate 0 }       -- 2: heq ∧ w
    , { kind := .and, l := .gate 1, r := .var 0 }       -- 3: ¬heq ∧ c
    , { kind := .or,  l := .gate 2, r := .gate 3 }      -- 4: inner
    , { kind := .not, l := .var 2, r := .var 2 }        -- 5: ¬halt
    , { kind := .and, l := .var 2, r := .var 0 }        -- 6: halt ∧ c
    , { kind := .and, l := .gate 5, r := .gate 4 }      -- 7: ¬halt ∧ inner
    , { kind := .or,  l := .gate 6, r := .gate 7 } ]    -- 8: out

/-- **验收 1：9 门。** -/
theorem cellDag_size : cellDag.gates.length = 9 := rfl

/-- **门型序列逐门对上 A22 的 `perCellGates`**（`[not,not,and,and,or,not,and,and,or]`）。 -/
theorem cellDag_kinds :
    cellDag.gates.map (fun g => kindToTy g.kind) = perCellGates := rfl

/-! ## §2 硬规则：无 `const` 门，所有边严格向后 -/

/-- 门型是不是 `const`。 -/
def isConst : GKind → Bool
  | .const _ => true
  | _ => false

/-- **没有常值门**：9 门里一个 `const` 都没有（`cellAt` 的值不可能被塞进常值门）。 -/
theorem cellDag_no_const : cellDag.gates.all (fun g => !isConst g.kind) = true := by decide

/-- 源是不是合法（`gate j` 要求 `j < 自身下标 i`；`var` 永远合法）。 -/
def srcOK (i : ℕ) : Src → Bool
  | .var _ => true
  | .gate j => j < i

/-- 单门在本下标 `i` 处是否所有输入都严格向后。 -/
def gateOK (i : ℕ) : DGate → Bool
  | ⟨.const _, _, _⟩ => true
  | ⟨.not, l, _⟩ => srcOK i l
  | ⟨.and, l, r⟩ => srcOK i l && srcOK i r
  | ⟨.or, l, r⟩ => srcOK i l && srcOK i r

/-- 整表检查：逐门（带下标）核对「输入下标严格小于自身」。 -/
def dagEdgesOK (gs : List DGate) : Bool :=
  gs.zipIdx.all (fun p => gateOK p.2 p.1)

/-- **每条边都指向更小下标**（9 门逐门 `decide`，不是抽一个门抽查）。 -/
theorem cellDag_edges_ok : dagEdgesOK cellDag.gates = true := by decide

/-! ## §3 语义：三输入选择器，且 = `cellAt` 的下一时刻 -/

/-- **验收 2a：对任意三位输入，输出 = `if halt then c else if heq then ¬c else c`。** -/
theorem cellDag_eval (c heq halt : Bool) :
    cellDag.evalFin (n := 3) (prevBits c heq halt) =
      some (if halt then c else if heq then !c else c) := by
  cases c <;> cases heq <;> cases halt <;> rfl

/-- **验收 2b（`demo` 机的一步局部规则）**：δ 写符号 = `¬` 头格符号，故
    `cellAt (t+1) p = if halted then cellAt t p else if headAt t = p then ¬(cellAt t p) else cellAt t p`。
    **对任意 `t`、任意 `p`。** -/
theorem cellAt_succ_demo (t : ℕ) (p : ℤ) :
    cellAt demo demoCfg (t + 1) p =
      if demo.halted (demo.run t demoCfg) then cellAt demo demoCfg t p
      else if headAt demo demoCfg t = p then !cellAt demo demoCfg t p
      else cellAt demo demoCfg t p := by
  rw [cell_local]
  by_cases hh : demo.halted (demo.run t demoCfg)
  · simp [hh]
  · by_cases hp : headAt demo demoCfg t = p
    · have hcell : cellAt demo demoCfg t p = (demo.run t demoCfg).head := by
        have h0 : p - headAt demo demoCfg t = 0 := by rw [hp]; ring
        simp [cellAt, h0, cellRel]
      have hw : writeSym demo (demo.run t demoCfg) = !(demo.run t demoCfg).head := rfl
      rw [hw, hcell]
    · simp [hh, hp]

/-- **验收 2（核心）：`cellDag` 的值 = `cellAt` 的下一时刻。**
    输入全是上一时刻的位：同格符号、头在本格、是否停机。对**任意 `t`、任意 `p`** 成立。 -/
theorem cellDag_value (t : ℕ) (p : ℤ) :
    cellDag.evalFin
        (prevBits (cellAt demo demoCfg t p)
          (decide (headAt demo demoCfg t = p))
          (decide (demo.halted (demo.run t demoCfg)))) =
      some (cellAt demo demoCfg (t + 1) p) := by
  rw [cellDag_eval, cellAt_succ_demo]
  by_cases hh : demo.halted (demo.run t demoCfg)
  · simp [hh]
  · by_cases hp : headAt demo demoCfg t = p
    · simp [hh, hp]
    · simp [hh, hp]

/-! ## §4 机器侧数字：9 门 ⇒ 10 步（`eval_time_le` 的 `n+1`） -/

/-- **验收 3：9 门表的求值恰在第 `10 = 9 + 1` 步落到 `done (value)`**（A21 的 `eval_time_le`）。
    ⚠️ 这是 `DagEval.Dag`（无输入槽）上的 9 门表：它的值只能是常数（见 §5），
    与 `cellAt` 的布线是 §1–§3 的 `cellDag`（`DagModel.Dag`，有输入位）。 -/
theorem dagEval_nine_ten :
    ((PvsNP.DagEval.evalTM (PvsNP.DagEval.chainDag 9)).run 10
        ((PvsNP.DagEval.evalTM (PvsNP.DagEval.chainDag 9)).init [])).state =
      PvsNP.DagEval.EvalQ.done (PvsNP.DagEval.value (PvsNP.DagEval.chainDag 9)) := by
  have h := PvsNP.DagEval.run_done_state (PvsNP.DagEval.chainDag 9) ([] : List Bool)
  rw [PvsNP.DagEval.chainDag_n] at h
  simpa using h

/-! ## §5 诚实边界：为什么不能在 `DagEval.Dag` 里写 `value = cellAt t p` -/

/-- `t = 0`、`p = 0` 的格：头格，符号 `false`。 -/
theorem cellAt_zero_zero : cellAt demo demoCfg 0 0 = false := by decide

/-- `t = 0`、`p = -1` 的格：左一格，符号 `true`。 -/
theorem cellAt_zero_neg_one : cellAt demo demoCfg 0 (-1) = true := by decide

/-- **同一时刻不同格的值不同**：所以任何「无输入、值唯一」的电路（`DagEval.Dag` 的 9 门表
    只能是这种）**不可能**同时等于 `cellAt 0 0` 与 `cellAt 0 (-1)`。
    要修，只能给门加输入槽（本卡用 `DagModel.Dag` 的 `Src.var`），而不是把值钉进常值门。 -/
theorem cellAt_not_const : cellAt demo demoCfg 0 0 ≠ cellAt demo demoCfg 0 (-1) := by
  rw [cellAt_zero_zero, cellAt_zero_neg_one]
  exact Bool.noConfusion

/-! ## §6 数字 -/

-- 9 门、门型序列、无 const、边全向后
#eval cellDag.gates.length
#eval cellDag.gates.map (fun g => kindToTy g.kind)
#eval cellDag.gates.all (fun g => !isConst g.kind)
#eval dagEdgesOK cellDag.gates

-- 三输入真值表（8 行）：与 `if halt then c else if heq then ¬c else c` 逐行对照
def allBits3 : List (Bool × Bool × Bool) :=
  ([false, true].product ([false, true].product [false, true])).map
    (fun p => (p.1, p.2.1, p.2.2))

#eval allBits3.map (fun p => (p.1, p.2.1, p.2.2, cellDag.evalFin (prevBits p.1 p.2.1 p.2.2)))

-- 具体一格：t=0, p=0（头格，false，heq=true，未停机）⇒ 下一时刻应为 ¬false = true
#eval (cellAt demo demoCfg 0 0, decide (headAt demo demoCfg 0 = 0),
        decide (demo.halted (demo.run 0 demoCfg)))
#eval cellDag.evalFin (prevBits (cellAt demo demoCfg 0 0) (decide (headAt demo demoCfg 0 = 0))
        (decide (demo.halted (demo.run 0 demoCfg))))
#eval cellAt demo demoCfg 1 0

-- DagEval 侧：9 门常量表 10 步的值
#eval PvsNP.DagEval.value (PvsNP.DagEval.chainDag 9)

theorem nine_ne_ten : (9 : ℕ) ≠ 10 := by decide
theorem ten_ne_nineteen : (10 : ℕ) ≠ 19 := by decide

end PvsNP.CellDag

#print axioms PvsNP.CellDag.cellDag_size
#print axioms PvsNP.CellDag.cellDag_kinds
#print axioms PvsNP.CellDag.cellDag_no_const
#print axioms PvsNP.CellDag.cellDag_edges_ok
#print axioms PvsNP.CellDag.cellDag_eval
#print axioms PvsNP.CellDag.cellAt_succ_demo
#print axioms PvsNP.CellDag.cellDag_value
#print axioms PvsNP.CellDag.dagEval_nine_ten
#print axioms PvsNP.CellDag.cellAt_not_const
#print axioms PvsNP.CellDag.nine_ne_ten
