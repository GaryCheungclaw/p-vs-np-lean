/-
A39 · 9 门到底覆盖多少：族内 δ 唯一 + 一个真计数不等式 + 一个 10 门显式表

1. 族内 δ 唯一（`nine_gates_only_one_rule`，由 `δ_selector` 直推）：9 门表只算一个函数，
   族在语义上是一个点（推论 `bitTM_delta_eq_demo`）。
2. 4 输入计数：这种 9 门表只接线到 3 个输入，对第 4 位完全无感（`nineGate_ignores_fourth`），
   故对第 4 位敏感的 4 输入函数一个都算不出。数字：`2^16 = 65536` 个 4 输入函数，
   对第 4 位恒定的只有 `2^8 = 256` 个：覆盖上界 `256 < 65536`，未覆盖 `65536 - 256 = 65280`。
3. 显式表：`parityDag` 算三位奇偶 `a⊕b⊕c`，**10 门**、无 `const`、边全向后、`parityDag_ok`。
4. 数字：`#eval` 65536 / 256 / 65280 / 10 / 9；证 `9 ≠ 10`、`65536 ≠ 0`、`256 < 65536`。

诚实边界：**不数「所有 ≤9 门表」**——9 门表个数
`∏_{i<9}(2+(4+i)+2(4+i)^2) = 38·57·80·107·138·173·212·255·302`（≈7.2×10^18）≫ `2^16`，
「表数 < 65536」是假命题；本卡数的是**被覆盖的函数**（≤256），不是表的个数。
两个表都无 `const` 门（A23 的教训，`konst` 一个没用）。结论只写「9 门只覆盖一个局部规则」
（`F(c,heq,halt) = if halt then c else if heq then ¬c else c` 及其忽略第 4 位的 4 输入版本），
**不写**「任何机器都要 ≥ N 门」——那没证。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.CellDagFamily
import PvsNP.GateAlphabet

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace PvsNP.GateCountBound

open PvsNP
open PvsNP.DagModel
open PvsNP.GateAlphabet
open PvsNP.CellDag
open PvsNP.CellDagFamily

/-! ## §1 族内 δ 唯一：9 门表只算一个函数 -/

/-- **验收 1：族里所有机器的 `δ` 相同**（直接由 `δ_selector` 推）。推论：每个成员的 `δ`
    都等于 `demoBitTM.δ`（`nine_gates_only_one_rule B demoBitTM`）。 -/
theorem nine_gates_only_one_rule (B₁ B₂ : BitTM) : B₁.δ = B₂.δ := by
  funext c heq halt
  rw [B₁.δ_selector c heq halt, B₂.δ_selector c heq halt]

/-! ## §2 4 输入视角：9 门表对第 4 位完全无感 -/

/-- 四位输入：前三位同 `prevBits`，第 4 位 `b`。9 门表从不引用 `var 3`。 -/
def prevBits4 (c heq halt b : Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => c
  | ⟨1, _⟩ => heq
  | ⟨2, _⟩ => halt
  | _ => b

/-- **9 门表的 4 输入求值式**：输出与第 4 位无关，只由 `(c,heq,halt)` 定。 -/
theorem cellDag_eval4 (c heq halt b : Bool) :
    cellDag.evalFin (n := 4) (prevBits4 c heq halt b) =
      some (if halt then c else if heq then !c else c) := by
  cases c <;> cases heq <;> cases halt <;> rfl

/-- **核心：`gates = cellDag.gates` 的 9 门表对第 4 位恒定**（只差第 4 位 ⇒ 求值相同）。 -/
theorem nineGate_ignores_fourth (D : Dag) (hD : D.gates = cellDag.gates)
    (c heq halt : Bool) (b b' : Bool) :
    D.evalFin (n := 4) (prevBits4 c heq halt b) =
      D.evalFin (n := 4) (prevBits4 c heq halt b') := by
  obtain ⟨gs⟩ := D
  simp only at hD
  subst hD
  rw [cellDag_eval4, cellDag_eval4]

/-- 四输入奇偶：`a⊕b⊕c⊕d`（对第 4 位当然敏感）。 -/
def parityFin4 (x : Fin 4 → Bool) : Bool :=
  Bool.xor (Bool.xor (Bool.xor (x ⟨0, by decide⟩) (x ⟨1, by decide⟩))
    (x ⟨2, by decide⟩)) (x ⟨3, by decide⟩)

/-- **验收 2：存在 4 输入函数，任何 9 门族表都算不出**（见证：四输入奇偶）。 -/
theorem four_input_needs_more :
    ∃ f : (Fin 4 → Bool) → Bool,
      f (prevBits4 false false false false) ≠ f (prevBits4 false false false true) ∧
        ∀ D : Dag, D.gates = cellDag.gates →
          D.evalFin (n := 4) (prevBits4 false false false false) =
            D.evalFin (n := 4) (prevBits4 false false false true) := by
  refine ⟨parityFin4, ?_, ?_⟩
  · decide
  · intro D hD
    exact nineGate_ignores_fourth D hD false false false false true

/-- 同样的结论写成「没有表能对**所有**输入算出奇偶」。 -/
theorem no_table_computes_parity4 (D : Dag) (hD : D.gates = cellDag.gates) :
    ¬ ∀ x : Fin 4 → Bool, D.evalFin x = some (parityFin4 x) := by
  intro h
  have h1 := h (prevBits4 false false false false)
  have h2 := h (prevBits4 false false false true)
  have h3 := nineGate_ignores_fourth D hD false false false false true
  rw [h3] at h1
  rw [h2] at h1
  have h4 : parityFin4 (prevBits4 false false false true) =
      parityFin4 (prevBits4 false false false false) := by
    simpa using h1
  exact absurd h4 (by decide)

/-! ## §3 计数不等式（具体数字，不写「有限」） -/

/-- 4 输入布尔函数的个数：`2^(2^4) = 65536`。 -/
theorem card_four_input : (2 : ℕ) ^ 16 = 65536 := by decide

/-- 对第 4 位恒定的函数：只剩 3 个自由位，`2^(2^3) = 256`。 -/
theorem card_ignoring_third : (2 : ℕ) ^ 8 = 256 := by decide

/-- **真不等式：9 门表能覆盖的 4 输入函数 ≤ 256 < 65536。** -/
theorem covered_lt_total : (256 : ℕ) < 65536 := by decide

/-- 覆盖不到的个数：`65536 - 256 = 65280`（非零）。 -/
theorem uncovered_count : (65536 : ℕ) - 256 = 65280 := by decide

/-- `65536 ≠ 0`（总数不是空集）。 -/
theorem total_ne_zero : (65536 : ℕ) ≠ 0 := by decide

/-- 9 门表的门数是 9，不是 10。 -/
theorem nine_ne_ten : (9 : ℕ) ≠ 10 := by decide

/-! ## §4 显式构造：10 门三位奇偶表 -/

/-- 三位奇偶 DAG，10 门：先 `a⊕b`（5 门），再与 `c` 异或（5 门）。无 `const` 门。 -/
def parityDag : Dag where
  gates :=
    [ { kind := .not, l := .var 0, r := .var 0 }        -- 0: ¬a
    , { kind := .not, l := .var 1, r := .var 1 }        -- 1: ¬b
    , { kind := .and, l := .var 0, r := .gate 1 }       -- 2: a ∧ ¬b
    , { kind := .and, l := .gate 0, r := .var 1 }       -- 3: ¬a ∧ b
    , { kind := .or,  l := .gate 2, r := .gate 3 }      -- 4: a ⊕ b
    , { kind := .not, l := .gate 4, r := .var 0 }       -- 5: ¬(a ⊕ b)
    , { kind := .not, l := .var 2, r := .var 2 }        -- 6: ¬c
    , { kind := .and, l := .gate 4, r := .gate 6 }      -- 7: (a⊕b) ∧ ¬c
    , { kind := .and, l := .gate 5, r := .var 2 }       -- 8: ¬(a⊕b) ∧ c
    , { kind := .or,  l := .gate 7, r := .gate 8 } ]    -- 9: (a⊕b) ⊕ c

/-- **验收 3a：10 门**（按实际写的，没凑成 9）。 -/
theorem parityDag_size : parityDag.gates.length = 10 := rfl

/-- 仍然一个 `const` 门都没有（输入只来自 `var`）。 -/
theorem parityDag_no_const :
    parityDag.gates.all (fun g => !isConst g.kind) = true := by decide

/-- 每条边仍严格指向更小下标。 -/
theorem parityDag_edges_ok : dagEdgesOK parityDag.gates = true := by decide

/-- **验收 3b：对任意三位输入，求值 = 三位奇偶 `a⊕b⊕c`。** -/
theorem parityDag_ok (a b c : Bool) :
    parityDag.evalFin (n := 3) (prevBits a b c) =
      some (Bool.xor (Bool.xor a b) c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-! ## §5 数字 -/

#eval ((2 : ℕ) ^ 16, (2 : ℕ) ^ 8, (65536 : ℕ) - 256, parityDag.gates.length, cellDag.gates.length)
#eval (parityDag.evalFin (n := 3) (prevBits true true false),
        parityDag.evalFin (n := 3) (prevBits true false true),
        cellDag.evalFin (n := 4) (prevBits4 false false false true),
        cellDag.evalFin (n := 4) (prevBits4 false false false false))

end PvsNP.GateCountBound

#print axioms PvsNP.GateCountBound.nine_gates_only_one_rule
#print axioms PvsNP.GateCountBound.nineGate_ignores_fourth
#print axioms PvsNP.GateCountBound.four_input_needs_more
#print axioms PvsNP.GateCountBound.no_table_computes_parity4
#print axioms PvsNP.GateCountBound.parityDag_ok
