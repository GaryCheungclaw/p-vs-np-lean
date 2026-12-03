/-
A22 · 门字母表与描述长度

1. **有限字母表**（验收 1）：`stepGate` 只用 `not / and / or`；把用到的门型加上一个
   （本图未用的）`konst` 显式列成归纳类型 `GateTy`，证 `Fintype` 与
   `Fintype.card GateTy = 4`（真数字，不是 `≤`），于是 `Nat.log2 4 = 2`：每门类型恰 2 位。
2. **9 门逐门核对**（验收 2）：`perCellGates` 按 `stepGate` 的实际顺序列出 9 个门型
   （1 个 not 求写符号 + 两级 2:1 选择器），长度仍是 9（没有多出门）；
   `stepGate_kinds` 把 `stepGate.gates` 的 kind 逐门翻成 `GateTy`，与 `perCellGates` 相等。
3. **描述长度**（验收 3）：`descBits t = 门数 × 每门位数`，显式和式：
   `= spaceTimeSize t * (log2 (card GateTy) + 2 * (log2 (spaceTimeSize t) + 1))`
   = 类型位 `2` + 每个输入边下标 `log2 N + 1` 位（`N = spaceTimeSize t`，每门 arity ≤ 2）。
   拓扑序不存（下标递增），加法常数项 = 0。
4. **数字**：`#eval` 给出 `card = 4`、`spaceTimeSize 1 = 27`、每门 12 位、`descBits 1 = 324`；
   证 `(27:ℕ) ≠ 9`、`(9:ℕ) ≠ 19`。

诚实边界：只做「门类型来自有限字母表 + 下标编码」的比特账；不声称压缩/最优编码，
也不再改门数（每格恰 9 门，见 `stepGate_has_nine` 与 `spaceTimeSize_counts_nine`）。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SpaceTimeCompact

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace PvsNP.GateAlphabet

open PvsNP
open PvsNP.DagModel
open PvsNP.SpaceTime
open PvsNP.SpaceTimeCompact

/-! ## §1 门字母表：`stepGate` 用到的门型（+ 一个未用的 `konst`） -/

/-- 门类型字母表。`konst` 在本时空图里没用上，但列进来才有「常量门」这个名字位置；
真正用到的只有 `not / and / or` 三种。 -/
inductive GateTy where
  | konst
  | not
  | and
  | or
  deriving DecidableEq, Repr

/-- 显式有限性：字母表就是这四个元素。 -/
instance : Fintype GateTy where
  elems := {.konst, .not, .and, .or}
  complete := by intro x; cases x <;> simp

/-- **验收 1（核心）：字母表大小是真数字 4。** -/
theorem card_GateTy : Fintype.card GateTy = 4 := by decide

/-- `log2 4 = 2`：每门类型恰 2 位，无小数余量。 -/
theorem log2_card_GateTy : Nat.log2 (Fintype.card GateTy) = 2 := by decide

/-- 把 `DagModel.GKind` 翻成字母表元素（`const _` 归到 `konst`）。 -/
def kindToTy : GKind → GateTy
  | .const _ => .konst
  | .not => .not
  | .and => .and
  | .or => .or

/-! ## §2 每格 9 门用的门型不超过字母表（逐门核对） -/

/-- 按 `stepGate` 的实际顺序列出的 9 个门型：1 个 `not`（求写符号 `¬c`）+
   两级 2:1 选择器的 8 门（`not, and, and, or` 与 `not, and, and, or`）。 -/
def perCellGates : List GateTy :=
  [.not, .not, .and, .and, .or, .not, .and, .and, .or]

/-- 门数仍是 9：没有悄悄多出第 10 门。 -/
theorem perCellGates_length : perCellGates.length = 9 := rfl

/-- 第 `i` 个门用的门型（9 个槽位）。 -/
def gateTy (i : Fin 9) : GateTy := perCellGates[i.val]'(by simp [perCellGates])

/-- **验收 2（核心）：每个门的类型都在字母表里**（`Finset.univ` 就是全字母表）。 -/
theorem gate_uses_alphabet (i : Fin 9) :
    gateTy i ∈ (Finset.univ : Finset GateTy) :=
  Finset.mem_univ _

/-- 逐门核对（顺序与 `stepGate.gates` 一致）：0..8 分别是
    `not, not, and, and, or, not, and, and, or`。 -/
theorem gateTy_values :
    [gateTy 0, gateTy 1, gateTy 2, gateTy 3, gateTy 4,
     gateTy 5, gateTy 6, gateTy 7, gateTy 8] = perCellGates := rfl

theorem gateTy_0 : gateTy 0 = .not := rfl
theorem gateTy_1 : gateTy 1 = .not := rfl
theorem gateTy_2 : gateTy 2 = .and := rfl
theorem gateTy_3 : gateTy 3 = .and := rfl
theorem gateTy_4 : gateTy 4 = .or := rfl
theorem gateTy_5 : gateTy 5 = .not := rfl
theorem gateTy_6 : gateTy 6 = .and := rfl
theorem gateTy_7 : gateTy 7 = .and := rfl
theorem gateTy_8 : gateTy 8 = .or := rfl

/-- **与真门表对接**：`stepGate.gates` 的 9 个 kind 逐个翻成 `GateTy` 后 = `perCellGates`。
    （`stepGate` 只用到了 `.not / .and / .or`，没有第 10 个门。） -/
theorem stepGate_kinds :
    stepGate.gates.map (fun g => kindToTy g.kind) = perCellGates := rfl

/-- 原门表的门数是 9（引用 A15）。 -/
theorem stepGate_has_nine : stepGate.gates.length = 9 := stepGate_size

/-- 整图门数仍是「每格 9 门」的口径，没有多出来：
    `spaceTimeSize t = 9 · t · (2t+1)`。 -/
theorem spaceTimeSize_counts_nine (t : ℕ) :
    spaceTimeSize t = 9 * t * (2 * t + 1) := spaceTimeSize_closed t

/-! ## §3 描述长度：门数 × 每门位数（显式和式） -/

/-- 每门类型位数：`log2 (card GateTy) = 2`。 -/
def typeBits : ℕ := Nat.log2 (Fintype.card GateTy)

/-- 一个输入边下标（`< N`）的位数：`log2 N + 1`（够用，见 `index_fits`）。 -/
def indexBits (N : ℕ) : ℕ := Nat.log2 N + 1

/-- 每门位数：类型位 + 两条边（arity ≤ 2）。 -/
def perGateBits (N : ℕ) : ℕ := typeBits + 2 * indexBits N

/-- 描述比特数 = 门数 × 每门位数。 -/
def descBits (t : ℕ) : ℕ := spaceTimeSize t * perGateBits (spaceTimeSize t)

/-- 下标 `< N` 用 `log2 N + 1` 位一定装得下（`N ≠ 0`）。 -/
theorem index_fits (N i : ℕ) (hN : N ≠ 0) (hi : i < N) :
    i < 2 ^ (Nat.log2 N + 1) := by
  have h := (Nat.log2_eq_iff hN).mp rfl
  exact Nat.lt_trans hi h.2

/-- **验收 3（核心）：描述长度显式和式。**
    门数 `spaceTimeSize t` ×（类型 `log2 (card GateTy)` + 边 `2 * (log2 N + 1)`），加法常数 0。 -/
theorem desc_length (t : ℕ) :
    descBits t
      = spaceTimeSize t *
          (Nat.log2 (Fintype.card GateTy) + 2 * (Nat.log2 (spaceTimeSize t) + 1)) := by
  rw [descBits, perGateBits, indexBits, typeBits]

/-- 拆开写：类型位合计 + 边位合计，常数项 = 0。 -/
theorem desc_length_expanded (t : ℕ) :
    descBits t = spaceTimeSize t * 2 +
      spaceTimeSize t * (2 * (Nat.log2 (spaceTimeSize t) + 1)) := by
  rw [desc_length, log2_card_GateTy]
  ring

/-- 每门位数的显式值：`2 + 2·(log2 N + 1)`。 -/
theorem perGateBits_eq (N : ℕ) :
    perGateBits N = 2 + 2 * (Nat.log2 N + 1) := by
  simp [perGateBits, typeBits, indexBits, log2_card_GateTy]

/-! ## §4 数字 -/

-- 字母表大小、t=1 的规模、每门位数、总描述位数
#eval (Fintype.card GateTy, spaceTimeSize 1, perGateBits (spaceTimeSize 1),
        descBits 1)

/-- `t = 1`：27 格门 × 每门 12 位 = 324 位。 -/
theorem descBits_one : descBits 1 = 324 := by decide

/-- **数字对照：`27 ≠ 9`**（每格门数是 9，`t=1` 总门数是 27，不能混）。 -/
theorem twentyseven_ne_nine : (27 : ℕ) ≠ 9 := by decide

/-- **数字对照：`9 ≠ 19`**（新口径每格 9 门，旧口径 19 门）。 -/
theorem nine_ne_nineteen : (9 : ℕ) ≠ 19 := by decide

end PvsNP.GateAlphabet

#print axioms PvsNP.GateAlphabet.card_GateTy
#print axioms PvsNP.GateAlphabet.gate_uses_alphabet
#print axioms PvsNP.GateAlphabet.stepGate_kinds
#print axioms PvsNP.GateAlphabet.index_fits
#print axioms PvsNP.GateAlphabet.desc_length
#print axioms PvsNP.GateAlphabet.descBits_one
