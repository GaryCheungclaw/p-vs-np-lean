/-
A38 · 把 9 门子图从 `demo` 提升到「一位符号机器族」

## 本卡做了什么（6 行）
1. **族（验收 1）**：`BitTM` = 「一位符号 + 一个停机位」的局部写规则族：
   `δ : Bool → Bool → Bool → Bool`（输入 = 同格符号 `c`、头是否在本格 `heq`、是否停机 `halt`）。
   `demoBitTM` 是它的一个成员，且有 `demo_local_is_BitTM`：`demo` 的下一时刻格值
   **恰是** `demoBitTM.δ` 作用在 `(cellAt t p, headAt t = p, halted)` 上。
2. **参数化子图（验收 2）**：`cellDagGen B t p` 每个时空点一份拷贝，
   门型序列仍是 `[not,not,and,and,or,not,and,and,or]`（`cellDagGen_kinds`），规模 9
   （`cellDagGen_size`），无 `const` 门（`cellDagGen_no_const`），边全向后（`cellDagGen_edges_ok`）。
   `cellDagGen_eval`：对**任意三位输入**，求值 = `B.δ c heq halt`（不再提 `demo`）。
3. **特化（验收 3）**：`cellDag_is_gen : cellDag = cellDagGen demoBitTM`（定义即相等），
   并把 A24 的结论收回：`cellDag_value_via_gen` 仍给出 `= some (cellAt (t+1) p)`。旧结果没被推翻。
4. **数字**：`#eval` 9 门、`demo` 特化后的值；证 `9 ≠ 10`、`9 ≠ 12`、`10 ≠ 12`。
5. **诚实边界 1（一位符号）**：任意 `Γ` 要把符号编码成 `⌈log2 |Γ|⌉` 位、任意 `Q` 要把状态
   编码成多位；输入位一多，9 门就不成立（本卡不声称覆盖一般 TM，也不覆盖多位符号机）。
6. **诚实边界 2（δ 不全）**：本 9 门表（无 `const` 门）只算**一个**三输入函数
   `F(c,heq,halt) = if halt then c else if heq then ¬c else c`。所以 `BitTM` 只收
   「局部规则 ≡ F」的机器；`∃ f, ∀ B : BitTM, B.δ ≠ f`（`exists_delta_not_in_family`，取三位奇偶）
   说明**任意 δ 不在这张 9 门表的能力范围内**——要覆盖任意 δ 必须加门/加 `const`（被 A23 禁），
   本卡不做也不暗示。

## 与卡的偏差（报告单列）
- 卡上 `structure BitTM where δ : ...` 只有 `δ` 一个字段；这里多一个证明字段
  `δ_selector : ∀ c heq halt, δ c heq halt = F c heq halt`。原因见上文第 6 条：
  对任意 δ，`cellDagGen_value` 为**假**（表就只有 F 这一个函数），要「值 = B.δ」必须先要求 δ ≡ F。
- `cellDagGen B t p` 的表不随 `B/t/p` 变（`B` 只经 `δ`/`δ_selector` 进入语义），
  这是 25 分钟内能证的最大范围；注释不掩饰这点。

## `demo` 的 δ 和 `BitTM` 接口差在哪（如实记）
- `demo.δ : Bool → Bool → (Bool × Bool × Dir)`：吃（状态、头格符号），吐（新状态、写符号、移动方向）；
  状态会翻转（`!s`），头会左右走。
- `BitTM.δ : Bool → Bool → Bool → Bool`：吃（同格符号、头是否在此、是否停机），**只吐下一格的值**；
  没有状态、没有方向、没有移动。
- 两者能对上，全靠 `cell_local` + `writeSym`：`demo` 未停机时写符号恒为 `¬(头格符号)`，
  与状态无关；状态只通过 `halted` 影响「是否再写」。`demo_local_is_BitTM` 就是这个桥的机器版；
  若哪天 `demo` 的写符号依赖状态（例如 `δ s a = (!s, s, ...)`），桥就断，这条定理不再成立。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.CellDag
import PvsNP.SpaceTime

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.CellDagFamily

open PvsNP
open PvsNP.DagModel
open PvsNP.SpaceTime
open PvsNP.GateAlphabet
open PvsNP.CellDag

/-! ## §1 族定义：一位符号 + 一个停机位 -/

/-- 「一位符号机器」的局部写规则：输入 = 同格符号 `c`、头是否在本格 `heq`、是否停机 `halt`，
    输出 = 该格下一时刻的符号。**没有状态位、没有方向位**（见文件头「差在哪」）。
    第二个字段是能力边界：9 门表只能算这一个函数，所以族只收 `δ ≡ F` 的机器。 -/
structure BitTM where
  δ : Bool → Bool → Bool → Bool
  δ_selector : ∀ c heq halt,
    δ c heq halt = (if halt then c else if heq then !c else c)

/-- `demo` 对应的族成员：未停机且头在本格时写 `¬c`。 -/
def demoBitTM : BitTM where
  δ := fun c heq halt => if halt then c else if heq then !c else c
  δ_selector := fun _ _ _ => rfl

/-- 同一个函数的另一种写法（8 行真值表）：说明「族」在 δ 的**表示**上是真的多元素，
    接线/门数完全不变。 -/
def tableBitTM : BitTM where
  δ c heq halt :=
    match halt, c, heq with
    | true, c, _ => c
    | false, false, true => true
    | false, true, false => true
    | false, _, _ => false
  δ_selector := by
    intro c heq halt
    cases c <;> cases heq <;> cases halt <;> rfl

/-- 两个表示确实是同一个函数。 -/
theorem demoBitTM_eq_tableBitTM : demoBitTM.δ = tableBitTM.δ := by
  funext c heq halt
  cases c <;> cases heq <;> cases halt <;> rfl

/-! ## §2 参数化子图：`cellDagGen`，仍是那 9 种门 -/

/-- 任意时空点 `(t,p)` 的单格子图。表**不随 `B/t/p` 变**：9 门无 `const` 的表只有一个，
    所以「参数化」体现在语义侧（`B.δ` 由 `δ_selector` 换算），门表本身固定。
    这也是本卡的边界：要按 δ 换表就得加门，9 门做不到。 -/
def cellDagGen (_B : BitTM) (_t : ℕ) (_p : ℤ) : Dag := cellDag

/-- **验收 2：9 门**（对任意族成员、任意时空点）。 -/
theorem cellDagGen_size (B : BitTM) (t : ℕ) (p : ℤ) :
    (cellDagGen B t p).gates.length = 9 := rfl

/-- 门型序列还是 A22 的那 9 种，没有为通用性换表。 -/
theorem cellDagGen_kinds (B : BitTM) (t : ℕ) (p : ℤ) :
    (cellDagGen B t p).gates.map (fun g => kindToTy g.kind) = perCellGates := rfl

/-- 仍然一个 `const` 门都没有。 -/
theorem cellDagGen_no_const (B : BitTM) (t : ℕ) (p : ℤ) :
    (cellDagGen B t p).gates.all (fun g => !isConst g.kind) = true := by
  simpa only [cellDagGen] using cellDag_no_const

/-- 每条边仍严格指向更小下标。 -/
theorem cellDagGen_edges_ok (B : BitTM) (t : ℕ) (p : ℤ) :
    dagEdgesOK (cellDagGen B t p).gates = true := by
  simpa only [cellDagGen] using cellDag_edges_ok

/-- **验收 2（核心）：对任意族成员、任意三位输入，求值 = `B.δ`。**
    这里不提 `demo`：这是电路本身的性质。 -/
theorem cellDagGen_eval (B : BitTM) (t : ℕ) (p : ℤ) (c heq halt : Bool) :
    (cellDagGen B t p).evalFin (n := 3) (prevBits c heq halt) = some (B.δ c heq halt) := by
  show cellDag.evalFin (n := 3) (prevBits c heq halt) = some (B.δ c heq halt)
  rw [cellDag_eval, B.δ_selector c heq halt]

/-- 「值 = 机器 δ」在真实时空点上的形态（接 `SpaceTime` 的三位输入）。 -/
theorem cellDagGen_value (B : BitTM) (t : ℕ) (p : ℤ) :
    (cellDagGen B t p).evalFin (n := 3)
        (prevBits (cellAt demo demoCfg t p)
          (decide (headAt demo demoCfg t = p))
          (decide (demo.halted (demo.run t demoCfg)))) =
      some (B.δ (cellAt demo demoCfg t p)
        (decide (headAt demo demoCfg t = p))
        (decide (demo.halted (demo.run t demoCfg)))) :=
  cellDagGen_eval B t p _ _ _

/-! ## §3 `demo` 落在族里；A24 的结果作为特例收回 -/

/-- **`demo` 一致性（不许删的那条）**：`demo` 的下一时刻格值就是 `demoBitTM.δ` 的值。 -/
theorem demo_local_is_BitTM (t : ℕ) (p : ℤ) :
    cellAt demo demoCfg (t + 1) p =
      demoBitTM.δ (cellAt demo demoCfg t p)
        (decide (headAt demo demoCfg t = p))
        (decide (demo.halted (demo.run t demoCfg))) := by
  rw [cellAt_succ_demo]
  by_cases hh : demo.halted (demo.run t demoCfg)
  · simp [demoBitTM, hh]
  · by_cases hp : headAt demo demoCfg t = p
    · simp [demoBitTM, hh, hp]
    · simp [demoBitTM, hh, hp]

/-- **验收 3：A24 的 `cellDag` 就是 `cellDagGen demoBitTM`（对任意时空点）。** -/
theorem cellDag_is_gen (t : ℕ) (p : ℤ) : cellDag = cellDagGen demoBitTM t p := rfl

/-- A24 的结论作为特例收回：值仍等于 `cellAt (t+1) p`。 -/
theorem cellDag_value_via_gen (t : ℕ) (p : ℤ) :
    (cellDagGen demoBitTM t p).evalFin (n := 3)
        (prevBits (cellAt demo demoCfg t p)
          (decide (headAt demo demoCfg t = p))
          (decide (demo.halted (demo.run t demoCfg)))) =
      some (cellAt demo demoCfg (t + 1) p) := by
  rw [cellDagGen_value, ← demo_local_is_BitTM t p]

/-! ## §4 边界 2 的机检：任意 δ 不在族里 -/

/-- 三位奇偶（XOR 两次）不是任何 `BitTM` 的 δ：
    族内 δ 在 `(false,false,true)` 必须是 `false`（停机 ⇒ 保持），奇偶给 `true`。 -/
theorem exists_delta_not_in_family :
    ∃ f : Bool → Bool → Bool → Bool, ∀ B : BitTM, B.δ ≠ f := by
  refine ⟨fun c heq halt => Bool.xor (Bool.xor c heq) halt, ?_⟩
  intro B h
  have h1 : B.δ false false true = true := by rw [h]; decide
  have h2 : B.δ false false true = false := by rw [B.δ_selector false false true]; decide
  rw [h2] at h1
  exact Bool.noConfusion h1

/-- 本 9 门表在停机位上的输出就是「保持」：拿奇偶当 δ 立刻对不上。 -/
theorem cellDagGen_ne_parity (B : BitTM) :
    (cellDagGen B 0 0).evalFin (n := 3) (prevBits false false true)
      ≠ some (Bool.xor (Bool.xor false false) true) := by
  rw [cellDagGen_eval, B.δ_selector false false true]
  decide

/-! ## §5 数字 -/

#eval (cellDagGen demoBitTM 0 0).gates.length
#eval (cellDagGen tableBitTM 3 (-2)).gates.length
#eval (cellDagGen demoBitTM 0 0).gates.map (fun g => kindToTy g.kind)

-- demo 特化后的值：t=0,p=0（头格、false、未停机）⇒ true；与 A24 的 `cellAt 1 0` 一致
#eval (cellDagGen demoBitTM 0 0).evalFin
        (prevBits (cellAt demo demoCfg 0 0) (decide (headAt demo demoCfg 0 = 0))
          (decide (demo.halted (demo.run 0 demoCfg))))
#eval cellAt demo demoCfg 1 0
#eval demoBitTM.δ true false false
#eval tableBitTM.δ true false false

theorem nine_ne_ten : (9 : ℕ) ≠ 10 := by decide
theorem nine_ne_twelve : (9 : ℕ) ≠ 12 := by decide
theorem ten_ne_twelve : (10 : ℕ) ≠ 12 := by decide

end PvsNP.CellDagFamily

#print axioms PvsNP.CellDagFamily.cellDagGen_size
#print axioms PvsNP.CellDagFamily.cellDagGen_kinds
#print axioms PvsNP.CellDagFamily.cellDagGen_no_const
#print axioms PvsNP.CellDagFamily.cellDagGen_edges_ok
#print axioms PvsNP.CellDagFamily.cellDagGen_eval
#print axioms PvsNP.CellDagFamily.cellDagGen_value
#print axioms PvsNP.CellDagFamily.demo_local_is_BitTM
#print axioms PvsNP.CellDagFamily.cellDag_is_gen
#print axioms PvsNP.CellDagFamily.cellDag_value_via_gen
#print axioms PvsNP.CellDagFamily.exists_delta_not_in_family
#print axioms PvsNP.CellDagFamily.nine_ne_ten
