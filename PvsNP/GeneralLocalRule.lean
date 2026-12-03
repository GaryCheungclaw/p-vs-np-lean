/-
A40 · 一般 4 输入局部规则：每格门数的常数上界（显式，算出来）

## 本卡做了什么（6 行）
1. **任意 4 输入函数都有常数门数的表**（验收 1）：`anyRuleDag f` 是 4 层 Shannon 展开
   （与 16 行 minterm DNF 等价），对**任意** `f : Bool→Bool→Bool→Bool→Bool` 建图。
   叶子是 `Dag.const (f 在具体 4 位输入上的真值)`，也只有 16 个这样的叶子；
   没有任何门直接吃 `f` 的某条输出线（A23 的教训）。
2. **门数是真数字 106**（验收 2）：`anyRuleDag_size : gates.length = 106`（16 个叶子 +
   15 层选择 × 6 门），上界写 200 更宽；`#eval` 打印 106；`106 ≠ 9`。
3. **语义对**（验收 1 续）：`anyRuleDag_ok`：任意 4 位输入，求值 = `f a b c d`。
4. **接回多项式规模**（验收 3）：`perCell_const`（∃ C = 200，每格 ≤ C 门）+
   `size_still_poly`（每格 C 门 ⇒ 总门数 = C · t · (2t+1)，仍是 t 的多项式）。
5. **边界**：只证「每格门数 ≤ C（常数）」这一条；不声称 106 最优，不重证 A35 的模型，
   也不声称这张表能复现 A39 的奇偶下界（那条是「9 门不够」，本卡是「常数门够」）。
6. **数字**：`#eval` 106 / 200·1·3=600 / 2000 / 4200；证 `106 ≠ 9`、`200 ≠ 106`。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.CellDagFamily
import PvsNP.GateCountBound

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace PvsNP.GeneralLocalRule

open PvsNP
open PvsNP.DagModel

/-! ## §1 文字门：正/负文字，各 1/2 门（无 `const`） -/

/-- 第 `i` 位上的正/负文字：`true` 取 `x i`，`false` 取 `¬x i`。 -/
def litDag (i : ℕ) : Bool → Dag
  | true => Dag.var i
  | false => Dag.not (Dag.var i)

/-- 负文字门数 = 2（`var` 1 门 + `not` 1 门）。 -/
theorem litDag_size_false (i : ℕ) : (litDag i false).size = 2 := by
  show (Dag.not (Dag.var i)).size = 2
  rw [Dag.size_not, Dag.size_var]

/-- 正文字门数 = 1（`var` 就是 `and (var i) (var i)`）。 -/
theorem litDag_size_true (i : ℕ) : (litDag i true).size = 1 := by
  show (Dag.var i).size = 1
  exact Dag.size_var i

/-- 负文字求值：`¬x i`。 -/
theorem litDag_eval_false (i : ℕ) (x : ℕ → Bool) :
    (litDag i false).eval x = some (!x i) := by
  show (Dag.not (Dag.var i)).eval x = some (!x i)
  rw [Dag.eval_not _ x (Dag.eval_var i x)]

/-- 正文字求值：`x i`。 -/
theorem litDag_eval_true (i : ℕ) (x : ℕ → Bool) :
    (litDag i true).eval x = some (x i) := by
  show (Dag.var i).eval x = some (x i)
  rw [Dag.eval_var]

/-! ## §2 Shannon 一层：`(¬x_i ∧ D₀) ∨ (x_i ∧ D₁)` -/

/-- 一位选择：`x i = false` 走 `D₀`，`x i = true` 走 `D₁`。 -/
def sel (i : ℕ) (D₀ D₁ : Dag) : Dag :=
  Dag.or (Dag.and (litDag i false) D₀) (Dag.and (litDag i true) D₁)

/-- 一层选择的规模**恰好**是两边之和 + 6。 -/
theorem sel_size_eq (i : ℕ) (D₀ D₁ : Dag) :
    (sel i D₀ D₁).size = D₀.size + D₁.size + 6 := by
  unfold sel
  rw [Dag.size_or, Dag.size_and, Dag.size_and, litDag_size_false, litDag_size_true]
  ring

/-- 一层选择的语义：`if x i then D₁ 的值 else D₀ 的值`。 -/
theorem sel_eval (i : ℕ) (D₀ D₁ : Dag) (x : ℕ → Bool) {a b : Bool}
    (h₀ : D₀.eval x = some a) (h₁ : D₁.eval x = some b) :
    (sel i D₀ D₁).eval x = some (if x i then b else a) := by
  unfold sel
  rw [Dag.eval_or _ _ x
    (Dag.eval_and _ _ x (litDag_eval_false i x) h₀)
    (Dag.eval_and _ _ x (litDag_eval_true i x) h₁)]
  cases x i <;> simp

/-! ## §3 多层 Shannon：按变量表递归，门数恰好算得出来 -/

/-- 每层新增门的规模界：`sizeBound (n+1) = 2 · sizeBound n + 6`，`sizeBound 0 = 1`。 -/
def sizeBound : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 * sizeBound n + 6

/-- 按变量表 `is` 递归建图；`bs` 是已选定的前若干位真值（构造期就固定，不依赖输入）。 -/
def shannonDag : List ℕ → List Bool → (List Bool → Bool) → Dag
  | [], bs, g => Dag.const (g bs)
  | i :: is, bs, g =>
      sel i (shannonDag is (bs ++ [false]) g) (shannonDag is (bs ++ [true]) g)

/-- **规模恰好等于算出来的界**：`size = sizeBound is.length`（16 叶 + 15×6 = 106）。 -/
theorem shannonDag_size_eq (is : List ℕ) (bs : List Bool) (g : List Bool → Bool) :
    (shannonDag is bs g).size = sizeBound is.length := by
  induction is generalizing bs with
  | nil => rfl
  | cons i is ih =>
      show (sel i (shannonDag is (bs ++ [false]) g) (shannonDag is (bs ++ [true]) g)).size
        = sizeBound (is.length + 1)
      rw [sel_size_eq, ih, ih]
      simp only [sizeBound]
      ring

/-- `sizeBound 4` 算出来就是 106（不是符号 `O(1)`）。 -/
theorem sizeBound_four : sizeBound 4 = 106 := rfl

/-- **语义**：求值 = 把 4 位输入按 `is` 的顺序喂给 `g`（`bs` 前缀保留）。 -/
theorem shannonDag_eval (is : List ℕ) (bs : List Bool) (g : List Bool → Bool)
    (x : ℕ → Bool) :
    (shannonDag is bs g).eval x = some (g (bs ++ is.map (fun i => x i))) := by
  induction is generalizing bs with
  | nil => simp [shannonDag, Dag.eval_const]
  | cons i is ih =>
      show (sel i (shannonDag is (bs ++ [false]) g) (shannonDag is (bs ++ [true]) g)).eval x
        = some (g (bs ++ (i :: is).map (fun j => x j)))
      rw [sel_eval _ _ _ x (ih (bs ++ [false])) (ih (bs ++ [true]))]
      cases hx : x i <;> simp [hx]

/-! ## §4 `anyRuleDag`：4 层 Shannon 建出的表 -/

/-- 取第 `k` 位（越界读 `false`，4 位场景用不到）。 -/
def bitAt (bs : List Bool) (k : ℕ) : Bool := bs.getD k false

/-- **任意 4 输入布尔函数的图**：按变量 `[0,1,2,3]` 做 4 层 Shannon 展开，
    叶子常量是 `f` 在 16 个**具体输入**上的真值。门表里没有一条边直接来自 `f` 的输出。 -/
def anyRuleDag (f : Bool → Bool → Bool → Bool → Bool) : Dag :=
  shannonDag [0, 1, 2, 3] []
    (fun bs => f (bitAt bs 0) (bitAt bs 1) (bitAt bs 2) (bitAt bs 3))

/-- **验收 2（核心）：门数是算出来的 106**（16 个叶子 + 15 层选择 × 6 门）。 -/
theorem anyRuleDag_size (f : Bool → Bool → Bool → Bool → Bool) :
    (anyRuleDag f).gates.length = 106 := by
  show (anyRuleDag f).size = 106
  rw [anyRuleDag, shannonDag_size_eq]
  rfl

/-! ## §5 语义：任意 4 位输入，求值 = `f a b c d` -/

/-- 4 位输入向量。 -/
def bits4 (a b c d : Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | _ => d

theorem extend_bits4_zero (a b c d : Bool) : Dag.extend (bits4 a b c d) 0 = a := rfl
theorem extend_bits4_one (a b c d : Bool) : Dag.extend (bits4 a b c d) 1 = b := rfl
theorem extend_bits4_two (a b c d : Bool) : Dag.extend (bits4 a b c d) 2 = c := rfl
theorem extend_bits4_three (a b c d : Bool) : Dag.extend (bits4 a b c d) 3 = d := rfl

/-- 变量表 `[0,1,2,3]` 在 4 位输入上取出的真值表就是 `[a,b,c,d]`。 -/
theorem map_bits4 (a b c d : Bool) :
    ([0, 1, 2, 3].map (fun i => Dag.extend (bits4 a b c d) i)) = [a, b, c, d] := by
  simp [extend_bits4_zero, extend_bits4_one, extend_bits4_two, extend_bits4_three]

/-- **验收 1（语义）：任意 `f`、任意 4 位输入，`anyRuleDag f` 求值 = `f a b c d`。** -/
theorem anyRuleDag_ok (f : Bool → Bool → Bool → Bool → Bool) (a b c d : Bool) :
    (anyRuleDag f).evalFin (n := 4) (bits4 a b c d) = some (f a b c d) := by
  rw [Dag.evalFin, anyRuleDag, shannonDag_eval, map_bits4]
  simp [bitAt]

/-! ## §6 常数界 ⇒ 每格常数门 ⇒ 总规模仍多项式 -/

/-- 每格门数的统一常数上界（比算出来的 106 更宽，且是漂亮整数）。 -/
def perCellBound : ℕ := 200

/-- **验收 3a：一个统一常数 C，对任意 `f` 都盖住每格门数。** -/
theorem perCell_const :
    ∃ C : ℕ, 9 ≤ C ∧ ∀ f : Bool → Bool → Bool → Bool → Bool,
      (anyRuleDag f).gates.length ≤ C := by
  refine ⟨perCellBound, by decide, ?_⟩
  intro f
  rw [anyRuleDag_size f]
  decide

/-- 每格 ≤ 200 门的复述（方便引用）。 -/
theorem perCell_le (f : Bool → Bool → Bool → Bool → Bool) :
    (anyRuleDag f).gates.length ≤ perCellBound := by
  rw [anyRuleDag_size f]
  decide

/-- 时空图的格子数：`t` 层 × `2t+1` 个窗口格（与 A20 的 `windowCount` 同口径）。 -/
def gridCells (t : ℕ) : ℕ := t * (2 * t + 1)

/-- 每格 `C` 门的总门数（按格数算好的乘积）。 -/
def totalGates (C t : ℕ) : ℕ := gridCells t * C

/-- 总门数的闭式：`C · t · (2t+1)`（常数项 0）。 -/
theorem totalGates_closed (C t : ℕ) : totalGates C t = C * t * (2 * t + 1) := by
  simp [totalGates, gridCells]
  ring

/-- A20 的规模口径就是「每格 9 门 × 格子数」。 -/
theorem spaceTimeSize_eq_nine_cells (t : ℕ) :
    PvsNP.SpaceTimeCompact.spaceTimeSize t = 9 * gridCells t := by
  rw [PvsNP.SpaceTimeCompact.spaceTimeSize_closed]
  simp [gridCells]
  ring

/-- **验收 3b：每格常数门 ⇒ 总规模仍是 `t` 的多项式 `C·t·(2t+1)`。** -/
theorem size_still_poly :
    ∃ C : ℕ, 9 ≤ C ∧
      (∀ f : Bool → Bool → Bool → Bool → Bool,
        (anyRuleDag f).gates.length ≤ C) ∧
      (∀ t : ℕ, totalGates C t = C * t * (2 * t + 1) ∧
        totalGates C t ≤ C * (2 * t + 1) * (2 * t + 1)) := by
  refine ⟨perCellBound, by decide, ?_, ?_⟩
  · intro f
    exact perCell_le f
  · intro t
    refine ⟨totalGates_closed perCellBound t, ?_⟩
    rw [totalGates_closed]
    have h : t ≤ 2 * t + 1 := by omega
    calc perCellBound * t * (2 * t + 1)
        = perCellBound * (t * (2 * t + 1)) := by ring
      _ ≤ perCellBound * ((2 * t + 1) * (2 * t + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
      _ = perCellBound * (2 * t + 1) * (2 * t + 1) := by ring

/-! ## §7 数字 -/

/-- 每格门数 106，不是 9（A38 的 9 门只覆盖一个 δ 的旧口径）。 -/
theorem oneTwoSix_ne_nine : (106 : ℕ) ≠ 9 := by decide

/-- 统一上界 200，不是 106（200 是宽松的漂亮数，不是紧值）。 -/
theorem twoHundred_ne_oneTwoSix : perCellBound ≠ 106 := by decide

-- 任意 f 的门数 / 每格 200 门时 t = 1..3 的总门数
#eval (anyRuleDag (fun a b c d => a && b || (c && !d))).gates.length
#eval (totalGates 200 1, totalGates 200 2, totalGates 200 3)

-- 语义抽查：与 / 四输入奇偶 / 常 false
#eval (anyRuleDag (fun a _ _ _ => a)).evalFin (n := 4) (bits4 true false true false)
#eval (anyRuleDag (fun a b c d => Bool.xor (Bool.xor (Bool.xor a b) c) d)).evalFin
        (n := 4) (bits4 true false true true)
#eval (anyRuleDag (fun _ _ _ _ => false)).evalFin (n := 4) (bits4 true true true true)

end PvsNP.GeneralLocalRule

#print axioms PvsNP.GeneralLocalRule.litDag_eval_false
#print axioms PvsNP.GeneralLocalRule.sel_eval
#print axioms PvsNP.GeneralLocalRule.shannonDag_size_eq
#print axioms PvsNP.GeneralLocalRule.anyRuleDag_size
#print axioms PvsNP.GeneralLocalRule.anyRuleDag_ok
#print axioms PvsNP.GeneralLocalRule.perCell_const
#print axioms PvsNP.GeneralLocalRule.totalGates_closed
#print axioms PvsNP.GeneralLocalRule.spaceTimeSize_eq_nine_cells
#print axioms PvsNP.GeneralLocalRule.size_still_poly
