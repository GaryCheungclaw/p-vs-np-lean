/-
  PvsNP/Depth3WidthCounter.lean — §AM1：深度 3（OR∘AND∘OR）、底层宽度 ≤ 2 的**反例**

  ## 任务书的命题

  「`n = 4, s = 2`：任何深度 3、底层宽度 ≤ 2 的 OR-AND-OR 电路，都算不了 PARITY(4)」

  ## 结论：**这个命题是假的**（本文件给出机检反例）

  显式电路（2 个中间项 × 4 个底层子句 × 每个子句 2 个文字 = 16 个文字）：

  * 记 `p = x₀ ⊕ x₁`，`q = x₂ ⊕ x₃`；
  * `T₁ = p ∧ ¬q`：
    `(x₀∨x₁) ∧ (¬x₀∨¬x₁) ∧ (x₂∨¬x₃) ∧ (¬x₂∨x₃)`；
  * `T₂ = ¬p ∧ q`：
    `(x₀∨¬x₁) ∧ (¬x₀∨x₁) ∧ (x₂∨x₃) ∧ (¬x₂∨¬x₃)`；
  * `D = T₁ ∨ T₂`。

  顶层是 OR（2 项）、中间是 AND（每项 4 个子句）、底层是 OR（每子句宽 2 = `s`），
  深度 3；`witness_computes_parity` 用 `decide` 在全部 16 个输入上机检
  `dnfEval x witness = parity4 x`。

  即：任务书的判死条件触发 —— 不是「枚举没做完」，而是**确实有反例电路**
  （`exists_depth3_width2_parity` / `not_no_depth3_width2_parity`）。

  ## 为什么「限制」路线在这里恰好断掉（§6 机检）

  该见证电路对**任何**钉死 ≤ 3 个变量的限制 `ρ` 都仍是「非恒假」的：要把 `T₁`、`T₂`
  都钉死（各有一个底层子句被钉成假），`ρ` 必须钉死全部 4 个变量
  （`witness_dead_requires_four`，对 3⁴ = 81 个 `ρ` 全枚举）。而钉死 4 个变量后
  PARITY 本身化成了常数，反证法拿不到矛盾 —— 这正是它能算 PARITY(4) 的原因。
  所以「对每个这样的电路都存在只钉 `≤ n-2` 个变量的 `ρ` 把每项都钉死」这条路线
  在 `n = 4, s = 2` 上是**假的**（不是预算不够）。

  ## 精确的项数门槛（`n = 4, s = 2`）

  * 1 个中间项（= 宽度 ≤ 2 的 CNF）算不了 PARITY(4)：`one_term_no_parity`；
  * 2 个中间项就够：`witness_computes_parity`。
  ⇒ 中间项数的阈值恰为 **2**（机检，零 `sorry`）。

  ## 规模表（为什么不能靠穷举「所有电路 × 81 个限制」）

  * 宽 ≤ 2 的子句（8 个文字，允许重复、允许空子句）：`1 + 8 + 64 = 73` 个；
  * `m` 个中间项、每项 `k` 个子句的电路形状数：`73^(m·k)`；
    见证形状 `m = 2, k = 4` ⇒ `73⁸ ≈ 8.1×10¹⁴` 个电路；
  * 再乘 `3⁴ = 81` 个限制 ⇒ 约 `6.6×10¹⁶` 次判定，
    远超 `decide` 的 `2^16 = 65536` 预算，也不该在单机上跑。
    故本文件不枚举，直接给反例。

  零 `sorry` / `admit` / 新 `axiom`；不用 `native_decide`；不设 `maxRecDepth`。
-/

import Mathlib.Tactic
import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Card

set_option autoImplicit false

namespace PvsNP.Depth3WidthCounter

/-! ## §1 语法与语义（OR∘AND∘OR，4 个变量） -/

/-- 文字：`(i, b)` 表示「`xᵢ` 取值 `b`」。 -/
abbrev Lit4 := Fin 4 × Bool
/-- 底层子句 = 文字的 OR。 -/
abbrev Clause4 := List Lit4
/-- 中间项 = 子句的 AND。 -/
abbrev Term4 := List Clause4
/-- 深度 3 公式 = 项的 OR。 -/
abbrev DNF3_4 := List Term4

/-- 单文字求值。 -/
def litEval (x : Fin 4 → Bool) (l : Lit4) : Bool := x l.1 == l.2
/-- 子句求值：任一文字为真则真。 -/
def clauseEval (x : Fin 4 → Bool) (c : Clause4) : Bool := c.any (litEval x)
/-- 项求值：全部子句为真才真。 -/
def termEval (x : Fin 4 → Bool) (T : Term4) : Bool := T.all (clauseEval x)
/-- 公式求值：任一项为真则真。 -/
def dnfEval (x : Fin 4 → Bool) (d : DNF3_4) : Bool := d.any (termEval x)

/-- 4 元 PARITY：`x₀ ⊕ x₁ ⊕ x₂ ⊕ x₃`（等价于「奇数个 true」）。 -/
def parity4 (x : Fin 4 → Bool) : Bool := (x 0 != x 1) != (x 2 != x 3)

/-- 全 0 赋值。 -/
def zero4 : Fin 4 → Bool := fun _ => false

/-- 第 `k` 个 4 位输入（第 `i` 位 = 二进制第 `i` 位）。 -/
def bits4 (k : ℕ) : Fin 4 → Bool := fun i => decide (k / 2 ^ (i : ℕ) % 2 = 1)

/-! ## §2 见证电路：`(p ∧ ¬q) ∨ (¬p ∧ q)`，`p = x₀⊕x₁`，`q = x₂⊕x₃` -/

/-- `T₁ = p ∧ ¬q`，其中 `p = x₀⊕x₁ = (x₀∨x₁)∧(¬x₀∨¬x₁)`，
`¬q = ¬(x₂⊕x₃) = (x₂∨¬x₃)∧(¬x₂∨x₃)`。 -/
def wT1 : Term4 :=
  [[(0, true), (1, true)], [(0, false), (1, false)],
   [(2, true), (3, false)], [(2, false), (3, true)]]

/-- `T₂ = ¬p ∧ q`：`¬p = (x₀∨¬x₁)∧(¬x₀∨x₁)`，`q = (x₂∨x₃)∧(¬x₂∨¬x₃)`。 -/
def wT2 : Term4 :=
  [[(0, true), (1, false)], [(0, false), (1, true)],
   [(2, true), (3, true)], [(2, false), (3, false)]]

/-- 反例电路：`D = T₁ ∨ T₂`。 -/
def witness : DNF3_4 := [wT1, wT2]

/-! ## §3 主定理：见证在全部 16 个输入上等于 PARITY(4) -/

/-- 单公式求值展开。 -/
lemma dnfEval_single (x : Fin 4 → Bool) (T : Term4) :
    dnfEval x [T] = termEval x T := by
  simp [dnfEval]

/-- 全 0 时 PARITY 为假。 -/
lemma parity4_zero : parity4 zero4 = false := by decide

/-- 恰有一个 true（`j` 位）时 PARITY 为真。 -/
lemma parity4_single (j : Fin 4) : parity4 (fun i => decide (i = j)) = true := by
  fin_cases j <;> decide

/-- **核心机检**：见证电路逐点等于 PARITY(4)（16 个输入全覆盖，`decide`）。 -/
theorem witness_computes_parity :
    ∀ x : Fin 4 → Bool, dnfEval x witness = parity4 x := by
  decide

/-- 见证电路的底层宽度确实都 ≤ 2。 -/
theorem witness_width_le_two :
    ∀ T ∈ witness, ∀ c ∈ T, c.length ≤ 2 := by
  intro T hT c hc
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with h1 | h2
  · subst h1
    simp only [wT1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> decide
  · subst h2
    simp only [wT2, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> decide

/-! ## §4 反例结论：任务书命题被否证 -/

/-- **反例存在**：存在深度 3、底层宽度 ≤ 2、却在 `Fin 4` 上算 PARITY 的电路
（2 个中间项 × 4 个子句 × 宽 2）。 -/
theorem exists_depth3_width2_parity :
    ∃ d : DNF3_4, (∀ T ∈ d, ∀ c ∈ T, c.length ≤ 2) ∧
      ∀ x : Fin 4 → Bool, dnfEval x d = parity4 x :=
  ⟨witness, witness_width_le_two, witness_computes_parity⟩

/-- **任务书命题的否定**：「任何深度 3、底层宽 ≤ 2 的电路都算不了 PARITY(4)」为假。 -/
theorem not_no_depth3_width2_parity :
    ¬ (∀ d : DNF3_4, (∀ T ∈ d, ∀ c ∈ T, c.length ≤ 2) →
        ∃ x : Fin 4 → Bool, dnfEval x d ≠ parity4 x) := by
  intro h
  obtain ⟨d, hw, hp⟩ := exists_depth3_width2_parity
  obtain ⟨x, hx⟩ := h d hw
  exact hx (hp x)

/-! ## §5 精确门槛：1 个中间项不够（= 宽 ≤ 2 的 CNF 算不了 PARITY(4)） -/

/-- 全 0 下 `litEval` 化简为「取反」。 -/
lemma litEval_zero (i : Fin 4) (b : Bool) : litEval zero4 (i, b) = !b := by
  cases b <;> rfl

/-- 全 0 下被 falsify 的子句，每个文字都要求「`xᵢ` 取 true」。 -/
lemma clauseEval_zero_false {c : Clause4} (h : clauseEval zero4 c = false) :
    ∀ l ∈ c, l.2 = true := by
  intro l hl
  have h1 : litEval zero4 l = false := by
    have h2 := (List.any_eq_false.mp (by simpa [clauseEval] using h)) l hl
    cases hv : litEval zero4 l <;> simp_all
  obtain ⟨i, b⟩ := l
  rw [litEval_zero] at h1
  cases b <;> simp_all

/-- 宽度 ≤ 2 的子句漏掉至少一个变量（4 个变量、最多 2 个文字）。 -/
lemma exists_var_not_mentioned {c : Clause4} (hc : c.length ≤ 2) :
    ∃ j : Fin 4, ∀ l ∈ c, l.1 ≠ j := by
  have hcard : (c.map (fun l => l.1)).toFinset.card ≤ 2 := by
    calc (c.map (fun l => l.1)).toFinset.card
        ≤ (c.map (fun l => l.1)).length := List.toFinset_card_le _
      _ = c.length := List.length_map ..
      _ ≤ 2 := hc
  have hlt : (c.map (fun l => l.1)).toFinset.card <
      (Finset.univ : Finset (Fin 4)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨j, fun l hl hlj => hj ?_⟩
  have hmem : l.1 ∈ (c.map (fun l => l.1)).toFinset := by
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨l, hl, rfl⟩
  simpa [hlj] using hmem

/-- 只把第 `j` 位翻成 true，漏掉 `j` 的子句仍然被 falsify。 -/
lemma clauseEval_single_false {c : Clause4} {j : Fin 4}
    (htrue : ∀ l ∈ c, l.2 = true) (hj : ∀ l ∈ c, l.1 ≠ j) :
    clauseEval (fun i => decide (i = j)) c = false := by
  rw [clauseEval, List.any_eq_false]
  intro l hl
  obtain ⟨i, b⟩ := l
  have hb : b = true := htrue (i, b) hl
  have hi : i ≠ j := hj (i, b) hl
  subst hb
  simp [litEval, hi]

/-- 列表里有一个 `false` 就整体 `all` 为 false。 -/
lemma all_eq_false_of_mem {T : Term4} {p : Clause4 → Bool} {c : Clause4}
    (hc : c ∈ T) (hp : p c = false) : T.all p = false := by
  by_contra h
  have h1 : T.all p = true := by
    cases hh : T.all p <;> simp_all
  have h2 : p c = true := List.all_eq_true.mp h1 c hc
  rw [h2] at hp
  exact Bool.noConfusion hp

/-- **1 个中间项不可能**：任何只有 1 个中间项、底层宽 ≤ 2 的深度 3 公式都算不了
PARITY(4)。（这条 = 宽度 2 的 CNF 下界在 `Fin 4` 上的实例。） -/
theorem one_term_no_parity (T : Term4) (hwidth : ∀ c ∈ T, c.length ≤ 2) :
    ¬ ∀ x : Fin 4 → Bool, dnfEval x [T] = parity4 x := by
  intro h
  have hz : termEval zero4 T = false := by
    have h1 := h zero4
    rwa [dnfEval_single, parity4_zero] at h1
  obtain ⟨c, hcT, hcf⟩ : ∃ c ∈ T, clauseEval zero4 c = false := by
    by_contra hc
    push Not at hc
    have hall : termEval zero4 T = true := by
      rw [termEval, List.all_eq_true]
      intro c' hc'
      cases hv : clauseEval zero4 c' with
      | false => exact absurd hv (hc c' hc')
      | true => rfl
    rw [hall] at hz
    exact Bool.noConfusion hz
  have htrue : ∀ l ∈ c, l.2 = true := clauseEval_zero_false hcf
  obtain ⟨j, hj⟩ := exists_var_not_mentioned (hwidth c hcT)
  have hc' : clauseEval (fun i => decide (i = j)) c = false :=
    clauseEval_single_false htrue hj
  have ht : termEval (fun i => decide (i = j)) T = false :=
    all_eq_false_of_mem hcT hc'
  have hp := h (fun i => decide (i = j))
  rw [dnfEval_single, ht, parity4_single] at hp
  exact Bool.noConfusion hp

/-! ## §6 限制路线为何断掉：钉死两项必须钉死全部 4 个变量 -/

/-- 部分赋值下文字的值。 -/
def litVal (ρ : Fin 4 → Option Bool) (l : Lit4) : Option Bool :=
  (ρ l.1).map fun b => b == l.2

/-- 子句被「钉死为假」：每个文字的取值都被钉成 `some false`。 -/
def clauseDead (ρ : Fin 4 → Option Bool) (c : Clause4) : Bool :=
  c.all fun l => litVal ρ l == some false

/-- 项被「钉死为假」：至少一个底层子句被钉死。 -/
def termDead (ρ : Fin 4 → Option Bool) (T : Term4) : Bool :=
  T.any (clauseDead ρ)

/-- 被钉死的变量个数。 -/
def pinnedCount (ρ : Fin 4 → Option Bool) : ℕ :=
  ((List.finRange 4).filter fun i => (ρ i).isSome).length

/-- **限制路线的死点（81 个 `ρ` 全枚举，`decide`）**：要把见证电路的两个中间项
都钉死，限制必须钉死**全部 4 个**变量；只钉 ≤ 3 个变量时总有某项没被钉死。 -/
theorem witness_dead_requires_four :
    ∀ ρ : Fin 4 → Option Bool,
      termDead ρ wT1 = true → termDead ρ wT2 = true → pinnedCount ρ = 4 := by
  decide

/-- 上一条的「≤ 3」形式（直接可用）。 -/
theorem witness_survives_three :
    ∀ ρ : Fin 4 → Option Bool, pinnedCount ρ ≤ 3 →
      ¬ (termDead ρ wT1 = true ∧ termDead ρ wT2 = true) := by
  intro ρ hpin hboth
  have h4 := witness_dead_requires_four ρ hboth.1 hboth.2
  omega

/-! ## §7 机检证据 -/

-- 16 个输入逐一核对（编译器求值，仅作 smoke）
#eval (List.range 16).all (fun k => dnfEval (bits4 k) witness == parity4 (bits4 k))

-- 见证的形状数字：2 项 × 4 子句 × 宽 2 = 16 个文字
#eval witness.length
#eval witness.map List.length
#eval witness.map (fun T => T.map List.length)

#print axioms witness_computes_parity
#print axioms exists_depth3_width2_parity
#print axioms not_no_depth3_width2_parity
#print axioms one_term_no_parity
#print axioms witness_dead_requires_four

end PvsNP.Depth3WidthCounter
