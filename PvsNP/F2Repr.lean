/-
  PvsNP/F2Repr.lean — §R16：F₂ 上的多项式表示（下界阶梯 · 换路线第一块砖）

  ## 这个文件是什么

  深度 2 电路（DNF）→ F₂ 上多元多项式（代数标准形 ANF 的第一步）。
  路线背景：限制法在宽度 2 上迭代会变大（已机检 `k2_no_contract`，正规路径封住），
  多项式方法（Razborov–Smolensky 走的就是它）是另一条主干。

  内容：
  1. `boolToF2 : Bool → ZMod 2`（true ↦ 1，false ↦ 0）；
  2. `litPoly`：文字 `xᵢ` ↦ `X i`，`¬xᵢ` ↦ `1 + X i`；
  3. `termPoly`：term（文字的 AND）↦ 乘积；
     `dnfPoly`：DNF（OR of terms）↦ `1 - ∏ (1 + termPoly t)`。
     **F₂ 上 `1 - ∏(1+·)` 与 OR 一致**：见 §2 的 `#eval`（四个输入逐个机检）；
     且 `1 - Q = 1 + Q`（特征 2），所以 `dnfPoly` 可无损改写成加法形（`dnfPoly_eq`）。
  4. **主定理 `dnfPoly_spec`**：对所有输入 x，
     `eval (dnfPoly D) (boolToF2 ∘ x) = boolToF2 (dnfEval x D)`；
  5. **次数上界 `dnfPoly_totalDegree_le`**：`(dnfPoly D).totalDegree ≤ size D`
     （size = 字面量总数，`Dnf.size`）。
     ⚠️ 原卡写的 `≤ maxTermWidth D` **是假的**：`x ∨ y` 的 maxWidth = 1，
     但 `dnfPoly` 的 totalDegree = 2（`#eval` 见 §4：3 个单项式，最高次数 2）。
     这里只证诚实的粗界 `≤ size`（不化简，F₂ 上多项式环不知道 xᵢ² = xᵢ）。
  6. `parity_degree_n`/`parity2_linear`（**引用 AC3 结论，不重证**）：
     F₂ 上 parity 是**线性**的（`Σ Xᵢ`，n=2 时即 `X 0 + X 1`，次数 1）。
     因此**次数下界在 F₂ 上给不出 parity 的任何约束** —— 这正是 R-S 必须换到 GF(3) 的原因。

  ## 这个文件不是什么（诚实条款）

  * **没有任何下界结论**。只有「表示 + 次数上界」。
  * 真正的 R-S 需要低次数**近似**（不是精确表示），且工作特征必须是 GF(3) 以上；
    本卡不做近似、不做 GF(3)，也不能从本卡推出任何分离。
  * 变量下标用 `ℕ`（`MvPolynomial ℕ (ZMod 2)`），避免 `Lit` 的 ℕ 下标与 `Fin n`
    的越界强制转换；n=2 的 parity 演示仍落在有限变量 `X 0, X 1` 上，无实质损失。
-/

import PvsNP.Dnf
import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.ZMod.Basic

namespace PvsNP.F2Repr
open PvsNP.Dnf

/-! ## 0. Bool → ZMod 2 -/

/-- 布尔值嵌入 F₂：true ↦ 1，false ↦ 0。 -/
def boolToF2 : Bool → ZMod 2
  | true => 1
  | false => 0

@[simp] lemma boolToF2_true : boolToF2 true = 1 := rfl

@[simp] lemma boolToF2_false : boolToF2 false = 0 := rfl

/-- AND 对应乘法（核对四个输入）。 -/
lemma boolToF2_and (a b : Bool) : boolToF2 (a && b) = boolToF2 a * boolToF2 b := by
  cases a <;> cases b <;> decide

/-- F₂ 上 `1 + b` 就是取反（因为 1 + 1 = 0）。 -/
lemma boolToF2_not (b : Bool) : (1 : ZMod 2) + boolToF2 b = boolToF2 (!b) := by
  cases b <;> decide

/-! ## 1. 文字 / 合取项 / DNF 的多项式 -/

/-- 文字 ↦ 多项式：`xᵢ ↦ X i`，`¬xᵢ ↦ 1 + X i`。 -/
noncomputable def litPoly (l : Lit) : MvPolynomial ℕ (ZMod 2) :=
  match l with
  | .pos i => MvPolynomial.X i
  | .neg i => 1 + MvPolynomial.X i

/-- 合取项 ↦ 乘积（空合取项 ↦ 1，即恒真）。 -/
noncomputable def termPoly (t : Term) : MvPolynomial ℕ (ZMod 2) :=
  t.foldr (fun l acc => litPoly l * acc) 1

/-- DNF 的「乘积核」`∏ (1 + termPoly t)`。 -/
noncomputable def prodTerms (d : DNF) : MvPolynomial ℕ (ZMod 2) :=
  d.foldr (fun t acc => (1 + termPoly t) * acc) 1

/-- DNF ↦ 多项式：F₂ 上 OR = `1 - ∏(1+·)`（见 §2 机检）。 -/
noncomputable def dnfPoly (d : DNF) : MvPolynomial ℕ (ZMod 2) :=
  1 - prodTerms d

/-- 特征 2：任何元素的相反数等于自身。 -/
lemma neg_eq_self_zmod2 (x : ZMod 2) : -x = x := by
  have h : (-1 : ZMod 2) = 1 := by decide
  calc -x = (-1 : ZMod 2) * x := by ring
    _ = 1 * x := by rw [h]
    _ = x := one_mul x

/-- 特征 2：F₂ 上多项式环中任何元素的相反数等于自身。 -/
lemma neg_eq_self_mvpoly (q : MvPolynomial ℕ (ZMod 2)) : -q = q := by
  ext m
  simp only [MvPolynomial.coeff_neg]
  exact neg_eq_self_zmod2 (q.coeff m)

/-- `dnfPoly` 的加法形：`1 - Q = 1 + Q`（F₂ 上）。 -/
lemma dnfPoly_eq (d : DNF) : dnfPoly d = 1 + prodTerms d := by
  unfold dnfPoly
  rw [sub_eq_add_neg]
  congr 1
  exact neg_eq_self_mvpoly (prodTerms d)

/-! ## 2. `1 - ∏(1+·)` 与 OR 一致（机检 + 求和恒等式） -/

/- 单个合取项因子：`1 - (1 + b)` 在 F₂ 上由 `b` 决定真假。 -/
#eval (1 - (1 + boolToF2 false) : ZMod 2)  -- 0
#eval (1 - (1 + boolToF2 true) : ZMod 2)   -- 1

/- 两个项的 OR：`1 - (1+b₀)(1+b₁)` 在四个输入上等于 `b₀ || b₁`。 -/
#eval (1 - (1 + boolToF2 false) * (1 + boolToF2 false) : ZMod 2)  -- 0 (false∨false)
#eval (1 - (1 + boolToF2 true) * (1 + boolToF2 false) : ZMod 2)   -- 1
#eval (1 - (1 + boolToF2 false) * (1 + boolToF2 true) : ZMod 2)   -- 1
#eval (1 - (1 + boolToF2 true) * (1 + boolToF2 true) : ZMod 2)    -- 1

/-! ## 3. 语义桥：文字 / 合取项 / DNF 的求值 -/

/-- 文字多项式在 `boolToF2 ∘ x` 下的值 = 文字求值的 `boolToF2`。 -/
lemma litPoly_eval (l : Lit) (x : ℕ → Bool) :
    MvPolynomial.eval (fun i => boolToF2 (x i)) (litPoly l) = boolToF2 (litEval x l) := by
  cases l with
  | pos i => simp [litPoly, litEval]
  | neg i =>
      rw [litPoly, map_add, map_one, MvPolynomial.eval_X]
      show (1 : ZMod 2) + boolToF2 (x i) = boolToF2 (!(x i))
      exact boolToF2_not (x i)

/-- 合取项多项式求值 = 合取项求值的 `boolToF2`。 -/
lemma termPoly_eval (t : Term) (x : ℕ → Bool) :
    MvPolynomial.eval (fun i => boolToF2 (x i)) (termPoly t) = boolToF2 (termEval x t) := by
  induction t with
  | nil => simp [termPoly, termEval]
  | cons l ls ih =>
      have h : termPoly (l :: ls) = litPoly l * termPoly ls := rfl
      rw [h, MvPolynomial.eval_mul, litPoly_eval, ih]
      show boolToF2 (litEval x l) * boolToF2 (ls.all (litEval x))
          = boolToF2 ((l :: ls).all (litEval x))
      rw [List.all_cons, ← boolToF2_and]

/-- **核心辅助**：`1 + ∏(1 + 项值)` 就是 DNF 求值的 `boolToF2`。 -/
theorem prodTerms_eval (d : DNF) (x : ℕ → Bool) :
    (1 : ZMod 2) + MvPolynomial.eval (fun i => boolToF2 (x i)) (prodTerms d)
      = boolToF2 (dnfEval x d) := by
  induction d with
  | nil =>
      have h : prodTerms ([] : DNF) = 1 := rfl
      rw [h, map_one]
      show (1 : ZMod 2) + 1 = boolToF2 false
      decide
  | cons t ts ih =>
      have hstep : prodTerms (t :: ts) = (1 + termPoly t) * prodTerms ts := rfl
      rw [hstep, map_mul, map_add, map_one, termPoly_eval, dnfEval, List.any_cons]
      cases ht : termEval x t with
      | true =>
          have h2 : (1 : ZMod 2) + 1 = 0 := by decide
          simp [boolToF2, h2]
      | false =>
          simpa [ht, boolToF2, dnfEval] using ih

/-- **主定理**：DNF 的多项式表示在布尔点上与 DNF 求值一致。 -/
theorem dnfPoly_spec (d : DNF) (x : ℕ → Bool) :
    MvPolynomial.eval (fun i => boolToF2 (x i)) (dnfPoly d) = boolToF2 (dnfEval x d) := by
  rw [dnfPoly_eq, map_add, map_one]
  exact prodTerms_eval d x

/-! ## 4. 次数上界（诚实粗界 `≤ size`，不是 `≤ maxWidth`） -/

/-- 文字多项式次数 ≤ 1。 -/
lemma litPoly_totalDegree_le (l : Lit) : (litPoly l).totalDegree ≤ 1 := by
  cases l with
  | pos i =>
      simp [litPoly]
  | neg i =>
      calc (1 + MvPolynomial.X i : MvPolynomial ℕ (ZMod 2)).totalDegree
          ≤ max (1 : MvPolynomial ℕ (ZMod 2)).totalDegree
              (MvPolynomial.X i).totalDegree := MvPolynomial.totalDegree_add _ _
        _ ≤ 1 := by
            rw [MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_X]
            decide

/-- 合取项多项式次数 ≤ 文字个数。 -/
lemma termPoly_totalDegree_le (t : Term) : (termPoly t).totalDegree ≤ t.length := by
  induction t with
  | nil => simp [termPoly]
  | cons l ls ih =>
      have h : termPoly (l :: ls) = litPoly l * termPoly ls := rfl
      rw [h]
      calc (litPoly l * termPoly ls).totalDegree
          ≤ (litPoly l).totalDegree + (termPoly ls).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 1 + ls.length := Nat.add_le_add (litPoly_totalDegree_le l) ih
        _ = (l :: ls).length := by simp only [List.length_cons]; omega

/-- 乘积核次数 ≤ DNF 的总字面量数（`Dnf.size`）。 -/
lemma prodTerms_totalDegree_le (d : DNF) : (prodTerms d).totalDegree ≤ Dnf.size d := by
  induction d with
  | nil => simp [prodTerms, Dnf.size]
  | cons t ts ih =>
      have h : prodTerms (t :: ts) = (1 + termPoly t) * prodTerms ts := rfl
      rw [h]
      have h1 : (1 + termPoly t : MvPolynomial ℕ (ZMod 2)).totalDegree ≤ t.length := by
        calc (1 + termPoly t).totalDegree
            ≤ max (1 : MvPolynomial ℕ (ZMod 2)).totalDegree (termPoly t).totalDegree :=
              MvPolynomial.totalDegree_add _ _
          _ ≤ t.length := by
              rw [MvPolynomial.totalDegree_one]
              exact max_le (Nat.zero_le _) (termPoly_totalDegree_le t)
      calc ((1 + termPoly t) * prodTerms ts).totalDegree
          ≤ (1 + termPoly t).totalDegree + (prodTerms ts).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ t.length + Dnf.size ts := Nat.add_le_add h1 ih
        _ = Dnf.size (t :: ts) := by simp [Dnf.size]

/-- **次数上界**：DNF 多项式次数 ≤ 字面量总数。
    （注意：这是粗界；ANF 化简 xᵢ²=xᵢ 后可能更低，本卡不证化简。） -/
theorem dnfPoly_totalDegree_le (d : DNF) : (dnfPoly d).totalDegree ≤ Dnf.size d := by
  rw [dnfPoly_eq]
  calc (1 + prodTerms d).totalDegree
      ≤ max (1 : MvPolynomial ℕ (ZMod 2)).totalDegree (prodTerms d).totalDegree :=
        MvPolynomial.totalDegree_add _ _
    _ ≤ Dnf.size d := by
        rw [MvPolynomial.totalDegree_one]
        exact max_le (Nat.zero_le _) (prodTerms_totalDegree_le d)

/-! ## 5. F₂ 上 parity 是线性的 —— 次数下界在此**失效**（R-S 必须换 GF(3)）

  引用 AC3（`PvsNP.ParityDnf` / `ACC0ModThree*` 线的结论），不在此重证：
  F₂ 上 parity = `Σ Xᵢ`，**次数 1**（线性）。而 DNF 表示 parity 需要指数多字面量，
  所以「次数下界 ⇒ 电路下界」在 F₂ 上对 parity 毫无约束力。
  Razborov–Smolensky 因此必须工作在多项式次数/近似都更灵的特征 GF(p)，p ≥ 3。
  下面 n=2 的 `example`/`lemma` 只做「线性 = XOR」的算术演示。 -/

/-- n=2 的输入：`x2Ex b0 b1` 在 0 处取 b0、1 处取 b1。 -/
def x2Ex (b0 b1 : Bool) : ℕ → Bool :=
  fun i => if i = 0 then b0 else if i = 1 then b1 else false

/-- n=2 的 parity（XOR）是 F₂ 上的**一次**多项式 `X 0 + X 1`：四个输入全覆盖。 -/
lemma parity2_linear (b0 b1 : Bool) :
    MvPolynomial.eval (fun i => boolToF2 (x2Ex b0 b1 i))
        (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial ℕ (ZMod 2))
      = boolToF2 (b0 != b1) := by
  cases b0 <;> cases b1 <;> simp [x2Ex, boolToF2]
  all_goals decide

/-- 该线性多项式的次数确实是 1（≤ 1 即线性）。 -/
example :
    (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial ℕ (ZMod 2)).totalDegree ≤ 1 := by
  calc (MvPolynomial.X 0 + MvPolynomial.X 1).totalDegree
      ≤ max (MvPolynomial.X 0).totalDegree (MvPolynomial.X 1).totalDegree :=
        MvPolynomial.totalDegree_add _ _
    _ ≤ 1 := by
        rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
        decide

/-! ## 6. 机检：n=2 的 XOR-DNF 展开后有哪些非零单项式

  用一个独立可执行的小 ANF 表示（单项式 = 升序变量表，多项式 = 支撑列表，
  系数只在 ZMod 2，故加法 = 对称差）来 `#eval` 展示：
  * 原始多项式（不化简）：6 个单项式，最高次数 4（= size）；
  * 布尔化简 xᵢ²=xᵢ 后：只剩 `[0]`、`[1]` 两个单项式（次数 1）
    —— 与 `parity2_linear` 一致，也说明「粗次数界 ≤ size」远非紧的 ANF 次数。
  这段只是演示计算，不参与任何定理。 -/

/-- 单项式：变量下标（升序，可重复表示幂）。 -/
abbrev Mono := List ℕ

/-- 多项式：**支撑**（系数为 1 的单项式列表；其余系数为 0）。 -/
abbrev Poly := List Mono

/-- 有序插入一个变量因子。 -/
def insertVar (a : ℕ) : Mono → Mono
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertVar a bs

/-- 单项式乘法（指数相加 = 有序归并）。 -/
def monoMul (m₁ m₂ : Mono) : Mono := m₂.foldr (fun a acc => insertVar a acc) m₁

/-- 多项式加法 = 对称差（F₂ 上系数模 2）。 -/
def symDiff (p q : Poly) : Poly :=
  q.foldl (fun acc m => if m ∈ acc then acc.erase m else m :: acc) p

/-- 多项式乘法（逐对单项式乘，再对称差并）。 -/
def polyMul (p q : Poly) : Poly :=
  p.foldl (fun acc m₁ =>
    q.foldl (fun acc₂ m₂ => symDiff acc₂ [monoMul m₁ m₂]) acc) []

/-- 文字 ↦ 支撑：`xᵢ ↦ {xᵢ}`，`¬xᵢ ↦ {1, xᵢ}`。 -/
def litMono : Lit → Poly
  | .pos i => [[i]]
  | .neg i => [[], [i]]

/-- 合取项 ↦ 支撑（乘积）。 -/
def termMono (t : Term) : Poly :=
  t.foldr (fun l acc => polyMul (litMono l) acc) [[]]

/-- DNF ↦ 支撑：`1 - ∏(1+·)` 的 F₂ 形 `1 + ∏(1+·)`。 -/
def dnfMono (d : DNF) : Poly :=
  symDiff [[]] (d.foldr (fun t acc => polyMul (symDiff [[]] (termMono t)) acc) [[]])

/-- 布尔化简 xᵢ² = xᵢ（单项式去重）后，再按模 2 收集支撑。 -/
def anfMono (d : DNF) : Poly :=
  (dnfMono d).foldl (fun acc m =>
    let m' := m.eraseDups
    if m' ∈ acc then acc.erase m' else m' :: acc) []

/-- n=2 的 XOR：`(x₀ ∧ ¬x₁) ∨ (¬x₀ ∧ x₁)`。 -/
def xorDnf2 : DNF := [[Lit.pos 0, Lit.neg 1], [Lit.neg 0, Lit.pos 1]]

/- 原始展开：6 个单项式，最高次数 4。 -/
#eval dnfMono xorDnf2

/- 布尔化简后：只剩 `[0]`、`[1]`，次数 1。 -/
#eval anfMono xorDnf2

  /- 对照：`x ∨ y` 的 maxWidth = 1，但多项式 3 项、最高次数 2 ——
    所以「≤ maxTermWidth」是假命题，诚实的粗界只能是 `≤ size`。 -/
#eval dnfMono [[Lit.pos 0], [Lit.pos 1]]

end PvsNP.F2Repr
