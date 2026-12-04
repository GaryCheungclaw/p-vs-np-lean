/-
  PvsNP/Dnf.lean  —  §AC1: DNF/CNF 的语法与语义（下界阶梯 · 第一级）

  ## 这个文件是什么

  深度 2 电路（DNF = OR of ANDs）的**最基础语法层**。后面几条线（限制、
  随机限制、下界）都靠这套对象。

  1. `Lit`      ：文字，`pos i`（xᵢ）或 `neg i`（¬xᵢ）；
  2. `Term`     ：合取项（文字的列表）；
  3. `DNF`      ：析取范式（合取项的列表）；
  4. `litEval / termEval / dnfEval`：标准三值求值（全 true 才 true / 任一 true 则 true）；
  5. `size`     ：**字面量个数**（不是项数）—— `(d.map List.length).sum`；
  6. 结构引理：空 DNF 为 false、cons 展开、合取项拼接 = `&&`、
     以及 `dnfEval_congr`：两个赋值在**相关变量**上相同 ⇒ 求值相同；
  7. `EquivDNF`：语义等价关系，证 `refl / symm / trans`。

  ## 这个文件不是什么

  * 没有下界，没有限制引理，没有复杂度类。纯语法。
  * `dnfEval_congr` 用的是「**出现在 d 里的变量**」这一最细口径
    （`AgreesOn`），比「处处相同」强，正好够后面做限制（restriction）。
  * 求值是**总函数**：`x : ℕ → Bool` 是全定义域，越界变量不存在。
-/

import Mathlib.Data.List.Basic

namespace PvsNP.Dnf

/-! ## 1. 语法对象 -/

/-- 一个文字：变量 i 的正文字或负文字。 -/
inductive Lit where
  | pos (i : ℕ)
  | neg (i : ℕ)
  deriving DecidableEq, Repr

/-- 合取项 = 文字的列表。 -/
abbrev Term := List Lit

/-- DNF = 合取项的列表（外层析取）。 -/
abbrev DNF := List Term

/-- 文字的变量下标。 -/
def Lit.var : Lit → ℕ
  | .pos i => i
  | .neg i => i

/-- 一个合取项里出现的变量。 -/
def termVars (t : Term) : List ℕ := t.map Lit.var

/-- 一个 DNF 里出现的变量（去重不做，只用于「相关变量」的成员判断）。 -/
def dnfVars (d : DNF) : List ℕ := d.flatten.map Lit.var

/-! ## 2. 语义 -/

/-- 单文字求值。 -/
def litEval (x : ℕ → Bool) : Lit → Bool
  | .pos i => x i
  | .neg i => !(x i)

/-- 合取项求值：全部文字为 true 才为 true。 -/
def termEval (x : ℕ → Bool) (t : Term) : Bool := t.all (litEval x)

/-- DNF 求值：任一项为 true 则为 true。 -/
def dnfEval (x : ℕ → Bool) (d : DNF) : Bool := d.any (termEval x)

/-- 规模 = **字面量个数**（不是项数），即每个合取项长度的和。 -/
def size (d : DNF) : ℕ := (d.map List.length).sum

/-! ## 3. 求值结构引理（四条） -/

/-- 空 DNF 恒为 false。 -/
theorem dnf_eval_nil (x : ℕ → Bool) : dnfEval x [] = false := rfl

/-- 一条 cons 的展开。 -/
theorem dnf_eval_cons (x : ℕ → Bool) (t : Term) (d : DNF) :
    dnfEval x (t :: d) = (termEval x t || dnfEval x d) := by
  simp [dnfEval, List.any_cons]

/-- 合取项拼接的求值 = 两个求值的 `&&`。 -/
theorem term_eval_append (x : ℕ → Bool) (a b : Term) :
    termEval x (a ++ b) = (termEval x a && termEval x b) := by
  simp [termEval, List.all_append]

/-  ### 相关性：两个赋值在相关变量上一致 ⇒ 求值一致  -/

/-- 两个赋值在 DNF `d` 出现的所有变量上相同。 -/
def AgreesOn (x y : ℕ → Bool) (d : DNF) : Prop :=
  ∀ i, i ∈ dnfVars d → x i = y i

/-- 文字求值只看它的变量。 -/
theorem litEval_congr {x y : ℕ → Bool} {l : Lit}
    (h : x l.var = y l.var) : litEval x l = litEval y l := by
  cases l <;> simpa [Lit.var, litEval] using h

/-- 合取项求值只看它的变量。 -/
theorem termEval_congr {x y : ℕ → Bool} {t : Term}
    (h : ∀ i, i ∈ termVars t → x i = y i) : termEval x t = termEval y t := by
  induction t with
  | nil => rfl
  | cons l ls ih =>
      simp only [termEval, List.all_cons, termVars, List.map_cons, List.mem_cons] at *
      rw [litEval_congr (h l.var (Or.inl rfl)),
          ih (fun i hi => h i (Or.inr hi))]

/-- **核心**：在相关变量上一致 ⇒ DNF 求值相同。（模拟 / 限制要用） -/
theorem dnfEval_congr {x y : ℕ → Bool} {d : DNF}
    (h : AgreesOn x y d) : dnfEval x d = dnfEval y d := by
  induction d with
  | nil => rfl
  | cons t ds ih =>
      simp only [AgreesOn, dnfVars, List.flatten_cons, List.map_append,
        List.mem_append, dnfEval, List.any_cons] at *
      rw [termEval_congr (fun i hi => h i (Or.inl hi)),
          ih (fun i hi => h i (Or.inr hi))]

/-! ## 4. 语义等价类 -/

/-- 两个 DNF 语义等价：对所有赋值求值相同。 -/
def EquivDNF (a b : DNF) : Prop := ∀ x, dnfEval x a = dnfEval x b

theorem equivDNF_refl (a : DNF) : EquivDNF a a := fun _ => rfl

theorem equivDNF_symm {a b : DNF} (h : EquivDNF a b) : EquivDNF b a :=
  fun x => (h x).symm

theorem equivDNF_trans {a b c : DNF} (h₁ : EquivDNF a b) (h₂ : EquivDNF b c) :
    EquivDNF a c :=
  fun x => (h₁ x).trans (h₂ x)

/- ## 5. 具体验算 -/

/-- x: 0 ↦ true, 1 ↦ false，其余 false。 -/
def xEx : ℕ → Bool := fun i => if i = 0 then true else if i = 1 then false else false

/- `[[pos 0, neg 1], [neg 0]]` 在 xEx 下应为 true：
    第一项 `x0 ∧ ¬x1 = true ∧ true = true`。 -/
#eval dnfEval xEx [[Lit.pos 0, Lit.neg 1], [Lit.neg 0]]

/- 该 DNF 的规模（字面量个数）应为 3。 -/
#eval size [[Lit.pos 0, Lit.neg 1], [Lit.neg 0]]

end PvsNP.Dnf
