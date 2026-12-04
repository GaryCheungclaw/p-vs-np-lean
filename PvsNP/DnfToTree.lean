/-
  PvsNP/DnfToTree.lean — §R27：DNF → 决策树（第四条独立路线，交叉验证 `n ≤ m·w`）

  ## 这条卡在做什么

  已有三条互不依赖的路线：

  | 路线 | 结论 | 文件 |
  |---|---|---|
  | 计数 | `2^(n-1) ≤ size` | `ParityDnf.lean` |
  | GF(3) 精确次数 | `n ≤ m·w` | `DegreeVsSize.lean` |
  | 决策树 | `depth ≥ n` | `DecisionTree.lean` |

  本卡把 DNF 和决策树接起来，看第四条能不能独立给出 `n ≤ m·w`。
  `dnfToTree` 依次检查每个合取项（逐字面量查询，命中即输出 true），全不满足输出 false；
  于是树深度 ≤ 各合取项宽度之和 ≤ `m·w`。而 `DecisionTree.parity_dt_depth` 说
  算 PARITY 的树深度 ≥ `n`。合起来就是第四条的 `n ≤ m·w`。

  ## 内容

  1. `termTree / dnfToTree`：构造（深度可算，因为「查询」是逐层一条链）；
  2. `dnfToTree_spec`：逐点 `dtEval x (dnfToTree D) = dnfEval x D`；
  3. `dnfToTree_depth`：`dtDepth (dnfToTree D) ≤ m * w`（细界 `≤ size D`，再 `≤ m·w`）；
  4. `fourth_route`：算 PARITY ⇒ `n ≤ m * w`，与 R24 的结论**逐字同一形状**；
  5. n = 3 的 `parityDNF3`（4 项 × 宽 3）转成树的真实深度 = 12 = `m·w`（取等）。

  ## 诚实条款

  第四条与 GF(3) 次数路线给出**同一个弱界** `n ≤ m·w`，都远弱于计数路线的 `2^(n-1)`。
  两条弱路线互相印证说明这个界是真的，**但不说明它有用**：真正的下界力量来自
  计数 / 限制 / 近似，而不是「树深度换 DNF 规模」这种逐点翻译。
-/

import PvsNP.DecisionTree
import PvsNP.DegreeVsSize

namespace PvsNP.DnfToTree

open PvsNP.ParityDnf
open PvsNP.DecisionTree

variable {n : ℕ}

/-! ## 1. 构造：一个合取项 → 一条「逐字面量查询」的链 -/

/-- 检查一个合取项：按字面量顺序逐个查询；全部满足输出 true，否则走 `next`。
    `b = true` 时查询命中走 `hi` 分支（继续），否则落回 `next`。 -/
def termTree : Term n → DT n → DT n
  | [], _next => .leaf true
  | (i, b) :: lits, next =>
      if b then .node i next (termTree lits next)
      else .node i (termTree lits next) next

/-- DNF → 决策树：依次检查每个合取项，全不满足输出 false。 -/
def dnfToTree : DNF n → DT n
  | [] => .leaf false
  | T :: rest => termTree T (dnfToTree rest)

/-! ## 2. 语义：逐点等于原 DNF -/

/-- 合取项在 cons 下的展开。 -/
lemma termEval_cons (x : Fin n → Bool) (i : Fin n) (b : Bool) (lits : Term n) :
    termEval x ((i, b) :: lits) = ((x i == b) && termEval x lits) := by
  simp [termEval, litEval]

/-- 一个合取项的树在 `x` 上的值 = 「这一项满足」或「走 next」。 -/
lemma termTree_spec (T : Term n) : ∀ (next : DT n) (x : Fin n → Bool),
    dtEval x (termTree T next) = (termEval x T || dtEval x next) := by
  induction T with
  | nil => intro next x; simp [termTree, termEval, dtEval]
  | cons l lits ih =>
      obtain ⟨i, b⟩ := l
      intro next x
      have h := ih next x
      cases b
      · show dtEval x (.node i (termTree lits next) next) = _
        cases hx : x i <;> simp [dtEval, termEval_cons, hx, h]
      · show dtEval x (.node i next (termTree lits next)) = _
        cases hx : x i <;> simp [dtEval, termEval_cons, hx, h]

/-- **`dnfToTree_spec`**：转成树后逐点等值，`dtEval x (dnfToTree D) = dnfEval x D`。 -/
theorem dnfToTree_spec (D : DNF n) (x : Fin n → Bool) :
    dtEval x (dnfToTree D) = dnfEval x D := by
  induction D with
  | nil => simp [dnfToTree, dtEval, dnfEval]
  | cons T rest ih =>
      show dtEval x (termTree T (dnfToTree rest)) = dnfEval x (T :: rest)
      rw [termTree_spec, ih]
      simp [dnfEval]

/-! ## 3. 深度：一个合取项加它的长度，整棵树加字面量总数 -/

/-- 一个合取项的树，深度 ≤ 它的宽度 + 后续树的深度。 -/
lemma termTree_depth (T : Term n) : ∀ (next : DT n),
    dtDepth (termTree T next) ≤ T.length + dtDepth next := by
  induction T with
  | nil => intro next; simp [termTree, dtDepth]
  | cons l lits ih =>
      obtain ⟨i, b⟩ := l
      intro next
      have h := ih next
      cases b
      · show dtDepth (.node i (termTree lits next) next) ≤ _
        have hm : max (dtDepth (termTree lits next)) (dtDepth next)
            ≤ lits.length + dtDepth next :=
          max_le h (by omega)
        simp only [dtDepth, List.length_cons]; omega
      · show dtDepth (.node i next (termTree lits next)) ≤ _
        have hm : max (dtDepth next) (dtDepth (termTree lits next))
            ≤ lits.length + dtDepth next :=
          max_le (by omega) h
        simp only [dtDepth, List.length_cons]; omega

/-- **细界**：整棵树的深度 ≤ DNF 的字面量总数 `size D`。 -/
lemma dnfToTree_depth_size (D : DNF n) : dtDepth (dnfToTree D) ≤ size D := by
  induction D with
  | nil => simp [dnfToTree, dtDepth, size]
  | cons T rest ih =>
      have h1 : dtDepth (termTree T (dnfToTree rest))
          ≤ T.length + dtDepth (dnfToTree rest) := termTree_depth T (dnfToTree rest)
      have hs : size (T :: rest) = T.length + size rest := by
        simp [size, List.map_cons, List.sum_cons]
      show dtDepth (termTree T (dnfToTree rest)) ≤ size (T :: rest)
      omega

/-- 字面量总数 ≤ 项数 × 宽度。 -/
lemma size_le_length_mul (D : DNF n) (w : ℕ) (hw : ∀ T ∈ D, T.length ≤ w) :
    size D ≤ D.length * w := by
  induction D with
  | nil => simp [size]
  | cons T rest ih =>
      have hT : T.length ≤ w := hw T (by simp)
      have hr : ∀ S ∈ rest, S.length ≤ w := fun S hS => hw S (by simp [hS])
      have h := ih hr
      have hs : size (T :: rest) = T.length + size rest := by
        simp [size, List.map_cons, List.sum_cons]
      rw [hs, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- **`dnfToTree_depth`**：`m` 项、每项宽度 ≤ `w` ⇒ 树深度 ≤ `m·w`。
    （实际只用到「深度 ≤ 字面量总数 ≤ 项数 × 宽度」，没有 `+1` 的额外损失。） -/
theorem dnfToTree_depth {m w : ℕ} (D : DNF n)
    (hm : D.length ≤ m) (hw : ∀ T ∈ D, T.length ≤ w) :
    dtDepth (dnfToTree D) ≤ m * w :=
  (dnfToTree_depth_size D).trans
    ((size_le_length_mul D w hw).trans (Nat.mul_le_mul_right w hm))

/-! ## 4. 第四条路线：与决策树下界相撞 ⇒ `n ≤ m·w` -/

/-- **`fourth_route`**：若 DNF 逐点等于 PARITY，则 `n ≤ m·w`。
    链：`n ≤ dtDepth (dnfToTree D)`（`parity_dt_depth`）`≤ m·w`（本卡第 3 条）。 -/
theorem fourth_route {m w : ℕ} (D : DNF n)
    (hm : D.length ≤ m) (hw : ∀ T ∈ D, T.length ≤ w)
    (h : ∀ x : Fin n → Bool, dnfEval x D = parity x) :
    n ≤ m * w := by
  have hdt : ∀ x : Fin n → Bool, dtEval x (dnfToTree D) = parity x :=
    fun x => (dnfToTree_spec D x).trans (h x)
  exact (parity_dt_depth (dnfToTree D) hdt).trans (dnfToTree_depth D hm hw)

/-- 与 R24 `degree_size_tradeoff` **同一形状**（把 `≤ m` 写成 `= m`）。 -/
theorem fourth_route_eq_form {m w : ℕ} (D : DNF n) (hm : D.length = m)
    (hw : ∀ T ∈ D, T.length ≤ w)
    (h : ∀ x : Fin n → Bool, dnfEval x D = parity x) :
    n ≤ m * w :=
  fourth_route D (le_of_eq hm) hw h

/-! ## 5. n = 3 的具体验算：真实深度 = 12 = m·w -/

/-- n = 3 的标准 PARITY DNF（4 个 minterm × 3 字面量）走第四条也得 `3 ≤ 4*3`。 -/
theorem fourth_route_parity3 : (3 : ℕ) ≤ 4 * 3 :=
  fourth_route parityDNF3 (by decide) (by decide) (by decide)

-- 4 项、每项宽 3，字面量总数 12。
#eval parityDNF3.length                  -- 4
#eval size parityDNF3                     -- 12
-- 转成树后的**真实深度**：4 项逐条检查 = 3 + 3 + 3 + 3 = 12（恰好取到 m·w）。
#eval dtDepth (dnfToTree parityDNF3)      -- 12
-- 树在全部 8 个输入上与 DNF 一致，且 DNF 与 PARITY 一致。
#eval (List.range 8).all
  (fun k => dtEval (bits3 k) (dnfToTree parityDNF3) == dnfEval (bits3 k) parityDNF3)  -- true
#eval (List.range 8).all
  (fun k => dnfEval (bits3 k) parityDNF3 == (psum (bits3 k) == 1))                    -- true

/-! ## 6. 公理足迹 -/

#print axioms dnfToTree_spec
#print axioms dnfToTree_depth
#print axioms fourth_route
#print axioms fourth_route_parity3

end PvsNP.DnfToTree
