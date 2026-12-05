/-
  PvsNP/ACC0XorScratch.lean  —  S2「陷阱侦察」草稿（2026-12-05）

  **这个文件只做侦察，不是 S2 本体。** 不碰任何现有 .lean，不改
  `Gate.ModTrivial` / `polyOfGate` / `totalDegree_polyOfGate_le` / `degree_le_of_depth`。

  三件事：
  §1 把计划里说的陷阱**钉成机检事实**：
     (a) 当前谓词已经把 `mod 2 [a,b,c]` 排除在外；
     (b) 放宽到 `k = 1 ∨ k = 2` 时，`2 * D` 这条界在 k=2、arity=3 处**为假**
         （XOR₃ 的任何表示多项式次数 ≥ 3，直接引用已机检的
          `ModTwoDegree.modTwo_degree_lower_bound`，不是新假设）；
     (c) 就算只看 arity=2，`polyOfGate` 的 k≠1 分支仍是占位符 0，
         语义上已经错（一个具体的 `≠`）。
  §2 给一个**不动现有定理**的替代接口草案：新谓词 `ModBinary`（k=2 且 arity=2）
     + 新多项式 `polyOfGateB`（真的写 `x + y - 2xy`）；主引理只写 `Prop` 签名，
     谓词的非平凡实例（收一个、拒一个）在这里当场验掉。

  编译：`lake build PvsNP.ACC0XorScratch`（零 sorry / 零 axiom）。
-/

import PvsNP.ModTwoDegreeLowerBound

set_option autoImplicit false

namespace PvsNP

/-! ## §1 陷阱的三个具体面 -/

namespace ACC0XorScratch

open PvsNP.ACC0Syntax
open PvsNP.ACC0Algebraize

/-! ### (a) 当前 `ModTrivial` 确实挡住了变长 MOD₂ -/

theorem modTrivial_rejects_ternary_xor (a b c : Nat) :
    ¬ (Gate.mod 2 [a, b, c]).ModTrivial := by
  simp [Gate.ModTrivial]

theorem modTrivial_rejects_binary_xor (a b : Nat) :
    ¬ (Gate.mod 2 [a, b]).ModTrivial := by
  simp [Gate.ModTrivial]

/-! ### (b) 放宽谓词后 `totalDegree_polyOfGate_le` 断在哪

  断点不是数学，是**类型检查**，位置 `PvsNP/ACC0Algebraize.lean:413`：

      | mod k args =>
          have hk : k = 1 := hg          -- ← 这一行

  `hg : g.ModTrivial`，`cases g` 之后 `hg : (Gate.mod k args).ModTrivial`，
  按定义**就是** `k = 1`，所以现在靠 definitional unfolding 直接过。
  把谓词换成 `k = 1 ∨ k = 2`，`hg` 的类型变成 `k = 1 ∨ k = 2`，
  这一行立刻 type mismatch；删掉类型标注改成 `have hk := hg` 也只是把错误推到
  下一行 `subst hk`／`simp [polyOfGate]`。同一处镜像在 `eval_polyOfGate`
  （`ACC0Algebraize.lean:263`），语义侧同样断。

  下面的引理就是把「拿不出 k = 1」写成定理：放宽后的谓词**不蕴含** k = 1。 -/
theorem relaxed_predicate_does_not_give_k_eq_one :
    ¬ (∀ k : Nat, (k = 1 ∨ k = 2) → k = 1) := by
  intro h
  have h2 : (2 : Nat) = 1 := h 2 (Or.inr rfl)
  omega

/-- 数值版本：`2 * D`（D = 1）给 2，而三元 XOR 需要 3 次。 -/
theorem two_mul_one_lt_three : 2 * 1 < 3 := by norm_num
/-! ### (b') 数学上的真反例：XOR₃ 不存在 2 次表示

  这不是新假设——`modTwo_degree_lower_bound`（已机检，`(2:F) ≠ 0`）对 n = 3 直接给
  `3 ≤ totalDegree`。所以「只要 k = 2 就用 2*D 界」在 `mod 2 [a,b,c]` 上是**假命题**：
  哪怕把 `polyOfGate` 的 k=2 分支写成「正确的 XOR 多项式」，次数也会是 3 > 2*1。
  这正是计划 §S2「怎么死 1」那条「会静默造假定理」。 -/

/-- 三元布尔奇偶（与 `parityFn` 同形的 Bool 版）。 -/
def xor3b (x : Fin 3 → Bool) : Bool :=
  decide (Odd ((Finset.univ.filter (fun i => x i)).card))

theorem parityFn_three_eq_bit (x : Fin 3 → Bool) :
    ModTwoDegree.parityFn (F := ℚ) 3 x = bit (xor3b x) := by
  unfold ModTwoDegree.parityFn xor3b bit
  by_cases h : Odd ((Finset.univ.filter (fun i => x i)).card) <;> simp [h]

/-- **任何在立方体上表示 XOR₃ 的多项式，全次数 ≥ 3**（char ≠ 2）。 -/
theorem xor3_degree_lower (p : MvPolynomial (Fin 3) ℚ)
    (hp : ∀ x : Fin 3 → Bool,
      MvPolynomial.eval (fun i => bit (x i)) p = bit (xor3b x)) :
    3 ≤ p.totalDegree := by
  refine ModTwoDegree.modTwo_degree_lower_bound (F := ℚ) (by norm_num) 3 p (fun x => ?_)
  rw [parityFn_three_eq_bit]
  exact hp x

/-- **反例命题（已证）**：次数 ≤ 2 的多项式不可能表示 XOR₃。
    即「k = 2 ⇒ 次数 ≤ 2*D」在 arity = 3 处为假。 -/
theorem no_degree_two_poly_for_xor3 :
    ¬ ∃ p : MvPolynomial (Fin 3) ℚ, p.totalDegree ≤ 2 ∧
      ∀ x : Fin 3 → Bool, MvPolynomial.eval (fun i => bit (x i)) p = bit (xor3b x) := by
  rintro ⟨p, hdeg, hp⟩
  have h3 := xor3_degree_lower p hp
  omega

/-! ### (c) arity = 2 也不行：`polyOfGate` 的 k≠1 分支是占位符 -/
/-- 具体 `≠`：`mod 2 [0,1]` 在全 1 输入上求值为 `true`，而 `polyOfGate` 给常数 0。
    所以 S2 必须**重写**门多项式，不是「放宽谓词」就能过。 -/
theorem placeholder_gap_mod_two :
    MvPolynomial.eval (fun _ : Fin 2 => (1 : ℚ))
        (polyOfGate (F := ℚ) 2 [MvPolynomial.X 0, MvPolynomial.X 1]
          (Gate.mod 2 [0, 1]))
      ≠ bit (Gate.eval [true, true] [true, true] (Gate.mod 2 [0, 1])) := by
  norm_num [polyOfGate, Gate.eval, bit]

end ACC0XorScratch

/-! ## §2 替代接口草案（只写签名；不动现有定理） -/

namespace ACC0Syntax

/-- **新谓词**：k = 2 **且** arity = 2 才收；其余 mod 门仍要求 k = 1。
    关键在 `args.length = 2`：`mod 2 [a,b,c]` 被拒，`2*D` 界才不会被 arity 撑破。 -/
def Gate.ModBinary : Gate → Prop
  | .mod 2 args => args.length = 2
  | .mod k _ => k = 1
  | _ => True

def Circuit.ModBinary (C : Circuit) : Prop := ∀ nd ∈ C.nodes, nd.gate.ModBinary

end ACC0Syntax

namespace ACC0XorScratch

open PvsNP.ACC0Syntax
open PvsNP.ACC0Algebraize

-- 非平凡实例先验掉（AGENTS.md 红线 6）：收一个、拒一个。
example : Gate.ModBinary (Gate.mod 2 [0, 1]) := rfl
example : ¬ Gate.ModBinary (Gate.mod 2 [0, 1, 2]) := by simp [Gate.ModBinary]
example : Gate.ModBinary (Gate.mod 1 []) := rfl

section PolyB

variable {F : Type*} [Field F]

/-- **新门多项式**：只给 arity-2 的 XOR 写真式子 `x + y - 2xy`（次数 2，与 AND 同阶），
    其余一律委托给现有 `polyOfGate`（k = 1 分支因此原样保留，不用重证）。 -/
noncomputable def polyOfGateB (n : Nat) (P : List (MvPolynomial (Fin n) F)) :
    Gate → MvPolynomial (Fin n) F
  | .mod 2 [a, b] => P.getD a 0 + P.getD b 0 - 2 * (P.getD a 0 * P.getD b 0)
  | g => polyOfGate (F := F) n P g

noncomputable def polyStepB (n : Nat) (acc : List (MvPolynomial (Fin n) F)) (nd : Node) :
    List (MvPolynomial (Fin n) F) :=
  acc ++ [polyOfGateB (F := F) n acc nd.gate]

noncomputable def polyValsB (n : Nat) (C : Circuit) : List (MvPolynomial (Fin n) F) :=
  C.nodes.foldl (polyStepB (F := F) n) []

noncomputable def polyEvalB (n : Nat) (C : Circuit) : MvPolynomial (Fin n) F :=
  (polyValsB (F := F) n C).getD ((polyValsB (F := F) n C).length - 1) 0

end PolyB

/-- 最终命题里的 `xorFn`（与 `parityFn` 同形，Bool 侧）。 -/
def xorFn (n : Nat) (x : Fin n → Bool) : Bool :=
  decide (Odd ((Finset.univ.filter (fun i => x i)).card))

/-- 草案引理 1（**门级语义**）：`ModBinary` 门上，多项式求值 = bit(布尔值)。
    S2 要证的就是它；k=2 分支只需新的 `bit_xor : bit (a != b) = x + y - 2xy`。
    备注：这个引理**不需要** `(2:F) ≠ 0`（char 2 时 `x+y-2xy = x+y` 在立方体上仍等于 XOR）。 -/
def EvalPolyOfGateB : Prop :=
  ∀ (F : Type) [Field F], ∀ (n : Nat) (P : List (MvPolynomial (Fin n) F))
    (x vals : List Bool) (v : Fin n → F) (g : Gate),
    x.length = n →
    (∀ i (h : i < n), v ⟨i, h⟩ = bit (x.getD i false)) →
    (∀ j, MvPolynomial.eval v (P.getD j 0) = bit (vals.getD j false)) →
    g.ModBinary →
    MvPolynomial.eval v (polyOfGateB (F := F) n P g) = bit (g.eval x vals)

/-- 草案引理 2（**门级次数**，即 `totalDegree_polyOfGate_le` 的 XOR 版）：
    引用次数 ≤ D ⇒ 门次数 ≤ 2D。k=2 分支：`deg(a + b - 2ab) ≤ max(D, 2D) = 2D`。 -/
def GateDegreeB : Prop :=
  ∀ (F : Type) [Field F], ∀ (n D : Nat) (P : List (MvPolynomial (Fin n) F)) (g : Gate),
    1 ≤ D → g.ModBinary →
    (∀ i ∈ g.refs, (P.getD i 0).totalDegree ≤ D) →
    (polyOfGateB (F := F) n P g).totalDegree ≤ 2 * D

/-- 草案引理 3（**电路级低次性**）：结构照抄 `degree_le_of_depth`，只换谓词和多项式。 -/
def DegreeLeOfDepthBinMod : Prop :=
  ∀ (F : Type) [Field F], ∀ (n : Nat) (C : Circuit),
    C.WellFormed → C.ModBinary →
    (polyEvalB (F := F) n C).totalDegree ≤ 2 ^ C.depth

/-- 最终装配目标（S2 的交卷命题；`h2` 在这里必须留，因为下界侧要用）。 -/
def Acc0NoParityOfDepthXor : Prop :=
  ∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ (n : Nat) (C : Circuit),
    C.WellFormed → C.ModBinary →
    (∀ x : Fin n → Bool, C.eval (List.ofFn x) = xorFn n x) →
    n ≤ 2 ^ C.depth

end ACC0XorScratch
end PvsNP
