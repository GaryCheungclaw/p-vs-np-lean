/-
  PvsNP/ApproxTable.lean — R31b：AND₃ / OR₃ 在 GF(3) 上的**近似误差真表**（n = 3 穷举）

  背景：`ApproxDemo.lean`（R29）在 n = 2 上发现次数 0 与次数 1 的最小误差都是 1，
  玩具未能区分次数。本卡把规模推到 n = 3（8 个布尔点），在 GF(3) 上穷举全部 ANF
  多项式，算每个次数上限 t 下的**最小 Hamming 误差**（8 点全算，不挑输入分布）。

  表示与计数（GF(3)，n = 3）：每个子集 S ⊆ {0,1,2} 一个系数（多线性 ANF）；布尔立方上
  xᵢ² = xᵢ，故任何多项式在 8 点上与某个多线性 ANF 一致且次数不升 —— 枚举 ANF 是 WLOG。
  子集共 8 个 ⇒ 全部 3⁸ = 6561 个：≤ 0 有 3 个常数；≤ 1 有 3⁴ = **81** 个仿射；
  ≤ 2 有 3⁷ = 2187 个；≤ 3 有 6561 个。

  ## 穷举结果（Python，8 点全算）

  | t | 多项式数 | AND₃ 最小误差 | 最大 | 平均 | 误差 = 1 的个数 |
  |---|---|---|---|---|---|
  | 0 | 3     | **1** | 8 | 5.3333 | 1（常数 0） |
  | 1 | 81    | **1** | 8 | 5.3333 | 1（常数 0） |
  | 2 | 2187  | **1** | 8 | 5.3333 | 8 |
  | 3 | 6561  | **0** | 8 | 5.3333 | 16（含唯一精确者 xyz） |

  OR₃ 的表**逐项相同**（对偶：OR₃(x) = 1 − AND₃(1−x)）。**t = 0、1、2 的最小误差全 = 1，
  没有分离**：次数从 0 升到 2 没换来任何误差改善，达到最小误差的仍是**平凡常数**
  （AND₃ 用常数 0，只错在 111；OR₃ 用常数 1，只错在 000）。误差 1 → 0 只在 **t = 3**
  （精确次数）发生。

  这不是 n = 3 的偶然：常数 0 对 AND_k 在整个立方上只错全 1 一点（误差 1），
  而 t < k 时不存在精确表示 ⇒ 任意 n、任意 t < k，最小误差恒 = 1
  （Python 另核 n = 4：t ≤ 2 最小误差仍 = 1）。即**「确定型多项式 + 全立方
  Hamming 误差」这个度量本身是退化的**，不可能展示次数收益；R–S 的力量来自
  **概率多项式**与乘积分布。本卡如实记录：这个玩具度量下，次数不省误差。

  ## 机检内容（n = 3，全部具体整数）

  §1 `and3_min_err_0/1/2 = 1`、`or3_min_err_0/1/2 = 1`（三个次数上限，两个函数）
  §2 下界统一用 Möbius/交错和：次数 ≤ 2 的 ANF 满足
      `f(111) − f(110) − f(101) − f(011) + f(100) + f(010) + f(001) − f(000) = 0`
      （每个 ≤ 2 次单项式在交错和里系数为 0 —— `ring` 可证）；
      而 AND₃ / OR₃ 的交错和都是 **1** ≠ 0 ⇒ 次数 ≤ 2 一律不可精确 ⇒ 每个都 ≥ 1 错。
  §3 上界靠平凡常数（AND₃：常数 0 错 1；OR₃：常数 1 错 1）。
  §4 `and3_separation_fails`：t = 1 的最小误差**不小于** t = 0（相等，没省）。
  §5 t = 3 精确：`and3_exact_degree_three` / `or3_exact_degree_three`。

  零 sorry / admit / 新增 axiom。诚实条款：n = 3（及 n = 4 抽样）穷举 ≠ 一般结论；
  只给数字与上述结构性论证，不声称任何电路下界。
-/

import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace PvsNP
namespace ApproxTable

/-! ## §0 位嵌入、ANF 枚举、误差计数 -/

/-- 布尔位嵌入 GF(3)：`true ↦ 1`，`false ↦ 0`。 -/
def bit (b : Bool) : ZMod 3 := if b then 1 else 0

def and3Bool (x : Fin 3 → Bool) : Bool := x 0 && x 1 && x 2

def or3Bool (x : Fin 3 → Bool) : Bool := x 0 || x 1 || x 2

/-- 次数 0：常数。 -/
def evalConst (c : ZMod 3) : (Fin 3 → Bool) → ZMod 3 := fun _ => c

/-- 次数 ≤ 1：`c₀ + c₁x + c₂y + c₃z`。 -/
def evalAff (c : Fin 4 → ZMod 3) (x : Fin 3 → Bool) : ZMod 3 :=
  c 0 + c 1 * bit (x 0) + c 2 * bit (x 1) + c 3 * bit (x 2)

/-- 次数 ≤ 2：再补 `xy, xz, yz`。 -/
def evalQuad (c : Fin 7 → ZMod 3) (x : Fin 3 → Bool) : ZMod 3 :=
  c 0 + c 1 * bit (x 0) + c 2 * bit (x 1) + c 3 * bit (x 2)
    + c 4 * (bit (x 0) * bit (x 1)) + c 5 * (bit (x 0) * bit (x 2))
    + c 6 * (bit (x 1) * bit (x 2))

/-- 次数 ≤ 3：再补 `xyz`（8 个系数，与 8 个子集一一对应）。 -/
def evalCubic (c : Fin 8 → ZMod 3) (x : Fin 3 → Bool) : ZMod 3 :=
  c 0 + c 1 * bit (x 0) + c 2 * bit (x 1) + c 3 * bit (x 2)
    + c 4 * (bit (x 0) * bit (x 1)) + c 5 * (bit (x 0) * bit (x 2))
    + c 6 * (bit (x 1) * bit (x 2))
    + c 7 * (bit (x 0) * bit (x 1) * bit (x 2))

/-- 多项式 `f` 相对布尔函数 `g` 在 8 个输入上的**错误个数**（全立方，无偏）。 -/
def errCount (f : (Fin 3 → Bool) → ZMod 3) (g : (Fin 3 → Bool) → Bool) : ℕ :=
  (Finset.univ.filter (fun x => f x ≠ bit (g x))).card

/-- 零误差 ⇔ 逐点精确。 -/
theorem errCount_eq_zero_iff {f : (Fin 3 → Bool) → ZMod 3}
    {g : (Fin 3 → Bool) → Bool} : errCount f g = 0 ↔ ∀ x, f x = bit (g x) := by
  unfold errCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h x
    by_contra hx
    exact h (Finset.mem_univ x) hx
  · intro h x _ hx
    exact hx (h x)

/-- 不能逐点精确 ⇒ 至少错 1 个。 -/
theorem one_le_errCount_of_not_exact {f : (Fin 3 → Bool) → ZMod 3}
    {g : (Fin 3 → Bool) → Bool} (h : ¬ ∀ x, f x = bit (g x)) : 1 ≤ errCount f g := by
  by_contra hlt
  have h0 : errCount f g = 0 := by omega
  exact h (errCount_eq_zero_iff.mp h0)

/-! ## §1 Möbius 交错和：次数 ≤ 2 一律为零，两个目标函数都为 1 -/

/-- 8 点上的交错和（`(-1)^{|x|}` 权重）。 -/
def altSum (f : (Fin 3 → Bool) → ZMod 3) : ZMod 3 :=
  f ![true, true, true] - f ![true, true, false] - f ![true, false, true]
    - f ![false, true, true] + f ![true, false, false] + f ![false, true, false]
    + f ![false, false, true] - f ![false, false, false]

/-- 仿射的交错和恒为 0（每个单项式权重和为 0，任意交换环上成立）。 -/
theorem altSum_aff (c : Fin 4 → ZMod 3) : altSum (fun x => evalAff c x) = 0 := by
  simp [altSum, evalAff, bit]
  ring

/-- 二次（次数 ≤ 2）的交错和恒为 0。 -/
theorem altSum_quad (c : Fin 7 → ZMod 3) : altSum (fun x => evalQuad c x) = 0 := by
  simp [altSum, evalQuad, bit]
  ring

theorem altSum_and3 : altSum (fun x => bit (and3Bool x)) = 1 := by
  simp [altSum, bit, and3Bool]

theorem altSum_or3 : altSum (fun x => bit (or3Bool x)) = 1 := by
  simp [altSum, bit, or3Bool]

/-- 交错和非零 ⇒ 不可精确表示 AND₃（次数 ≤ 2 都适用）。 -/
theorem and3_no_exact_of_altSum_zero {f : (Fin 3 → Bool) → ZMod 3} (h : altSum f = 0) :
    ¬ (∀ x : Fin 3 → Bool, f x = bit (and3Bool x)) := by
  intro hx
  have h2 : altSum f = altSum (fun x => bit (and3Bool x)) := by rw [funext hx]
  rw [h2, altSum_and3] at h
  exact one_ne_zero h

/-- 交错和非零 ⇒ 不可精确表示 OR₃。 -/
theorem or3_no_exact_of_altSum_zero {f : (Fin 3 → Bool) → ZMod 3} (h : altSum f = 0) :
    ¬ (∀ x : Fin 3 → Bool, f x = bit (or3Bool x)) := by
  intro hx
  have h2 : altSum f = altSum (fun x => bit (or3Bool x)) := by rw [funext hx]
  rw [h2, altSum_or3] at h
  exact one_ne_zero h

theorem and3_no_affine_exact (c : Fin 4 → ZMod 3) :
    ¬ (∀ x : Fin 3 → Bool, evalAff c x = bit (and3Bool x)) :=
  and3_no_exact_of_altSum_zero (altSum_aff c)

theorem and3_no_quad_exact (c : Fin 7 → ZMod 3) :
    ¬ (∀ x : Fin 3 → Bool, evalQuad c x = bit (and3Bool x)) :=
  and3_no_exact_of_altSum_zero (altSum_quad c)

theorem or3_no_affine_exact (c : Fin 4 → ZMod 3) :
    ¬ (∀ x : Fin 3 → Bool, evalAff c x = bit (or3Bool x)) :=
  or3_no_exact_of_altSum_zero (altSum_aff c)

theorem or3_no_quad_exact (c : Fin 7 → ZMod 3) :
    ¬ (∀ x : Fin 3 → Bool, evalQuad c x = bit (or3Bool x)) :=
  or3_no_exact_of_altSum_zero (altSum_quad c)

/-! ## §2 具体误差数（`decide`，8 点全算） -/

theorem errConst0_and3 : errCount (evalConst 0) and3Bool = 1 := by decide
theorem errConst1_or3 : errCount (evalConst 1) or3Bool = 1 := by decide

theorem errAff0_and3 : errCount (evalAff 0) and3Bool = 1 := by decide
theorem errAffOne_or3 : errCount (evalAff ![1, 0, 0, 0]) or3Bool = 1 := by decide
theorem errQuad0_and3 : errCount (evalQuad 0) and3Bool = 1 := by decide
theorem errQuadOne_or3 : errCount (evalQuad ![1, 0, 0, 0, 0, 0, 0]) or3Bool = 1 := by decide

/-! ## §3 最小误差（三个次数上限 × 两个函数） -/

abbrev AffCoeff := Fin 4 → ZMod 3
abbrev QuadCoeff := Fin 7 → ZMod 3

def minErrConstOf (g : (Fin 3 → Bool) → Bool) : ℕ :=
  (Finset.univ.image (fun c : ZMod 3 => errCount (evalConst c) g)).min'
    ⟨errCount (evalConst 0) g, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

def minErrAffOf (g : (Fin 3 → Bool) → Bool) : ℕ :=
  (Finset.univ.image (fun c : AffCoeff => errCount (evalAff c) g)).min'
    ⟨errCount (evalAff 0) g, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

def minErrQuadOf (g : (Fin 3 → Bool) → Bool) : ℕ :=
  (Finset.univ.image (fun c : QuadCoeff => errCount (evalQuad c) g)).min'
    ⟨errCount (evalQuad 0) g, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

/-- 通用小工具：值全 ≥ 1 且有人取 1 ⇒ 最小值 = 1。 -/
theorem min'_image_eq_one {α : Type*} [Fintype α] (f : α → ℕ)
    (h : (Finset.univ.image f).Nonempty) (h1 : ∀ a, 1 ≤ f a) (h2 : ∃ a, f a = 1) :
    (Finset.univ.image f).min' h = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha⟩ := h2
    exact (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)).trans_eq ha
  · refine Finset.le_min' _ h 1 ?_
    intro y hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
    exact h1 a

theorem and3_min_err_0 : minErrConstOf and3Bool = 1 := by
  unfold minErrConstOf
  exact min'_image_eq_one _ _ (fun c => by revert c; decide) ⟨0, errConst0_and3⟩

theorem and3_min_err_1 : minErrAffOf and3Bool = 1 := by
  unfold minErrAffOf
  exact min'_image_eq_one _ _ (fun c => one_le_errCount_of_not_exact (and3_no_affine_exact c))
    ⟨0, errAff0_and3⟩

theorem and3_min_err_2 : minErrQuadOf and3Bool = 1 := by
  unfold minErrQuadOf
  exact min'_image_eq_one _ _ (fun c => one_le_errCount_of_not_exact (and3_no_quad_exact c))
    ⟨0, errQuad0_and3⟩

theorem or3_min_err_0 : minErrConstOf or3Bool = 1 := by
  unfold minErrConstOf
  exact min'_image_eq_one _ _ (fun c => by revert c; decide)
    ⟨1, errConst1_or3⟩

theorem or3_min_err_1 : minErrAffOf or3Bool = 1 := by
  unfold minErrAffOf
  exact min'_image_eq_one _ _ (fun c => one_le_errCount_of_not_exact (or3_no_affine_exact c))
    ⟨![1, 0, 0, 0], errAffOne_or3⟩

theorem or3_min_err_2 : minErrQuadOf or3Bool = 1 := by
  unfold minErrQuadOf
  exact min'_image_eq_one _ _
    (fun c => one_le_errCount_of_not_exact (or3_no_quad_exact c))
    ⟨![1, 0, 0, 0, 0, 0, 0], errQuadOne_or3⟩

/-! ## §4 判死条款：次数没换来误差改善 -/

theorem and3_separation_fails :
    ¬ (minErrAffOf and3Bool < minErrConstOf and3Bool) := by
  rw [and3_min_err_1, and3_min_err_0]
  exact lt_irrefl 1

theorem or3_separation_fails :
    ¬ (minErrAffOf or3Bool < minErrConstOf or3Bool) := by
  rw [or3_min_err_1, or3_min_err_0]
  exact lt_irrefl 1

/-- 每个次数 ≤ 2 的多项式都至少错 1 个：无一能击败平凡常数。 -/
theorem and3_approx_no_gain :
    (∀ c : AffCoeff, 1 ≤ errCount (evalAff c) and3Bool) ∧
    (∀ c : QuadCoeff, 1 ≤ errCount (evalQuad c) and3Bool) :=
  ⟨fun c => one_le_errCount_of_not_exact (and3_no_affine_exact c),
   fun c => one_le_errCount_of_not_exact (and3_no_quad_exact c)⟩

/-! ## §5 精确（t = 3 才把误差打到 0） -/

def and3Poly : Fin 8 → ZMod 3 := ![0, 0, 0, 0, 0, 0, 0, 1]
def or3Poly : Fin 8 → ZMod 3 := ![0, 1, 1, 1, 2, 2, 2, 1]

theorem and3_cubic_exact (x : Fin 3 → Bool) :
    evalCubic and3Poly x = bit (and3Bool x) := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    simp [evalCubic, and3Poly, bit, and3Bool, h0, h1, h2] <;> decide

theorem or3_cubic_exact (x : Fin 3 → Bool) :
    evalCubic or3Poly x = bit (or3Bool x) := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    simp [evalCubic, or3Poly, bit, or3Bool, h0, h1, h2] <;> decide

theorem and3_exact_degree_three :
    (∃ c : Fin 8 → ZMod 3, ∀ x : Fin 3 → Bool, evalCubic c x = bit (and3Bool x)) ∧
    (∀ c : QuadCoeff, ¬ ∀ x : Fin 3 → Bool, evalQuad c x = bit (and3Bool x)) ∧
    (∀ c : AffCoeff, ¬ ∀ x : Fin 3 → Bool, evalAff c x = bit (and3Bool x)) :=
  ⟨⟨and3Poly, and3_cubic_exact⟩, and3_no_quad_exact, and3_no_affine_exact⟩

theorem or3_exact_degree_three :
    (∃ c : Fin 8 → ZMod 3, ∀ x : Fin 3 → Bool, evalCubic c x = bit (or3Bool x)) ∧
    (∀ c : QuadCoeff, ¬ ∀ x : Fin 3 → Bool, evalQuad c x = bit (or3Bool x)) ∧
    (∀ c : AffCoeff, ¬ ∀ x : Fin 3 → Bool, evalAff c x = bit (or3Bool x)) :=
  ⟨⟨or3Poly, or3_cubic_exact⟩, or3_no_quad_exact, or3_no_affine_exact⟩

/-! ## §6 真值表抽样（`#eval`） -/

#eval (Finset.univ.filter (fun x : Fin 3 → Bool => evalConst 1 x ≠ bit (or3Bool x))).card
#eval (Finset.univ.filter (fun x : Fin 3 → Bool => evalCubic and3Poly x ≠ bit (and3Bool x))).card

/-! ## §7 公理足迹自检 -/

#print axioms and3_min_err_0
#print axioms and3_min_err_1
#print axioms and3_min_err_2
#print axioms or3_min_err_1
#print axioms and3_separation_fails
#print axioms and3_approx_no_gain
#print axioms and3_exact_degree_three
#print axioms or3_exact_degree_three

end ApproxTable
end PvsNP
