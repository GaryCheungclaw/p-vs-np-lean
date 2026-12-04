/-
  PvsNP/ApproxDemo.lean — R29：多项式方法的「近似」机制（n = 2 最小演示）

  背景：三条精确路线（R24 次数、R25 顶点覆盖、R27 DNF→决策树）都只给出弱界
  `n ≤ m·w`，已三次机检、结果一致。Razborov–Smolensky 的力量不在精确表示，
  而在**允许错误**。本卡只做一个可机检的**玩具演示**：说明「允许错误」如何
  换来次数下降。

  ## 机检清单

  §1 精确：AND₂（`x 0 && x 1`）在 GF(3) 上**次数 = 2**
      · `and2Poly_eval`：`X 0 * X 1` 在 4 个布尔点上等于 AND₂；
      · `andPoly_degree`：其次数 ≤ 2；
      · `and2_not_degree1_exact`：任何次数 ≤ 1 的多项式都**不能精确表示** AND₂
        （仿射分解 + 四点上 `0 = 1` 的矛盾，与 `NoDegreeOneModThree` 同法）；
      · `and2_exact_degree_two`：打包 ⇒ 精确表示恰好需要次数 2。

  §2 近似：次数 ≤ 1 可以只错 1 个（ε = 1/4）
      · `q1 := C 2 + X 0 + X 1`；`q1_degree : totalDegree ≤ 1`；
      · `q1_errCount : errCount q1 = 1`；
      · `and2_degree1_approx`：∃ p, 次数 ≤ 1 ∧ 错 1 个 ∧ `ApproxOn p (1/4)`。

  §3 判死条款的实测：任务书建议的 `(x + y)/2`（= `2*(x+y)`，GF(3) 上 `2⁻¹ = 2`）
      在 4 个输入上**错 2 个**（不是 1 个）：
      (0,0)→0 ✓、(0,1)→2 ✗、(1,0)→2 ✗、(1,1)→1 ✓。
      `avg_errCount : errCount avg = 2`、`avg_not_approx_quarter : ¬ ApproxOn avg (1/4)`。
      因此 §2 改用 `q1 = 2 + x + y`（错 1 个），并如实记录这次失败。

  §4 次数 0：常数多项式至少错 1 个（常数 0 错 1 个、常数 1 错 3 个、常数 2 错 4 个）
      · `const_error_ge_one`、`and2_no_degree0_exact`。

  §5 `approx_cheaper`：精确要 2 次，近似只要 1 次（一句话结论，打包 §1 + §2）。

  ## 诚实条款

  1. 这是 **n = 2 的玩具演示**，不是 Razborov–Smolensky。R–S 引理做的是
     **一般 k、误差指数小、次数 O(√k)** 的多项式近似，本卡**不证明它**，
     也不能把本卡当成「近似方法已实现」。
  2. 在 n = 2、ε = 1/4 这个阈值下，常数 0（次数 0）也恰好错 1 个，
     所以本演示**不能**区分「次数 0」和「次数 1」的近似能力；
     真正需要 n 变大（或 ε 变小）才能显出次数阶的差距。这一点在 §4 末端注明。
  3. 精确次数 = 2 的结论是引用/重证的 `NoDegreeOneModThree` 同型论证
     （那里是 NOR，这里是 AND，四点值相反，矛盾方向相同）。

  零 sorry / admit / 新增 axiom。
-/

import PvsNP.NoDegreeOneModThree
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace PvsNP
namespace ApproxDemo

open MvPolynomial

/-! ## §0 位嵌入、真值表、误差计数 -/

/-- 布尔位嵌入 GF(3)：`true ↦ 1`，`false ↦ 0`。 -/
noncomputable def bit (b : Bool) : ZMod 3 := if b then 1 else 0

/-- 二元合取的真值表。 -/
def and2Bool (x : Fin 2 → Bool) : Bool := x 0 && x 1

/-- 四个布尔输入，按 (0,0)、(0,1)、(1,0)、(1,1) 排列。 -/
def cube4 : List (Fin 2 → Bool) :=
  [![false, false], ![false, true], ![true, false], ![true, true]]

/-- 多项式 `p` 在四个输入上的**错误个数**。 -/
noncomputable def errCount (p : MvPolynomial (Fin 2) (ZMod 3)) : ℕ :=
  (cube4.filter (fun x => eval (fun i => bit (x i)) p ≠ bit (and2Bool x))).length

/-- 近似正确：错误个数 / 4 ≤ ε。 -/
noncomputable def ApproxOn (p : MvPolynomial (Fin 2) (ZMod 3)) (ε : ℚ) : Prop :=
  (errCount p : ℚ) / 4 ≤ ε

/-- 有一个错误点，就至少错 1 个。 -/
theorem one_le_errCount_of_err {p : MvPolynomial (Fin 2) (ZMod 3)} {x : Fin 2 → Bool}
    (hx : x ∈ cube4)
    (h : eval (fun i => bit (x i)) p ≠ bit (and2Bool x)) : 1 ≤ errCount p := by
  unfold errCount
  exact List.length_pos_iff_ne_nil.mpr
    (List.ne_nil_of_mem (List.mem_filter_of_mem hx (by rw [decide_eq_true_eq]; exact h)))

/-! ## §1 精确：AND₂ 在 GF(3) 上次数 = 2 -/

/-- `X 0 * X 1` 在四个布尔点上等于 AND₂（逐点验证四种情形）。 -/
theorem and2Poly_eval (x : Fin 2 → Bool) :
    eval (fun i => bit (x i)) (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 3))
      = bit (and2Bool x) := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> simp [bit, and2Bool, h0, h1]

/-- 上界：`X 0 * X 1` 的全次数 ≤ 2。 -/
theorem andPoly_degree :
    (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 3)).totalDegree ≤ 2 := by
  have h : (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 3)).totalDegree
      ≤ (X 0 : MvPolynomial (Fin 2) (ZMod 3)).totalDegree
        + (X 1 : MvPolynomial (Fin 2) (ZMod 3)).totalDegree :=
    totalDegree_mul (X 0) (X 1)
  rw [totalDegree_X, totalDegree_X] at h
  simpa using h

/-- **下界（核心）**：次数 ≤ 1 的多项式不能在四点精确表示 AND₂。
    仿射 `p = c + a₀x + a₁y`，四点给出 `c = 0`、`c+a₀ = 0`、`c+a₁ = 0`、
    `c+a₀+a₁ = 1`，线性组合得 `1 = 0`，矛盾。 -/
theorem and2_not_degree1_exact (p : MvPolynomial (Fin 2) (ZMod 3))
    (hp : p.totalDegree ≤ 1) :
    ¬ (∀ x : Fin 2 → Bool,
        eval (fun i => bit (x i)) p = bit (and2Bool x)) := by
  intro hrep
  obtain ⟨c, a, hp_eq⟩ := PvsNP.ACC0ModThreeArity3.eq_affine_of_totalDegree_le_one p hp
  have h00 : c = 0 := by
    have h := hrep ![false, false]
    rw [hp_eq, PvsNP.ACC0ModThreeArity3.eval_affine] at h
    simpa [bit, and2Bool, Fin.sum_univ_two] using h
  have h10 : c + a 0 = 0 := by
    have h := hrep ![true, false]
    rw [hp_eq, PvsNP.ACC0ModThreeArity3.eval_affine] at h
    simpa [bit, and2Bool, Fin.sum_univ_two] using h
  have h01 : c + a 1 = 0 := by
    have h := hrep ![false, true]
    rw [hp_eq, PvsNP.ACC0ModThreeArity3.eval_affine] at h
    simpa [bit, and2Bool, Fin.sum_univ_two] using h
  have h11 : c + (a 0 + a 1) = 1 := by
    have h := hrep ![true, true]
    rw [hp_eq, PvsNP.ACC0ModThreeArity3.eval_affine] at h
    simpa [bit, and2Bool, Fin.sum_univ_two] using h
  have hE : (c + (a 0 + a 1)) - (c + a 0) - (c + a 1) + c = (0 : ZMod 3) := by ring
  rw [h11, h10, h01, h00] at hE
  simp only [sub_zero] at hE
  exact one_ne_zero hE

/-- 上界打包：存在次数 ≤ 2 的精确表示。 -/
theorem and2_degree2_suffices :
    ∃ p : MvPolynomial (Fin 2) (ZMod 3),
      p.totalDegree ≤ 2 ∧
        ∀ x : Fin 2 → Bool, eval (fun i => bit (x i)) p = bit (and2Bool x) :=
  ⟨X 0 * X 1, andPoly_degree, and2Poly_eval⟩

/-- **精确次数恰为 2**：次数 2 足够，次数 ≤ 1 不够。 -/
theorem and2_exact_degree_two :
    (∃ p : MvPolynomial (Fin 2) (ZMod 3),
        p.totalDegree ≤ 2 ∧
          ∀ x : Fin 2 → Bool, eval (fun i => bit (x i)) p = bit (and2Bool x)) ∧
    (∀ p : MvPolynomial (Fin 2) (ZMod 3), p.totalDegree ≤ 1 →
        ¬ (∀ x : Fin 2 → Bool,
            eval (fun i => bit (x i)) p = bit (and2Bool x))) :=
  ⟨and2_degree2_suffices, and2_not_degree1_exact⟩

/-! ## §2 近似：次数 ≤ 1 只错 1 个 -/

/-- 近似候选 `2 + x + y`（GF(3) 上）。四点值：2、0、0、1。 -/
noncomputable def q1 : MvPolynomial (Fin 2) (ZMod 3) := C 2 + X 0 + X 1

/-- `q1` 的全次数 ≤ 1。 -/
theorem q1_degree : q1.totalDegree ≤ 1 := by
  unfold q1
  have h1 : (C (2 : ZMod 3) + X 0 : MvPolynomial (Fin 2) (ZMod 3)).totalDegree ≤ 1 := by
    have h := totalDegree_add (C (2 : ZMod 3) : MvPolynomial (Fin 2) (ZMod 3)) (X 0)
    rw [totalDegree_C, totalDegree_X] at h
    simpa using h
  have h2 := totalDegree_add (C (2 : ZMod 3) + X 0 : MvPolynomial (Fin 2) (ZMod 3)) (X 1)
  rw [totalDegree_X] at h2
  exact h2.trans (max_le h1 le_rfl)

/-- `q1` 在四个输入上恰好错 **1** 个（(0,0) 处取 2，目标 0）。 -/
theorem q1_errCount : errCount q1 = 1 := by
  unfold errCount cube4 q1
  simp [bit, and2Bool] <;> decide

/-- **近似定理**：存在次数 ≤ 1 的多项式，在 4 个输入上错 1 个（ε = 1/4）。 -/
theorem and2_degree1_approx :
    ∃ p : MvPolynomial (Fin 2) (ZMod 3),
      p.totalDegree ≤ 1 ∧ errCount p = 1 ∧ ApproxOn p (1 / 4) := by
  refine ⟨q1, q1_degree, q1_errCount, ?_⟩
  unfold ApproxOn
  rw [q1_errCount]
  norm_num

/-! ## §3 判死条款实测：`(x + y) / 2` 实际错 **2** 个 -/

/-- 任务书建议的 `(x + y)/2`。GF(3) 上 `2⁻¹ = 2`，故等于 `2x + 2y`。 -/
noncomputable def avg : MvPolynomial (Fin 2) (ZMod 3) := C 2 * X 0 + C 2 * X 1

/-- `avg` 的全次数 ≤ 1。 -/
theorem avg_degree : avg.totalDegree ≤ 1 := by
  unfold avg
  have hm : ∀ i : Fin 2,
      (C (2 : ZMod 3) * X i : MvPolynomial (Fin 2) (ZMod 3)).totalDegree ≤ 1 := by
    intro i
    have h := totalDegree_mul (C (2 : ZMod 3) : MvPolynomial (Fin 2) (ZMod 3)) (X i)
    rw [totalDegree_C, totalDegree_X] at h
    simpa using h
  have h := totalDegree_add (C (2 : ZMod 3) * X 0 : MvPolynomial (Fin 2) (ZMod 3))
    (C (2 : ZMod 3) * X 1)
  exact h.trans (max_le (hm 0) (hm 1))

/-- `(x+y)/2` 的真实误差：**2 个**（(0,1)、(1,0) 处取 2，目标 0）。 -/
theorem avg_errCount : errCount avg = 2 := by
  unfold errCount cube4 avg
  simp [bit, and2Bool] <;> decide

/-- 因此 `(x+y)/2` **达不到** ε = 1/4（实际 2/4 = 1/2）。 -/
theorem avg_not_approx_quarter : ¬ ApproxOn avg (1 / 4) := by
  unfold ApproxOn
  rw [avg_errCount]
  norm_num

/-! ## §4 次数 0：常数至少错 1 个 -/

theorem errConst_zero : errCount (C (0 : ZMod 3)) = 1 := by
  unfold errCount cube4
  simp [bit, and2Bool] <;> decide

theorem errConst_one : errCount (C (1 : ZMod 3)) = 3 := by
  unfold errCount cube4
  simp [bit, and2Bool] <;> decide

theorem errConst_two : errCount (C (2 : ZMod 3)) = 4 := by
  unfold errCount cube4
  simp [bit, and2Bool] <;> decide

/-- 任何常数多项式在四个输入上**至少错 1 个**。 -/
theorem const_error_ge_one (c : ZMod 3) : 1 ≤ errCount (C c) := by
  have h : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
  rcases h c with rfl | rfl | rfl
  · rw [errConst_zero]
  · rw [errConst_one]; norm_num
  · rw [errConst_two]; norm_num

/-- 等价的「不可精确」表述：常数多项式不能精确表示 AND₂。 -/
theorem and2_no_degree0_exact (c : ZMod 3) :
    ¬ (∀ x : Fin 2 → Bool,
        eval (fun i => bit (x i)) (C c : MvPolynomial (Fin 2) (ZMod 3))
          = bit (and2Bool x)) := by
  intro hrep
  by_cases hc : c = 0
  · have h := hrep ![true, true]
    simp [bit, and2Bool, hc] at h
  · have h := hrep ![false, false]
    simp [bit, and2Bool, hc] at h

/-! ## §5 对比结论 -/

/-- **精确要 2 次，近似只要 1 次**：次数 2 可精确；次数 ≤ 1 不能精确，
    但次数 ≤ 1 存在只错 1 个（ε = 1/4）的多项式。 -/
theorem approx_cheaper :
    (∃ p : MvPolynomial (Fin 2) (ZMod 3),
        p.totalDegree ≤ 2 ∧
          ∀ x : Fin 2 → Bool, eval (fun i => bit (x i)) p = bit (and2Bool x)) ∧
    (∀ p : MvPolynomial (Fin 2) (ZMod 3), p.totalDegree ≤ 1 →
        ¬ (∀ x : Fin 2 → Bool,
            eval (fun i => bit (x i)) p = bit (and2Bool x))) ∧
    (∃ p : MvPolynomial (Fin 2) (ZMod 3), p.totalDegree ≤ 1 ∧ errCount p = 1) :=
  ⟨and2_degree2_suffices, and2_not_degree1_exact, ⟨q1, q1_degree, q1_errCount⟩⟩

/-! ## §6 误差表（真数字）

  `MvPolynomial` 在 `ZMod 3` 上依赖非可计算的 `AddMonoidAlgebra.semiring` 实例，
  无法直接 `#eval` 求值。这里用同一闭式（`q1 = 2 + x + y`、`avg = 2x + 2y`）在
  `ℕ` 上算出真值表；`q1Nat_eq_eval` 证明它与多项式求值一致，故表是真数字。 -/

/-- `q1 = 2 + x + y` 在 GF(3) 上的可计算版本（取模 3）。 -/
def q1Nat (a b : Bool) : ℕ := (2 + (if a then 1 else 0) + (if b then 1 else 0)) % 3

/-- `avg = 2x + 2y` 的可计算版本。 -/
def avgNat (a b : Bool) : ℕ := (2 * (if a then 1 else 0) + 2 * (if b then 1 else 0)) % 3

/-- AND₂ 的 `ℕ` 版本（0/1）。 -/
def andNat (a b : Bool) : ℕ := if a && b then 1 else 0

/-- `q1` 的可计算值等于其 ZMod 求值（逐点四情形）。 -/
theorem q1Nat_eq_eval (a b : Bool) :
    (eval (fun i => bit (![a, b] i)) q1).val = q1Nat a b := by
  cases a <;> cases b <;> simp [q1, q1Nat, bit] <;> decide

/-- `avg` 的可计算值等于其 ZMod 求值。 -/
theorem avgNat_eq_eval (a b : Bool) :
    (eval (fun i => bit (![a, b] i)) avg).val = avgNat a b := by
  cases a <;> cases b <;> simp [avg, avgNat, bit] <;> decide

-- (x, y, q1值, AND值, q1是否错)
#eval cube4.map (fun x =>
  (x 0, x 1, q1Nat (x 0) (x 1), andNat (x 0) (x 1), q1Nat (x 0) (x 1) != andNat (x 0) (x 1)))

-- (x, y, avg值, AND值, avg是否错)
#eval cube4.map (fun x =>
  (x 0, x 1, avgNat (x 0) (x 1), andNat (x 0) (x 1), avgNat (x 0) (x 1) != andNat (x 0) (x 1)))

/-! ## §7 公理足迹自检 -/

#print axioms and2_exact_degree_two
#print axioms and2_degree1_approx
#print axioms avg_not_approx_quarter
#print axioms const_error_ge_one
#print axioms and2_no_degree0_exact
#print axioms approx_cheaper

end ApproxDemo
end PvsNP
