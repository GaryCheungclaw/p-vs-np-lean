/-
  PvsNP/CircDegreeDepth.lean  —  补 HHH1 的缺口：任意深度 d 的次数界（门二元）

  ## 结论（机检）

  `deg_le_two_pow_depth`：对任意输入数 `n`、任意深度 `d`，任何 **二元门**
  （`Gate2`）深度 `d` 的电路 `c : CircD n d`，都存在多项式
  `p : MvPolynomial (Fin n) (ZMod 3)`，使

      p.totalDegree ≤ 2 ^ d      且      ∀ v : Fin n → ZMod 3, p.eval v = evalZ c v.

  证明就是归纳（不是新想法，只是把它做出来）：

  * `inp i ↦ X i`：次数 `1 = 2⁰`；
  * `lift c ↦ poly c`：`2^d ≤ 2^(d+1)`，次数不增；
  * `gate g l r ↦ bind₁ (两个子电路的多项式) (gatePoly g)`：
    外层 `gatePoly` 次数 ≤ 2（`gatePoly_totalDegree_le`），两个子电路各 ≤ `2^d`
    （归纳假设），`degree_comp` 给 `≤ 2 * 2^d = 2^(d+1)`。

  这条把 HHH1 的 `deg_le_of_circ2`（深度 2 ⇒ 次数 ≤ 4，写死两个门）
  推广成**任意 n、任意 d**（`d = 2` 时正好对上 ≤ 4）。

  ## 诚实边界（这一段是重点，不许被引用时省略）

  1. **只对二元门成立。** `Gate2` 的每个门恰好两个输入，类型层面卡死，不是口头约定。
     对**扇入无界**的 AND/OR **完全不适用**：`x₁·x₂·…·xₙ` 是深度 1 的（无界扇入）AND，
     总次数 = `n`，而 `2^1 = 2`。所以「深度 d ⇒ 次数 ≤ 2^d」是**二元门专属**的事实，
     不是电路的普遍事实，也不构成任何下界。
  2. **这不是下界，也不证 P ≠ NP。** 这条只是把「电路算出的函数是低次多项式」
     这件事做成定理；MOD₃ 本身次数只有 2（HHH1 的 `degree_lower_bound_route_dead`），
     所以次数路线依旧闭合不了。
  3. `mod3_not_depth_zero`：`d = 0` 时 `2^0 = 1 < 2`，深度 0 电路只是投影 `xᵢ`，
     算不出 MOD₃（取全 0 输入：投影给 0，MOD₃ 给 1）。这条说明界在 `d = 0` 不空。
     **没有**做 `n ≥ 2` 的一般 `2^d < n` 结论——那需要 MOD₃ 的次数下界，而它不存在。

  零 sorry / 零 admit / 零新 axiom / 零 `native_decide`。
-/

import PvsNP.ModThreeDegreeClose
import PvsNP.ModThreeDegreeComp
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 100000

namespace PvsNP
namespace CircDegreeDepth

open ModThreeBinarySpike
open ModThreeDegreeClose
open ModThreeDegreeComp

/-! ## §1 归纳型深度电路与语义

`CircD n d` 是「深度 ≤ d 的二元门电路」：

* `inp i`：深度 0，就是输入变量 `xᵢ`；
* `lift c`：把深度 `d` 的电路塞进深度 `d + 1`（所以本型包含所有「≤ d」而不只是「恰为 d」）；
* `gate g l r`：深度 `d + 1`，门 `g`（二元）吃两个深度 `d` 的子电路。
-/

inductive CircD (n : Nat) : Nat → Type where
  /-- 输入变量 `xᵢ`（深度 0）。 -/
  | inp (i : Fin n) : CircD n 0
  /-- 深度不变的嵌入：深度 `d` 的电路也是深度 `d + 1` 的电路。 -/
  | lift {d : Nat} (c : CircD n d) : CircD n (d + 1)
  /-- 二元门，吃两个深度 `d` 的子电路。 -/
  | gate {d : Nat} (g : Gate2) (l r : CircD n d) : CircD n (d + 1)

/-- 电路在 F₃ 上的求值（与 `Gate2` 的 F₃ 语义逐点一致）。 -/
def evalZ {n : Nat} : {d : Nat} → CircD n d → (Fin n → ZMod 3) → ZMod 3
  | _, .inp i, v => v i
  | _, .lift c, v => evalZ c v
  | _, .gate g l r, v => gateEvalZ g (evalZ l v) (evalZ r v)

/-- 二元门的两个源多项式（`Fin 2` 上：`0 ↦ a`，`1 ↦ b`）。写成显式 `motive`
    是为了在参数位置也能推出类型（否则 `Fin.cases` 的 motive 无处可推）。 -/
def srcPoly {n : Nat} (a b : MvPolynomial (Fin n) (ZMod 3)) : Fin 2 → MvPolynomial (Fin n) (ZMod 3) :=
  Fin.cases (motive := fun _ => MvPolynomial (Fin n) (ZMod 3)) a (fun _ => b)

@[simp] theorem srcPoly_zero {n : Nat} (a b : MvPolynomial (Fin n) (ZMod 3)) :
    srcPoly a b (0 : Fin 2) = a := rfl

@[simp] theorem srcPoly_one {n : Nat} (a b : MvPolynomial (Fin n) (ZMod 3)) :
    srcPoly a b (1 : Fin 2) = b := rfl

/-- 电路在 F₃ 上的多项式表示。 -/
noncomputable def poly {n : Nat} : {d : Nat} → CircD n d → MvPolynomial (Fin n) (ZMod 3)
  | _, .inp i => MvPolynomial.X i
  | _, .lift c => poly c
  | _, .gate g l r => MvPolynomial.bind₁ (srcPoly (poly l) (poly r)) (gatePoly g)

@[simp] theorem poly_inp {n : Nat} (i : Fin n) :
    poly (.inp i) = MvPolynomial.X i := by simp [poly]

@[simp] theorem poly_lift {n d : Nat} (c : CircD n d) : poly (.lift c) = poly c := by
  simp [poly]

@[simp] theorem poly_gate {n d : Nat} (g : Gate2) (l r : CircD n d) :
    poly (.gate g l r)
      = MvPolynomial.bind₁ (srcPoly (poly l) (poly r)) (gatePoly g) := by
  simp [poly]

@[simp] theorem evalZ_inp {n : Nat} (i : Fin n) (v : Fin n → ZMod 3) :
    evalZ (.inp i) v = v i := by simp [evalZ]

@[simp] theorem evalZ_lift {n d : Nat} (c : CircD n d) (v : Fin n → ZMod 3) :
    evalZ (.lift c) v = evalZ c v := by simp [evalZ]

@[simp] theorem evalZ_gate {n d : Nat} (g : Gate2) (l r : CircD n d) (v : Fin n → ZMod 3) :
    evalZ (.gate g l r) v = gateEvalZ g (evalZ l v) (evalZ r v) := by simp [evalZ]

/-! ## §2 两条算术小引理（归纳步的指数拼接） -/

theorem pow_le_pow_succ (d : Nat) : 2 ^ d ≤ 2 ^ (d + 1) :=
  Nat.pow_le_pow_right (by norm_num) (Nat.le_succ d)

/-- `2 * 2^d = 2^(d+1)`（归纳步里 `2` 是外层门的次数上界）。 -/
theorem two_mul_pow (d : Nat) : 2 * 2 ^ d = 2 ^ (d + 1) := by
  rw [Nat.pow_succ]
  exact Nat.mul_comm 2 (2 ^ d)

/-! ## §3 多项式与求值一致：`poly_eval` -/

theorem poly_eval {n : Nat} :
    ∀ {d : Nat} (c : CircD n d) (v : Fin n → ZMod 3), (poly c).eval v = evalZ c v
  | _, .inp i, v => by simp
  | _, .lift c, v => poly_eval c v
  | _, .gate g l r, v => by
      rw [poly_gate, eval_bind₁_w, gatePoly_eval, evalZ_gate]
      simp only [srcPoly_zero, srcPoly_one]
      rw [poly_eval l v, poly_eval r v]

/-! ## §4 次数界：`poly_totalDegree_le` 与主定理 `deg_le_two_pow_depth` -/

theorem poly_totalDegree_le {n : Nat} :
    ∀ {d : Nat} (c : CircD n d), (poly c).totalDegree ≤ 2 ^ d
  | 0, .inp i => by
      rw [poly_inp, MvPolynomial.totalDegree_X]
      norm_num
  | d + 1, .lift c => by
      rw [poly_lift]
      exact (poly_totalDegree_le c).trans (pow_le_pow_succ d)
  | d + 1, .gate g l r => by
      have hf : ∀ i : Fin 2, (srcPoly (poly l) (poly r) i).totalDegree ≤ 2 ^ d := by
        intro i
        fin_cases i
        · simpa using poly_totalDegree_le l
        · simpa using poly_totalDegree_le r
      have hmain := degree_comp (srcPoly (poly l) (poly r))
        (gatePoly g) 2 (2 ^ d) (gatePoly_totalDegree_le g) hf
      rw [poly_gate]
      exact hmain.trans (le_of_eq (two_mul_pow d))

/-- **主定理**：门二元、深度 `d` ⇒ 存在总次数 ≤ `2^d` 的多项式，逐点等于电路的值。 -/
theorem deg_le_two_pow_depth {n d : Nat} (c : CircD n d) :
    ∃ p : MvPolynomial (Fin n) (ZMod 3), p.totalDegree ≤ 2 ^ d ∧
      ∀ v : Fin n → ZMod 3, p.eval v = evalZ c v :=
  ⟨poly c, poly_totalDegree_le c, fun v => poly_eval c v⟩

/-! ## §5 不空：`d = 0` 时算不出 MOD₃（`2^0 = 1 < 2`） -/

theorem onesCount_false {n : Nat} : onesCount (fun _ : Fin n => false) = 0 := by
  rw [onesCount, foldl_indicator_add]
  simp

theorem mod3FnZ_false {n : Nat} : mod3FnZ (fun _ : Fin n => false) = 1 := by
  simp [mod3FnZ, onesCount_false]

/-- **深度 0 算不出 MOD₃**（对每个 `n`；`n = 0` 时 `CircD 0 0` 是空型，自动成立）。
    深度 0 的电路只能是投影 `xᵢ`（`lift` / `gate` 的指数是 `d + 1`，类型层面排除），
    取全 0 输入：投影给 `0`，MOD₃ 给 `1`。 -/
theorem mod3_not_depth_zero (n : Nat) :
    ∀ c : CircD n 0, ∃ v : Fin n → Bool, evalZ c (boolValZ v) ≠ mod3FnZ v
  | .inp i => ⟨fun _ => false, by simp [boolValZ, bitZ, mod3FnZ_false]⟩

end CircDegreeDepth
end PvsNP
