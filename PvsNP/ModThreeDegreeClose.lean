/-
  PvsNP/ModThreeDegreeClose.lean  —  HHH1（MOD₃ 路线的闭合/判死）

  任务：把「`MOD₃` 的二元门下界能不能靠**次数**闭合」变成一条硬结论。

  ## 这个文件证明了什么

  §1 每个 `Gate2` 在 F₃ 上的多项式表示 `gatePoly`（总次数 ≤ 2）与求值一致性
     `gatePoly_eval`；**语义不是照抄的**：`Gate2.eval` 是 `Nat` 上「先算再 `% 3`」，
     所以 §4 另外证明 `gateEvalZ_eq_eval` / `evalZ_eq_eval` 把 F₃ 语义钉回 UU1 的 `Nat` 语义。
  §3 **`deg_le_of_circ2`**：深度 ≤ 2 的两门电路算出的函数 = 某个总次数 ≤ 4 的多项式
     （内层 `degree_comp` 给 ≤ 2，外层 `degree_comp_two` 给 ≤ 4；
     `band(band x y, band x y)` 次数 4 说明界是紧的——见 UU1 的 `band_sq_not_degree_two`）。
  §5 **判死**：`MOD₃` 在布尔立方体上**恰好**是 `1 - (Σ xᵢ)²`，总次数 2，**对一切 n**。
     于是 `degree_lower_bound_route_dead`：任何「MOD₃ 的次数 > 4」式的缺口都是空的，
     次数路线**在任何 n 上都闭合不了**（不只是 UU1 机检的 n = 3）。

  ## 这个文件不是什么

  * 不证 P ≠ NP，不给任何电路下界；
  * 只处理 `Circ2`（两个二元门）。次数界对**广度无界**的深度 2 电路同样成立
    （每个节点次数 ≤ 2，输出再复合一次 ⇒ ≤ 4），但本文件没有把宽度无界形式化；
  * 零 sorry / 零 admit / 零新 axiom / 零 `native_decide`（`decide` 只在有限闭式上）。
-/

import PvsNP.ModThreeBinarySpike
import PvsNP.ModThreeDegreeComp
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 100000

namespace PvsNP
namespace ModThreeDegreeClose

open ModThreeBinarySpike
open ModThreeDegreeComp

/-! ## §1 门的多项式表示（F₃ 上，总次数 ≤ 2） -/

/-- 五个门在 F₃ 上的多项式。`mod2` 用的是 `Gate2.eval` 里那个 `1+s+s²`，`s = x+y`。 -/
noncomputable def gatePoly : Gate2 → MvPolynomial (Fin 2) (ZMod 3)
  | .band => X 0 * X 1
  | .bor  => X 0 + X 1 + 2 * (X 0 * X 1)
  | .bnot => 1 + 2 * X 0
  | .bxor => X 0 + X 1 + X 0 * X 1
  | .mod2 => let s : MvPolynomial (Fin 2) (ZMod 3) := X 0 + X 1; 1 + s + s ^ 2

/-- 同一批门，但**直接**在 `ZMod 3` 里求值（这是「在 F₃ 上」的语义）。 -/
def gateEvalZ : Gate2 → ZMod 3 → ZMod 3 → ZMod 3
  | .band, x, y => x * y
  | .bor, x, y => x + y + 2 * (x * y)
  | .bnot, x, _ => 1 + 2 * x
  | .bxor, x, y => x + y + x * y
  | .mod2, x, y => let s := x + y; 1 + s + s * s

/-- 多项式 = ZMod 求值（在全部 `f : Fin 2 → ZMod 3` 上）。 -/
theorem gatePoly_eval (g : Gate2) (f : Fin 2 → ZMod 3) :
    (gatePoly g).eval f = gateEvalZ g (f 0) (f 1) := by
  cases g <;> simp [gatePoly, gateEvalZ, pow_two]

/-- 次数加法律：和不超过二者上界。 -/
theorem td_add_le {n : Nat} (a b : MvPolynomial (Fin n) (ZMod 3)) (d : Nat)
    (ha : a.totalDegree ≤ d) (hb : b.totalDegree ≤ d) : (a + b).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_add a b).trans (Nat.max_le.mpr ⟨ha, hb⟩)

theorem td_mul_le {n : Nat} (a b : MvPolynomial (Fin n) (ZMod 3)) (d e : Nat)
    (ha : a.totalDegree ≤ d) (hb : b.totalDegree ≤ e) : (a * b).totalDegree ≤ d + e :=
  (MvPolynomial.totalDegree_mul a b).trans (Nat.add_le_add ha hb)

theorem td_X_le {n : Nat} (i : Fin n) :
    (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 3)).totalDegree ≤ 1 :=
  le_of_eq (MvPolynomial.totalDegree_X i)

theorem td_one_le {n : Nat} : ((1 : MvPolynomial (Fin n) (ZMod 3))).totalDegree ≤ 0 := by
  rw [MvPolynomial.totalDegree_one]

theorem td_two_le {n : Nat} : ((2 : MvPolynomial (Fin n) (ZMod 3))).totalDegree ≤ 0 := by
  rw [show (2 : MvPolynomial (Fin n) (ZMod 3)) = MvPolynomial.C 2 from
    (map_ofNat MvPolynomial.C 2).symm]
  exact le_of_eq (MvPolynomial.totalDegree_C (2 : ZMod 3))

theorem td_pow_two_of_le_one {n : Nat} (a : MvPolynomial (Fin n) (ZMod 3))
    (h : a.totalDegree ≤ 1) : (a ^ 2).totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_pow a 2).trans (by have := Nat.mul_le_mul_left 2 h; omega)

/-- 每个门的总次数 ≤ 2。 -/
theorem gatePoly_totalDegree_le (g : Gate2) : (gatePoly g).totalDegree ≤ 2 := by
  cases g
  · calc (X (0:Fin 2) * X 1 : MvPolynomial (Fin 2) (ZMod 3)).totalDegree ≤ 1 + 1 :=
          td_mul_le _ _ 1 1 (td_X_le (0 : Fin 2)) (td_X_le (1 : Fin 2))
      _ ≤ 2 := by norm_num
  · have ha : (X (0:Fin 2) + X 1 : MvPolynomial (Fin 2) (ZMod 3)).totalDegree ≤ 2 :=
        (td_add_le _ _ 1 (td_X_le (0 : Fin 2)) (td_X_le (1 : Fin 2))).trans (by norm_num)
    have hb : ((2 : MvPolynomial (Fin 2) (ZMod 3)) * (X 0 * X 1)).totalDegree ≤ 2 :=
        (td_mul_le _ _ 0 2 (td_two_le (n := 2))
          (td_mul_le _ _ 1 1 (td_X_le (0 : Fin 2)) (td_X_le (1 : Fin 2)))).trans (by norm_num)
    exact td_add_le _ _ 2 ha hb
  · have ha : ((1 : MvPolynomial (Fin 2) (ZMod 3))).totalDegree ≤ 2 :=
        (td_one_le (n := 2)).trans (by norm_num)
    have hb : ((2 : MvPolynomial (Fin 2) (ZMod 3)) * X 0).totalDegree ≤ 2 :=
        (td_mul_le _ _ 0 1 (td_two_le (n := 2)) (td_X_le (0 : Fin 2))).trans (by norm_num)
    exact td_add_le _ _ 2 ha hb
  · have ha : (X (0:Fin 2) + X 1 : MvPolynomial (Fin 2) (ZMod 3)).totalDegree ≤ 2 :=
        (td_add_le _ _ 1 (td_X_le (0 : Fin 2)) (td_X_le (1 : Fin 2))).trans (by norm_num)
    have hb : (X (0:Fin 2) * X 1 : MvPolynomial (Fin 2) (ZMod 3)).totalDegree ≤ 2 :=
        (td_mul_le _ _ 1 1 (td_X_le (0 : Fin 2)) (td_X_le (1 : Fin 2))).trans (by norm_num)
    exact td_add_le _ _ 2 ha hb
  · have hs : (X (0:Fin 2) + X 1 : MvPolynomial (Fin 2) (ZMod 3)).totalDegree ≤ 1 :=
        td_add_le _ _ 1 (td_X_le (0 : Fin 2)) (td_X_le (1 : Fin 2))
    have ha : ((1 : MvPolynomial (Fin 2) (ZMod 3))).totalDegree ≤ 2 :=
        (td_one_le (n := 2)).trans (by norm_num)
    have hb : (X (0:Fin 2) + X 1 : MvPolynomial (Fin 2) (ZMod 3)).totalDegree ≤ 2 :=
        hs.trans (by norm_num)
    show ((1 : MvPolynomial (Fin 2) (ZMod 3)) + (X 0 + X 1) + (X 0 + X 1) ^ 2).totalDegree ≤ 2
    exact td_add_le _ _ 2 (td_add_le _ _ 2 ha hb) (td_pow_two_of_le_one _ hs)

/-! ## §2 电路的 F₃ 语义与多项式 -/

/-- `gate1` 的两个源（`Fin 2 → Fin n`）。 -/
def pickIn {n : Nat} (c : Circ2 n) : Fin 2 → Fin n := fun i => Fin.cases c.a (fun _ => c.b) i

/-- `gate2` 的两个源（`Fin 2 → Fin (n+1)`）。 -/
def pick {n : Nat} (c : Circ2 n) : Fin 2 → Fin (n + 1) := fun i => Fin.cases c.p (fun _ => c.q) i

/-- 多项式版「取值」：`j < n` 取输入变量，否则取 `gate1` 的多项式 `w`。 -/
noncomputable def srcP {n : Nat} (w : MvPolynomial (Fin n) (ZMod 3)) (j : Fin (n + 1)) :
    MvPolynomial (Fin n) (ZMod 3) :=
  if h : (j : Nat) < n then MvPolynomial.X ⟨(j : Nat), h⟩ else w

/-- 数值版「取值」。 -/
def srcZ {n : Nat} (v : Fin n → ZMod 3) (w : ZMod 3) (j : Fin (n + 1)) : ZMod 3 :=
  if h : (j : Nat) < n then v ⟨(j : Nat), h⟩ else w

/-- `gate1` 的多项式。 -/
noncomputable def gate1Poly {n : Nat} (c : Circ2 n) : MvPolynomial (Fin n) (ZMod 3) :=
  MvPolynomial.bind₁ (fun i : Fin 2 => MvPolynomial.X (pickIn c i)) (gatePoly c.t1)

/-- 整条电路的多项式（`gate2 ∘ (输入, gate1)` 的复合）。 -/
noncomputable def circPoly {n : Nat} (c : Circ2 n) : MvPolynomial (Fin n) (ZMod 3) :=
  MvPolynomial.bind₁ (fun i : Fin 2 => srcP (gate1Poly c) (pick c i)) (gatePoly c.t2)

/-- 电路的 `ZMod 3` 求值（与 `Circ2.eval` 逐字对应，只是值域换成 F₃）。 -/
def circEvalZ {n : Nat} (c : Circ2 n) (v : Fin n → ZMod 3) : ZMod 3 :=
  gateEvalZ c.t2 (srcZ v (gateEvalZ c.t1 (v c.a) (v c.b)) c.p)
    (srcZ v (gateEvalZ c.t1 (v c.a) (v c.b)) c.q)

/-! ## §3 次数界：`deg_le_of_circ2` -/

/-- `bind₁` 与求值可交换。 -/
theorem eval_bind₁_w {σ τ : Type*} (f : σ → MvPolynomial τ (ZMod 3))
    (p : MvPolynomial σ (ZMod 3)) (v : τ → ZMod 3) :
    (MvPolynomial.bind₁ f p).eval v = p.eval (fun i => (f i).eval v) :=
  MvPolynomial.eval₂Hom_bind₁ (RingHom.id (ZMod 3)) v f p

/-- 源多项式的求值。 -/
theorem srcP_eval {n : Nat} (w : MvPolynomial (Fin n) (ZMod 3)) (v : Fin n → ZMod 3)
    (j : Fin (n + 1)) : (srcP w j).eval v = srcZ v (w.eval v) j := by
  rw [srcP, srcZ]
  split
  · next h => rw [MvPolynomial.eval_X]
  · next h => rfl

theorem gate1Poly_eval {n : Nat} (c : Circ2 n) (v : Fin n → ZMod 3) :
    (gate1Poly c).eval v = gateEvalZ c.t1 (v c.a) (v c.b) := by
  rw [gate1Poly, eval_bind₁_w, gatePoly_eval]
  have h0 : pickIn c 0 = c.a := rfl
  have h1 : pickIn c 1 = c.b := rfl
  simp only [MvPolynomial.eval_X]
  rw [h0, h1]

theorem circPoly_eval {n : Nat} (c : Circ2 n) (v : Fin n → ZMod 3) :
    (circPoly c).eval v = circEvalZ c v := by
  rw [circPoly, eval_bind₁_w, gatePoly_eval, circEvalZ]
  have e0 : (srcP (gate1Poly c) (pick c 0)).eval v
      = srcZ v (gateEvalZ c.t1 (v c.a) (v c.b)) c.p := by
    rw [srcP_eval, gate1Poly_eval]; rfl
  have e1 : (srcP (gate1Poly c) (pick c 1)).eval v
      = srcZ v (gateEvalZ c.t1 (v c.a) (v c.b)) c.q := by
    rw [srcP_eval, gate1Poly_eval]; rfl
  simp only [e0, e1]

theorem gate1Poly_totalDegree_le {n : Nat} (c : Circ2 n) : (gate1Poly c).totalDegree ≤ 2 := by
  refine degree_comp (fun i : Fin 2 => MvPolynomial.X (pickIn c i)) (gatePoly c.t1) 2 1
    (gatePoly_totalDegree_le c.t1) ?_
  intro i
  rw [MvPolynomial.totalDegree_X]

theorem circPoly_totalDegree_le {n : Nat} (c : Circ2 n) : (circPoly c).totalDegree ≤ 4 := by
  -- 外层：`gate2` 的门多项式（次数 ≤ 2）代入「次数 ≤ 2」的两个源 ⇒ 次数 ≤ 2*2 = 4
  refine degree_comp_two (fun i : Fin 2 => srcP (gate1Poly c) (pick c i)) (gatePoly c.t2)
    (gatePoly_totalDegree_le c.t2) ?_
  intro i
  by_cases h : ((pick c i : Fin (n + 1)) : Nat) < n
  · rw [srcP, dite_eq_left h, MvPolynomial.totalDegree_X]; norm_num
  · rw [srcP, dite_eq_right h]; exact gate1Poly_totalDegree_le c

/-- **主定理 `deg_le_of_circ2`**：深度 ≤ 2 的两门电路算出的函数在 F₃ 上
    = 某个总次数 ≤ 4 的多项式。（内层 `degree_comp` 得 ≤ 2，外层 `degree_comp_two` 得 ≤ 4。） -/
theorem deg_le_of_circ2 {n : Nat} (c : Circ2 n) :
    ∃ p : MvPolynomial (Fin n) (ZMod 3), p.totalDegree ≤ 4 ∧
      ∀ v : Fin n → ZMod 3, p.eval v = circEvalZ c v :=
  ⟨circPoly c, circPoly_totalDegree_le c, circPoly_eval c⟩

/-! ## §4 语义对接：F₃ 求值 = UU1 的 `Nat` 语义（先算再 `% 3`） -/

theorem gateEvalZ_eq_eval (g : Gate2) (x y : Nat) :
    gateEvalZ g (x : ZMod 3) (y : ZMod 3) = ((g.eval x y : Nat) : ZMod 3) := by
  cases g <;> simp [gateEvalZ, Gate2.eval, ZMod.natCast_mod]

/-- `srcZ` 在「输入是 Nat 的 ZMod 嵌入」时的形式。 -/
theorem srcZ_natCast {n : Nat} (v : Fin n → Nat) (W : Nat) (j : Fin (n + 1)) :
    srcZ (fun i => (v i : ZMod 3)) (W : ZMod 3) j
      = ((if h : (j : Nat) < n then v ⟨(j : Nat), h⟩ else W : Nat) : ZMod 3) := by
  by_cases h : (j : Nat) < n <;> simp [srcZ, h]

theorem evalZ_eq_eval {n : Nat} (c : Circ2 n) (v : Fin n → Nat) :
    circEvalZ c (fun i => (v i : ZMod 3)) = ((c.eval v : Nat) : ZMod 3) := by
  unfold circEvalZ Circ2.eval
  rw [gateEvalZ_eq_eval, srcZ_natCast, srcZ_natCast, gateEvalZ_eq_eval]

/-! ## §5 判死：`MOD₃` 在 F₃ 上的次数是 2，对一切 n -/

/-- Bool 的 0/1 嵌入（到 F₃）。 -/
def bitZ (b : Bool) : ZMod 3 := if b then 1 else 0

/-- 布尔输入嵌进 F₃。 -/
def boolValZ {n : Nat} (v : Fin n → Bool) : Fin n → ZMod 3 := fun i => bitZ (v i)

/-- `MOD₃` 的 F₃ 值版本。 -/
def mod3FnZ {n : Nat} (v : Fin n → Bool) : ZMod 3 := if onesCount v % 3 == 0 then 1 else 0

/-- F₃ 里的算术：`1 - k² = 1` 当且仅当 `3 ∣ k`。 -/
theorem mod3_arith (k : Nat) :
    ((1 : ZMod 3) - (k : ZMod 3) ^ 2) = (if k % 3 == 0 then (1 : ZMod 3) else 0) := by
  have hk : (k : ZMod 3) = ((k % 3 : Nat) : ZMod 3) := by
    rw [ZMod.natCast_eq_natCast_iff']; simp
  rw [hk]
  have hb : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by
    have := Nat.mod_lt k (by norm_num : 0 < 3); omega
  rcases hb with h | h | h <;> rw [h] <;> decide

/-- `foldl` 版计数（带累加器）。 -/
theorem foldl_indicator_add {α : Type*} (l : List α) (p : α → Bool) (c : Nat) :
    l.foldl (fun acc a => if p a then acc + 1 else acc) c
      = c + (l.map (fun a => if p a then (1 : Nat) else 0)).sum := by
  induction l generalizing c with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      split <;> omega

/-- `Σᵢ bitZ(vᵢ) = #ones`（在 F₃ 里）。 -/
theorem sum_bitZ_eq (n : Nat) (v : Fin n → Bool) :
    (∑ i : Fin n, bitZ (v i)) = (onesCount v : ZMod 3) := by
  have hNat : (∑ i : Fin n, (if v i then (1 : Nat) else 0)) = onesCount v := by
    rw [onesCount, Fin.sum_univ_def, foldl_indicator_add]
    simp
  rw [← hNat]
  push_cast
  rfl

/-- **核心恒等式**：`MOD₃ = 1 - (Σ xᵢ)²`（在布尔立方体上，任意 n）。 -/
theorem mod3Fn_eq_degree_two (n : Nat) (v : Fin n → Bool) :
    (1 - (∑ i : Fin n, MvPolynomial.X i) ^ 2 : MvPolynomial (Fin n) (ZMod 3)).eval (boolValZ v)
      = mod3FnZ v := by
  have hsum : (∑ i : Fin n, MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 3)).eval (boolValZ v)
      = (onesCount v : ZMod 3) := by
    rw [map_sum]
    simp only [MvPolynomial.eval_X, boolValZ, bitZ]
    exact sum_bitZ_eq n v
  have h1 : (1 : MvPolynomial (Fin n) (ZMod 3)).eval (boolValZ v) = 1 := by simp
  have h2 : (((∑ i : Fin n, MvPolynomial.X i) ^ 2 : MvPolynomial (Fin n) (ZMod 3)).eval
      (boolValZ v)) = (onesCount v : ZMod 3) ^ 2 := by rw [map_pow, hsum]
  rw [map_sub, h1, h2, mod3FnZ]
  exact mod3_arith (onesCount v)

/-- 上述见证多项式的总次数 ≤ 2。 -/
theorem mod3_witness_totalDegree_le (n : Nat) :
    (1 - (∑ i : Fin n, MvPolynomial.X i) ^ 2 : MvPolynomial (Fin n) (ZMod 3)).totalDegree ≤ 2 := by
  have hs : (∑ i : Fin n, MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 3)).totalDegree ≤ 1 :=
    MvPolynomial.totalDegree_finsetSum_le (fun i _ => le_of_eq (MvPolynomial.totalDegree_X i))
  have hsq : ((∑ i : Fin n, MvPolynomial.X i) ^ 2 : MvPolynomial (Fin n) (ZMod 3)).totalDegree
      ≤ 2 := by
    calc _ ≤ 2 * (∑ i : Fin n, MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 3)).totalDegree :=
          MvPolynomial.totalDegree_pow _ 2
      _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 hs
      _ = 2 := by norm_num
  calc (1 - (∑ i : Fin n, MvPolynomial.X i) ^ 2 : MvPolynomial (Fin n) (ZMod 3)).totalDegree
      ≤ max (1 : MvPolynomial (Fin n) (ZMod 3)).totalDegree
          ((∑ i : Fin n, MvPolynomial.X i) ^ 2).totalDegree := MvPolynomial.totalDegree_sub _ _
    _ ≤ 2 := by
        rw [MvPolynomial.totalDegree_one]
        exact Nat.max_le.mpr ⟨by norm_num, hsq⟩

/-- `MOD₃` 有一个总次数 ≤ 2 的多项式代表，对**每个** `n`。 -/
theorem mod3Fn_has_degree_two_witness (n : Nat) :
    ∃ p : MvPolynomial (Fin n) (ZMod 3), p.totalDegree ≤ 2 ∧
      ∀ v : Fin n → Bool, p.eval (boolValZ v) = mod3FnZ v :=
  ⟨_, mod3_witness_totalDegree_le n, mod3Fn_eq_degree_two n⟩

/-- **判死定理**：「MOD₃ 的次数 > 4」是假的（连 `> 2` 都假），
    所以任何以「深度 2 电路次数 ≤ 4 < MOD₃ 次数」为缺口的论证都闭合不了。
    这一条对**每个 n** 成立，不只是 UU1 机检的 n = 3。 -/
theorem degree_lower_bound_route_dead (n : Nat) :
    ¬ (∀ p : MvPolynomial (Fin n) (ZMod 3), p.totalDegree ≤ 2 →
        ∃ v : Fin n → Bool, p.eval (boolValZ v) ≠ mod3FnZ v) := by
  intro h
  obtain ⟨p, hp, hagree⟩ := mod3Fn_has_degree_two_witness n
  obtain ⟨v, hv⟩ := h p hp
  exact hv (hagree v)

end ModThreeDegreeClose
end PvsNP
