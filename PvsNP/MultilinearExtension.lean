/-
  PvsNP/MultilinearExtension.lean

  **代数化屏障（algebrization）所需的代数工具之一 —— 不是 algebrization 定理本身。**

  algebrization（Aaronson–Wigderson）的骨架是：把 Boolean 电路/公式「算术化」成
  低次多项式，让 oracle 的回答也被扩展成多项式，然后对多项式做代数操作。那份工作的
  第一块数学地基就是本文件的三样东西：

  §0  布尔 → 环 的 `0/1` 嵌入，以及算术化恒等式（AND/OR/NOT 的多项式表示）；
  §1  显式多线性扩展 `extPoly`：`∑ a, C (if f a then 1 else 0) * ∏ i, (if a i then X i else 1 - X i)`；
  §2  一致性（在布尔立方体上取回 `f`）、多线性（每个变量次数 ≤ 1）、唯一性；
  §3  `ZMod p` 特化（`p` 素数在**这一层**用不到，只要求 `ZMod p` 是交换环；
      素性留给上层做域上的次数/求值论证）。

  与既有文件的关系（诚实说明）：
  * 存在性/一致性的**核心证明**已在 `PvsNP/AlgModel.lean`（`mulExt`, `mulExt_eval`,
    `mulExt_multilinear`, `multilinear_unique`）里完成，本文件**复用**它，不重复证明。
  * 本文件新增的是：(a) 与论文口径逐字一致的显式公式 `extPoly` 及其与 `mulExt` 的
    定义级相等；(b) 算术化恒等式（`b2R_and/or/not/idem`）；(c) 打包成单一存在性定理、
    两两一致 ⇒ 相等的唯一性表述；(d) `ZMod p` 特化。
  * 不声称任何复杂度分离结论；不涉及 oracle、不涉及图灵机。

  硬约束：零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/
import PvsNP.AlgModel

namespace PvsNP
namespace MultilinearExt

open MvPolynomial

variable {R : Type*} [CommRing R]

/-! ## §0 布尔到环的 `0/1` 嵌入与算术化恒等式 -/

/-- 布尔值嵌入交换环：`true ↦ 1`，`false ↦ 0`。 -/
def b2R (b : Bool) : R := if b then 1 else 0

@[simp] theorem b2R_true : b2R (R := R) true = 1 := rfl

@[simp] theorem b2R_false : b2R (R := R) false = 0 := rfl

/-- `cubePt` 就是逐坐标的 `b2R`。 -/
theorem cubePt_eq_b2R {n : ℕ} (x : Fin n → Bool) :
    cubePt (R := R) x = fun i => b2R (R := R) (x i) := rfl

/-- 算术化 · 合取：`AND` 变成乘法。 -/
theorem b2R_and (a b : Bool) :
    b2R (R := R) (a && b) = b2R (R := R) a * b2R (R := R) b := by
  cases a <;> cases b <;> simp [b2R]

/-- 算术化 · 析取：`OR` 变成 `x + y - x·y`。 -/
theorem b2R_or (a b : Bool) :
    b2R (R := R) (a || b)
      = b2R (R := R) a + b2R (R := R) b - b2R (R := R) a * b2R (R := R) b := by
  cases a <;> cases b <;> simp [b2R]

/-- 算术化 · 否定：`NOT` 变成 `1 - x`。 -/
theorem b2R_not (a : Bool) : b2R (R := R) (!a) = 1 - b2R (R := R) a := by
  cases a <;> simp [b2R]

/-- 算术化 · 异或：`XOR` 变成 `x + y - 2·x·y`。 -/
theorem b2R_xor (a b : Bool) :
    b2R (R := R) (xor a b)
      = b2R (R := R) a + b2R (R := R) b - 2 * b2R (R := R) a * b2R (R := R) b := by
  cases a <;> cases b <;> simp [b2R]
  ring

/-- 布尔值的幂等性：`x·x = x`（立方体点上的关键化简）。 -/
theorem b2R_idem (a : Bool) :
    b2R (R := R) a * b2R (R := R) a = b2R (R := R) a := by
  cases a <;> simp [b2R]

/-- 布尔值只取 `0` 或 `1`，且二者在非平凡环里不同（供上层区分 `false/true` 用）。 -/
theorem b2R_eq_zero_or_one (a : Bool) :
    b2R (R := R) a = 0 ∨ b2R (R := R) a = 1 := by
  cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## §1 显式多线性扩展公式 -/

/-- **显式构造**（与论文口径逐字一致）：

    `P f = ∑_{a : Fin n → Bool} C(if f a then 1 else 0) · ∏_i (if a i then X i else 1 - X i)`。

    每个 `∏_i` 是关于点 `a` 的指示多项式（在 `a` 处取 `1`，其余立方体点取 `0`）。 -/
noncomputable def extPoly {n : ℕ} (f : (Fin n → Bool) → Bool) : MvPolynomial (Fin n) R :=
  ∑ a : Fin n → Bool, C (if f a then (1 : R) else 0) *
    ∏ i : Fin n, (if a i then X i else 1 - X i)

/-- 显式公式就是 `AlgModel.mulExt` 作用在 `0/1` 提升上的同一个对象（定义级相等）。 -/
theorem extPoly_eq_mulExt {n : ℕ} (f : (Fin n → Bool) → Bool) :
    extPoly (R := R) f = mulExt (R := R) (fun a => if f a then (1 : R) else 0) := rfl

/-! ## §2 一致性 · 多线性 · 唯一性 -/

/-- **一致性**：`extPoly f` 在任意布尔立方体点上取回 `f` 的 `0/1` 值。 -/
theorem extPoly_eval {n : ℕ} (f : (Fin n → Bool) → Bool) (a : Fin n → Bool) :
    MvPolynomial.eval (cubePt (R := R) a) (extPoly (R := R) f)
      = if f a then (1 : R) else 0 := by
  rw [extPoly_eq_mulExt]
  exact mulExt_eval _ a

/-- **多线性**：每个变量的次数 ≤ 1。 -/
theorem extPoly_multilinear {n : ℕ} (f : (Fin n → Bool) → Bool) :
    Multilinear (extPoly (R := R) f) := by
  rw [extPoly_eq_mulExt]
  exact mulExt_multilinear _

/-- **存在性（打包版）**：对任意布尔函数，存在多线性多项式在立方体上一致于它。 -/
theorem exists_multilinear_extension {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∃ P : MvPolynomial (Fin n) R,
      Multilinear P ∧
        ∀ a : Fin n → Bool,
          MvPolynomial.eval (cubePt (R := R) a) P = if f a then (1 : R) else 0 :=
  ⟨extPoly (R := R) f, extPoly_multilinear f, extPoly_eval f⟩

/-- **唯一性（与显式公式对撞）**：任何多线性且在立方体上一致于 `f` 的多项式都等于 `extPoly f`。 -/
theorem extPoly_unique {n : ℕ} {f : (Fin n → Bool) → Bool} {P : MvPolynomial (Fin n) R}
    (hP : Multilinear P)
    (h : ∀ a : Fin n → Bool,
      MvPolynomial.eval (cubePt (R := R) a) P = if f a then (1 : R) else 0) :
    P = extPoly (R := R) f := by
  rw [extPoly_eq_mulExt]
  exact mulExt_unique hP h

/-- **唯一性（两两一致形式）**：两个多线性多项式在所有立方体点上取值相同，则相等。 -/
theorem extPoly_unique_of_agree {n : ℕ} {P Q : MvPolynomial (Fin n) R}
    (hP : Multilinear P) (hQ : Multilinear Q)
    (h : ∀ a : Fin n → Bool,
      MvPolynomial.eval (cubePt (R := R) a) P = MvPolynomial.eval (cubePt (R := R) a) Q) :
    P = Q :=
  multilinear_unique hP hQ h

/-! ## §3 `ZMod p` 特化 -/

/-- `ZMod p` 版本的存在性：`p` 的素性在本层**不需要**（`ZMod p` 对一切 `p` 都是交换环）；
    素性只在上层用到（域上的次数/除法论证）。 -/
theorem exists_multilinear_extension_zmod (p n : ℕ) (f : (Fin n → Bool) → Bool) :
    ∃ P : MvPolynomial (Fin n) (ZMod p),
      Multilinear P ∧
        ∀ a : Fin n → Bool,
          MvPolynomial.eval (cubePt (R := ZMod p) a) P
            = if f a then (1 : ZMod p) else 0 :=
  exists_multilinear_extension (R := ZMod p) f

/-- `ZMod p` 版本的一致性 + 多线性（取出两条性质，方便上层直接用）。 -/
theorem extPoly_zmod_eval_multilinear (p n : ℕ) (f : (Fin n → Bool) → Bool) :
    Multilinear (extPoly (R := ZMod p) f) ∧
      ∀ a : Fin n → Bool,
        MvPolynomial.eval (cubePt (R := ZMod p) a) (extPoly (R := ZMod p) f)
          = if f a then (1 : ZMod p) else 0 :=
  ⟨extPoly_multilinear f, extPoly_eval f⟩

/-- 退化检查：常值 `false` 的扩展就是零多项式（公式非空转的烟测）。 -/
theorem extPoly_const_false {n : ℕ} :
    extPoly (R := R) (fun _ : Fin n → Bool => false) = 0 := by
  unfold extPoly
  refine Finset.sum_eq_zero (fun a _ => ?_)
  simp

/-! ## §4 审计用示例：`n = 1` 时的显式取值

`Fin 1 → Bool` 只有两个点，可以直接展开公式，确认「显式公式确实在做插值」。 -/

/-- `n = 1`、`f = id` 的扩展在 `0` 与 `1` 上分别取 `0` 与 `1`。 -/
example :
    MvPolynomial.eval (cubePt (R := R) (fun _ : Fin 1 => false))
        (extPoly (R := R) (fun a : Fin 1 → Bool => a 0)) = 0 ∧
      MvPolynomial.eval (cubePt (R := R) (fun _ : Fin 1 => true))
        (extPoly (R := R) (fun a : Fin 1 → Bool => a 0)) = 1 :=
  ⟨extPoly_eval _ _, extPoly_eval _ _⟩

end MultilinearExt
end PvsNP
