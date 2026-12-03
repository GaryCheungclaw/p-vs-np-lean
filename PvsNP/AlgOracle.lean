/-
  PvsNP/AlgOracle.lean

  **「代数化 oracle」的第一层：把布尔 oracle 扩展成 `ZMod p` 上的多线性函数。**
  （E7-b。承接 `PvsNP/MultilinearExtension.lean` 的 `extPoly`，把它接到 `Oracle` 上。）

  ## 本文件做了什么

  §1 固定编码 `encPt`：`(Fin n → Bool) → List Bool`，即把 `n` 个布尔坐标按索引
     `0,1,…,n-1` 的顺序写成一条**长度恰为 `n`** 的查询串（`List.ofFn`）。
  §2 `restrictOracle`：把任意 `Oracle = List Bool → Bool` 限制到「只看长度 `n` 的那些查询」，
     得到一个布尔函数 `(Fin n → Bool) → Bool`。
  §3 `algOraclePoly`：该布尔函数的多线性扩展（复用它 = `extPoly`），类型
     `MvPolynomial (Fin n) (ZMod p)`；`algOracle` 是它在 `(Fin n → ZMod p)` 上的求值函数。
  §4 三条契约：
     (a) **一致性**：在布尔立方体点上 `algOracle` 取回 `A` 的 `1/0` 值；
     (b) **次数界**：`algOraclePoly` 每个变量次数 ≤ 1（直接来自 `extPoly_multilinear`）；
     (c) **唯一性**：任何多线性且在立方体上与 `A` 一致的多项式都等于 `algOraclePoly`。
  §5 推论：两个 oracle 若在长度 `n` 的查询上取值一致，则它们的扩展多项式、
     以及扩展函数在**整个** `(Fin n → ZMod p)` 上都一致。

  ## 编码假设（写清楚，不许含糊）

  `encPt x = List.ofFn x`。也就是说：

  * 一个 `n` 位查询串 `w` 被解读为「第 `i` 位是变量 `i` 的值」，仅当 `w.length = n`；
  * `algOracle` **只**依赖 `A` 在长度恰为 `n` 的串上的取值（长度不匹配的串根本不会被问到）；
  * 因此「`A` 在别的长度上是什么」这个信息在本层被**丢弃**——这是本层的简化，
    不是无害的：真正的代数化要求 oracle 能对**任意**长度的查询给出低次扩展，
    并在这条家族上做一致性/插值论证。

  ## 诚实边界（必须读）

  真正的 algebrization（Aaronson–Wigderson）需要的不止这些，至少还要：

  1. **低次测试**（low-degree test）：机器只能抽查多项式在少数点上的值，需要
     自校正（self-correction）与低次测试的可靠性分析；
  2. **代数化归约**（algebrizing reduction）的形式化：归约不仅要访问 `A`，还要访问
     `A` 的**扩展** `Ã`，且归约本身要在多项式时间内模拟这些扩展查询；
  3. **查询次数 / 域大小 / 次数** 三者之间的定量权衡（Schwartz–Zippel 那一套）。

  本文件**只有第一层**：扩展存在 + 一致 + 次数界 + 唯一性。
  它**不是** algebrization 定理，也不声称任何复杂度分离或坍缩结论。

  硬约束：零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/
import PvsNP.RouteBGS
import PvsNP.MultilinearExtension

set_option autoImplicit false

namespace PvsNP

namespace AlgOracleLayer

open MvPolynomial

/-! ## §1 固定编码：布尔立方体点 → 长度恰为 `n` 的查询串 -/

/-- 固定编码：把 `(Fin n → Bool)` 的点按索引顺序写成一条长度恰为 `n` 的布尔串。

    这是本层唯一的编码假设。它决定「哪个查询串对应哪个变量赋值」：
    第 `i` 位对应变量 `i`（`i = 0, …, n-1`）。 -/
def encPt {n : ℕ} (x : Fin n → Bool) : List Bool := List.ofFn x

@[simp] theorem encPt_length {n : ℕ} (x : Fin n → Bool) : (encPt x).length = n := by
  simp [encPt]

/-- 长度恰好是 `n`：`algOracle` 的问询永远不会落在别的长度上。 -/
theorem encPt_mem_length {n : ℕ} (x : Fin n → Bool) : (encPt x).length = n := encPt_length x

/-- 取回第 `i` 位：编码是可逆的（这条只用于说明编码不是乱写的）。 -/
theorem encPt_get {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (encPt x).get ⟨i.val, by rw [encPt_length]; exact i.isLt⟩ = x i := by
  simp [encPt]

/-! ## §2 把 oracle 限制到长度 `n` 的查询上 -/

/-- 把任意 oracle 限制成布尔函数：只问长度恰为 `n` 的串（由 `encPt` 生成）。 -/
def restrictOracle {n : ℕ} (A : Oracle) : (Fin n → Bool) → Bool :=
  fun x => A (encPt x)

@[simp] theorem restrictOracle_apply {n : ℕ} (A : Oracle) (x : Fin n → Bool) :
    restrictOracle A x = A (encPt x) := rfl

/-! ## §3 代数化 oracle：多线性扩展及其求值函数 -/

/-- **代数化 oracle 的多项式形态**：把 `A` 在长度 `n` 查询上的真值表做多线性扩展。

    这是 `extPoly` 在 `R = ZMod p` 上的特化；`p` 的素性在这一层用不到
    （`extPoly` 只要求交换环），保留 `[Fact p.Prime]` 是为了与上层（域上的次数论证）
    的口径一致。 -/
noncomputable def algOraclePoly {n : ℕ} (A : Oracle) (p : ℕ) [Fact p.Prime] :
    MvPolynomial (Fin n) (ZMod p) :=
  MultilinearExt.extPoly (R := ZMod p) (restrictOracle A)

/-- **代数化 oracle（函数形态）**：在域点 `(Fin n → ZMod p)` 上求 `algOraclePoly`。 -/
noncomputable def algOracle {n : ℕ} (A : Oracle) (p : ℕ) [Fact p.Prime] :
    (Fin n → ZMod p) → ZMod p :=
  fun x => MvPolynomial.eval x (algOraclePoly A p)

/-! ## §4 三条契约 -/

/-- **(a) 一致性**：在布尔立方体点上，`algOracle` 恰好取回 `A` 在对应长度 `n`
    查询串上的 `1/0` 值。 -/
theorem algOracle_cube {n : ℕ} (A : Oracle) (p : ℕ) [Fact p.Prime] (x : Fin n → Bool) :
    algOracle A p (cubePt (R := ZMod p) x) = if A (encPt x) then (1 : ZMod p) else 0 := by
  unfold algOracle
  exact MultilinearExt.extPoly_eval (R := ZMod p) (restrictOracle A) x

/-- **(b) 次数界**：`algOraclePoly` 是多线性的——每个变量次数 ≤ 1。 -/
theorem algOraclePoly_multilinear {n : ℕ} (A : Oracle) (p : ℕ) [Fact p.Prime] :
    Multilinear (algOraclePoly (n := n) A p) :=
  MultilinearExt.extPoly_multilinear (R := ZMod p) (restrictOracle A)

/-- **(b') 逐变量形式**：单个变量的次数 ≤ 1（方便上层直接 `rw`）。 -/
theorem algOraclePoly_degreeOf_le_one {n : ℕ} (A : Oracle) (p : ℕ) [Fact p.Prime]
    (i : Fin n) : (algOraclePoly A p).degreeOf i ≤ 1 :=
  algOraclePoly_multilinear A p i

/-- **(c) 唯一性**：任何多线性、且在布尔立方体上与 `A` 一致的多项式都等于 `algOraclePoly A p`。
    这条把「代数化 oracle」钉死成唯一的对象，不只是「存在一个」。 -/
theorem algOraclePoly_unique {n : ℕ} (A : Oracle) (p : ℕ) [Fact p.Prime]
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : Multilinear P)
    (h : ∀ x : Fin n → Bool,
      MvPolynomial.eval (cubePt (R := ZMod p) x) P = if A (encPt x) then (1 : ZMod p) else 0) :
    P = algOraclePoly A p :=
  MultilinearExt.extPoly_unique hP h

/-- 一致性定理的函数形态：`algOracle` 的任何多项式表示若多线性且在立方体上一致，就是它自己。
    （等价重述，供上层按函数形式引用。） -/
theorem algOracle_eval_eq_of_multilinear {n : ℕ} (A : Oracle) (p : ℕ) [Fact p.Prime]
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : Multilinear P)
    (h : ∀ x : Fin n → Bool,
      MvPolynomial.eval (cubePt (R := ZMod p) x) P = if A (encPt x) then (1 : ZMod p) else 0)
    (y : Fin n → ZMod p) :
    MvPolynomial.eval y P = algOracle A p y := by
  rw [algOraclePoly_unique A p hP h]
  rfl

/-! ## §5 推论：扩展只依赖 `A` 在长度 `n` 查询上的值 -/

/-- 若两个 oracle 在所有长度 `n` 的查询上一致，则它们的扩展多项式相等。 -/
theorem algOraclePoly_congr {n : ℕ} {A A' : Oracle} (p : ℕ) [Fact p.Prime]
    (h : ∀ x : Fin n → Bool, A (encPt x) = A' (encPt x)) :
    algOraclePoly (n := n) A p = algOraclePoly (n := n) A' p := by
  have hf : restrictOracle (n := n) A = restrictOracle (n := n) A' := funext h
  exact congrArg (fun f => MultilinearExt.extPoly (R := ZMod p) (n := n) f) hf

/-- 同上，函数形态：`algOracle` 在**整个** `(Fin n → ZMod p)` 上相等（不只是布尔点）。
    注意 `n` 无法从 `A`/`p` 推出，所以这里显式写成 `algOracle (n := n)`。 -/
theorem algOracle_congr {n : ℕ} {A A' : Oracle} (p : ℕ) [Fact p.Prime]
    (h : ∀ x : Fin n → Bool, A (encPt x) = A' (encPt x)) :
    algOracle (n := n) A p = algOracle (n := n) A' p := by
  funext y
  exact congrArg (fun P => MvPolynomial.eval y P) (algOraclePoly_congr (n := n) p h)

/-- 「在布尔点一致」的等价刻画：`A` 与 `A'` 在长度 `n` 的串上一致。 -/
theorem restrictOracle_eq_iff {n : ℕ} (A A' : Oracle) :
    restrictOracle (n := n) A = restrictOracle (n := n) A'
      ↔ ∀ x : Fin n → Bool, A (encPt x) = A' (encPt x) :=
  ⟨fun h x => congrFun h x, fun h => funext h⟩

/-! ## §6 烟雾测试：常值 oracle -/

/-- 常 `true` oracle 在长度 `n` 查询上恒真 ⇒ 扩展在布尔点上恒取 `1`。 -/
example (p : ℕ) [Fact p.Prime] (n : ℕ) (x : Fin n → Bool) :
    algOracle (fun _ => true) p (cubePt (R := ZMod p) x) = 1 := by
  rw [algOracle_cube]
  simp

/-- 常 `false` oracle ⇒ 扩展在布尔点上恒取 `0`。 -/
example (p : ℕ) [Fact p.Prime] (n : ℕ) (x : Fin n → Bool) :
    algOracle (fun _ => false) p (cubePt (R := ZMod p) x) = 0 := by
  rw [algOracle_cube]
  simp

end AlgOracleLayer
end PvsNP
