/-
  PvsNP/THRDegreeFail.lean — S3（负结果）：次数法对 THR / 无界扇入**必然失效**

  计划书：`paper/ACC0_PLAN_1205.md` §S3。本文件只做**多项式层**，不碰
  `THRCircuit.lean` / `WilliamsTHR.lean` 的语法（那两处要重构，不在本轮范围）。

  ## 一句话结论（本文件机检的内容）

  次数法给「深度 `d` 的电路」的输出多项式全次数上界。在**有界扇入**（叶子次数 1，
  等价于 `w = 2` 的二元门）时上界是 `2^d`；一旦叶子是**扇入 `m` 的阈值门**
  （`THR` 门，次数 `m`），上界就变成 `2^d * m`。于是 PARITY 的 `n` 次需求只能
  给出 `n ≤ 2^d * m`；当 `m ≥ n`（一个门读全部输入）时这条不等式对**每个**
  `d`（包括 `d = 0`）都成立，**不排除任何电路** —— 次数法在此彻底失声。

  这不是「我们的证明不够细」：叶子次数 `m` 是**可达的**（`n` 元 AND 就是阈值 `n`
  的 THR 门，多项式次数恰为 `n`），所以 `2^d * m` 无法改进，失效是结构性的。

  ## 本文件**不是**什么（红线）

  * **不证** `PARITY ∉ ACC⁰∘THR`。本库连这条命题的陈述都没有；它强于已机检的
    `PARITY ∉ AC⁰`，不能由「次数法失效」顺手得到。本文件证的是**证明技术**的
    边界，不是**语言分离**。
  * **不证** `PARITY ∉ AC⁰`（那是文献：Furst–Saxe–Sipser 1981 / Håstad 1986，
    本库未收录）。本文件 §5 只是把 `m = 1` 的退化情形与已机检的
    `ACC0Algebraize.degree_le_of_depth`（`2^d`）对齐，作为回归护栏。
  * 关于 `THR` 门语义：现有语法 `THRCircuit.GateT.thrG w args`
    （`THRCircuit.lean:70`）取**任意长的 `args`**，求值是
    `decide (w ≤ ∑_{i∈args} bit v_i)`。它**能**表达「一个门读全部输入」。
    为了不碰旧文件，本文件在 `Fin m → Bool` 向量层定义最小模型 `thrFun`
    （逐字同语义），并机检 `w = m` 时它**就是** AND（`thrFun_top_eq_andFun`）。

  ## 内容

  §1 `Expr`：叶子 = 阈值门的代表多项式、内部 = 二元门（mul / add / oneSub）。
     `totalDegree_eval_le`：次数 ≤ `2^depth * leafMax`（即 `2^d * m` 的精确版）
  §2 非平凡实例：`thrFun m m = AND`；`∏ X_i` 的次数**恰为** `n`（不是 `≤`）
  §3 与 PARITY 的接口：`n ≤ p.totalDegree ≤ 2^d * m`，但 `n ≤ m` 时后者恒真；
     可行深度集合是 `univ`
  §4 数值对照：`n = 1025, d = 10`
  §5 与旧 `2^d` 界的兼容（`m = 1` 退化）
  §6 公理足迹自检

  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/

import PvsNP.ACC0Algebraize
import PvsNP.ModTwoDegreeLowerBound

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP
namespace THRDegreeFail

open MvPolynomial

variable {F : Type*} [Field F]
variable {n : Nat}

/-! ## §1 次数组合模型：叶子次数 `m`，每层二元门翻倍

`ACC0Algebraize` 的门集里，AND 是乘法、OR 是 `1-(1-a)(1-b)`、NOT 是 `1-a`；
所以三元组 `(mul, add, oneSub)` 已经能逐字表达 `ModTrivial` 片段里的全部门。
本文件把「叶子」放宽成**任意**多项式（代表扇入 `m` 的阈值门），组合规则不变。 -/

/-- 电路的代数表达式：叶子携带多项式，内部节点是二元/一元门。

    * `lit p`：叶子，`p` 是该门（阈值门）在 `{0,1}^m` 上的多线性代表多项式；
    * `mul`：AND（乘法）；
    * `add`：XOR 形式的加（次数不超过两者的 max，宽松但安全）；
    * `oneSub`：NOT，以及 OR 的 `1-(1-a)(1-b)` 的一部分。 -/
inductive Expr (F : Type*) [Field F] (n : Nat) : Type _ where
  | lit (p : MvPolynomial (Fin n) F)
  | mul (a b : Expr F n)
  | add (a b : Expr F n)
  | oneSub (a : Expr F n)

namespace Expr

/-- 表达式对应的输出多项式。 -/
noncomputable def eval : Expr F n → MvPolynomial (Fin n) F
  | .lit p => p
  | .mul a b => a.eval * b.eval
  | .add a b => a.eval + b.eval
  | .oneSub a => 1 - a.eval

/-- 深度：叶子的门算第 0 层，每个内部节点 +1。 -/
def depth : Expr F n → Nat
  | .lit _ => 0
  | .mul a b => max a.depth b.depth + 1
  | .add a b => max a.depth b.depth + 1
  | .oneSub a => a.depth + 1

/-- 叶子次数的最大值（`m` 的精确版：每片叶子各自的次数）。 -/
noncomputable def leafMax : Expr F n → Nat
  | .lit p => p.totalDegree
  | .mul a b => max a.leafMax b.leafMax
  | .add a b => max a.leafMax b.leafMax
  | .oneSub a => a.leafMax

@[simp] theorem eval_lit (p : MvPolynomial (Fin n) F) :
    (Expr.lit p : Expr F n).eval = p := rfl

@[simp] theorem depth_lit (p : MvPolynomial (Fin n) F) :
    (Expr.lit p : Expr F n).depth = 0 := rfl

@[simp] theorem leafMax_lit (p : MvPolynomial (Fin n) F) :
    (Expr.lit p : Expr F n).leafMax = p.totalDegree := rfl

/-- 乘法的次数翻倍算术：`2^(D+1) * L = 2^D * L + 2^D * L`。 -/
private theorem pow_succ_mul (D L : Nat) :
    2 ^ (D + 1) * L = 2 ^ D * L + 2 ^ D * L := by
  rw [pow_succ]
  ring

/-- **次数组合主引理**：`totalDegree (eval e) ≤ 2 ^ depth * leafMax`。

    当所有叶子次数 ≤ `m` 时，右边 ≤ `2^depth * m`；这正是计划书里的
    「`2^d` 变成 `2^d * m`」。 -/
theorem totalDegree_eval_le (e : Expr F n) :
    e.eval.totalDegree ≤ 2 ^ e.depth * e.leafMax := by
  induction e with
  | lit p => simp
  | mul a b iha ihb =>
      have hD : (Expr.mul a b : Expr F n).depth = max a.depth b.depth + 1 := rfl
      have hL : (Expr.mul a b : Expr F n).leafMax = max a.leafMax b.leafMax := rfl
      rw [hD, hL, pow_succ_mul]
      have h1 : (Expr.eval a).totalDegree
          ≤ 2 ^ (max a.depth b.depth) * max a.leafMax b.leafMax :=
        le_trans iha (Nat.mul_le_mul
          (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)) (le_max_left _ _))
      have h2 : (Expr.eval b).totalDegree
          ≤ 2 ^ (max a.depth b.depth) * max a.leafMax b.leafMax :=
        le_trans ihb (Nat.mul_le_mul
          (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)) (le_max_right _ _))
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add h1 h2)
  | add a b iha ihb =>
      have hD : (Expr.add a b : Expr F n).depth = max a.depth b.depth + 1 := rfl
      have hL : (Expr.add a b : Expr F n).leafMax = max a.leafMax b.leafMax := rfl
      rw [hD, hL]
      have h1 : (Expr.eval a).totalDegree
          ≤ 2 ^ (max a.depth b.depth + 1) * max a.leafMax b.leafMax :=
        le_trans iha (Nat.mul_le_mul
          (Nat.pow_le_pow_right (by norm_num)
            (le_trans (le_max_left _ _) (Nat.le_succ _))) (le_max_left _ _))
      have h2 : (Expr.eval b).totalDegree
          ≤ 2 ^ (max a.depth b.depth + 1) * max a.leafMax b.leafMax :=
        le_trans ihb (Nat.mul_le_mul
          (Nat.pow_le_pow_right (by norm_num)
            (le_trans (le_max_right _ _) (Nat.le_succ _))) (le_max_right _ _))
      exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le h1 h2)
  | oneSub a iha =>
      have hD : (Expr.oneSub a : Expr F n).depth = a.depth + 1 := rfl
      have hL : (Expr.oneSub a : Expr F n).leafMax = a.leafMax := rfl
      rw [hD, hL]
      have h1 : (Expr.eval a).totalDegree ≤ 2 ^ (a.depth + 1) * a.leafMax :=
        le_trans iha (Nat.mul_le_mul
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)) (le_refl _))
      calc (1 - Expr.eval a).totalDegree
          ≤ max (1 : MvPolynomial (Fin n) F).totalDegree (Expr.eval a).totalDegree :=
            MvPolynomial.totalDegree_sub _ _
        _ = (Expr.eval a).totalDegree := by simp
        _ ≤ 2 ^ (a.depth + 1) * (a.leafMax) := h1

/-- 叶子次数统一 ≤ `m` 时的版本（计划书里 `2^d * m` 的字面形式）。 -/
theorem totalDegree_eval_le_of_leaf_bound (e : Expr F n) {m : Nat}
    (hm : e.leafMax ≤ m) :
    e.eval.totalDegree ≤ 2 ^ e.depth * m :=
  le_trans (totalDegree_eval_le e) (Nat.mul_le_mul (le_refl _) hm)

end Expr

/-! ## §2 非平凡实例：`m` 不是虚设的上界

两件事都要机检：

1. **扇入 `m` 的阈值门（阈值取 `m`）就是 AND** —— 所以「一个门读全部输入」
   在 THR 门集里是**合法的一层**，不是假设出来的东西；
2. `∏_{i<n} X_i` 的次数**恰为** `n`（不是 `≤`）—— 所以叶子界 `m` 是紧的，
   `2^d * m` 无法改成更小的数，失效是结构性的。 -/

/-- 扇入 `m`、阈值 `w` 的阈值函数：至少 `w` 个输入为真。与 `GateT.thrG w args`
    的求值 `decide (w ≤ ∑ bits)` 同语义（`args` 取全部 `m` 个输入）。 -/
def thrFun (m w : Nat) (x : Fin m → Bool) : Bool :=
  decide (w ≤ (Finset.univ.filter (fun i => x i = true)).card)

/-- 全真谓词（`m` 元 AND）。 -/
def andFun (m : Nat) (x : Fin m → Bool) : Bool :=
  decide (∀ i, x i = true)

/-- 阈值取满（`w = m`）的阈值门**就是** AND：扇入 `m` 的 THR 门读全部输入时，
    它同时是一个无界 AND。这条把「`m ≥ n` 的叶子」落在真实的门集里。 -/
theorem thrFun_top_eq_andFun (m : Nat) (x : Fin m → Bool) :
    thrFun m m x = andFun m x := by
  unfold thrFun andFun
  by_cases h : ∀ i, x i = true
  · have hcard : (Finset.univ.filter (fun j => x j = true)).card = m := by
      have huniv : (Finset.univ.filter (fun j => x j = true)) = Finset.univ := by
        ext j
        simp [h j]
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    rw [decide_eq_true h, decide_eq_true (le_of_eq hcard.symm)]
  · have hlt : (Finset.univ.filter (fun j => x j = true)).card < m := by
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ true := by
        by_contra hc
        push Not at hc
        exact h hc
      have hsub : (Finset.univ.filter (fun j => x j = true)) ⊆ Finset.univ.erase i := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hi hj, Finset.mem_univ j⟩
      have hcard : (Finset.univ.filter (fun j => x j = true)).card ≤ m - 1 := by
        calc (Finset.univ.filter (fun j => x j = true)).card
            ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
          _ = m - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
                Fintype.card_fin]
      have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      omega
    rw [decide_eq_false h, decide_eq_false (Nat.not_le.mpr hlt)]

/-- `∏_{i<n} X_i` 作为单项式的写法（`Finsupp.indicator` 在全集上恒 1）。 -/
theorem prod_X_eq_monomial (n : Nat) :
    (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F))
      = MvPolynomial.monomial
          (Finsupp.indicator (Finset.univ : Finset (Fin n)) (fun _ _ => (1 : ℕ))) 1 := by
  have h := MvPolynomial.prod_X_pow (R := F) (x := fun _ : Fin n => (1 : ℕ))
    (t := (Finset.univ : Finset (Fin n)))
  simpa using h

/-- **单项式次数**：`Finsupp.indicator univ (fun _ _ => 1)` 的全次数就是 `n`。 -/
theorem indicator_sum_eq (n : Nat) :
    (Finsupp.indicator (Finset.univ : Finset (Fin n))
        (fun _ _ => (1 : ℕ))).sum (fun _ e => e) = n := by
  rw [Finsupp.sum]
  have hsupp : (Finsupp.indicator (Finset.univ : Finset (Fin n))
      (fun _ _ => (1 : ℕ))).support = Finset.univ := by
    ext i
    rw [Finsupp.mem_support_iff, Finsupp.indicator_apply]
    simp
  rw [hsupp]
  simp [Finsupp.indicator_apply]

/-- **次数恰为 `n`**（不是 `≤`）：`n` 元 AND 的单项式次数是 `n`。 -/
theorem prod_X_totalDegree (n : Nat) :
    (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F)).totalDegree = n := by
  rw [prod_X_eq_monomial, MvPolynomial.totalDegree_monomial _ (one_ne_zero)]
  exact indicator_sum_eq n

/-- `n` 元 AND 作为树：**单片叶子**，即一个门（深度 0，扇入 `n`）。 -/
noncomputable def andTree (n : Nat) : Expr F n :=
  .lit (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F))

@[simp] theorem andTree_depth (n : Nat) : (andTree (F := F) n).depth = 0 := rfl

@[simp] theorem andTree_leafMax (n : Nat) : (andTree (F := F) n).leafMax = n :=
  prod_X_totalDegree n

/-- 上界**恰好取等**：`2^0 * n = n`。叶子界 `m = n` 是紧的，不能改进。 -/
theorem andTree_bound_tight (n : Nat) :
    (andTree (F := F) n).eval.totalDegree
      = 2 ^ (andTree (F := F) n).depth * (andTree (F := F) n).leafMax := by
  simp [andTree, prod_X_totalDegree]

/-- 多项式 `∏ X_i` 在布尔立方体上**就是** AND（不是「某个碰巧次数高的多项式」）。 -/
theorem eval_prod_X (n : Nat) (x : Fin n → Bool) :
    MvPolynomial.eval (fun i => ACC0Algebraize.bit (F := F) (x i))
        (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F))
      = ∏ i : Fin n, ACC0Algebraize.bit (F := F) (x i) := by
  rw [map_prod]
  simp

/-- 按位乘积 = AND 的 0/1 嵌入。 -/
theorem prod_bit_eq_bit_andFun (n : Nat) (x : Fin n → Bool) :
    (∏ i : Fin n, ACC0Algebraize.bit (F := F) (x i))
      = ACC0Algebraize.bit (F := F) (andFun n x) := by
  by_cases h : ∀ i, x i = true
  · have hb : andFun n x = true := by
      unfold andFun
      exact decide_eq_true h
    rw [hb, ACC0Algebraize.bit_true]
    exact Finset.prod_eq_one (fun i _ => by rw [h i]; rfl)
  · have hb : andFun n x = false := by
      unfold andFun
      exact decide_eq_false h
    rw [hb, ACC0Algebraize.bit_false]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ true := by
      by_contra hc
      push Not at hc
      exact h hc
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    show ACC0Algebraize.bit (F := F) (x i) = 0
    rw [show x i = false by simpa using hi]
    rfl

/-- 组装：`andTree` 求值的函数语义 = AND。 -/
theorem andTree_computes_and (n : Nat) (x : Fin n → Bool) :
    MvPolynomial.eval (fun i => ACC0Algebraize.bit (F := F) (x i))
        (andTree (F := F) n).eval
      = ACC0Algebraize.bit (F := F) (andFun n x) := by
  simp only [andTree, Expr.eval_lit]
  rw [eval_prod_X, prod_bit_eq_bit_andFun]

/-! ## §3 与 PARITY 的接口：约束是 `n ≤ 2^d * m`，且当 `m ≥ n` 时恒真 -/

/-- 次数法在 THR 电路上能给出的**唯一**约束：若 `p` 在立方体上表示 PARITY
    （`ModTwoDegree.parityFn`），且 `p.totalDegree ≤ 2^d * m`，则 `n ≤ 2^d * m`。 -/
theorem parity_constraint_from_degree (h2 : (2 : F) ≠ 0) (n : Nat)
    (p : MvPolynomial (Fin n) F)
    (hp : ∀ x : Fin n → Bool,
      MvPolynomial.eval (fun i => ACC0Algebraize.bit (F := F) (x i)) p
        = ModTwoDegree.parityFn n x)
    {m d : Nat} (hdeg : p.totalDegree ≤ 2 ^ d * m) :
    n ≤ 2 ^ d * m :=
  le_trans (ModTwoDegree.modTwo_degree_lower_bound h2 n p hp) hdeg

/-- **关键观察（负结果的核心）**：同一条不等式，只要 `n ≤ m` 就**与 `d` 无关**地
    成立 —— 完全不用任何次数信息。`2^d ≥ 1`，所以 `n ≤ m ≤ m * 2^d`。 -/
theorem parity_constraint_trivial (n m : Nat) (hm : n ≤ m) (d : Nat) :
    n ≤ 2 ^ d * m := by
  calc n ≤ m := hm
    _ = m * 1 := (Nat.mul_one m).symm
    _ ≤ m * 2 ^ d := Nat.mul_le_mul_left m (Nat.one_le_two_pow)
    _ = 2 ^ d * m := Nat.mul_comm _ _

/-- 于是「满足次数约束的深度」是**全体自然数**：没有任何深度被排除，
    连 `d = 0`（单层、单门）也在里面。 -/
theorem thr_bound_depths_univ (n m : Nat) (hm : n ≤ m) :
    {d : Nat | n ≤ 2 ^ d * m} = Set.univ := by
  ext d
  exact ⟨fun _ => Set.mem_univ d, fun _ => parity_constraint_trivial n m hm d⟩

/-- `m = n`（一个门读全部输入）的特例：`n ≤ 2^d * n` 对一切 `d` 成立。 -/
theorem full_fan_in_vacuous (n : Nat) (hn : 1 ≤ n) (d : Nat) :
    n ≤ 2 ^ d * n :=
  parity_constraint_trivial n n (le_refl n) d

/-- 连 `d = 0` 都成立：次数法连「深度至少 1」都推不出来。 -/
theorem full_fan_in_at_depth_zero (n : Nat) (hn : 1 ≤ n) :
    n ≤ 2 ^ 0 * n :=
  full_fan_in_vacuous n hn 0

/-! ## §4 数值对照：`n = 1025`、`d = 10`

有界扇入（叶子次数 1）：`2^10 = 1024 < 1025` —— 差 1，深度 10 不够。
叶子次数 2：`2^10 * 2 = 2048 ≥ 1025` —— 够。
全扇入（`m = n`）：`2^0 * 1025 = 1025` —— 深度 0 就够。
同一台机器，`m` 从 1 走到 `n`，下界从「需要 11 层」变成「一层都不用」。 -/

theorem bounded_fan_in_depth10_fails : ¬ (1025 ≤ 2 ^ 10) := by norm_num

theorem leaf_degree_two_depth10_ok : 1025 ≤ 2 ^ 10 * 2 := by norm_num

theorem full_fan_in_depth0_ok : 1025 ≤ 2 ^ 0 * 1025 := by norm_num

/-- 三段对照打包（这就是「次数法失效」的可复跑数值证据）。 -/
theorem degree_method_contrast :
    ¬ (1025 ≤ 2 ^ 10) ∧ (1025 ≤ 2 ^ 10 * 2) ∧ (1025 ≤ 2 ^ 0 * 1025) :=
  ⟨bounded_fan_in_depth10_fails, leaf_degree_two_depth10_ok, full_fan_in_depth0_ok⟩

/-- 一般化：`m ≥ n` 时若 `2^d < n`，`2^d * m` 依然 ≥ `n`（m 补上了缺的因子）。 -/
theorem gap_covered_by_leaf_degree (n m d : Nat) (hm : n ≤ m) :
    n ≤ 2 ^ d * m :=
  parity_constraint_trivial n m hm d

/-! ## §5 与旧 `2^d` 界的兼容（`m = 1` 退化）

`ACC0Algebraize.degree_le_of_depth` 的 `2^d` 是本文件 `leafMax = 1`
（叶子是输入变量，扇入 1、次数 1）的特例。这里只做一行转述，作为回归护栏：
旧定理不因新框架而失效，新框架在 `m = 1` 时与旧定理一致。 -/

theorem agrees_with_acc0_bound (n : Nat) (C : PvsNP.ACC0Syntax.Circuit)
    (hWF : C.WellFormed) (hmod : C.ModTrivial) :
    (ACC0Algebraize.polyEval F n C).totalDegree ≤ 2 ^ C.depth :=
  ACC0Algebraize.degree_le_of_depth F n C hWF hmod

/-! ## §6 公理足迹自检 -/

#print axioms Expr.totalDegree_eval_le
#print axioms Expr.totalDegree_eval_le_of_leaf_bound
#print axioms thrFun_top_eq_andFun
#print axioms prod_X_totalDegree
#print axioms andTree_bound_tight
#print axioms parity_constraint_from_degree
#print axioms parity_constraint_trivial
#print axioms thr_bound_depths_univ
#print axioms full_fan_in_vacuous

end THRDegreeFail
end PvsNP
