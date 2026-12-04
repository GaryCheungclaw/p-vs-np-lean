/-
  PvsNP/ACC0ModThreeConditional.lean  —  E27

  夜班 E1 车线（Williams / ACC⁰ 代数化）：把「MOD_3 难 ⇒ ACC⁰（无 MOD_3 门）算不了 MOD_3」
  这一步做成**条件式定理**。

  ## 这个文件做了什么（全部机器检查，零 sorry / 零 admit / 零新增 axiom）

  §1 目标函数
     * `modThreeOnes` / `modThreeFn : (Fin n → Bool) → Bool`（`true` 的个数 % 3 = 0）；
     * 具体取值：`modThreeFn 0 _ = true`、`modThreeFn 1 (all false) = true`、
       `modThreeFn 1 (all true) = false`。

  §2 显式假设谓词
     * `ModThreeNeedsDegree F n m`：任何在布尔立方体上精确表示 `modThreeFn` 的
       多项式，全次数都 ≥ m。**只定义，不证明**（MOD_3 的次数下界是研究级问题）。

  §3 语义桥
     * `eval_polyEval_on_cube`：在 `x : Fin n → Bool` 上，
       `polyEval F n C` 的求值 = `bit (C.eval (List.ofFn x))`。

  §4 主定理（条件式）
     * `acc0_no_modthree_of_degree_gap`：若「所有深度 ≤ d 的 `ModTrivial` 电路，
       其输出多项式次数 < m」，且 `ModThreeNeedsDegree F n m`，则**不存在**
       深度 ≤ d 的 `ModTrivial` 电路计算 `modThreeFn`（在长度 n 上）。
     * `acc0_no_modthree_of_pow_gap`：把上一条的次数前提换成可判定的数值缺口
       `2 ^ d < m`（用 E15 的 `degree_le_of_depth` 得出上界 `2^d`，与假设下界
       `m` 直接矛盾）。**这条是真证的**。
     * `no_acc0_modthree_depth10`：数值实例 `d = 10, m = 1025`（`2^10 = 1024 < 1025`），
       条件于 `ModThreeNeedsDegree F n 1025`。

  §5 防退化
     * `acc0_zero_three`：`ACC0 0 3 L ↔ ∀ x, ¬ L x`（复用 `acc0_zero_iff`）；
     * `not_acc0_zero_modThreeLang`：`modThreeFn` 对应的长度-n 语言**不属于**
       `ACC0 0 3`（因为它在全零输入上为真）。

  §6 假设谓词的非空性检查（**诚实账**）
     * 证了：`ModThreeNeedsDegree F n 0` 平凡成立（`0 ≤ totalDegree`）——
       参数集合非空；
     * 证了：`ModThreeNeedsDegree` 对 m **向下单调**（`m' ≤ m` 传递）；
     * 证了：`¬ ModThreeNeedsDegree F 0 1`（n = 0 时目标函数恒真，常数多项式 `1`
       就表示了它）——这个谓词**不是恒真**，有真实内容；
     * 证了：`ModThreeNeedsDegree F 1 1`（n = 1 时目标函数是 `NOT x₀`，任何表示
       次数 ≥ 1）——这是**一个有内容的 m ≥ 1 实例**（次数=0 ⇒ 常数 ⇒ 在两个
       顶点上取值相同，矛盾）。
     * **未证**：`ModThreeNeedsDegree F n m` 对 `m ≥ 2`（更不用说 m = 1025）在
       任意 n 上成立。那正是 MOD_3 的次数下界，属研究级，本文件不碰。

  ## 关于定理的强度（不要误读）

  `ModTrivial`（E15 的定义）收的是「MOD 门模数 = 1」的电路，即**没有 MOD_3 门**
  的电路。所以本文件证明的是：

  > 若 MOD_3 的次数下界为 m 且 `2^d < m`，则**不用 MOD_3 门**的深度-d 电路
  > 算不了 MOD_3。

  它**没有**说 `ACC0 d 3` 算不了 MOD_3 —— `ACC0 d 3` 恰恰**允许** MOD_3 门
  （`UsesModOnly 3`），而 `polyOfGate` 对 `k = 3` 只是占位符 `0`
  （见 E15 §9 的 `mod_placeholder_gap` 与 E18 §7 的残留缺口清单）。
  要跨过这一点，需要 MOD_3 门的精确/近似代数化（E18 的 `CKKModApproxInput`，
  只有字段、没有实例）。这是本文件**没有**解决的部分。
-/

import PvsNP.ACC0ModExact

set_option autoImplicit false

namespace PvsNP
namespace ACC0ModThree

open ACC0Syntax
open ACC0Algebraize

variable {F : Type*} [Field F]

/-! ## §1 目标函数：`sum mod 3 = 0` -/

/-- `true` 的个数（把 `Bool` 当 0/1 计数）。 -/
def modThreeOnes (n : Nat) (x : Fin n → Bool) : Nat :=
  (Finset.univ.filter (fun i => x i = true)).card

/-- **MOD_3 目标函数**：`true` 的个数 ≡ 0 (mod 3)。 -/
def modThreeFn (n : Nat) (x : Fin n → Bool) : Bool :=
  decide (modThreeOnes n x % 3 = 0)

@[simp] theorem modThreeOnes_allFalse (n : Nat) :
    modThreeOnes n (fun _ => false) = 0 := by
  simp [modThreeOnes]

@[simp] theorem modThreeOnes_allTrue (n : Nat) :
    modThreeOnes n (fun _ => true) = n := by
  simp [modThreeOnes]

/-- 长度 0：空输入上没有 `true`，`0 % 3 = 0`，所以恒真。 -/
theorem modThreeFn_zero (x : Fin 0 → Bool) : modThreeFn 0 x = true := by
  have hx : x = fun _ => false := by
    funext i
    exact Fin.elim0 i
  rw [hx]
  simp [modThreeFn]

/-- 长度 1、全零输入：0 个 `true`，为真。 -/
theorem modThreeFn_one_false : modThreeFn 1 (fun _ => false) = true := by
  simp [modThreeFn]

/-- 长度 1、全一输入：1 个 `true`，`1 % 3 ≠ 0`，为假。 -/
theorem modThreeFn_one_true : modThreeFn 1 (fun _ => true) = false := by
  simp [modThreeFn]

/-- 一般长度下的全零输入：恒真（本文件 §5 的防退化检查要用）。 -/
theorem modThreeFn_allFalse (n : Nat) : modThreeFn n (fun _ => false) = true := by
  simp [modThreeFn]

/-! ## §2 显式假设：`modThreeFn` 的次数下界

**这个谓词只定义，不证明。** 它就是「MOD_3 难」的形式化陈述：任何在布尔立方体
上精确表示 `modThreeFn` 的多项式，全次数至少 m。

注意它谈的是**立方体上的精确表示**（`x : Fin n → Bool`，取值经 `bit` 嵌入），
与 `ModTwoDegree.modTwo_degree_lower_bound` 的口径一致。 -/
def ModThreeNeedsDegree (F : Type*) [Field F] (n m : Nat) : Prop :=
  ∀ p : MvPolynomial (Fin n) F,
    (∀ x : Fin n → Bool,
      MvPolynomial.eval (fun i => bit (F := F) (x i)) p = bit (F := F) (modThreeFn n x)) →
    m ≤ p.totalDegree

/-- `ofFn` 的 `getD` 展开（`List.getD_ofFn` 不在导入闭包里，自己证一遍）。 -/
theorem getD_ofFn {α : Type*} {n : Nat} (f : Fin n → α) (i : Nat) (d : α) :
    (List.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h : i < n <;> simp [h]

/-! ## §3 语义桥：`polyEval` 在布尔立方体上的取值 -/

/-- **语义桥**：若 `C` 在 `ModTrivial` 片段内，则对每个 `x : Fin n → Bool`，
`polyEval F n C` 在 `bit ∘ x` 处求值等于电路在 `List.ofFn x` 上输出的 0/1 嵌入。 -/
theorem eval_polyEval_on_cube (n : Nat) (C : Circuit) (hmod : C.ModTrivial)
    (x : Fin n → Bool) :
    MvPolynomial.eval (fun i => bit (F := F) (x i)) (polyEval F n C)
      = bit (F := F) (C.eval (List.ofFn x)) := by
  refine eval_polyEval F n C (List.ofFn x) (fun i => bit (F := F) (x i))
    List.length_ofFn ?_ hmod
  intro i hi
  show bit (F := F) (x ⟨i, hi⟩) = bit (F := F) ((List.ofFn x).getD i false)
  rw [getD_ofFn]
  simp [hi]

/-! ## §4 主定理：次数缺口 ⇒ 无 MOD_3 门电路算不了 MOD_3 -/

/-- **主定理（条件式，假设形式）**。

前提 `hdeg` 就是「`polyEval` 的次数上界 < m」这一条（在 `2^d < m` 时由
`degree_le_of_depth` 免费得到，见下一条）。前提 `hneeds` 是显式的「MOD_3 难」假设。

结论：**不存在**深度 ≤ d 的 `ModTrivial` 电路在长度 n 上计算 `modThreeFn`。 -/
theorem acc0_no_modthree_of_degree_gap (n d m : Nat)
    (hdeg : ∀ C : Circuit, C.WellFormed → C.depth ≤ d → C.ModTrivial →
      (polyEval F n C).totalDegree < m)
    (hneeds : ModThreeNeedsDegree F n m) :
    ¬ ∃ C : Circuit, C.WellFormed ∧ C.ModTrivial ∧ C.depth ≤ d ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) = modThreeFn n x := by
  rintro ⟨C, hWF, hmod, hd, hcomp⟩
  have hupper : (polyEval F n C).totalDegree < m := hdeg C hWF hd hmod
  have hlower : m ≤ (polyEval F n C).totalDegree := by
    refine hneeds (polyEval F n C) (fun x => ?_)
    rw [eval_polyEval_on_cube n C hmod x, hcomp x]
  omega

/-- **主定理（数值缺口形式）**：`2 ^ d < m` + `ModThreeNeedsDegree F n m`
⇒ 不存在深度 ≤ d 的 `ModTrivial` 电路计算 `modThreeFn`。

证明：`degree_le_of_depth`（E15）给出上界 `≤ 2^C.depth ≤ 2^d < m`，
与假设下界 `m` 矛盾。 -/
theorem acc0_no_modthree_of_pow_gap (n d m : Nat)
    (hgap : 2 ^ d < m)
    (hneeds : ModThreeNeedsDegree F n m) :
    ¬ ∃ C : Circuit, C.WellFormed ∧ C.ModTrivial ∧ C.depth ≤ d ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) = modThreeFn n x := by
  refine acc0_no_modthree_of_degree_gap n d m ?_ hneeds
  intro C hWF hd hmod
  have hupper : (polyEval F n C).totalDegree ≤ 2 ^ d := by
    refine Nat.le_trans (degree_le_of_depth F n C hWF hmod) ?_
    exact Nat.pow_le_pow_right (by norm_num) hd
  omega

/-- `2^10 = 1024`（供数值实例引用）。 -/
theorem two_pow_ten : (2 : Nat) ^ 10 = 1024 := by norm_num

/-- **数值实例**：`d = 10, m = 1025`，因为 `2^10 = 1024 < 1025`。

条件于显式假设 `ModThreeNeedsDegree F n 1025`（未证，见 §6 的账）。 -/
theorem no_acc0_modthree_depth10 (n : Nat)
    (hneeds : ModThreeNeedsDegree F n 1025) :
    ¬ ∃ C : Circuit, C.WellFormed ∧ C.ModTrivial ∧ C.depth ≤ 10 ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) = modThreeFn n x := by
  refine acc0_no_modthree_of_pow_gap n 10 1025 ?_ hneeds
  rw [two_pow_ten]
  norm_num

/-! ## §5 防退化

两条：
1. 深度 0 的 `ACC0 0 3` 只含恒假语言（复用 `acc0_zero_iff`）；
2. `modThreeFn` 在长度 n 上对应的语言**不**属于 `ACC0 0 3`（它在全零输入上为真）。 -/

/-- `ACC0 0 3` 恰好是恒假语言类。 -/
theorem acc0_zero_three (L : List Bool → Prop) :
    ACC0 0 3 L ↔ ∀ x, ¬ L x :=
  acc0_zero_iff 3 L

/-- `modThreeFn`（长度 n 切片）作为语言：`∃ x, xs = ofFn x ∧ modThreeFn n x = true`。 -/
def modThreeLang (n : Nat) : List Bool → Prop :=
  fun xs => ∃ x : Fin n → Bool, xs = List.ofFn x ∧ modThreeFn n x = true

theorem modThreeLang_ofFn {n : Nat} {x : Fin n → Bool} (h : modThreeFn n x = true) :
    modThreeLang n (List.ofFn x) := ⟨x, rfl, h⟩

/-- **防退化**：`modThreeFn` 的长度-n 语言不在 `ACC0 0 3` 里。

（事实上它在全零输入上为真，而 `ACC0 0 3` 只含恒假语言。） -/
theorem not_acc0_zero_modThreeLang (n : Nat) :
    ¬ ACC0 0 3 (modThreeLang n) := by
  intro h
  have hnot := (acc0_zero_iff 3 (modThreeLang n)).mp h
    (List.ofFn (fun _ : Fin n => false))
  exact hnot (modThreeLang_ofFn (modThreeFn_allFalse n))

/-- 更一般的形式：任何在某个输入上为真的语言都不在 `ACC0 0 3`。 -/
theorem not_acc0_zero_of_true {L : List Bool → Prop} {x : List Bool}
    (hx : L x) : ¬ ACC0 0 3 L := by
  intro h
  exact ((acc0_zero_iff 3 L).mp h x) hx

/-! ## §6 假设谓词的非空性检查（诚实账）

**这里区分「证了的」与「没证的」，不假装。** -/

/-- 参数 `m = 0` 时假设平凡成立（`0 ≤ 任何自然数`）：参数集合非空。 -/
theorem modThreeNeedsDegree_zero (n : Nat) : ModThreeNeedsDegree F n 0 := by
  intro p _
  exact Nat.zero_le _

/-- `ModThreeNeedsDegree` 对 `m` 向下单调：若 `m` 成立，则更小的 `m'` 也成立。 -/
theorem modThreeNeedsDegree_mono {n m m' : Nat}
    (h : ModThreeNeedsDegree F n m) (hm : m' ≤ m) :
    ModThreeNeedsDegree F n m' := by
  intro p hp
  exact Nat.le_trans hm (h p hp)

/-- **这个谓词不是恒真**：`n = 0` 时目标函数恒真（`modThreeFn_zero`），
常数多项式 `1` 就表示了它，而 `totalDegree 1 = 0 < 1`。 -/
theorem not_modThreeNeedsDegree_zero_one : ¬ ModThreeNeedsDegree F 0 1 := by
  intro h
  have h1 : (1 : Nat) ≤ (1 : MvPolynomial (Fin 0) F).totalDegree := by
    refine h 1 (fun x => ?_)
    rw [modThreeFn_zero x]
    simp [bit]
  rw [MvPolynomial.totalDegree_one] at h1
  omega

/-- 更强：`n = 0` 时任何 `m ≥ 1` 都不成立（目标函数是常数 `true`）。 -/
theorem not_modThreeNeedsDegree_zero_of_pos {m : Nat} (hm : 1 ≤ m) :
    ¬ ModThreeNeedsDegree F 0 m := by
  intro h
  have h1 : m ≤ (1 : MvPolynomial (Fin 0) F).totalDegree := by
    refine h 1 (fun x => ?_)
    rw [modThreeFn_zero x]
    simp [bit]
  rw [MvPolynomial.totalDegree_one] at h1
  omega

/-- **一个有内容的 `m ≥ 1` 实例**：`n = 1` 时目标函数是 `NOT x₀`，
任何精确表示的全次数 ≥ 1。

证明：若次数 = 0，则多项式是常数（`totalDegree_eq_zero_iff_eq_C`），
在所有输入上取值相同；但目标函数在两个顶点上分别是 `1` 和 `0`，矛盾。 -/
theorem modThreeNeedsDegree_one : ModThreeNeedsDegree F 1 1 := by
  intro p hp
  by_contra hlt
  push Not at hlt
  have hdeg0 : p.totalDegree = 0 := by omega
  have hC : p = MvPolynomial.C (p.coeff 0) :=
    (MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp hdeg0
  have hfalse := hp (fun _ => (false : Bool))
  have htrue := hp (fun _ => (true : Bool))
  rw [hC, MvPolynomial.eval_C] at hfalse htrue
  rw [modThreeFn_one_false] at hfalse
  rw [modThreeFn_one_true] at htrue
  simp [bit] at hfalse htrue
  have h01 : (1 : F) = 0 := by rw [← hfalse, htrue]
  exact one_ne_zero h01

/-! ## §7 公理足迹自检 -/

#print axioms eval_polyEval_on_cube
#print axioms acc0_no_modthree_of_degree_gap
#print axioms acc0_no_modthree_of_pow_gap
#print axioms no_acc0_modthree_depth10
#print axioms acc0_zero_three
#print axioms not_acc0_zero_modThreeLang
#print axioms modThreeNeedsDegree_zero
#print axioms modThreeNeedsDegree_mono
#print axioms not_modThreeNeedsDegree_zero_one
#print axioms not_modThreeNeedsDegree_zero_of_pos
#print axioms modThreeNeedsDegree_one

end ACC0ModThree
end PvsNP
