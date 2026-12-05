/-
  PvsNP/ACC0NoParity.lean  —  ACC⁰-S1（装配卡，2026-12-05）

  把两块**已机检**的零件拼起来，得到「有界扇入、深度 `d`、无真 MOD 门」的电路
  算不了 PARITY：

  * `ModTwoDegree.modTwo_degree_lower_bound`（`ModTwoDegreeLowerBound.lean`）：
    在 `(2 : F) ≠ 0` 的域上，任何在布尔立方体上精确表示奇偶函数
    `parityFn n` 的多项式，全次数 `≥ n`；
  * `ACC0Algebraize.degree_le_of_depth`（`ACC0Algebraize.lean`）：
    `WellFormed` + `ModTrivial` 的电路，其输出多项式 `polyEval F n C`
    全次数 `≤ 2 ^ C.depth`；
  * `ACC0ModThreeConditional.eval_polyEval_on_cube`：立方体上多项式求值
    = `bit (C.eval x)`。

  两条界夹同一个对象 `polyEval F n C`，直接得 `n ≤ 2 ^ C.depth`。
  装配形状照抄已机检的 MOD₃ 版 `ACC0ModThreeCircuit.acc0_no_modthree_of_mod_ne_three`，
  把 `modThreeFn` 换成 `parityBool`。

  ## 定理清单

  §1 目标函数与桥
     * `parityBool`：`Fin n → Bool` 上的奇偶函数（`true` 的个数为奇数）；
     * `bit_parityBool`：`bit (parityBool n x) = ModTwoDegree.parityFn n x`；
     * `parityBool_zero` / `parityBool_one_true` / `parityBool_one_false`：小值自检。

  §2 主定理
     * `acc0_no_parity_of_depth`：
         `(2 : F) ≠ 0`、`C.WellFormed`、`C.ModTrivial`、`C` 在 `{0,1}^n`
         上算出 PARITY ⇒ **`n ≤ 2 ^ C.depth`**。

  §3 推论
     * `no_acc0_parity`：`1 ≤ n`、`2 ^ d < n` ⇒ 不存在深度 ≤ `d` 的
       `ModTrivial` 良形电路算 PARITY；
     * `rat_no_acc0_parity`：同上，`F = ℚ`（`char` 假设自动消掉）；
     * `no_acc0_parity_depth10_real` / `no_acc0_parity_at_1025`：`d = 10, n = 1025`
       的数值实例（后者完全封闭，无任何假设）。

  §4 边界（诚实的范围声明）
     * `modTrivial_excludes_mod_two`：`ModTrivial` 电路里**没有** `MOD_2` 门。
     * `parityFn_zero`：`n = 0` 时 PARITY 恒为 `0`（零输入的边界口径）。

  ## 这个文件**没有**说什么（务必按这个口径引用）

  1. **不是「PARITY ∉ AC⁰」**。本定理的假设是 `ModTrivial`：门集只有二元
     AND / OR / NOT 和 `MOD_1`（恒真常数），**没有**真正的 `MOD` 门。
     `MOD_2` 门被 `ModTrivial` 明确排除（见 §4）；而只要有 `MOD_2` 门，
     PARITY 一个门就够了——所以本定理对 `ACC⁰[2]` 一无所言。
     真 AC⁰（无界扇入）的下界是 Furst–Saxe–Sipser / Håstad 的文献结果，
     本文件不涉及。
  2. **有界扇入是本定理的全部内容**。扇入 ≤ 2、深度 `d` 的电路最多读
     `2 ^ d` 个输入；`n ≤ 2 ^ d` 与其说是「次数下界技术」，不如说是
     「读不到所有输入」。这也是为什么次数法对无界扇入必然失效：
     一个读 `n` 个输入的 AND 门次数就是 `n`，PARITY 的 `n` 次需求正好落进界内。
  3. **`(2 : F) ≠ 0` 是硬前提**。`F = ZMod 2` 时次数论证不存在
     （`2 ^ (n-1) = 0`），定理不可陈述。但电路是布尔的、域只是证明工具，
     所以「在 ℚ 上成立」已经足以推出「不存在这样的电路」；`ℚ` 版在 §3。
  4. 结论是 `n ≤ 2 ^ C.depth`，即**深度必须随 `log₂ n` 增长**——这正是
     「常数深度算不了 PARITY」的定量形式（在有界扇入、无真 MOD 门的片段内）。

  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/

import PvsNP.ACC0ModThreeConditional
import PvsNP.ModTwoDegreeLowerBound

set_option autoImplicit false

namespace PvsNP
namespace ACC0NoParity

open ACC0Syntax
open ACC0Algebraize

variable {F : Type*} [Field F]

/-! ## §1 目标函数与桥 -/

/-- `Fin n → Bool` 上的奇偶函数：`true` 的个数为奇数时取 `true`。

按 `ModTwoDegree.parityFn` 的 `filter` + `Odd` 形式写，让 `bit_decide` 一步过桥，
避免 `xor` 折叠带来的换算（见计划 §1「怎么死」第 1 条）。 -/
def parityBool (n : Nat) (x : Fin n → Bool) : Bool :=
  decide (Odd ((Finset.univ.filter (fun i => x i)).card))

/-- **桥**：`bit` 嵌入把 `parityBool` 送到 `ModTwoDegree.parityFn`。 -/
theorem bit_parityBool (n : Nat) (x : Fin n → Bool) :
    ACC0Algebraize.bit (F := F) (parityBool n x) = ModTwoDegree.parityFn (F := F) n x := by
  unfold parityBool ModTwoDegree.parityFn
  rw [ACC0ModExact.bit_decide]

/-- 小值自检：零输入时 PARITY 为 `false`（`0` 个 `true` 是偶数）。 -/
@[simp] theorem parityBool_zero (x : Fin 0 → Bool) : parityBool 0 x = false := by
  unfold parityBool
  simp

/-- 小值自检：一个输入且为 `true` 时 PARITY 为 `true`。 -/
theorem parityBool_one_true : parityBool 1 (fun _ => true) = true := by
  unfold parityBool
  simp

/-- 小值自检：一个输入且为 `false` 时 PARITY 为 `false`。 -/
theorem parityBool_one_false : parityBool 1 (fun _ => false) = false := by
  unfold parityBool
  simp

/-- 对应的多项式侧小值：`parityFn 0 = 0`。 -/
theorem parityFn_zero (x : Fin 0 → Bool) :
    ModTwoDegree.parityFn (F := F) 0 x = 0 := by
  unfold ModTwoDegree.parityFn
  simp

/-! ## §2 主定理：电路层 `n ≤ 2 ^ C.depth` -/

/-- **主定理（PARITY 的电路层次数下界，R1 片段）**：

`(2 : F) ≠ 0`；`C` 良形（`WellFormed`）；`C` 的所有门都在 `ModTrivial`
片段内（即没有真 `MOD` 门，特别地没有 `MOD_2` 门）；并且 `C` 在布尔立方体
`{0,1}^n` 上逐点算出 PARITY。则 **`n ≤ 2 ^ C.depth`**。

证明：`degree_le_of_depth` 给输出多项式次数上界 `2^C.depth`；
`eval_polyEval_on_cube` 把 `hcomp` 转成「`polyEval F n C` 在立方体上表示
`parityFn n`」；`modTwo_degree_lower_bound` 给下界 `n`。两条界夹同一个
`polyEval F n C`。 -/
theorem acc0_no_parity_of_depth (h2 : (2 : F) ≠ 0) (n : Nat) (C : Circuit)
    (hWF : C.WellFormed) (hmod : C.ModTrivial)
    (hcomp : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = parityBool n x) :
    n ≤ 2 ^ C.depth := by
  have hlower : n ≤ (polyEval F n C).totalDegree := by
    refine ModTwoDegree.modTwo_degree_lower_bound (F := F) h2 n (polyEval F n C) ?_
    intro x
    rw [ACC0ModThree.eval_polyEval_on_cube n C hmod x, hcomp x]
    exact bit_parityBool n x
  have hupper : (polyEval F n C).totalDegree ≤ 2 ^ C.depth :=
    ACC0Algebraize.degree_le_of_depth F n C hWF hmod
  exact Nat.le_trans hlower hupper

/-! ## §3 推论：存在性否定与数值实例 -/

/-- **不存在性推论**：若 `1 ≤ n` 且 `2 ^ d < n`（即 `d < log₂ n`），
则不存在深度 ≤ `d` 的 `ModTrivial` 良形电路在 `{0,1}^n` 上算 PARITY。

`1 ≤ n` 显式写出，避免把 `n = 0` 的空真混进「已证」。 -/
theorem no_acc0_parity (h2 : (2 : F) ≠ 0) (n d : Nat) (_hn : 1 ≤ n)
    (hnd : 2 ^ d < n) :
    ¬ ∃ C : Circuit, C.WellFormed ∧ C.ModTrivial ∧ C.depth ≤ d ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) = parityBool n x := by
  rintro ⟨C, hWF, hmod, hd, hcomp⟩
  have hmain : n ≤ 2 ^ C.depth :=
    acc0_no_parity_of_depth h2 n C hWF hmod hcomp
  have hpow : 2 ^ C.depth ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  omega

/-- `ℚ` 上的版本：`char = 0`，`(2 : ℚ) ≠ 0` 自动满足。 -/
theorem rat_no_acc0_parity (n d : Nat) (hn : 1 ≤ n) (hnd : 2 ^ d < n) :
    ¬ ∃ C : Circuit, C.WellFormed ∧ C.ModTrivial ∧ C.depth ≤ d ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) = parityBool n x :=
  no_acc0_parity (F := ℚ) (by norm_num) n d hn hnd

/-- `2 ^ 10 = 1024 < 1025`。 -/
theorem two_pow_ten_lt_1025 : (2 : Nat) ^ 10 < 1025 := by norm_num

/-- **数值实例（d = 10）**：`n ≥ 1025` 时，深度 ≤ 10 的 `ModTrivial` 电路
算不出 PARITY。 -/
theorem no_acc0_parity_depth10_real (n : Nat) (hn : 1025 ≤ n)
    (h2 : (2 : F) ≠ 0) :
    ¬ ∃ C : Circuit, C.WellFormed ∧ C.ModTrivial ∧ C.depth ≤ 10 ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) = parityBool n x := by
  refine no_acc0_parity (F := F) h2 n 10 (by omega) ?_
  have h1024 : (2 : Nat) ^ 10 = 1024 := by norm_num
  rw [h1024]
  omega

/-- **完全封闭的实例**：`n = 1025`、`F = ℚ`，无任何假设——
深度 10 的 `ModTrivial` 电路算不出 PARITY。 -/
theorem no_acc0_parity_at_1025 :
    ¬ ∃ C : Circuit, C.WellFormed ∧ C.ModTrivial ∧ C.depth ≤ 10 ∧
      ∀ x : Fin 1025 → Bool, C.eval (List.ofFn x) = parityBool 1025 x :=
  no_acc0_parity_depth10_real (F := ℚ) 1025 (le_refl 1025) (by norm_num)

/-! ## §4 边界（把「这一卡没有说什么」写成机器可查的形式） -/

/-- **范围之 1**：`ModTrivial` 电路里不可能出现 `MOD_2` 门。

所以主定理说的是「**不用** `MOD_2` 门的深度-`d` 电路算不了 PARITY」，
而不是「`ACC⁰[2]` 算不了 PARITY」——后者允许 `MOD_2` 门，
而 `MOD_2` 门一个就够算 PARITY。 -/
theorem modTrivial_excludes_mod_two {C : Circuit} (h : C.ModTrivial)
    {nd : Node} (hnd : nd ∈ C.nodes) {args : List Nat}
    (hg : nd.gate = Gate.mod 2 args) : False := by
  have h1 : nd.gate.ModTrivial := h nd hnd
  rw [hg] at h1
  have h21 : (2 : Nat) = 1 := by simp [Gate.ModTrivial] at h1
  omega

/- **范围之 2（注释，非定理）**：`MOD_2` 门若被允许，次数论证当场失效。

   `ACC0ModExact.mod_two_empty_placeholder_gap`（已机检）说明：`polyOfGate` 对
   `k ≥ 2` 只返回占位 `0`，语义引理 `eval_polyOfGate` 的 `hP` 前提要求 `k = 1`。
   所以把 `ModTrivial` 放宽成 `k = 1 ∨ k = 2` 不能直接复用 `degree_le_of_depth`；
   这正是计划 S2 要重做的整条 `polyVals` 归纳。本文件不碰这个谓词。 -/

/-! ## §5 公理足迹自检 -/

#print axioms bit_parityBool
#print axioms acc0_no_parity_of_depth
#print axioms no_acc0_parity
#print axioms rat_no_acc0_parity
#print axioms no_acc0_parity_at_1025
#print axioms modTrivial_excludes_mod_two

end ACC0NoParity
end PvsNP
