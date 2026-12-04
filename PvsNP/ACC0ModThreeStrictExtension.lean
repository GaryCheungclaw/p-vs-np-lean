/-
  PvsNP/ACC0ModThreeStrictExtension.lean  —  E43

  E39 把 E34 的 `ModTrivial` 片段（所有 MOD 门模数都是 1）放宽成
  `SmallExactOK = (k = 1) ∨ (k = 3 ∧ arity ≤ 2)`。本文件回答一个问题：

  **这是真放宽，还是换个写法？**

  答案：真放宽。`Gate.ModTrivial` 对 `.mod k _` 定义为 `k = 1`，而
  `SmallExactOK` 额外允许 `k = 3 ∧ args.length ≤ 2`。§1 给出一个具体的、
  良形的见证电路，机器检查 `SmallGateOK C ∧ ¬ ModTrivial C`。

  ## 定理清单

  §1 严格包含见证
     * `witnessCircuit`：两个输入门 + 一个 `MOD_3` 二元门（= NOR）；
     * `witness_smallGateOK` / `witness_not_modTrivial`；
     * `witness_strict`：`SmallGateOK C ∧ ¬ ModTrivial C`；
     * `witness_wellFormed`：见证是合法电路（fanin 2、depth 2）；
     * `gate_smallExactOK_strict`：门级的同一件事（集合真包含）。

  §2 含小门的 depth-10 数值实例
     * `no_acc0_modthree_small_depth10`：`n ≥ 1025`、`n % 6 ≠ 3` ⇒ 不存在
       深度 ≤ 10、`SmallGateOK`、算出 `MOD_3` 的电路；
       复用 E34 的 `two_pow_ten_lt_1025`（不重证 1024 < 1025）。
     * `no_acc0_modthree_small_at_1025`：`n = 1025`、`F = ℚ`，无假设。

  §3 可读的账：E34 版本是本卡版本的特例
     * `e34_version_is_special_case`：两条蕴含并列，第一条由
       `acc0_no_modthree_of_small_superset`（E39 已证）得到。

  零 sorry / 零 admit / 零新增 axiom。
-/

import PvsNP.ACC0ModThreeSmallCircuit

set_option autoImplicit false

namespace PvsNP
namespace ACC0ModThreeStrictExtension

open ACC0Syntax
open ACC0Algebraize
open ACC0ModThree
open ACC0ModThreeCircuit
open ACC0ModThreeSmallCircuit

variable {F : Type*} [Field F]

/-! ## §1 严格包含的见证电路

`Gate.ModTrivial (.mod k _)` 定义为 `k = 1`；`SmallExactOK` 还允许
`k = 3 ∧ args.length ≤ 2`。下面的电路只用合法门，但含一个 `MOD_3` 二元门。 -/

/-- 见证电路：`nodes = [inp 0, inp 1, MOD_3 [0,1]]`，`fanin = 2`，`depth = 2`。
    语义上第三个节点算的是 `NOR(x₀, x₁)`（两位里 true 的个数 ∈ {0} ⇒ %3 = 0）。 -/
def witnessCircuit : Circuit where
  nodes := [⟨Gate.inp 0, 0⟩, ⟨Gate.inp 1, 0⟩, ⟨Gate.mod 3 [0, 1], 1⟩]
  fanin := 2
  depth := 2

/-- 见证电路在 `SmallGateOK` 片段内。 -/
theorem witness_smallGateOK : witnessCircuit.SmallGateOK := by
  intro nd hnd
  simp only [witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hnd
  rcases hnd with rfl | rfl | rfl
  · exact trivial
  · exact trivial
  · exact Or.inr ⟨rfl, by simp⟩

/-- 见证电路**不**在 E34 的 `ModTrivial` 片段内（第三个门是 k = 3）。 -/
theorem witness_not_modTrivial : ¬ witnessCircuit.ModTrivial := by
  intro h
  have h3 : (Gate.mod 3 [0, 1]).ModTrivial :=
    h ⟨Gate.mod 3 [0, 1], 1⟩ (by simp [witnessCircuit])
  have h31 : (3 : Nat) = 1 := h3
  omega

/-- **严格包含见证**（机器检查）：`SmallGateOK C ∧ ¬ ModTrivial C`。 -/
theorem witness_strict : witnessCircuit.SmallGateOK ∧ ¬ witnessCircuit.ModTrivial :=
  ⟨witness_smallGateOK, witness_not_modTrivial⟩

/-- 门级的同一件事：`MOD_3` 二元门在小片段内、不在 E34 片段内。 -/
theorem gate_smallExactOK_strict :
    (Gate.mod 3 [0, 1]).SmallExactOK ∧ ¬ (Gate.mod 3 [0, 1]).ModTrivial := by
  refine ⟨Or.inr ⟨rfl, by simp⟩, ?_⟩
  intro h
  have h31 : (3 : Nat) = 1 := h
  omega

/-- 见证电路是合法电路（`fanin = 2`、`depth = 2`）。 -/
theorem witness_wellFormed : witnessCircuit.WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    simp only [witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  · intro n hn
    simp only [witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  · intro j n hj i hi
    have hjlt : j < 3 := by
      by_contra hge
      have hnone : witnessCircuit.nodes[j]? = none :=
        List.getElem?_eq_none (by simpa [witnessCircuit] using Nat.le_of_not_lt hge)
      rw [hnone] at hj
      simp at hj
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl | rfl
    · simp [witnessCircuit] at hj
      subst hj
      simp [Gate.refs] at hi
    · simp [witnessCircuit] at hj
      subst hj
      simp [Gate.refs] at hi
    · simp [witnessCircuit] at hj
      subst hj
      simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact ⟨by decide, ⟨⟨Gate.inp 0, 0⟩, rfl, by decide⟩⟩
      · exact ⟨by decide, ⟨⟨Gate.inp 1, 0⟩, rfl, by decide⟩⟩

/-! ## §2 含小门的 depth-10 实例（复用 E34 的数值引理） -/

/-- **数值实例**：`n ≥ 1025`、`n % 6 ≠ 3` 时，不存在深度 ≤ 10、
`SmallGateOK`（允许 k = 3、arity ≤ 2 的 MOD 门）的电路算出 `MOD_3`。 -/
theorem no_acc0_modthree_small_depth10 (n : Nat) (hn : 1025 ≤ n) (h6 : n % 6 ≠ 3)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ¬ ∃ C : Circuit, C.WellFormed ∧ C.SmallGateOK ∧ C.depth ≤ 10 ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) = modThreeFn n x := by
  rintro ⟨C, hWF, hok, hd, hcomp⟩
  have hmain : n ≤ 2 ^ C.depth :=
    acc0_no_modthree_small_gates n h6 h2 h3 C hWF hok hcomp
  have hpow : (2 : Nat) ^ C.depth ≤ 2 ^ 10 :=
    Nat.pow_le_pow_right (by norm_num) hd
  have hlt : (2 : Nat) ^ 10 < n :=
    Nat.lt_of_lt_of_le ACC0ModThreeCircuit.two_pow_ten_lt_1025 hn
  omega

/-- **完全封闭的实例**：`n = 1025`、`F = ℚ`，无任何假设。 -/
theorem no_acc0_modthree_small_at_1025 :
    ¬ ∃ C : Circuit, C.WellFormed ∧ C.SmallGateOK ∧ C.depth ≤ 10 ∧
      ∀ x : Fin 1025 → Bool, C.eval (List.ofFn x) = modThreeFn 1025 x :=
  no_acc0_modthree_small_depth10 (F := ℚ) 1025 (le_refl 1025) (by norm_num)
    (by norm_num) (by norm_num)

/-! ## §3 可读的账：E34 版本 = 本卡版本的特例

`ModTrivial C → SmallGateOK C`（E39 `Gate.smallExactOK_of_modTrivial`），
所以 E34 的定理是 E39 定理的直接特化；反过来不成立（§1 的见证）。 -/

/-- **蕴含链**：同一组 `(n, h6, h2, h3, C, hWF, hcomp)` 下，
    `ModTrivial` 版本与 `SmallGateOK` 版本并列；前者由后者特化得到。 -/
theorem e34_version_is_special_case (n : Nat) (h6 : n % 6 ≠ 3)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (C : Circuit) (hWF : C.WellFormed)
    (hcomp : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = modThreeFn n x) :
    (C.ModTrivial → n ≤ 2 ^ C.depth) ∧ (C.SmallGateOK → n ≤ 2 ^ C.depth) := by
  refine ⟨?_, ?_⟩
  · intro hmod
    exact acc0_no_modthree_of_small_superset n h6 h2 h3 C hWF hmod hcomp
  · intro hok
    exact acc0_no_modthree_small_gates n h6 h2 h3 C hWF hok hcomp

/-- 反过来不成立：存在 `SmallGateOK` 但非 `ModTrivial` 的电路，
    所以第二个蕴含**不**能由第一个蕴含代替。 -/
theorem smallGateOK_not_imp_modTrivial :
    ∃ C : Circuit, C.SmallGateOK ∧ ¬ C.ModTrivial :=
  ⟨witnessCircuit, witness_strict⟩

/-! ## §4 公理足迹自检 -/

#print axioms witness_smallGateOK
#print axioms witness_not_modTrivial
#print axioms witness_strict
#print axioms witness_wellFormed
#print axioms gate_smallExactOK_strict
#print axioms no_acc0_modthree_small_depth10
#print axioms no_acc0_modthree_small_at_1025
#print axioms e34_version_is_special_case
#print axioms smallGateOK_not_imp_modTrivial

end ACC0ModThreeStrictExtension
end PvsNP
