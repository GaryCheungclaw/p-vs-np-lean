/-
  PvsNP/ACC0ModThreePositiveWitness.lean  —  E49

  夜班 E1 车线（Williams / ACC⁰）· **正面见证卡**。

  ## 为什么需要这张卡

  E34 / E39 说的是负面结论：「`n % 6 ≠ 3` 且门在 `SmallGateOK` 片段内时，
  任何算出 `MOD_3` 的电路必须有 `n ≤ 2 ^ C.depth`（即深度 ≥ log₂ n）」。
  E31/E44 又说 `n = 3` 是 `β₃ = 0` 的退化点：`MOD_3` 在 3 位上有**次数 2**
  的精确多项式表示。

  一个健康的框架应该在 `n = 3` 上**允许**小电路存在，而不是把一切都判死。
  本文件造一个**显式**的 9 节点、深度 4 的电路 `C3`，机检它

  1. 语法合法（`WellFormed`）；
  2. 门在 E39 的 `SmallGateOK` 片段内（只用 AND / OR / NOT / `mod 3` 二元门）；
  3. 在 `{0,1}³` 上逐点算出 `modThreeFn 3`。

  这是「下界不是空的、但也不是万能的」的正面对照。

  ## 电路长什么样（9 节点，fan-in 2，depth 4）

  `MOD_3(x₀,x₁,x₂) = (¬x₀∧¬x₁∧¬x₂) ∨ (x₀∧x₁∧x₂)`（true 的个数 ≡ 0 mod 3）。

  | idx | gate            | level | 含义              |
  |-----|-----------------|-------|-------------------|
  | 0   | `inp 0`         | 0     | x₀                |
  | 1   | `inp 1`         | 0     | x₁                |
  | 2   | `inp 2`         | 0     | x₂                |
  | 3   | `and 0 1`       | 1     | x₀∧x₁             |
  | 4   | `mod 3 [0,1]`   | 1     | ¬x₀∧¬x₁（元数 2 的 MOD_3 就是 NOR） |
  | 5   | `not 2`         | 1     | ¬x₂               |
  | 6   | `and 4 5`       | 2     | ¬x₀∧¬x₁∧¬x₂       |
  | 7   | `and 3 2`       | 2     | x₀∧x₁∧x₂          |
  | 8   | `or 6 7`        | 3     | MOD_3             |

  ## 关于深度：为什么不是 2 或 3（**手工论证，未机检**）

  `Gate` 只有二元 AND/OR、一元 NOT、以及任意元数 `mod`。而 `SmallGateOK`
  只允许 `k = 1` 或 `k = 3 ∧ arity ≤ 2` 的 MOD 门，所以 `MOD_3` 不能用一个
  三元门直接算。

  * 深度 2（levels 0–1）：输出是单个门作用在输入/常量上。二元门只能给出
    `xᵢ∧xⱼ`、`xᵢ∨xⱼ`、`¬xᵢ`、`¬(xᵢ∨xⱼ)` 或常量，都算不出 `MOD_3`。
  * 深度 3（levels 0–2）：设输出为 `g(f₁,f₂)`，其中 `f₁,f₂` 各是一层的门
    （依赖 ≤ 2 个变量），或输入/常量。逐种情况：
    - `g = ∧`：`MOD_3(000) = MOD_3(111) = 1` 迫使 `f₁,f₂` 在 `000` 和 `111`
      都真；单层函数里只有常量 `1` 同时满足，于是输出恒 1，错。
    - `g = ∨`：对偶地只有常量 `0` 同时在两处为假，输出恒 0，错。
    - `g = ¬`：`¬MOD_3` 依赖 3 个变量，单层函数依赖 ≤ 2 个，错。
    - `g = mod 3 [·,·]`（= NOR）：需要 `f₁,f₂` 在 `000`、`111` 都为假，
      同样只有常量 `0`，于是恒 1，错；`mod 1` 恒真也错。
  * 所以二元门 + `SmallGateOK` 下 **深度 4 已是最小**；本文件的构造达到它。

  如果 `Gate` 允许三元 AND/OR（或三元 MOD 门），深度 2 就够了 —— 但那样
  就离开了 E39 的 `SmallGateOK` 片段（三元 `mod 3` 正是被排除的
  `modThree_arity3_not_small`），对照就失去意义。**这条最小性只是纸笔论证，
  没有机检**，如实记在降级清单里。

  ## 一致性（不产生矛盾）

  E39 主定理的前提是 `n % 6 ≠ 3`；而 `n = 3` 时 `3 % 6 = 3`，前提为假，
  定理在 `C3` 上**不适用** —— 这正是 `β₃ = 0` 例外点的含义。即使硬核对结论，
  `3 ≤ 2 ^ 4 = 16` 也成立。见 `C3_no_contradiction`。
-/

import PvsNP.ACC0ModThreeSmallCircuit

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace ACC0ModThreePositiveWitness

open ACC0Syntax

/-! ## §1 显式电路 `C3` -/

/-- 9 节点、fan-in 2、depth 4 的显式电路，在 `{0,1}³` 上算 `MOD_3`。 -/
def C3 : Circuit where
  nodes := [
    ⟨Gate.inp 0, 0⟩,
    ⟨Gate.inp 1, 0⟩,
    ⟨Gate.inp 2, 0⟩,
    ⟨Gate.and 0 1, 1⟩,
    ⟨Gate.mod 3 [0, 1], 1⟩,
    ⟨Gate.not 2, 1⟩,
    ⟨Gate.and 4 5, 2⟩,
    ⟨Gate.and 3 2, 2⟩,
    ⟨Gate.or 6 7, 3⟩]
  fanin := 2
  depth := 4

@[simp] theorem C3_size : C3.size = 9 := rfl

@[simp] theorem C3_depth : C3.depth = 4 := rfl

/-! ## §2 语法合法性 -/

/-- **`C3` 良形**：扇入 ≤ 2、所有 level < 4、每条引用指向更早且 level 更小的节点。 -/
theorem C3_wf : C3.WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) 扇入
    intro n hn
    simp only [C3, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [C3, Gate.arity]
  · -- (2) 电平 < depth
    intro n hn
    simp only [C3, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [C3]
  · -- (3) 引用：更早 + 电平更小
    intro j n hj i hi
    have hjlt : j < 9 := by
      by_contra h
      have hle : 9 ≤ j := Nat.le_of_not_lt h
      have hnone : C3.nodes[j]? = none := by
        rw [List.getElem?_eq_none]
        simpa [C3] using hle
      rw [hnone] at hj
      simp at hj
    interval_cases j
    · -- j = 0 : inp，无引用
      simp only [C3, List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      simp [Gate.refs] at hi
    · -- j = 1 : inp，无引用
      simp only [C3, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hj
      subst hj
      simp [Gate.refs] at hi
    · -- j = 2 : inp，无引用
      simp only [C3, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hj
      subst hj
      simp [Gate.refs] at hi
    · -- j = 3 : and 0 1
      simp only [C3, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hj
      subst hj
      simp only [C3, Gate.refs, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hi
      rcases hi with rfl | rfl
      · exact ⟨by omega, ⟨⟨Gate.inp 0, 0⟩, rfl, by simp [C3]⟩⟩
      · exact ⟨by omega, ⟨⟨Gate.inp 1, 0⟩, rfl, by simp [C3]⟩⟩
    · -- j = 4 : mod 3 [0,1]
      simp only [C3, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hj
      subst hj
      simp only [C3, Gate.refs, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hi
      rcases hi with rfl | rfl
      · exact ⟨by omega, ⟨⟨Gate.inp 0, 0⟩, rfl, by simp [C3]⟩⟩
      · exact ⟨by omega, ⟨⟨Gate.inp 1, 0⟩, rfl, by simp [C3]⟩⟩
    · -- j = 5 : not 2
      simp only [C3, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hj
      subst hj
      simp only [C3, Gate.refs, List.mem_singleton] at hi
      subst hi
      exact ⟨by omega, ⟨⟨Gate.inp 2, 0⟩, rfl, by simp [C3]⟩⟩
    · -- j = 6 : and 4 5
      simp only [C3, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hj
      subst hj
      simp only [C3, Gate.refs, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hi
      rcases hi with rfl | rfl
      · exact ⟨by omega, ⟨⟨Gate.mod 3 [0, 1], 1⟩, rfl, by simp [C3]⟩⟩
      · exact ⟨by omega, ⟨⟨Gate.not 2, 1⟩, rfl, by simp [C3]⟩⟩
    · -- j = 7 : and 3 2
      simp only [C3, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hj
      subst hj
      simp only [C3, Gate.refs, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hi
      rcases hi with rfl | rfl
      · exact ⟨by omega, ⟨⟨Gate.and 0 1, 1⟩, rfl, by simp [C3]⟩⟩
      · exact ⟨by omega, ⟨⟨Gate.inp 2, 0⟩, rfl, by simp [C3]⟩⟩
    · -- j = 8 : or 6 7
      simp only [C3, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hj
      subst hj
      simp only [C3, Gate.refs, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hi
      rcases hi with rfl | rfl
      · exact ⟨by omega, ⟨⟨Gate.and 4 5, 2⟩, rfl, by simp [C3]⟩⟩
      · exact ⟨by omega, ⟨⟨Gate.and 3 2, 2⟩, rfl, by simp [C3]⟩⟩

/-! ## §3 门片段：`SmallGateOK` -/

/-- **`C3` 落在 E39 的片段内**：MOD 门只有 `mod 3 [0,1]`（元数 2），其余是
    AND / OR / NOT / 输入，全部允许。 -/
theorem C3_smallGateOK : C3.SmallGateOK := by
  intro nd hnd
  simp only [C3, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hnd
  rcases hnd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Gate.SmallExactOK]

/-! ## §4 正确性：8 个输入点逐一核对 -/

/-- **`C3` 在 `{0,1}³` 上算出 `MOD_3`**。 -/
theorem C3_correct (x : Fin 3 → Bool) :
    C3.eval (List.ofFn x) = ACC0ModThree.modThreeFn 3 x := by
  revert x
  decide

/-- 点自由版（供 `decide` 直接吃全称）。 -/
theorem C3_correct_all :
    ∀ x : Fin 3 → Bool, C3.eval (List.ofFn x) = ACC0ModThree.modThreeFn 3 x :=
  C3_correct

/-! ## §5 深度与一致性 -/

/-- **深度 = 4**（`≤ 4` 的机器版）。 -/
theorem C3_depth_le_four : C3.depth ≤ 4 := by simp [C3]

/-- **一致性检查（不产生矛盾）**。

E39 主定理 `acc0_no_modthree_small_gates` 的前提含 `n % 6 ≠ 3`；
`n = 3` 时 `3 % 6 = 3`，前提为假，定理在 `C3` 上不适用 —— 这正是
`β₃ = 0` 的例外点。退一步核对结论：`3 ≤ 2 ^ C3.depth = 16`，成立。 -/
theorem C3_no_contradiction :
    ¬ (3 % 6 ≠ 3) ∧ (3 : Nat) ≤ 2 ^ C3.depth := by
  refine ⟨by decide, ?_⟩
  simp [C3]

/-- 结论侧的直接核对（把 `C3` 代进 E39 主定理的**结论**形状）。 -/
theorem C3_satisfies_E39_conclusion_shape : (3 : Nat) ≤ 2 ^ C3.depth :=
  C3_no_contradiction.2

/-! ## §6 公理足迹自检 -/

#print axioms C3_wf
#print axioms C3_smallGateOK
#print axioms C3_correct
#print axioms C3_correct_all
#print axioms C3_depth_le_four
#print axioms C3_no_contradiction

end ACC0ModThreePositiveWitness
end PvsNP
