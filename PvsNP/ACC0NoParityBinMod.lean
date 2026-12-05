/-
  PvsNP/ACC0NoParityBinMod.lean  —  ACC⁰-S2 装配卡（2026-12-05，AF1）

  把**已机检**的 `ACC0ModBinaryCircuit.acc0_no_parity_of_depth_binMod`（偶校验版）
  接到 S1 的**奇校验** `parityBool`（`ACC0NoParity.parityBool`）上，得到

      允许门集含**二元** MOD₂（`mod 2 [a,b]`）时，深度 d、门扇入 ≤ 2 的
      良形电路在 {0,1}^n 上算出 PARITY  ⇒  n ≤ 2 ^ d

  注意：`C.ModBinary` 已经把门集限制成「AND / OR（二元）/ NOT / `mod 1 _`
  （恒真）/ `mod 2 [a,b]`（二元偶校验）」，所以**门扇入 ≤ 2 是语法自带的**，
  不需要另加 `C.fanin ≤ 2` 前提（见 §4 的边界说明）。

  ## 逻辑口径（与任务书的修正）

  任务书猜的是「电路用到的 XOR 门数 ≤ r ⇒ n ≤ 2^d + r」。这里不需要那个修正：
  扇入 ≤ 2 的电路**无论有没有 XOR 门**，从输出到叶子的路径最多读 2^d 个输入；
  PARITY 对每一位都敏感，故 n 个输入都得被读到，直接得 n ≤ 2^d。
  次数法在这套语法里给出的是同一条界（每个门最多把次数翻倍），所以二元 MOD₂
  不削弱 2^d 界——**`r` 这个参数是多余的**。本文件证的就是更强的 `n ≤ 2^d`。

  ## 这个文件**没有**说什么（务必按这个口径引用）

  1. **不是「PARITY ∉ ACC⁰[2]」**。`C.ModBinary` 只收**二元** `mod 2`；
     无界扇入的 `mod 2`（一个门就算 PARITY）被排除，而那种门确实能算 PARITY
     （深度 1），本定理对它一无所言。真 ACC⁰[2] 下界（Razborov–Smolensky）
     是文献结果，本库未收录。
  2. 结论 `n ≤ 2 ^ d` 的本质是「**读不到全部输入**」（同 S1）：
     扇入 ≤ 2、深度 d 最多读 2^d 个输入。
  3. `(2 : F) ≠ 0` 仍是硬前提（下界侧经 `1 - parity` 桥用到它，`F = ℚ` 版在 §2）。

  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/

import PvsNP.ACC0NoParity
import PvsNP.ACC0ModBinaryCircuit

set_option autoImplicit false

namespace PvsNP
namespace ACC0NoParityBinMod

open ACC0Syntax
open ACC0Algebraize
open PvsNP.ACC0NoParity

variable {F : Type*} [Field F]

/-! ## §1 主定理（奇校验版，直接接到 S1 的 `parityBool`） -/

/-- **主定理（S2 装配）**：`(2 : F) ≠ 0`；`C` 良形；`C` 的每个门都在
`ModBinary` 片段内（AND/OR 二元、NOT、`mod 1`、**二元** `mod 2`）；且 `C` 在
`{0,1}^n` 上逐点算出 PARITY。则 **`n ≤ 2 ^ C.depth`**。

证明：`degree_le_of_depth_binMod` 给输出多项式次数上界 `2^C.depth`；
`eval_polyEvalB_on_cube` 把 `hcomp` 转成「`polyEvalB F n C` 在立方体上表示
`parityFn n`」；`modTwo_degree_lower_bound` 给下界 `n`。两条界夹同一个
`polyEvalB F n C`。 -/
theorem acc0_no_parity_binMod_of_depth (h2 : (2 : F) ≠ 0) (n : Nat) (C : Circuit)
    (hWF : C.WellFormed) (hmod : C.ModBinary)
    (hcomp : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = parityBool n x) :
    n ≤ 2 ^ C.depth := by
  have hlower : n ≤ (polyEvalB F n C).totalDegree := by
    refine ModTwoDegree.modTwo_degree_lower_bound (F := F) h2 n (polyEvalB F n C) ?_
    intro x
    rw [eval_polyEvalB_on_cube (F := F) n C hmod x, hcomp x]
    exact bit_parityBool (F := F) n x
  exact Nat.le_trans hlower (degree_le_of_depth_binMod F n C hWF hmod)

/-! ## §2 推论：存在性否定与数值实例 -/

/-- **不存在性推论**：若 `1 ≤ n` 且 `2 ^ d < n`，则不存在深度 ≤ `d` 的
`ModBinary` 良形电路在 `{0,1}^n` 上算 PARITY。 -/
theorem no_acc0_parity_binMod (h2 : (2 : F) ≠ 0) (n d : Nat) (_hn : 1 ≤ n)
    (hnd : 2 ^ d < n) :
    ¬ ∃ C : Circuit, C.WellFormed ∧ C.ModBinary ∧ C.depth ≤ d ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) = parityBool n x := by
  rintro ⟨C, hWF, hmod, hd, hcomp⟩
  have hmain : n ≤ 2 ^ C.depth :=
    acc0_no_parity_binMod_of_depth h2 n C hWF hmod hcomp
  have hpow : 2 ^ C.depth ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  omega

/-- `ℚ` 上的版本：`(2 : ℚ) ≠ 0` 自动满足。 -/
theorem rat_no_acc0_parity_binMod (n d : Nat) (hn : 1 ≤ n) (hnd : 2 ^ d < n) :
    ¬ ∃ C : Circuit, C.WellFormed ∧ C.ModBinary ∧ C.depth ≤ d ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) = parityBool n x :=
  no_acc0_parity_binMod (F := ℚ) (by norm_num) n d hn hnd

/-- **完全封闭的实例**：`n = 1025`、`d = 10`、`F = ℚ`，无任何假设——
深度 10 的 `ModBinary` 电路算不出 PARITY（`2^10 = 1024 < 1025`）。 -/
theorem no_acc0_parity_binMod_at_1025 :
    ¬ ∃ C : Circuit, C.WellFormed ∧ C.ModBinary ∧ C.depth ≤ 10 ∧
      ∀ x : Fin 1025 → Bool, C.eval (List.ofFn x) = parityBool 1025 x :=
  rat_no_acc0_parity_binMod 1025 10 (by norm_num) (by norm_num)

/-! ## §3 非平凡实例（护栏：假设可满足 ⇒ 主定理**不是**空真） -/

/-- 真电路：`[x₀, x₁, MOD₂(x₀,x₁), NOT]`——两个输入 + 一个二元偶校验 + 一个取反。
偶校验取反就是奇校验，所以这条电路在 `{0,1}²` 上算 PARITY。 -/
def parityCircuit2 : Circuit :=
  ⟨[⟨Gate.inp 0, 0⟩, ⟨Gate.inp 1, 1⟩, ⟨Gate.mod 2 [0, 1], 2⟩, ⟨Gate.not 2, 3⟩], 2, 4⟩

theorem parityCircuit2_wf : parityCircuit2.WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · intro nd hnd
    simp only [parityCircuit2, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl | rfl | rfl <;>
      simp [Gate.arity, parityCircuit2]
  · intro nd hnd
    simp only [parityCircuit2, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl | rfl | rfl <;>
      simp [parityCircuit2]
  · intro j nd hnd i hi
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hnd
    simp only [parityCircuit2, List.length_cons, List.length_nil] at hj
    interval_cases j
    · simp [parityCircuit2, Gate.refs] at hi
    · simp [parityCircuit2, Gate.refs] at hi
    · simp [parityCircuit2, Gate.refs] at hi
      rcases hi with rfl | rfl
      · exact ⟨by norm_num, ⟨⟨Gate.inp 0, 0⟩, rfl, by simp [parityCircuit2]⟩⟩
      · exact ⟨by norm_num, ⟨⟨Gate.inp 1, 1⟩, rfl, by simp [parityCircuit2]⟩⟩
    · simp [parityCircuit2, Gate.refs] at hi
      subst hi
      exact ⟨by norm_num, ⟨⟨Gate.mod 2 [0, 1], 2⟩, rfl, by simp [parityCircuit2]⟩⟩

theorem parityCircuit2_mb : parityCircuit2.ModBinary := by
  intro nd hnd
  simp only [parityCircuit2, List.mem_cons, List.not_mem_nil, or_false] at hnd
  rcases hnd with rfl | rfl | rfl | rfl <;>
    simp [Gate.ModBinary]

/-- **非空真之证**：这条电路确实在 `{0,1}²` 上算出 PARITY。 -/
theorem parityCircuit2_computes :
    ∀ x : Fin 2 → Bool, parityCircuit2.eval (List.ofFn x) = parityBool 2 x := by
  decide

/-- 主定理在这条电路上的实例：`n = 2 ≤ 2^4 = 16`。 -/
theorem parityCircuit2_bound : 2 ≤ 2 ^ parityCircuit2.depth :=
  acc0_no_parity_binMod_of_depth (F := ℚ) (by norm_num) 2 parityCircuit2
    parityCircuit2_wf parityCircuit2_mb parityCircuit2_computes

/-! ## §4 边界（把「这一卡没有说什么」写成机器可查的形式） -/

/-- **范围之 1**：`ModBinary` 里的 `mod 2` 门**只能**有两个参数（二元）。
    所以主定理说的是「**二元** MOD₂ 门」，不是无界扇入的 MOD₂。 -/
theorem modBinary_mod_two_arity {C : Circuit} (h : C.ModBinary)
    {nd : Node} (hnd : nd ∈ C.nodes) {args : List Nat}
    (hg : nd.gate = Gate.mod 2 args) : args.length = 2 := by
  have h1 : nd.gate.ModBinary := h nd hnd
  rw [hg] at h1
  exact (Gate.modBinary_mod_two args).mp h1

/-- **范围之 2**：二元 `mod 2 [a,b]` 门的多项式次数不超过参考次数的两倍
    （`GateDegreeB` 的直接推论）——这正是 `2^depth` 界在门级不失效的原因。 -/
theorem mod_two_pair_degree (n D : Nat) (P : List (MvPolynomial (Fin n) F)) (a b : Nat)
    (hD : 1 ≤ D) (ha : (P.getD a 0).totalDegree ≤ D)
    (hb : (P.getD b 0).totalDegree ≤ D) :
    (polyOfGateB n P (Gate.mod 2 [a, b])).totalDegree ≤ 2 * D := by
  have href : ∀ i ∈ (Gate.mod 2 [a, b]).refs, (P.getD i 0).totalDegree ≤ D := by
    intro i hi
    simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ha
    · exact hb
  exact GateDegreeB n D P (Gate.mod 2 [a, b]) hD rfl href

/-! ## §5 公理足迹自检 -/

#print axioms acc0_no_parity_binMod_of_depth
#print axioms no_acc0_parity_binMod
#print axioms no_acc0_parity_binMod_at_1025
#print axioms parityCircuit2_computes
#print axioms parityCircuit2_bound

end ACC0NoParityBinMod
end PvsNP
