/-
  PvsNP/ACC0UnboundedGuard.lean — ACC⁰-S3 护栏（2026-12-06）

  **机检负结果，不是下界。** S1（`ACC0NoParity.acc0_no_parity_of_depth`）在
  `ModTrivial` 片段上机检了 `n ≤ 2 ^ C.depth`。本文件划出它的边界：一个无界
  扇入的 `Gate.mod 2` 门读全部 n 个输入就是偶校验（= PARITY 的补，差一个
  NOT）；n = 5、深度 2 的良形电路就算出它，而 `2^2 = 4 < 5`。所以 `n ≤ 2^d`
  不能推广到无界扇入 / ACC⁰[2]——把它当下界引用正是本护栏要拦的错误。

  次数法断点：`polyOfGate` 对 `Gate.mod 2` 只给占位 `0`（§5），门多项式次数
  是 0 而门算 n 变量偶校验，代数桥在门级就断了。零 `sorry` / 零新 `axiom`。
-/
import PvsNP.ACC0NoParity
import PvsNP.ACC0ModBinaryCircuit

set_option autoImplicit false

namespace PvsNP
namespace ACC0UnboundedGuard

open ACC0Syntax
open ACC0Algebraize
open ACC0NoParity

/-! ## §1 目标函数 -/

/-- 偶校验（`Gate.mod 2` 的语义）。 -/
def evenParityBool (n : Nat) (x : Fin n → Bool) : Bool :=
  decide (Even ((Finset.univ.filter (fun i => x i)).card))

/-- 偶校验 = PARITY 的补：差一个 NOT。 -/
theorem evenParityBool_eq_not (n : Nat) (x : Fin n → Bool) :
    evenParityBool n x = !parityBool n x := by
  unfold evenParityBool parityBool
  by_cases h : Even ((Finset.univ.filter (fun i => x i)).card)
  · have ho : ¬ Odd ((Finset.univ.filter (fun i => x i)).card) :=
      fun ho => (Nat.not_even_iff_odd.mpr ho) h
    simp [h, ho]
  · have ho : Odd ((Finset.univ.filter (fun i => x i)).card) := Nat.not_even_iff_odd.mp h
    simp [h, ho]

/-! ## §2 一个门读 n 个输入：无界扇入 MOD₂ = 偶校验 -/

/-- 一个 `Gate.mod 2` 门读全部 n 个输入（无界扇入）的输出。 -/
def gateEven (n : Nat) (x : Fin n → Bool) : Bool :=
  Gate.eval (List.ofFn x) ((List.finRange n).map x) (Gate.mod 2 ((List.finRange n).map Fin.val))

theorem getD_map_finRange {n : Nat} {α : Type*} (f : Fin n → α) (d : α) (j : Nat) :
    ((List.finRange n).map f).getD j d = if h : j < n then f ⟨j, h⟩ else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : j < n
  · rw [dite_eq_left h, List.getElem?_eq_getElem (by simpa [List.length_finRange] using h)]
    simp [List.getElem_finRange]
  · rw [dite_eq_right h,
      List.getElem?_eq_none_iff.mpr (by simpa [List.length_finRange] using Nat.le_of_not_lt h)]
    rfl

/-- **门级反例（任意 n）**：一个门直接读 n 个输入算偶校验。 -/
theorem gateEven_eq_even (n : Nat) (x : Fin n → Bool) :
    gateEven n x = evenParityBool n x := by
  unfold gateEven evenParityBool
  simp only [Gate.eval]
  have hmap : ((List.finRange n).map Fin.val).map
        (fun j => if ((List.finRange n).map x).getD j false then 1 else 0)
      = (List.finRange n).map (fun i => if x i then 1 else 0) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    rw [getD_map_finRange]
    simp
  simp only [hmap]
  have hsum : ((List.finRange n).map (fun i => if x i then 1 else 0)).foldr (· + ·) 0
      = (Finset.univ.filter (fun i => x i)).card := by
    rw [← List.sum_eq_foldr,
      ← List.ofFn_eq_map (f := fun i : Fin n => if x i then 1 else 0)]
    rw [List.sum_ofFn, ← Finset.card_filter]
  simp only [hsum, Nat.even_iff]

theorem gateEven_eq_not_parity (n : Nat) (x : Fin n → Bool) :
    gateEven n x = !parityBool n x := by
  rw [gateEven_eq_even, evenParityBool_eq_not]

/-! ## §3 电路级最小反例（n = 5：`2^2 = 4 < 5`） -/

/-- 5 个输入门 + 一个读全部 5 个输入的 `Gate.mod 2` 门，深度 2。 -/
def C5 : Circuit :=
  { nodes := [(⟨Gate.inp 0, 0⟩ : Node), (⟨Gate.inp 1, 0⟩ : Node), (⟨Gate.inp 2, 0⟩ : Node),
              (⟨Gate.inp 3, 0⟩ : Node), (⟨Gate.inp 4, 0⟩ : Node),
              (⟨Gate.mod 2 [0, 1, 2, 3, 4], 1⟩ : Node)],
    fanin := 5, depth := 2 }

theorem C5_wellFormed : C5.WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · intro nd hnd
    simp [C5] at hnd ⊢
    rcases hnd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Gate.arity]
  · intro nd hnd
    simp [C5] at hnd ⊢
    rcases hnd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro j nd hj
    have hjlt : j < 6 := by
      have h := (List.getElem?_eq_some_iff.mp hj).1
      simpa [C5] using h
    interval_cases j <;> (simp [C5] at hj; subst nd; simp [C5, Gate.refs])

/-- **电路级交付**：`C5` 算偶校验（逐点，5 个变量共 32 个输入）。 -/
theorem C5_eval : ∀ x : Fin 5 → Bool, C5.eval (List.ofFn x) = evenParityBool 5 x := by
  decide

/-- `C5` 不是 `ModTrivial`：用了 S1 排除的真 MOD 门。 -/
theorem C5_not_modTrivial : ¬ C5.ModTrivial := by
  intro h
  have hmem : (⟨Gate.mod 2 [0, 1, 2, 3, 4], 1⟩ : Node) ∈ C5.nodes := by simp [C5]
  have hg := h _ hmem
  norm_num [Gate.ModTrivial] at hg

/-! ## §4 护栏主定理与并列对照 -/

/-- **护栏**：`n ≤ 2 ^ C.depth` 作为「良形电路算偶校验」的一般结论是假的
（`C5`：深度 2、`2^2 = 4 < 5`）。所以 S1 的结论不能去掉 `ModTrivial`。 -/
theorem counting_conclusion_fails :
    ¬ (∀ C : Circuit, C.WellFormed →
        (∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = evenParityBool 5 x) → 5 ≤ 2 ^ C.depth) := by
  intro h
  have hb := h C5 C5_wellFormed C5_eval
  norm_num [C5] at hb

/-- **并列对照**：S1 原定理——加回 `ModTrivial` 后 `n ≤ 2 ^ C.depth` 仍成立。 -/
theorem s1_with_modTrivial {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (n : Nat) (C : Circuit)
    (hWF : C.WellFormed) (hmod : C.ModTrivial)
    (hcomp : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = parityBool n x) :
    n ≤ 2 ^ C.depth :=
  ACC0NoParity.acc0_no_parity_of_depth h2 n C hWF hmod hcomp

/-- 次数法断点：MOD₂ 的门多项式恒为占位 `0`（`k ≠ 1` 分支），而门算 n 变量偶校验。 -/
theorem polyOfGate_mod_two_zero {F : Type*} [Field F] (n : Nat)
    (P : List (MvPolynomial (Fin n) F)) (args : List Nat) :
    polyOfGate F n P (Gate.mod 2 args) = 0 := by
  simp [polyOfGate]

#print axioms gateEven_eq_not_parity
#print axioms C5_wellFormed
#print axioms C5_eval
#print axioms counting_conclusion_fails
#print axioms polyOfGate_mod_two_zero

end ACC0UnboundedGuard
end PvsNP
