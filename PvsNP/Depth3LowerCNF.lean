/-
  PvsNP/Depth3LowerCNF.lean — §D1 收口（一）：PARITY 的 CNF3 一般-n 无条件下界 + 深度 3 紧性。

  * `cnf3_lower_uncond`：CNF3 形（∧∘∨∘∧，clause 宽 ≤2）算 PARITY_n ⇒ clause 数 ≥ `2^(n-1-⌊n/2⌋)`。
    做法：De Morgan（`demorgan3_dnf`）得到算 ¬PARITY 的 DNF3，再翻一位（`psum_flip`）回 PARITY，
    套用 `MajorityParity.depth3_lower_sharp`；补函数到 PARITY 的桥是 `parity_eq_odd`（一般 n）。
  * `tight_depth3`：下界与构造 `parity3Gen` 的项数 `2^(⌈n/2⌉-1)` 逐 n 相等。
  * 诚实：宽度 ≤2 是前提；宽度 >2 不覆盖。
-/
import PvsNP.MajorityParity
import PvsNP.Depth3Normalize
import PvsNP.Cnf3Parity
import PvsNP.Parity3Construct
import Mathlib.Tactic

namespace PvsNP.Depth3Capstone
open PvsNP.ShortClause PvsNP.Cnf3Parity PvsNP.Parity3Construct PvsNP.Depth3Normalize
open PvsNP.Target (Circuit evalC evalAll evalAny depthC depthL sizeC sizeL isLitC allLit allLit_of_depthL_zero depthC_le_depthL isLitC_spec)
variable {n : ℕ}

lemma psum_eq_natCast (x : Fin n → Bool) :
    PvsNP.ParityDnf.psum x = ((PvsNP.TermCapacity.wsum x : ℕ) : ZMod 2) := by
  unfold PvsNP.ParityDnf.psum PvsNP.TermCapacity.wsum
  rw [Finset.card_filter]
  push_cast
  rfl
lemma parity_eq_odd (x : Fin n → Bool) :
    PvsNP.ParityDnf.parity x = PvsNP.TermCapacity.odd x := by
  unfold PvsNP.ParityDnf.parity PvsNP.TermCapacity.odd
  rw [psum_eq_natCast]
  rcases Nat.mod_two_eq_zero_or_one (PvsNP.TermCapacity.wsum x) with h | h
  · have hz : (((PvsNP.TermCapacity.wsum x : ℕ)) : ZMod 2) = 0 := by
      rw [ZMod.natCast_eq_zero_iff (PvsNP.TermCapacity.wsum x) 2]
      omega
    rw [hz, h]; decide
  · have hz : (((PvsNP.TermCapacity.wsum x : ℕ)) : ZMod 2) = 1 :=
      (PvsNP.MajorityParity.natCast_eq_one_zmod2 _).mpr h
    rw [hz, h]; decide
theorem cnf3_lower_uncond (hn : 2 ≤ n) (C : CNF3 n) (hwidth : widthN C)
    (h : ∀ x : Fin n → Bool, cnf3Eval x C = PvsNP.ParityDnf.parity x) :
    2 ^ (n - 1 - n / 2) ≤ C.length := by
  let i : Fin n := ⟨0, by omega⟩
  have hD : ∀ x : Fin n → Bool,
      dnf3Eval x (flipVarAll i (negAll C)) = PvsNP.ParityDnf.parity x := by
    intro x
    calc dnf3Eval x (flipVarAll i (negAll C))
        = dnf3Eval (PvsNP.ParityDnf.flip i x) (negAll C) := dnf3Eval_flip x i (negAll C)
      _ = !(cnf3Eval (PvsNP.ParityDnf.flip i x) C) := demorgan3_dnf C (PvsNP.ParityDnf.flip i x)
      _ = !(PvsNP.ParityDnf.parity (PvsNP.ParityDnf.flip i x)) := by rw [h]
      _ = !(!(PvsNP.ParityDnf.parity x)) := by rw [parity_flip]
      _ = PvsNP.ParityDnf.parity x := by cases PvsNP.ParityDnf.parity x <;> rfl
  have hwD : widthN (flipVarAll i (negAll C)) :=
    (width_flipVarAll i (negAll C)).mpr ((width_negAll C).mpr hwidth)
  have hlen : (flipVarAll i (negAll C)).length = C.length := by simp [flipVarAll, negAll]
  have hval : ∀ T ∈ flipVarAll i (negAll C), ∀ x : Fin n → Bool,
      term3Eval x T = true → PvsNP.TermCapacity.odd x = true := by
    intro T hT x hx
    have h1 : dnf3Eval x (flipVarAll i (negAll C)) = true :=
      List.any_eq_true.mpr ⟨T, hT, hx⟩
    rw [hD x, parity_eq_odd] at h1
    exact h1
  have hcov : ∀ x : Fin n → Bool, PvsNP.TermCapacity.odd x = true →
      ∃ T ∈ flipVarAll i (negAll C), term3Eval x T = true := by
    intro x hx
    have h1 : dnf3Eval x (flipVarAll i (negAll C)) = true := by
      rw [hD x, parity_eq_odd]; exact hx
    exact List.any_eq_true.mp h1
  have hb := PvsNP.MajorityParity.depth3_lower_sharp hn hwD hval hcov
  rwa [hlen] at hb
lemma blk_eq : ∀ m, blk m = (m + 1) / 2
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by rw [PvsNP.Parity3Construct.blk, blk_eq m]; omega
theorem tight_depth3 (hn : 2 ≤ n) :
    (PvsNP.Parity3Construct.parity3Gen n).length = 2 ^ (n - 1 - n / 2) := by
  rw [PvsNP.Parity3Construct.parity3Gen_terms, blk_eq]
  have hk : 2 ^ ((n + 1) / 2) / 2 = 2 ^ ((n + 1) / 2 - 1) := by
    rw [show 2 ^ ((n + 1) / 2) = 2 ^ ((n + 1) / 2 - 1) * 2 from ?_]
    · exact Nat.mul_div_cancel _ (by norm_num)
    · rw [← pow_succ]; congr 1; omega
  rw [hk]
  have hsub : (n + 1) / 2 - 1 = n - 1 - n / 2 := by omega
  rw [hsub]

#eval (List.range 6).map (fun k => (k + 2, 2 ^ (k + 2 - 1 - (k + 2) / 2),
  2 ^ ((k + 2 + 1) / 2 - 1), (PvsNP.Parity3Construct.parity3Gen (k + 2)).length))

end PvsNP.Depth3Capstone
