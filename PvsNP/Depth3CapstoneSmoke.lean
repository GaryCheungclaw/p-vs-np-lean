/-
  PvsNP/Depth3CapstoneSmoke.lean — §D1 的**非空性**检验（不是新定理，只是实例）。
  n=2 的 CNF 型 / DNF 型 XOR 电路（各 4 字面量、深度 2）都满足
  `depth3_all_gates_uncond` 的前提，定理真的给出 `1 ≤ sizeC`。
-/
import PvsNP.Depth3AllGates
open PvsNP.Depth3Capstone PvsNP.Target
def xorCNF : Circuit 2 := .and [.or [.lit 0 true, .lit 1 true], .or [.lit 0 false, .lit 1 false]]
def xorDNF : Circuit 2 := .or [.and [.lit 0 true, .lit 1 false], .and [.lit 0 false, .lit 1 true]]
#eval (sizeC xorCNF, sizeC xorDNF, depthC xorCNF, depthC xorDNF)
lemma hwCNF : widthOK (PvsNP.Depth3Normalize.normA xorCNF) := by
  simp [xorCNF, widthOK, PvsNP.Depth3Normalize.normA, PvsNP.Depth3Normalize.normLA,
    PvsNP.Depth3Normalize.normLO, isLitC]
lemma hwDNF : widthOK (PvsNP.Depth3Normalize.normA xorDNF) := by
  simp [xorDNF, widthOK, PvsNP.Depth3Normalize.normA, PvsNP.Depth3Normalize.normLA,
    PvsNP.Depth3Normalize.normLO, isLitC]
example : 2 ^ (2 - 1 - 2 / 2) ≤ sizeC xorCNF :=
  depth3_all_gates_uncond (by norm_num) xorCNF (by decide) hwCNF (by decide)
example : 2 ^ (2 - 1 - 2 / 2) ≤ sizeC xorDNF :=
  depth3_all_gates_uncond (by norm_num) xorDNF (by decide) hwDNF (by decide)
