import PvsNP.ChainJoin
namespace PvsNP
namespace ProbeCnt
open PvsNP Lookup Lookup.CfgCodec StepB
set_option autoImplicit false
set_option synthInstance.maxSize 2000
theorem g_o_ne_z : (o : ΓL) ≠ z := by decide
theorem g_w_ne_z : (w : ΓL) ≠ z := by decide
theorem g_x_ne_z : (x : ΓL) ≠ z := by decide
example (n : ℕ) : (List.replicate n o).count (z : ΓL) = 0 := by
  simp [List.count_replicate, g_o_ne_z]
example (W v : ℕ) : (encCellW W v).count (z : ΓL) = 1 := by
  simp [encCellW, List.count_append, List.count_replicate, g_o_ne_z, g_w_ne_z]
example (W v : ℕ) : (encHeadW W v).count (z : ΓL) = 0 := by
  simp [encHeadW, List.count_append, List.count_replicate, g_o_ne_z, g_w_ne_z, g_x_ne_z]
example (W v : ℕ) : ((encCellW W v).tail).count (z : ΓL) = 1 := by
  simp [encCellW, List.count_append, List.count_replicate, g_o_ne_z, g_w_ne_z]
example (W v : ℕ) (A : List (ℕ × Bool)) : (encCellsW W ((v,false)::A)).count (z : ΓL) = 1 + (encCellsW W A).count z := by
  simp [encCellsW, List.count_append, encCellW, List.count_replicate, g_o_ne_z, g_w_ne_z]
end ProbeCnt
end PvsNP
