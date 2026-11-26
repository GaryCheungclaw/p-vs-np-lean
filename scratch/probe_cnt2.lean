import PvsNP.ChainJoin
namespace PvsNP
namespace ProbeCnt2
open PvsNP Lookup Lookup.CfgCodec StepB
set_option autoImplicit false
set_option synthInstance.maxSize 2000
theorem g_o_ne_z : (o : ΓL) ≠ z := by decide
theorem g_w_ne_z : (w : ΓL) ≠ z := by decide
theorem g_x_ne_z : (x : ΓL) ≠ z := by decide
theorem g_s_ne_z : (s : ΓL) ≠ z := by decide
theorem g_s_ne_o : (s : ΓL) ≠ o := by decide
theorem g_s_ne_w : (s : ΓL) ≠ w := by decide
theorem g_s_ne_x : (s : ΓL) ≠ x := by decide
example (k : ℕ) (l : List ΓL) : (l.take k).count (z : ΓL) ≤ l.count z := by
  exact List.Sublist.count_le _ (List.take_sublist ..)
example (k : ℕ) : ((List.replicate k o).count (z:ΓL)) = 0 := by simp [List.count_replicate, g_o_ne_z]
example (k n : ℕ) : (((List.replicate k o ++ z :: List.replicate n w)).take (k+1)).count (z:ΓL) = 1 := by
  simp [List.take_append_of_le_length, List.count_append, List.count_replicate, g_o_ne_z, g_s_ne_z]
end ProbeCnt2
end PvsNP
