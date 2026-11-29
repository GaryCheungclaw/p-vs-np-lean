import PvsNP.RoundMove

open PvsNP
open PvsNP.HeadTM3
open PvsNP.RoundMove

namespace ProbeT

theorem t1 (c : ℕ) : 9 ≠ (roundMove c).accept := by decide
theorem t2 (c : ℕ) : ¬ (roundMove c).halted (cfH 9 ([] : List ΓH) []) := by decide
theorem t3 (c : ℕ) : 10 + c ≠ (roundMove c).accept := by show 10 + c ≠ 1; omega
theorem t4 (i : ℕ) (hi : 10 ≤ i) : i ≠ (roundMove c).accept := by show i ≠ 1; omega
theorem t5 (c : ℕ) : ¬ (roundMove c).halted (cfH (11+c) ([]:List ΓH) ([] : List ΓH)) := by
  simp only [TM.halted, cfH]; omega

end ProbeT
