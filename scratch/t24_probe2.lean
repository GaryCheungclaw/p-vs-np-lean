import PvsNP.FourNoHalt

set_option synthInstance.maxSize 4000

namespace PvsNP
namespace DevThreeT

open TM
open PvsNP.CandZone (WS nx)

variable {Q : Type} [DecidableEq Q]

example (t : ℕ) (q : Q) (j : ℕ) (a : Bool) (P₀ : List (Option Bool))
    (hP₀ : P₀ = [] ∨ P₀ = [none]) (r : List (Option Bool)) :
    (PvsNP.ZoneCtl2.zoneTM2 t q).run (0 + 1)
        ⟨Sum.inr (.b (j + 1)), List.replicate 0 (some true) ++ P₀, some a, r⟩
      = ⟨Sum.inr (.b (j + 1)), P₀, none, List.replicate (0 + 1) (some false) ++ r⟩ := by
  rw [show (0 + 1 : ℕ) = 1 from rfl, PvsNP.ZoneCtl2.run_one, List.replicate_zero,
    List.nil_append]
  rcases hP₀ with h | h
  · rw [h, PvsNP.ZoneCtl2.b_step_empty]
    simp
  · rw [h]
    trace_state
    rw [PvsNP.ZoneCtl2.b_step_none]

end DevThreeT
end PvsNP
