import PvsNP.FourNoHalt

set_option synthInstance.maxSize 4000

namespace PvsNP
namespace DevThree

open TM
open PvsNP.CandZone (WS nx)

variable {Q : Type} [DecidableEq Q]

-- 1. halted 化简是否够强
example (t : ℕ) (q : Q) (j : ℕ) (P : List (Option Bool)) (b : Bool) :
    ¬ (PvsNP.ZoneCtl2.zoneTM2 t q).halted
      ⟨Sum.inr (WS.m (j + 1)), P, some b, []⟩ := by
  simp [TM.halted, PvsNP.ZoneCtl2.zoneTM2]

example (t : ℕ) (q : Q) (P : List (Option Bool)) (b : Bool) :
    ¬ (PvsNP.ZoneCtl2.zoneTM2 t q).halted
      ⟨Sum.inr (WS.b 1), P, some b, []⟩ := by
  simp [TM.halted, PvsNP.ZoneCtl2.zoneTM2]

-- 2. noHalt_add
theorem noHalt_add_zone (t : ℕ) (q : Q) {a b : ℕ} {c : Cfg (Q ⊕ WS) (Option Bool)}
    (h1 : ∀ i < a, ¬ (PvsNP.ZoneCtl2.zoneTM2 t q).halted ((PvsNP.ZoneCtl2.zoneTM2 t q).run i c))
    (h2 : ∀ i < b, ¬ (PvsNP.ZoneCtl2.zoneTM2 t q).halted
      ((PvsNP.ZoneCtl2.zoneTM2 t q).run i ((PvsNP.ZoneCtl2.zoneTM2 t q).run a c))) :
    ∀ i < a + b, ¬ (PvsNP.ZoneCtl2.zoneTM2 t q).halted ((PvsNP.ZoneCtl2.zoneTM2 t q).run i c) := by
  intro i hi
  by_cases h : i < a
  · exact h1 i h
  · obtain ⟨k, rfl⟩ : ∃ k, i = a + k := ⟨i - a, by omega⟩
    rw [TM.run_add]
    exact h2 k (by omega)

-- 3. nextCfg 与 homeAt 的一致性（loop 入口）
example (q : Q) (B : TM (Fin 2) (Option Bool)) (bs : List Bool) :
    @PvsNP.DevFour.nextCfg (Q ⊕ WS) (Fin 2 ⊕ Fin 6) (Option Bool) (PvsNP.EnumLoop.loopTM B).start
      (PvsNP.EnumLoop.homeAt (Sum.inl q) bs)
      = PvsNP.EnumLoop.homeAt (PvsNP.EnumLoop.loopTM B).start bs := by
  cases bs <;> rfl

-- 4. threeTM.init 与 encL encL init 的一致性
example (q : Q) (t : ℕ) (B : TM (Fin 2) (Option Bool)) (x : List Bool) :
    (PvsNP.DevFourN.threeTM q t B).init x
      = PvsNP.DevStage.encL (PvsNP.DevStage.encL ((PvsNP.DevPrefix.prefixTM q).init x)) := by
  cases x <;> rfl

end DevThree
end PvsNP
