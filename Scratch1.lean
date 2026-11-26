import PvsNP.T9Loop7

namespace PvsNP
namespace T9Scratch

open PvsNP Lookup Lookup.CfgCodec

set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev QSW : Type := (ℕ × (Bool × ℕ × ΓL)) ⊕ Fin 2

def segRot (n m : ℕ) : TM QSW ΓL where
  start := Sum.inl (m, (false, n - 1, y))
  accept := Sum.inr 0
  reject := Sum.inr 1
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    match q with
    | Sum.inl (i, (false, j, a)) =>
      if j = 0 then (Sum.inl (i, (true, n - 2, g)), a, Dir.left)
      else if a = y then (Sum.inl (i, (false, j - 1, g)), g, Dir.right)
      else (Sum.inl (i, (false, j - 1, a)), g, Dir.right)
    | Sum.inl (i, (true, j, a)) =>
      if j = 0 then
        (if i = 1 then (Sum.inr 0, a, Dir.stay)
         else (Sum.inl (i - 1, (false, n - 1, y)), a, Dir.stay))
      else (Sum.inl (i, (true, j - 1, g)), a, Dir.left)
    | Sum.inr k => (Sum.inr k, g, Dir.stay)

-- A: 全 simp
theorem tA {n m i j : ℕ} {a : ΓL} (ha : a ≠ y) (L : List ΓL) (b c : ΓL) (R : List ΓL) :
    (segRot n m).step ⟨Sum.inl (i, (false, j + 1, a)), L, b, c :: R⟩
      = ⟨Sum.inl (i, (false, j, a)), b :: L, c, R⟩ := by
  have h1 : ¬ ((Sum.inl (i, (false, j + 1, a)) : QSW) = Sum.inr (0 : Fin 2)) := by simp
  have h2 : ¬ ((Sum.inl (i, (false, j + 1, a)) : QSW) = Sum.inr (1 : Fin 2)) := by simp
  have h3 : ¬ (j + 1 = 0) := by omega
  simp [TM.step, TM.halted, TM.move, segRot, h1, h2, h3, ha]

end T9Scratch
end PvsNP
