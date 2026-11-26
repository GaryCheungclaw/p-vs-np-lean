import PvsNP.PolyLayout
namespace PvsNP

def foo (w : List Lookup.ΓL) {i : ℕ} (h1 : w.length ≤ i) (h2 : i < 2 * w.length) :
    Fin (2 * w.length + 3) := ⟨i + 1, by omega⟩

end PvsNP
