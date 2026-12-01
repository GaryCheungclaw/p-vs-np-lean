import PvsNP.MulU
namespace PvsNP
namespace MulU
open PvsNP.HeadTM3
example (L : List ΓH) (q : ℕ) :
    mulU.run 1 (cfH 51 L [hs]) = mulU.step (cfH 51 L [hs]) := by rw [run_one]
example (L : List ΓH) (j : ℕ) (X : List ΓH) :
    mulU.run (j + 1) (mulU.run 1 (cfH 51 L (hs :: X))) = mulU.run (j+1) (mulU.step (cfH 51 L (hs :: X))) := by rw [run_one]
end MulU
end PvsNP
