import PvsNP.BranchMirror
open PvsNP

abbrev Q3 : Type := (Fin 4 ⊕ Fin 10) ⊕ Fin 3
abbrev Q3L : Type := (((Fin 4 ⊕ (Fin 5 ⊕ Fin 6)) ⊕ Fin 8) ⊕ Fin 10) ⊕ Fin 3
abbrev QD : Type := Fin 2 ⊕ (Q3 ⊕ Q3L)

instance : DecidableEq Q3 := inferInstance
instance : DecidableEq Q3L := inferInstance
instance : DecidableEq QD := inferInstance

example : DecidableEq QD := inferInstance
