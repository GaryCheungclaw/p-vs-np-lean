import PvsNP.PolyLayout
open PvsNP.Lookup
#check @List.getElem?_eq_getElem
#check @List.reverse_reverse
#check @List.drop_left
#check @List.getElem_reverse
#check @List.drop_eq_getElem_cons
#check @List.drop_one
#check @List.take_zero
#check @List.drop_zero
#check @List.getElem_cons_zero
#check @List.append_assoc
#check @List.take_append
#check @Option.toList_some
#check @List.getElem?_cons_zero
example (l : List ΓL) (i : ℕ) (h : i < l.length) : (l.take (i+1)).reverse = l[i] :: (l.take i).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
  simp
example (w : List ΓL) (hw : 2 ≤ w.length) : w.drop 1 = w[1] :: w.drop 2 := by
  rw [List.drop_eq_getElem_cons (by omega)]
example (w : List ΓL) (hw : 1 ≤ w.length) : w.reverse[w.length - 1] = w[0] := by
  rw [List.getElem_reverse]
  congr 1
  omega
