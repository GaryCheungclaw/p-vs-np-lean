import PvsNP.PolyLayout
open PvsNP.Lookup

example (l : List ΓL) (i : ℕ) (h1 h2 : i < l.length) : l[i]'h1 = l[i]'h2 := by rfl
example (l : List ΓL) (i : ℕ) (h1 h2 : i < l.length) : l[i]'h1 = l[i]'h2 := by simp
example (l : List ΓL) (i : ℕ) (h : i + 1 ≤ l.length) : l.take (i+1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one]; simp
example (l : List ΓL) (i : ℕ) (h : i + 1 ≤ l.length) : (l.take (i+1)).reverse = l[i] :: (l.take i).reverse := by
  rw [List.take_add_one]; simp
example (l : List ΓL) (i : ℕ) : (l.drop (i+1)).tail = (l.drop i).tail.tail := by rw [List.tail_drop]
example (l : List ΓL) (i : ℕ) : l.drop (i+1) = (l.drop i).tail := by rw [List.tail_drop]
example (a : ΓL) (R : List ΓL) : ((a :: R).drop 0).head? = some a := by simp
example (l : List ΓL) : l.drop l.length = [] := List.drop_length l
example (w : List ΓL) (h : 1 ≤ w.length) : ((w.reverse).take (w.length - 1)).reverse = w.drop 1 := by
  rw [List.take_reverse, Nat.sub_sub_self h, List.drop_zero]
example (w : List ΓL) (h : 1 ≤ w.length) : w.reverse[w.length - 1]'? = none := by simp
