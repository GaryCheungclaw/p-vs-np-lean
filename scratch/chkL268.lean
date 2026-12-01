import PvsNP.ExactPrinter
import PvsNP.CodeEmit

#check @List.getElem?_eq_getElem
#check @List.take_succ
#check @List.take_succ_cons
#check @List.getElem?_append_left
#check @List.getElem?_append_right
#check @List.take_length
#check @List.length_take
#check @Nat.zero_pow
#check @one_pow
#check @CodeBits.unary_length
#check @codeQuery_length
#check @List.length_append
#check @OTM.orun_succ
#check @List.drop_eq_getElem_cons

example (l : List Bool) (n : ℕ) (h : n < l.length) : l.take (n+1) = l.take n ++ [l[n]'h] := by
  induction l generalizing n with
  | nil => simp at h
  | cons a as ih =>
    cases n with
    | zero => rfl
    | succ n => simp [List.take, ih n (by simpa using h)]
