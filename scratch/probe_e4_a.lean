import PvsNP.StepBridge

namespace PvsNP
namespace BridgeFull

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.StepBridge

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem take_cons_at (A : List ΓL) (b : ΓL) (r : List ΓL) :
    (A ++ b :: r).take (A.length + 1) = A ++ [b] := by
  induction A with
  | nil => simp
  | cons x A ih =>
    simp only [List.length_cons, List.cons_append]
    rw [show A.length + 1 + 1 = (A.length + 1) + 1 from rfl, List.take_succ_cons, ih]

theorem drop_cons_at (A : List ΓL) (b : ΓL) (r : List ΓL) :
    (A ++ b :: r).drop (A.length + 1) = r := by
  induction A with
  | nil => simp
  | cons x A ih =>
    simp only [List.length_cons, List.cons_append]
    rw [show A.length + 1 + 1 = (A.length + 1) + 1 from rfl, List.drop_succ_cons, ih]

theorem getD_cons_at (A : List ΓL) (b : ΓL) (r : List ΓL) (n : ℕ) :
    (A ++ b :: r).getD (A.length + n) z = (b :: r).getD n z := by
  induction A generalizing n with
  | nil => simp
  | cons x A ih =>
    simp only [List.length_cons, List.cons_append]
    rw [show A.length + 1 + n = (A.length + n) + 1 from by omega, List.getD_cons_succ, ih]

theorem take_app_app (A B r : List ΓL) :
    (A ++ B ++ r).take (A.length + B.length) = A ++ B := by
  rw [List.take_append_of_le_length (by rw [List.length_append]),
    List.take_of_length_le (by rw [List.length_append])]

theorem take_app_app1 (A B r : List ΓL) (n : ℕ) (hn : n ≤ B.length) :
    (A ++ B ++ r).take (A.length + n) = A ++ B.take n := by
  rw [List.take_append_of_le_length (by rw [List.length_append]; omega),
    List.take_append, List.take_of_length_le (Nat.le_refl _), Nat.add_sub_cancel_left]

theorem drop_app_app (A B r : List ΓL) (n : ℕ) (hn : n ≤ B.length) :
    (A ++ B ++ r).drop (A.length + n) = B.drop n ++ r := by
  rw [List.drop_append_of_le_length (by rw [List.length_append]; omega),
    List.length_append, Nat.add_sub_cancel_left, List.drop_append_of_le_length hn]

theorem getD_app_app (A B r : List ΓL) (n : ℕ) :
    (A ++ B ++ r).getD (A.length + n) z = (B ++ r).getD n z := by
  induction A generalizing n with
  | nil => simp
  | cons x A ih =>
    simp only [List.length_cons, List.cons_append]
    rw [show A.length + 1 + n = (A.length + n) + 1 from by omega, List.getD_cons_succ, ih]

theorem getD_rev_cons (a : ΓL) (X' Y : List ΓL) :
    ((a :: X').reverse ++ Y).getD X'.length z = a := by
  rw [List.reverse_cons, List.append_assoc, getD_cons_at, List.getD_cons_zero]

theorem drop_app_append_self (X Y : List ΓL) : (X ++ Y).drop X.length = Y := by
  rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append,
    Nat.sub_self, List.drop_zero]

theorem getD_app_self (X Y : List ΓL) (n : ℕ) : (X ++ Y).getD (X.length + n) z = Y.getD n z := by
  induction X generalizing n with
  | nil => simp
  | cons x X ih =>
    simp only [List.length_cons, List.cons_append]
    rw [show X.length + 1 + n = (X.length + n) + 1 from by omega, List.getD_cons_succ, ih]

end BridgeFull
end PvsNP
