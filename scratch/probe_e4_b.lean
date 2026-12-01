import PvsNP.StepBridge

namespace PvsNP
namespace BridgeFull

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.StepBridge
open PvsNP.StepB (oneStep oneStepIn oneStepOut oneStepSteps)
open PvsNP.Search5Run (seq_round)

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000

/-! ## 1. 列表手术 -/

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

theorem getD_app_cons0 (A : List ΓL) (b : ΓL) (r : List ΓL) :
    (A ++ b :: r).getD A.length z = b := by
  induction A with
  | nil => simp
  | cons x A ih =>
    simp only [List.length_cons, List.cons_append]
    rw [show A.length + 1 = A.length + 1 from rfl, List.getD_cons_succ, ih]

theorem getD_app_self (X Y : List ΓL) (n : ℕ) : (X ++ Y).getD (X.length + n) z = Y.getD n z := by
  induction X generalizing n with
  | nil => simp
  | cons x X ih =>
    simp only [List.length_cons, List.cons_append]
    rw [show X.length + 1 + n = (X.length + n) + 1 from by omega, List.getD_cons_succ, ih]

theorem take_app_app (A B r : List ΓL) :
    (A ++ B ++ r).take (A.length + B.length) = A ++ B := by
  rw [List.take_append_of_le_length (by rw [List.length_append]),
    List.take_of_length_le (by rw [List.length_append])]

theorem drop_app_app (A B r : List ΓL) :
    (A ++ B ++ r).drop (A.length + B.length) = r := by
  rw [List.drop_append_of_le_length (by rw [List.length_append]),
    List.drop_eq_nil_of_le (by rw [List.length_append]), List.nil_append]

theorem getD_app_app (A B r : List ΓL) (n : ℕ) :
    (A ++ B ++ r).getD (A.length + n) z = (B ++ r).getD n z := by
  induction A generalizing n with
  | nil => simp
  | cons x A ih =>
    simp only [List.length_cons, List.cons_append]
    rw [show A.length + 1 + n = (A.length + n) + 1 from by omega, List.getD_cons_succ, ih]

theorem drop_app_append_self (X Y : List ΓL) : (X ++ Y).drop X.length = Y := by
  rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]

theorem getD_rev_cons (a : ΓL) (X' Y : List ΓL) :
    ((a :: X').reverse ++ Y).getD X'.length z = a := by
  have h : (a :: X').reverse ++ Y = X'.reverse ++ a :: Y := by
    simp [List.reverse_cons]
  rw [h, ← List.length_reverse (as := X'), getD_app_cons0]

theorem take_getD_drop (l : List ΓL) (n : ℕ) (hn : n < l.length) :
    l.take n ++ l.getD n z :: l.drop (n + 1) = l := by
  induction l generalizing n with
  | nil => simp at hn
  | cons x l ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.getD_cons_succ, List.cons_append]
      rw [ih n (by simpa using hn)]

theorem encCellW_ne_nil (W v : ℕ) : encCellW W v ≠ [] := by
  simp [encCellW, List.replicate]

theorem encCellW_tail_cons (W v : ℕ) : encCellW W v = o :: (encCellW W v).tail := by
  have h : encCellW W v = o :: (List.replicate v o ++ (z :: List.replicate (W - (v + 2)) w)) := by
    simp only [encCellW, List.replicate_succ, List.cons_append]
  rw [h]
  congr 1

end BridgeFull
end PvsNP
