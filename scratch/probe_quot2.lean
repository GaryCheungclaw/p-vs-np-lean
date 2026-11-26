import PvsNP.EnumInner

set_option maxRecDepth 100000

namespace PvsNP
namespace QTest

/-! 只为测引理写法（第二版） -/

def stripNone : List (Option Bool) → List (Option Bool)
  | [] => []
  | a :: r => if stripNone r = [] then (if a = none then [] else [a]) else a :: stripNone r

theorem stripNone_nil : stripNone [] = [] := rfl

theorem stripNone_cons (a : Option Bool) (r : List (Option Bool)) :
    stripNone (a :: r) =
      (if stripNone r = [] then (if a = none then [] else [a]) else a :: stripNone r) := rfl

theorem stripNone_cons_nil_iff (a : Option Bool) (r : List (Option Bool)) :
    stripNone (a :: r) = [] ↔ a = none ∧ stripNone r = [] := by
  rw [stripNone_cons]
  by_cases ht : stripNone r = []
  · rw [if_pos ht]
    by_cases ha : a = none
    · simp [ha, ht]
    · simp [ha, ht]
  · rw [if_neg ht]
    simp [ht]

theorem stripNone_append_none (l : List (Option Bool)) :
    stripNone (l ++ [none]) = stripNone l := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.cons_append, stripNone_cons, stripNone_cons, ih]

theorem stripNone_append_replicate (r : List (Option Bool)) (k : ℕ) :
    stripNone (r ++ List.replicate k none) = stripNone r := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ]
    rw [show r ++ (none :: List.replicate k none)
        = (r ++ [none]) ++ List.replicate k none from
      (List.append_assoc r [none] (List.replicate k none)).symm]
    rw [ih (r ++ [none]), stripNone_append_none]

theorem stripNone_all_none : ∀ (l : List (Option Bool)), (∀ x ∈ l, x = none) → stripNone l = []
  | [], _ => rfl
  | a :: t, h => by
    have ha : a = none := h a (by simp)
    have ht : ∀ x ∈ t, x = none := fun x hx => h x (by simp [hx])
    exact (stripNone_cons_nil_iff a t).mpr ⟨ha, stripNone_all_none t ht⟩

theorem all_none_of_stripNone_nil : ∀ (r : List (Option Bool)), stripNone r = [] → ∀ x ∈ r, x = none
  | [], _, x, hx => by simp at hx
  | a :: t, h, x, hx => by
    obtain ⟨ha, ht⟩ := (stripNone_cons_nil_iff a t).mp h
    have htall := all_none_of_stripNone_nil t ht
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha
    · exact htall x hx'

theorem exists_pad : ∀ (r : List (Option Bool)), ∃ k, r = stripNone r ++ List.replicate k none
  | [] => ⟨0, by simp [stripNone]⟩
  | a :: t => by
    obtain ⟨k, hk⟩ := exists_pad t
    by_cases ht : stripNone t = []
    · have hrep : t = List.replicate k none := by rw [hk, ht]; simp [stripNone]
      rw [stripNone_cons, if_pos ht]
      by_cases ha : a = none
      · refine ⟨k + 1, ?_⟩
        rw [hrep, ha]
        simp [List.replicate_succ]
      · refine ⟨k, ?_⟩
        rw [hrep, if_neg ha]
        simp
    · rw [stripNone_cons, if_neg ht]
      refine ⟨k, ?_⟩
      rw [show (a :: stripNone t) ++ List.replicate k none
          = a :: (stripNone t ++ List.replicate k none) from rfl, ← hk]

theorem stripNone_tail_pad (s : List (Option Bool)) (k : ℕ) :
    (s ++ List.replicate k none).tail =
      (if s = [] then (List.replicate k none).tail else s.tail ++ List.replicate k none) := by
  cases s <;> rfl

theorem stripNone_tail_replicate (k : ℕ) :
    stripNone (List.replicate k none).tail = [] := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [List.replicate_succ]
    exact stripNone_all_none _ (by
      intro x hx
      obtain ⟨_, _, rfl⟩ := List.mem_replicate.mp hx
      rfl)

theorem stripNone_tail_pad_strip (s : List (Option Bool)) (k : ℕ) :
    stripNone (s ++ List.replicate k none).tail =
      (if s = [] then [] else stripNone s.tail) := by
  rw [stripNone_tail_pad]
  by_cases hs : s = []
  · rw [if_pos hs, if_pos hs]
    exact stripNone_tail_replicate k
  · rw [if_neg hs, if_neg hs, stripNone_append_replicate]

theorem stripNone_tail_congr {r r' : List (Option Bool)} (h : stripNone r' = stripNone r) :
    stripNone r'.tail = stripNone r.tail := by
  obtain ⟨k', hk'⟩ := exists_pad r'
  obtain ⟨k, hk⟩ := exists_pad r
  have hr' : r' = stripNone r ++ List.replicate k' none := by rw [hk', h]
  have hr : r = stripNone r ++ List.replicate k none := hk
  rw [hr']
  conv_rhs => rw [hr]
  rw [stripNone_tail_pad_strip, stripNone_tail_pad_strip]

theorem stripNone_cons_congr {r r' : List (Option Bool)} (a : Option Bool)
    (h : stripNone r' = stripNone r) : stripNone (a :: r') = stripNone (a :: r) := by
  rw [stripNone_cons, stripNone_cons, h]

theorem stripNone_head_eq {x y : Option Bool} {t t' : List (Option Bool)}
    (h : stripNone (y :: t') = stripNone (x :: t)) : x = y := by
  rw [stripNone_cons, stripNone_cons] at h
  by_cases ht : stripNone t = []
  · by_cases ht' : stripNone t' = []
    · rw [if_pos ht, if_pos ht'] at h
      cases x with
      | none => cases y with
        | none => rfl
        | some b => simp at h
      | some a => cases y with
        | none => simp at h
        | some b => simpa using h.symm
    · rw [if_pos ht, if_neg ht'] at h
      cases x <;> simp_all
  · by_cases ht' : stripNone t' = []
    · rw [if_neg ht, if_pos ht'] at h
      cases y <;> simp_all
    · rw [if_neg ht, if_neg ht'] at h
      exact (List.cons.inj h).1.symm

def rhead (b : Option Bool) : List (Option Bool) → Option Bool
  | [] => b
  | x :: _ => x

def rtail : List (Option Bool) → List (Option Bool)
  | [] => []
  | _ :: t => t

theorem stripNone_rhead_rtail {b : Option Bool} (hb : b = none) {r r' : List (Option Bool)}
    (h : stripNone r' = stripNone r) :
    rhead b r' = rhead b r ∧ stripNone (rtail r') = stripNone (rtail r) := by
  cases r with
  | nil =>
    cases r' with
    | nil => exact ⟨rfl, rfl⟩
    | cons y t =>
      have h' : stripNone (y :: t) = [] := h
      obtain ⟨hy, ht⟩ := (stripNone_cons_nil_iff y t).mp h'
      refine ⟨?_, ?_⟩
      · show y = b; rw [hy, hb]
      · show stripNone t = stripNone []; rw [ht]; rfl
  | cons x t =>
    cases r' with
    | nil =>
      have h' : stripNone (x :: t) = [] := h.symm
      obtain ⟨hx, ht⟩ := (stripNone_cons_nil_iff x t).mp h'
      refine ⟨?_, ?_⟩
      · show b = x; rw [hb, hx]
      · show stripNone [] = stripNone t; rw [ht]; rfl
    | cons y t' =>
      refine ⟨?_, ?_⟩
      · show y = x
        exact (stripNone_head_eq h).symm
      · show stripNone t' = stripNone t
        exact stripNone_tail_congr h

end QTest
end PvsNP
