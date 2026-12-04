/-
# MCSP → SAT: the naive reduction and its size ledger

`PvsNP.MCSP` defines the MCSP instance `Inst` (truth table + gate budget) and proves the
YES predicate has a certificate relation of linear length. This file writes down the
*obvious* reduction of MCSP to CNF-SAT and computes honestly what it costs.

Shape of the naive reduction (`reduce`):

* a candidate list `C` of formula-circuits on `n` variables;
* one selector variable `x_i` per candidate `C[i]`;
* clauses: `(∨_i x_i)` — at least one candidate is selected;
  `(¬x_i)` for every candidate over budget — you may not pick an oversized circuit;
  for every truth-table row `r` and every candidate `i` disagreeing on row `r`:
  `(¬x_i)` — the selected candidate must agree on every row.

So `Sat (reduce I C) ↔ ∃ c ∈ C, c.size ≤ I.s ∧ tableOfFn c.eval = I.tt`, and with `C`
containing every circuit of size `≤ s` this is exactly `I.mcsp`.

Size ledger (the point of the file):

* `reduce_size_le`: `size ≤ 4·|C| + 1 + 2·(2^n·|C|)` — linear in `|C|`, and `|C|` is
  multiplied by the row count `2^n`.
* `allCircuits` enumerates circuits by a size-graded closure that already has `≥ 2^k`
  elements at level `k` (pure length arithmetic, `two_pow_le_cnt`). Instantiated:
  `naive_size_ge : 2^s ≤ (reduceNaive I).size` while `instLen I = 2^n + s`.
* `naive_not_poly`: there are **no** `B, e` with `size ≤ B · (instLen I)^e` for all
  instances. The exponential blow-up in `s` is proved, not asserted.

Zero `sorry`, zero `admit`, no new axioms.
-/

import PvsNP.MCSP
import Mathlib.Tactic

set_option autoImplicit false
set_option maxRecDepth 100000

namespace PvsNP.MCSPReduce

open PvsNP
open PvsNP.Natural
open PvsNP.MCSP

/-! ## 1. The SAT side: CNF over numbered variables -/

/-- A literal: variable index together with the polarity it is asserted at. -/
abbrev Lit := ℕ × Bool

/-- A CNF instance: number of variables, and a list of clauses (lists of literals). -/
structure SATInst where
  /-- number of variables (`0 .. nvars - 1` are the legal indices) -/
  nvars : ℕ
  /-- the clauses -/
  clauses : List (List Lit)

namespace SATInst

/-- Size of a CNF: variable count plus, for every clause, one symbol per literal and one
clause terminator. -/
def size (S : SATInst) : ℕ :=
  S.nvars + (S.clauses.map (fun cl => cl.length + 1)).sum

/-- Total number of literal occurrences. -/
def litCount (S : SATInst) : ℕ := (S.clauses.map (fun cl => cl.length)).sum

/-- Satisfaction: some assignment makes every clause contain a true literal. -/
def Sat (S : SATInst) : Prop :=
  ∃ a : ℕ → Bool, ∀ cl ∈ S.clauses, ∃ l ∈ cl, a l.1 = l.2

/-- Splitting the size into variables, literals and clause terminators. -/
theorem size_eq (S : SATInst) :
    S.size = S.nvars + S.litCount + S.clauses.length := by
  have h : (S.clauses.map (fun cl => cl.length + 1)).sum
      = (S.clauses.map (fun cl => cl.length)).sum + S.clauses.length := by
    induction S.clauses with
    | nil => simp
    | cons cl t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega
  unfold size litCount
  omega

end SATInst

/-! ## 2. The naive reduction `Inst → SATInst`

`reduce I C` takes the candidate list explicitly: the reduction is only as honest as the
enumeration it is handed.  Section 5 supplies `allCircuits`. -/

/-- The all-ones clause: some candidate is selected. -/
def bigClause (I : Inst) (C : List (Circuit I.n)) : List Lit :=
  (List.finRange C.length).map (fun i => (i.val, true))

/-- Unit clauses forbidding the selection of every candidate over budget. -/
def exclClauses (I : Inst) (C : List (Circuit I.n)) : List (List Lit) :=
  (List.finRange C.length).filterMap
    (fun i => if (C.get i).size ≤ I.s then none else some [(i.val, false)])

/-- For a fixed truth-table row `r`: one unit clause `(¬x_i)` per candidate whose table
disagrees with `I.tt` on row `r`. -/
def rowClauses (I : Inst) (C : List (Circuit I.n)) (r : Fin (2 ^ I.n)) : List (List Lit) :=
  (List.finRange C.length).filterMap (fun i =>
    if (C.get i).eval (rowOf I.n r.val) = I.tt r then none else some [(i.val, false)])

/-- All row clauses together. -/
def rowAll (I : Inst) (C : List (Circuit I.n)) : List (List Lit) :=
  (List.finRange (2 ^ I.n)).flatMap (rowClauses I C)

/-- **The naive MCSP → SAT reduction.**  One selector variable per candidate circuit; the
all-ones clause demands a choice; oversized candidates are forbidden by unit clauses; every
row mismatch forbids the offending candidate. -/
def reduce (I : Inst) (C : List (Circuit I.n)) : SATInst where
  nvars := C.length
  clauses := [bigClause I C] ++ exclClauses I C ++ rowAll I C

/-! ## 3. Correctness of the reduction -/

/-- Every clause produced for a row is a unit clause. -/
theorem rowClauses_eq_one {I : Inst} {C : List (Circuit I.n)} {r : Fin (2 ^ I.n)}
    {cl : List Lit} (h : cl ∈ rowClauses I C r) : cl.length = 1 := by
  unfold rowClauses at h
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp h
  by_cases hm : (C.get i).eval (rowOf I.n r.val) = I.tt r
  · rw [if_pos hm] at hi; exact absurd hi (by simp)
  · rw [if_neg hm] at hi
    simp only [Option.some.injEq] at hi
    rw [← hi]; rfl

/-- Every exclusion clause is a unit clause. -/
theorem exclClauses_eq_one {I : Inst} {C : List (Circuit I.n)} {cl : List Lit}
    (h : cl ∈ exclClauses I C) : cl.length = 1 := by
  unfold exclClauses at h
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp h
  by_cases hm : (C.get i).size ≤ I.s
  · rw [if_pos hm] at hi; exact absurd hi (by simp)
  · rw [if_neg hm] at hi
    simp only [Option.some.injEq] at hi
    rw [← hi]; rfl

/-- Summing the lengths of a list of unit clauses counts them. -/
theorem sum_lengths_of_units (l : List (List Lit))
    (h : ∀ cl ∈ l, cl.length = 1) : (l.map List.length).sum = l.length := by
  induction l with
  | nil => simp
  | cons cl t ih =>
    have h1 : cl.length = 1 := h cl (by simp)
    have h2 : (t.map List.length).sum = t.length := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Unit clauses cost exactly 2 each. -/
theorem sum_cost_of_units : ∀ (l : List (List Lit)),
    (∀ cl ∈ l, cl.length = 1) → (l.map (fun cl => cl.length + 1)).sum = 2 * l.length
  | [], _ => by simp
  | cl :: t, h => by
    have h1 : cl.length = 1 := h cl (by simp)
    have h2 : (t.map (fun cl => cl.length + 1)).sum = 2 * t.length :=
      sum_cost_of_units t (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [h1, h2]
    omega

/-- Costs of a flatmap of unit clauses. -/
theorem sum_cost_flatMap_units : ∀ {α : Type} (l : List α) (f : α → List (List Lit)),
    (∀ a ∈ l, ∀ cl ∈ f a, cl.length = 1) →
    ((l.flatMap f).map (fun cl => cl.length + 1)).sum = 2 * (l.flatMap f).length
  | _, [], _, _ => by simp
  | α, a :: t, f, h => by
    have h1 : ((f a).map (fun cl => cl.length + 1)).sum = 2 * (f a).length :=
      sum_cost_of_units (f a) (h a (by simp))
    have h2 : ((t.flatMap f).map (fun cl => cl.length + 1)).sum
        = 2 * (t.flatMap f).length :=
      sum_cost_flatMap_units t f (fun x hx => h x (by simp [hx]))
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_append]
    rw [h1, h2]
    omega

/-- Length of a flatmap bounded by the source length times a uniform fibre bound. -/
theorem flatMap_length_le {α β : Type} {l : List α} {f : α → List β} {M : ℕ}
    (h : ∀ a ∈ l, (f a).length ≤ M) : (l.flatMap f).length ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h1 : (f a).length ≤ M := h a (by simp)
    have h2 : (t.flatMap f).length ≤ t.length * M := ih (fun x hx => h x (by simp [hx]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hmul : (t.length + 1) * M = t.length * M + M := by
      rw [Nat.succ_mul]
    rw [hmul]
    omega

/-- **Correctness.**  A CNF from `reduce` is satisfiable exactly when some candidate in `C`
is within budget and computes the table.  With `C` containing all circuits of size `≤ I.s`
(the hypothesis of `reduce_sat_iff_mcsp`) this is the MCSP predicate. -/
theorem reduce_sat_iff (I : Inst) (C : List (Circuit I.n)) :
    (reduce I C).Sat ↔
      ∃ c ∈ C, c.size ≤ I.s ∧ tableOfFn c.eval = I.tt := by
  constructor
  · rintro ⟨a, ha⟩
    -- the all-ones clause yields a selected variable
    have hbigmem : bigClause I C ∈ (reduce I C).clauses := by
      simp [reduce]
    obtain ⟨l, hl, hal⟩ := ha _ hbigmem
    have hl' : l ∈ (List.finRange C.length).map (fun i => (i.val, true)) := by
      simpa [bigClause] using hl
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hl'
    obtain rfl : (i.val, true) = l := hi
    have hsel : a i.val = true := hal
    -- no forbidden (oversized) candidate may be selected
    have hsize : (C.get i).size ≤ I.s := by
      by_contra hgt
      have hexm : [(i.val, false)] ∈ exclClauses I C := by
        unfold exclClauses
        rw [List.mem_filterMap]
        exact ⟨i, List.mem_finRange i, by rw [if_neg hgt]⟩
      have hmem : [(i.val, false)] ∈ (reduce I C).clauses := by
        simp only [reduce]
        refine List.mem_append.mpr (Or.inl ?_)
        exact List.mem_append.mpr (Or.inr hexm)
      obtain ⟨l, hl, hal⟩ := ha _ hmem
      rw [List.mem_singleton] at hl
      subst hl
      simp only at hal
      exact Bool.noConfusion (hsel ▸ hal)
    -- the selected candidate matches the table on every row
    refine ⟨C.get i, List.get_mem C i, hsize, ?_⟩
    funext j
    by_contra hne
    have hne' : ¬ ((C.get i).eval (rowOf I.n j.val) = I.tt j) := hne
    have hrm : [(i.val, false)] ∈ rowClauses I C j := by
      unfold rowClauses
      rw [List.mem_filterMap]
      exact ⟨i, List.mem_finRange i, by rw [if_neg hne']⟩
    have hmem : [(i.val, false)] ∈ rowAll I C := by
      unfold rowAll
      rw [List.mem_flatMap]
      exact ⟨j, List.mem_finRange j, hrm⟩
    have hcl : [(i.val, false)] ∈ (reduce I C).clauses := by
      simp only [reduce]
      refine List.mem_append.mpr (Or.inr hmem)
    obtain ⟨l, hl, hal⟩ := ha _ hcl
    rw [List.mem_singleton] at hl
    subst hl
    simp only at hal
    exact Bool.noConfusion (hsel ▸ hal)
  · -- a good candidate ⇒ SAT
    rintro ⟨c, hc, hsz, htab⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hc
    refine ⟨fun v => decide (v = i.val), ?_⟩
    intro cl hcl
    have hcl' : cl ∈ [bigClause I C] ++ exclClauses I C ++ rowAll I C := by
      simpa [reduce] using hcl
    rcases List.mem_append.mp hcl' with hbex | hrow
    · rcases List.mem_append.mp hbex with hbig | hex
      · -- the all-ones clause
        rw [List.mem_singleton] at hbig
        subst hbig
        exact ⟨(i.val, true), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, by simp⟩
      · -- an exclusion clause, for a candidate `j` over budget
        unfold exclClauses at hex
        obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hex
        by_cases hgt : (C.get j).size ≤ I.s
        · rw [if_pos hgt] at hj; exact absurd hj (by simp)
        · rw [if_neg hgt] at hj
          simp only [Option.some.injEq] at hj
          subst hj
          refine ⟨(j.val, false), by simp, ?_⟩
          have hji : j.val ≠ i.val := by
            intro hEq
            have hji' : j = i := Fin.ext hEq
            rw [hji'] at hgt
            rw [hi] at hgt
            exact hgt hsz
          simp [hji]
    · -- a row clause, for a candidate `j` disagreeing on row `r`
      unfold rowAll at hrow
      rw [List.mem_flatMap] at hrow
      obtain ⟨r, _, hr⟩ := hrow
      unfold rowClauses at hr
      obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hr
      by_cases hm : (C.get j).eval (rowOf I.n r.val) = I.tt r
      · rw [if_pos hm] at hj; exact absurd hj (by simp)
      · rw [if_neg hm] at hj
        simp only [Option.some.injEq] at hj
        subst hj
        refine ⟨(j.val, false), by simp, ?_⟩
        have hji : j.val ≠ i.val := by
          intro hEq
          have hji' : j = i := Fin.ext hEq
          have hcontra : (C.get j).eval (rowOf I.n r.val) = I.tt r := by
            rw [hji', hi]
            exact congrFun htab r
          exact hm hcontra
        simp [hji]

/-- With a complete candidate list, the reduction decides MCSP. -/
theorem reduce_sat_iff_mcsp (I : Inst) (C : List (Circuit I.n))
    (_hsound : ∀ c ∈ C, c.size ≤ I.s) (hcomp : ∀ c, c.size ≤ I.s → c ∈ C) :
    (reduce I C).Sat ↔ I.mcsp := by
  rw [reduce_sat_iff]
  constructor
  · rintro ⟨c, _, hsz, htab⟩
    exact ⟨c, hsz, htab⟩
  · rintro ⟨c, hsz, htab⟩
    exact ⟨c, hcomp c hsz, hsz, htab⟩

/-! ## 4. The size ledger for `reduce` -/

/-- Length of an exclusion list is at most the candidate count. -/
theorem exclClauses_length_le (I : Inst) (C : List (Circuit I.n)) :
    (exclClauses I C).length ≤ C.length := by
  unfold exclClauses
  calc (List.filterMap _ (List.finRange C.length)).length
      ≤ (List.finRange C.length).length := List.length_filterMap_le _ _
    _ = C.length := List.length_finRange

/-- Each row contributes at most `|C|` unit clauses, so at most `2^n·|C|` in total. -/
theorem rowAll_length_le (I : Inst) (C : List (Circuit I.n)) :
    (rowAll I C).length ≤ 2 ^ I.n * C.length := by
  unfold rowAll
  have h := flatMap_length_le (l := List.finRange (2 ^ I.n)) (f := rowClauses I C)
    (M := C.length) (fun r _ => ?_)
  · simpa [List.length_finRange] using h
  · unfold rowClauses
    calc (List.filterMap _ (List.finRange C.length)).length
        ≤ (List.finRange C.length).length := List.length_filterMap_le _ _
      _ = C.length := List.length_finRange

/-- **Size of the naive reduction.**  Linear in the candidate count `|C|`, times the row
count `2^n`. -/
theorem reduce_size_le (I : Inst) (C : List (Circuit I.n)) :
    (reduce I C).size ≤ 4 * C.length + 1 + 2 * (2 ^ I.n * C.length) := by
  have hrowcost : ((rowAll I C).map (fun cl => cl.length + 1)).sum
      = 2 * (rowAll I C).length := by
    unfold rowAll
    exact sum_cost_flatMap_units _ _ (fun r _ cl hcl => rowClauses_eq_one hcl)
  have hexcost : ((exclClauses I C).map (fun cl => cl.length + 1)).sum
      = 2 * (exclClauses I C).length :=
    sum_cost_of_units _ (fun cl hcl => exclClauses_eq_one hcl)
  have hbiglen : (bigClause I C).length = C.length := by
    unfold bigClause
    simp only [List.length_map, List.length_finRange]
  have hrowlen := rowAll_length_le I C
  have hexlen := exclClauses_length_le I C
  simp only [reduce, SATInst.size, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  rw [hrowcost, hexcost]
  simp only [hbiglen]
  omega

/-- The same bound, merged. -/
theorem reduce_size_le' (I : Inst) (C : List (Circuit I.n)) :
    (reduce I C).size ≤ 4 * C.length + 1 + 2 * (2 ^ I.n * C.length) :=
  reduce_size_le I C

/-! ## 5. Candidate enumeration and the exponential lower bound -/

/-- `allCircuits n k` lists formula-circuits on `n` variables generated by a size-graded
closure: at level `k+1` we keep the previous level, all variables, both constants, all
negations, and all conjunctions/disjunctions of pairs.  It is *not* deduplicated and it
overshoots sizes (a pair of level-`k` circuits has size `2k+1`), which is fine: the
reduction forbids oversized candidates explicitly. -/
def allCircuits (n : ℕ) : ℕ → List (Circuit n)
  | 0 => []
  | k + 1 =>
      allCircuits n k
      ++ (List.finRange n).map (fun i => Circuit.var i)
      ++ [Circuit.const true, Circuit.const false]
      ++ (allCircuits n k).map (fun c => Circuit.not c)
      ++ ((allCircuits n k) ×ˢ (allCircuits n k)).map (fun p => Circuit.and p.1 p.2)
      ++ ((allCircuits n k) ×ˢ (allCircuits n k)).map (fun p => Circuit.or p.1 p.2)

/-- Every circuit of size at most `k` occurs in `allCircuits n k`. -/
theorem mem_allCircuits {n k : ℕ} {c : Circuit n} (h : c.size ≤ k) :
    c ∈ allCircuits n k := by
  induction k generalizing c with
  | zero => have hp := Circuit.size_pos c; omega
  | succ k ih =>
    cases c with
    | var i => simp [allCircuits]
    | const b => cases b <;> simp [allCircuits]
    | not c =>
      have hs : c.size ≤ k := by simp only [Circuit.size] at h; omega
      have hmem : c ∈ allCircuits n k := ih hs
      simp only [allCircuits]
      simp [List.mem_append, List.mem_map, hmem]
    | and c d =>
      have hc : c.size ≤ k := by
        have := Circuit.size_pos d; simp only [Circuit.size] at h; omega
      have hd : d.size ≤ k := by
        have := Circuit.size_pos c; simp only [Circuit.size] at h; omega
      have hcc : c ∈ allCircuits n k := ih hc
      have hdd : d ∈ allCircuits n k := ih hd
      simp only [allCircuits]
      simp [List.mem_append, List.mem_map, List.mem_product, hcc, hdd]
    | or c d =>
      have hc : c.size ≤ k := by
        have := Circuit.size_pos d; simp only [Circuit.size] at h; omega
      have hd : d.size ≤ k := by
        have := Circuit.size_pos c; simp only [Circuit.size] at h; omega
      have hcc : c ∈ allCircuits n k := ih hc
      have hdd : d ∈ allCircuits n k := ih hd
      simp only [allCircuits]
      simp [List.mem_append, List.mem_map, List.mem_product, hcc, hdd]

/-- The counting function mirroring `allCircuits`. -/
def cnt (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cnt n k + n + 2 + cnt n k + cnt n k * cnt n k + cnt n k * cnt n k

/-- `cnt` is exactly the length of the enumeration. -/
theorem length_allCircuits (n k : ℕ) : (allCircuits n k).length = cnt n k := by
  induction k with
  | zero => simp [allCircuits, cnt]
  | succ k ih =>
    simp only [allCircuits, cnt, ih, List.length_append, List.length_map, List.length_cons,
      List.length_nil, List.length_finRange, List.length_product]

/-- `n ≤ 2^n`. -/
theorem le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_two]
    have hp : 0 < 2 ^ k := Nat.two_pow_pos k
    omega

/-- Squaring catches up with exponentiation from `4` on. -/
theorem sq_le_two_pow_aux : ∀ j : ℕ,
    (j + 4) * (j + 4) ≤ 2 ^ (j + 4) ∧ 2 * (j + 4) + 1 ≤ 2 ^ (j + 4)
  | 0 => by norm_num
  | j + 1 => by
    obtain ⟨h1, h2⟩ := sq_le_two_pow_aux j
    have hpow : 2 ^ (j + 1 + 4) = 2 ^ (j + 4) * 2 := by rw [pow_succ]
    constructor
    · have hid : (j + 1 + 4) * (j + 1 + 4)
          = (j + 4) * (j + 4) + 2 * (j + 4) + 1 := by ring
      rw [hid, hpow]; omega
    · rw [hpow]; omega

/-- Exponential growth beats every fixed polynomial in the exponent variable. -/
theorem exists_pow_gt_poly (B e : ℕ) : ∃ s : ℕ, 1 ≤ s ∧ B * (s + 1) ^ e < 2 ^ s := by
  refine ⟨2 ^ (2 * (e + B) + 16), ?_, ?_⟩
  · have hp := Nat.two_pow_pos (2 * (e + B) + 16); omega
  set t := 2 * (e + B) + 16 with ht
  have ht4 : 4 ≤ t := by omega
  have hsq : t * t ≤ 2 ^ t := by
    have := (sq_le_two_pow_aux (t - 4)).1
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hs1 : 2 ^ t + 1 ≤ 2 ^ (t + 1) := by
    have hp : 0 < 2 ^ t := Nat.two_pow_pos t
    calc 2 ^ t + 1 ≤ 2 ^ t + 2 ^ t := by omega
      _ = 2 ^ (t + 1) := by rw [pow_succ]; ring
  have hpoly : (2 ^ t + 1) ^ e ≤ 2 ^ (e * (t + 1)) := by
    calc (2 ^ t + 1) ^ e ≤ (2 ^ (t + 1)) ^ e := Nat.pow_le_pow_left hs1 e
      _ = 2 ^ (e * (t + 1)) := by rw [← pow_mul, Nat.mul_comm]
  have hB : B ≤ 2 ^ B := le_two_pow B
  have hBt : B * 2 ^ (e * (t + 1)) ≤ 2 ^ (e * (t + 1) + B) := by
    calc B * 2 ^ (e * (t + 1)) ≤ 2 ^ B * 2 ^ (e * (t + 1)) := Nat.mul_le_mul_right _ hB
      _ = 2 ^ (B + e * (t + 1)) := by rw [← pow_add]
      _ = 2 ^ (e * (t + 1) + B) := by rw [Nat.add_comm]
  have hexp : e * (t + 1) + B < 2 ^ t := by
    have hkey : e * (t + 1) + B < t * t := by
      have ht2 : t = 2 * (e + B) + 16 := ht
      nlinarith
    exact lt_of_lt_of_le hkey hsq
  calc B * (2 ^ t + 1) ^ e ≤ B * 2 ^ (e * (t + 1)) := Nat.mul_le_mul_left _ hpoly
    _ ≤ 2 ^ (e * (t + 1) + B) := hBt
    _ < 2 ^ (2 ^ t) := Nat.pow_lt_pow_right (by norm_num) hexp

/-! `two_pow_le_cnt` is stated here (after `cnt`) with a clean double induction. -/

theorem two_pow_le_cnt : ∀ (n k : ℕ), 1 ≤ k → 2 ^ k ≤ cnt n k
  | n, 0, hk => by omega
  | n, 1, _ => by simp [cnt]
  | n, k + 2, _ => by
    have h1 : 2 ^ (k + 1) ≤ cnt n (k + 1) := two_pow_le_cnt n (k + 1) (by omega)
    have hstep : 2 * (cnt n (k + 1) * cnt n (k + 1)) ≤ cnt n (k + 2) := by
      simp only [cnt]; omega
    have hmono : 2 * (2 ^ (k + 1) * 2 ^ (k + 1)) ≤ 2 * (cnt n (k + 1) * cnt n (k + 1)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul h1 h1)
    have hbase : 2 ^ (k + 2) ≤ 2 * (2 ^ (k + 1) * 2 ^ (k + 1)) := by
      have heq : 2 * (2 ^ (k + 1) * 2 ^ (k + 1)) = 2 ^ (2 * (k + 1) + 1) := by
        rw [← pow_add, ← pow_succ']
        congr 1
        ring
      rw [heq]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans hbase (le_trans hmono hstep)

/-- The reduction built on the full enumeration. -/
def reduceNaive (I : Inst) : SATInst := reduce I (allCircuits I.n I.s)

/-- **Exponential blow-up, kernel-checked.**  The naive CNF has more variables than there
are enumerated candidates, and `allCircuits` already has `≥ 2^s` of them. -/
theorem naive_size_ge (I : Inst) (hs : 1 ≤ I.s) : 2 ^ I.s ≤ (reduceNaive I).size := by
  have hnv : (reduceNaive I).nvars = cnt I.n I.s := by
    show (allCircuits I.n I.s).length = cnt I.n I.s
    exact length_allCircuits I.n I.s
  have h2 : 2 ^ I.s ≤ cnt I.n I.s := two_pow_le_cnt I.n I.s hs
  have hsize : (reduceNaive I).size
      = (reduceNaive I).nvars + (reduceNaive I).litCount + (reduceNaive I).clauses.length :=
    SATInst.size_eq _
  omega

/-! ## 6. The refutation: no polynomial-size naive expansion -/

/-- A concrete instance with `n = 0` and budget `s`. -/
def inst0 (s : ℕ) : Inst where
  n := 0
  tt := fun _ => false
  s := s

/-- **The naive expansion does not preserve polynomial size.**  There are no constants
`B, e` with `size ≤ B · (instLen I)^e` uniformly.  (The family `n = 0` already kills it:
`size ≥ 2^s` while `instLen = 1 + s`.) -/
theorem naive_not_poly :
    ¬ ∃ (B e : ℕ), ∀ I : Inst, (reduceNaive I).size ≤ B * (instLen I) ^ e := by
  rintro ⟨B, e, h⟩
  obtain ⟨s, hs1, hs⟩ := exists_pow_gt_poly B e
  have hI := h (inst0 s)
  have hlen : instLen (inst0 s) = s + 1 := by simp [instLen, inst0, Nat.add_comm]
  have hsize : 2 ^ s ≤ (reduceNaive (inst0 s)).size := naive_size_ge (inst0 s) hs1
  rw [hlen] at hI
  omega

/-! ## 7. Numerical report -/

-- 3 variables, budget 2: enumeration size
#eval (allCircuits 3 2).length
#eval cnt 3 2
-- 3 variables, budget 3
#eval (allCircuits 3 3).length
-- 3 variables, budget 4: the enumeration is too large to materialise, the counter is cheap
#eval cnt 3 4
-- the naive CNF at n = 3, s = 2: variables, clauses, size
#eval (reduceNaive (Inst.mk 3 (fun _ => false) 2)).nvars
#eval (reduceNaive (Inst.mk 3 (fun _ => false) 2)).clauses.length
#eval (reduceNaive (Inst.mk 3 (fun _ => false) 2)).size
-- the size *bound* at n = 3, s = 4 (with cnt = |C|)
#eval 4 * cnt 3 4 + 1 + 2 * (2 ^ 3 * cnt 3 4)

#print axioms reduce_sat_iff
#print axioms reduce_size_le
#print axioms naive_size_ge
#print axioms naive_not_poly

end PvsNP.MCSPReduce
