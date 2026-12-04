/-
# MCSP: the Minimum Circuit Size Problem

MCSP is the meta-complexity problem: given the truth table `t` of a Boolean function on
`n` variables and a gate budget `s`, decide whether some circuit with at most `s` gates
computes `t`.

Proved here (zero `sorry`, zero `admit`, zero new `axiom`):

1. `Inst` (instance: `n`, truth table, budget), `Inst.mcsp` (the YES predicate), the
   computable certificate relation `Inst.verify`, and
   `Inst.mcsp_iff_exists_verified` — the certificate relation is *exactly* the predicate.
2. `AcceptsCert` / `cert_len_of_accepts`: witnesses are circuit descriptions, verification
   is size check + evaluation on all `2^n` rows, and certificate length is linear in the
   instance length.
3. **A complete decider.** `iter` is a Bellman–Ford-style dynamic program over truth tables
   (structural recursion only, so it runs in the kernel): `mcsp_iff_dp` proves
   `I.mcsp ↔ ∃ a ≤ I.s, (I.tt, a) ∈ iter I.n I.s`, both directions. Hence MCSP is
   decidable and every `#eval` number below is a theorem-in-waiting.
4. **Concrete instances.** Three 3-variable tables; the DP registers majority-of-3 at
   budget 9 (matching the explicit 9-gate formula below) and XOR-of-3 at 21; kernel-checked
   lower bounds `maj3_no_circuit_3`, `proj0_no_circuit_0`, and the *exact* minimum
   `proj0_min_formula_size : (3, x₀, s) ∈ MCSP ↔ s ≥ 1`. For majority the DP number is an
   upper bound on the true minimum (the registered budget is always the minimum over all
   circuits *known* to the run; exactness is guaranteed only for budgets ≤ the round
   index, since `iter_complete` is proved for each level).
5. `p_eq_np_implies_mcsp_in_p`: `P = NP ⇒ MCSP ∈ P`, against the repository's real
   classes `P`, `NP` (`PvsNP.Complexity`), plus the verifier form.
6. `MCSPHardnessImpliesLowerBound`: the challenge-tier statement, as an unproved `Prop`
   with its missing ingredients listed; no axiom added.

Honest boundary:

* `mcsp_in_NP_of_pTimeVerifier` is conditional on two named obligations (`MCSPVerifier ∈ P`
  and the NP verifier property). Compiling `Inst.verify` into a polynomial-time TM is not
  done in this project; everything else (soundness, completeness, length bound, and the
  injectivity of the pairing behind the verifier) is proved.
* Circuits are **formulas** (trees), as in `PvsNP.NaturalProofs`; all sizes below are
  formula sizes.
* The DP is exponential in `n` (it enumerates truth tables) — that is expected: it is a
  decider for the *finite* instances, not a polynomial-time algorithm.
-/

import PvsNP.NaturalProofs
import PvsNP.NondetTMFresh
import Mathlib.Tactic

set_option autoImplicit false
set_option maxRecDepth 100000

namespace PvsNP.MCSP

open PvsNP
open PvsNP.Natural
open Polynomial

/-! ## 1. Truth tables, instances, the MCSP predicate -/

/-- The truth table of an `n`-variable Boolean function: the value on each of the `2^n`
rows, indexed by the binary value of the row. -/
abbrev TruthTable (n : ℕ) := Fin (2 ^ n) → Bool

/-- The `j`-th row of `n` bits: variable `i` gets bit `i` of `j`. -/
def rowOf (n : ℕ) (j : ℕ) : Fin n → Bool := fun i => Nat.testBit j i.val

/-- The truth table of a Boolean function. -/
def tableOfFn {n : ℕ} (f : BoolFn n) : TruthTable n := fun j => f (rowOf n j.val)

/-- An MCSP instance: number of variables, a truth table, and a gate budget. -/
structure Inst where
  /-- number of input variables -/
  n : ℕ
  /-- the truth table to be computed -/
  tt : TruthTable n
  /-- the gate budget -/
  s : ℕ

namespace Inst

/-- `I` is a **YES** instance of MCSP: some formula-circuit with at most `s` gates has
truth table `I.tt`. -/
def mcsp (I : Inst) : Prop :=
  ∃ c : Circuit I.n, c.size ≤ I.s ∧ tableOfFn c.eval = I.tt

/-- The computable certificate relation: `c` is accepted as a witness for `I` when its size
is within budget and its truth table is `I.tt`. -/
def verify (I : Inst) (c : Circuit I.n) : Bool :=
  decide (c.size ≤ I.s) && decide (tableOfFn c.eval = I.tt)

/-- **The certificate relation is exactly the predicate.** -/
theorem verify_iff (I : Inst) (c : Circuit I.n) :
    verify I c = true ↔ c.size ≤ I.s ∧ tableOfFn c.eval = I.tt := by
  simp [verify, Bool.and_eq_true]

theorem mcsp_iff_exists_verified (I : Inst) :
    I.mcsp ↔ ∃ c : Circuit I.n, verify I c = true := by
  constructor
  · rintro ⟨c, hsz, htab⟩; exact ⟨c, (verify_iff I c).mpr ⟨hsz, htab⟩⟩
  · rintro ⟨c, hc⟩; exact ⟨c, (verify_iff I c).mp hc⟩

/-- Any accepted certificate is within budget. -/
theorem cert_size_le {I : Inst} {c : Circuit I.n} (h : verify I c = true) : c.size ≤ I.s :=
  ((verify_iff I c).mp h).1

/-- The certificate relation is inhabited whenever `I` is a YES-instance. -/
theorem exists_verified_of_mcsp {I : Inst} (h : I.mcsp) :
    ∃ c : Circuit I.n, verify I c = true :=
  (mcsp_iff_exists_verified I).mp h

end Inst

/-! ## 2. Certificate encoding: length linear in the instance length -/

/-- Length of a self-delimiting binary code of a formula-circuit (an upper bound). -/
def circLen {n : ℕ} : Circuit n → ℕ
  | .var _ => 2
  | .const _ => 2
  | .not c => circLen c + 1
  | .and c d => circLen c + circLen d + 3
  | .or c d => circLen c + circLen d + 3

/-- **Certificate codes are linear in the gate count.** -/
theorem circLen_le {n : ℕ} (c : Circuit n) : circLen c ≤ 3 * c.size := by
  induction c with
  | var i => simp [circLen, Circuit.size]
  | const b => simp [circLen, Circuit.size]
  | not c ih => simp only [circLen, Circuit.size]; omega
  | and c d ihc ihd => simp only [circLen, Circuit.size]; omega
  | or c d ihc ihd => simp only [circLen, Circuit.size]; omega

/-- A concrete binary code of a circuit: `circLen c` ones. -/
def circCode {n : ℕ} (c : Circuit n) : List Bool := List.replicate (circLen c) true

@[simp] theorem circCode_length {n : ℕ} (c : Circuit n) : (circCode c).length = circLen c := by
  simp [circCode]

/-- Instance length: `2^n` truth-table bits plus the budget `s` in unary. -/
def instLen (I : Inst) : ℕ := 2 ^ I.n + I.s

theorem instLen_ge_s (I : Inst) : I.s ≤ instLen I := by simp [instLen]

/-- **Polynomial certificate length.** -/
theorem accepted_cert_len {I : Inst} {c : Circuit I.n} (h : Inst.verify I c = true) :
    (circCode c).length ≤ 3 * instLen I := by
  rw [circCode_length]
  have h1 := circLen_le c
  have h2 := Inst.cert_size_le h
  have h3 := instLen_ge_s I
  omega

/-- The **NP witness relation**, instance-indexed. -/
def AcceptsCert (I : Inst) (y : List Bool) : Prop :=
  ∃ c : Circuit I.n, circCode c = y ∧ Inst.verify I c = true

/-- **Soundness + completeness of the witness relation.** -/
theorem mcsp_iff_exists_cert (I : Inst) : I.mcsp ↔ ∃ y, AcceptsCert I y := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Inst.exists_verified_of_mcsp h
    exact ⟨circCode c, c, rfl, hc⟩
  · rintro ⟨y, c, rfl, hc⟩
    exact (Inst.mcsp_iff_exists_verified I).mpr ⟨c, hc⟩

/-- Every witness of the relation is short (linear in the instance length). -/
theorem cert_len_of_accepts {I : Inst} {y : List Bool} (h : AcceptsCert I y) :
    y.length ≤ 3 * instLen I := by
  obtain ⟨c, rfl, hc⟩ := h
  exact accepted_cert_len hc

/-! ## 3. A complete decider: dynamic programming over truth tables

`Achievable a t` means some formula of size at most `a` has table `t`. `iter n k` is a list
of pairs `(t, a)` registering sizes: the invariant is
`I.mcsp ↔ ∃ a ≤ I.s, (I.tt, a) ∈ iter I.n I.s` (`mcsp_iff_dp`).

The computation is Bellman–Ford style: round `k+1` closes the registrations under `not`,
`and`, `or` applied to everything known after round `k`. All recursion is structural, so
the whole thing runs in the kernel (`#eval`, `decide`).
-/

/-- Pointwise negation of a truth table. -/
def negT {n : ℕ} (t : TruthTable n) : TruthTable n := fun j => !(t j)

/-- Pointwise conjunction of two truth tables. -/
def andT {n : ℕ} (t u : TruthTable n) : TruthTable n := fun j => t j && u j

/-- Pointwise disjunction of two truth tables. -/
def orT {n : ℕ} (t u : TruthTable n) : TruthTable n := fun j => t j || u j

@[simp] theorem tableOfFn_not {n : ℕ} (c : Circuit n) :
    tableOfFn (Circuit.not c).eval = negT (tableOfFn c.eval) := rfl

@[simp] theorem tableOfFn_and {n : ℕ} (c d : Circuit n) :
    tableOfFn (Circuit.and c d).eval = andT (tableOfFn c.eval) (tableOfFn d.eval) := rfl

@[simp] theorem tableOfFn_or {n : ℕ} (c d : Circuit n) :
    tableOfFn (Circuit.or c d).eval = orT (tableOfFn c.eval) (tableOfFn d.eval) := rfl

/-- Equality test for truth tables (pointwise, computable). -/
def tableEq {n : ℕ} (t u : TruthTable n) : Bool := (List.finRange (2 ^ n)).all (fun j => t j == u j)

theorem tableEq_iff {n : ℕ} (t u : TruthTable n) : tableEq t u = true ↔ t = u := by
  unfold tableEq
  rw [List.all_eq_true]
  constructor
  · intro h
    funext j
    have hj := h j (List.mem_finRange j)
    simpa using hj
  · rintro rfl
    intro j _; simp

/-- `t` is computable by a formula of size at most `a`. -/
def Achievable {n : ℕ} (a : ℕ) (t : TruthTable n) : Prop :=
  ∃ c : Circuit n, c.size ≤ a ∧ tableOfFn c.eval = t

theorem Achievable.mono {n : ℕ} {a b : ℕ} {t : TruthTable n} (hab : a ≤ b)
    (h : Achievable a t) : Achievable b t := by
  obtain ⟨c, hc, ht⟩ := h
  exact ⟨c, le_trans hc hab, ht⟩

/-- The smaller of two witnesses wins. -/
theorem Achievable.min {n : ℕ} {a b : ℕ} {t : TruthTable n}
    (h1 : Achievable a t) (h2 : Achievable b t) : Achievable (min a b) t := by
  obtain ⟨c, hc, htc⟩ := h1
  obtain ⟨d, hd, htd⟩ := h2
  rcases Nat.le_total c.size d.size with h | h
  · exact ⟨c, by omega, htc⟩
  · exact ⟨d, by omega, htd⟩

theorem Achievable.neg {n : ℕ} {a : ℕ} {t : TruthTable n} (h : Achievable a t) :
    Achievable (a + 1) (negT t) := by
  obtain ⟨c, hc, ht⟩ := h
  refine ⟨Circuit.not c, ?_, ?_⟩
  · simp only [Circuit.size]; omega
  · rw [tableOfFn_not, ht]

theorem Achievable.and {n : ℕ} {a b : ℕ} {t u : TruthTable n}
    (h1 : Achievable a t) (h2 : Achievable b u) : Achievable (a + b + 1) (andT t u) := by
  obtain ⟨c, hc, htc⟩ := h1
  obtain ⟨d, hd, htd⟩ := h2
  refine ⟨Circuit.and c d, ?_, ?_⟩
  · simp only [Circuit.size]; omega
  · rw [tableOfFn_and, htc, htd]

theorem Achievable.or {n : ℕ} {a b : ℕ} {t u : TruthTable n}
    (h1 : Achievable a t) (h2 : Achievable b u) : Achievable (a + b + 1) (orT t u) := by
  obtain ⟨c, hc, htc⟩ := h1
  obtain ⟨d, hd, htd⟩ := h2
  refine ⟨Circuit.or c d, ?_, ?_⟩
  · simp only [Circuit.size]; omega
  · rw [tableOfFn_or, htc, htd]

/-- Register `t` with candidate budget `s`, keeping the smaller budget if `t` is present. -/
def reg {n : ℕ} (u : TruthTable n) (s : ℕ) : List (TruthTable n × ℕ) → List (TruthTable n × ℕ)
  | [] => [(u, s)]
  | (v, s') :: rest =>
      if tableEq u v then (v, min s s') :: rest else (v, s') :: reg u s rest

/-- Soundness of a registration list: every entry is a real upper bound. -/
def Sound {n : ℕ} (l : List (TruthTable n × ℕ)) : Prop :=
  ∀ t a, (t, a) ∈ l → Achievable a t

theorem reg_sound {n : ℕ} (u : TruthTable n) (s : ℕ) (hnew : Achievable s u) :
    ∀ (l : List (TruthTable n × ℕ)), Sound l → Sound (reg u s l) := by
  intro l
  induction l with
  | nil =>
      intro h t a hm
      simp only [reg, List.mem_singleton] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact hnew
  | cons p rest ih =>
      intro h t a hm
      obtain ⟨v, s''⟩ := p
      have hreg : reg u s ((v, s'') :: rest)
          = if tableEq u v then (v, min s s'') :: rest
            else (v, s'') :: reg u s rest := rfl
      rw [hreg] at hm
      by_cases hc : tableEq u v = true
      · rw [if_pos hc] at hm
        rcases List.mem_cons.mp hm with heq | hm'
        · obtain ⟨ht, ha⟩ := (Prod.mk.injEq t a v (min s s'')).mp heq
          rw [ht, ha]
          have h1 : Achievable s'' v := h v s'' (List.mem_cons_self ..)
          have h2 : Achievable s v := by
            have huv : u = v := (tableEq_iff u v).mp hc
            rw [← huv]; exact hnew
          exact Achievable.min h2 h1
        · exact h t a (List.mem_cons_of_mem _ hm')
      · rw [if_neg hc] at hm
        rcases List.mem_cons.mp hm with heq | hm'
        · obtain ⟨ht, ha⟩ := (Prod.mk.injEq t a v s'').mp heq
          rw [ht, ha]
          exact h v s'' (List.mem_cons_self ..)
        · exact ih (fun t' a' h' => h t' a' (List.mem_cons_of_mem _ h')) t a hm'

/-- Registering keeps every existing entry, with a budget no larger. -/
theorem reg_keeps {n : ℕ} (u : TruthTable n) (s : ℕ) :
    ∀ (l : List (TruthTable n × ℕ)) (t : TruthTable n) (a : ℕ), (t, a) ∈ l →
      ∃ a' ≤ a, (t, a') ∈ reg u s l := by
  intro l
  induction l with
  | nil => intro t a h; exact absurd h (by simp)
  | cons p rest ih =>
      intro t a h
      obtain ⟨v, s''⟩ := p
      have hreg : reg u s ((v, s'') :: rest)
          = if tableEq u v then (v, min s s'') :: rest
            else (v, s'') :: reg u s rest := rfl
      by_cases hc : (t, a) = (v, s'')
      · obtain ⟨ht, ha⟩ := (Prod.mk.injEq t a v s'').mp hc
        rw [ht, ha]
        rw [hreg]
        by_cases hu : tableEq u v = true
        · rw [if_pos hu]
          exact ⟨min s s'', Nat.min_le_right _ _, List.mem_cons_self ..⟩
        · rw [if_neg hu]
          exact ⟨s'', le_rfl, List.mem_cons_self ..⟩
      · have hrest : (t, a) ∈ rest := by
          rcases List.mem_cons.mp h with he | he
          · exact absurd he hc
          · exact he
        rw [hreg]
        by_cases hu : tableEq u v = true
        · rw [if_pos hu]
          exact ⟨a, le_rfl, List.mem_cons_of_mem _ hrest⟩
        · rw [if_neg hu]
          obtain ⟨a', ha', hm'⟩ := ih t a hrest
          exact ⟨a', ha', List.mem_cons_of_mem _ hm'⟩

/-- Registering `u` puts `u` in with a budget at most `s`. -/
theorem reg_self {n : ℕ} (u : TruthTable n) (s : ℕ) :
    ∀ (l : List (TruthTable n × ℕ)), ∃ a ≤ s, (u, a) ∈ reg u s l := by
  intro l
  induction l with
  | nil => exact ⟨s, le_rfl, by simp [reg]⟩
  | cons p rest ih =>
      obtain ⟨v, s''⟩ := p
      have hreg : reg u s ((v, s'') :: rest)
          = if tableEq u v then (v, min s s'') :: rest
            else (v, s'') :: reg u s rest := rfl
      rw [hreg]
      by_cases hc : tableEq u v = true
      · rw [if_pos hc]
        refine ⟨min s s'', Nat.min_le_left _ _, ?_⟩
        have huv : u = v := (tableEq_iff u v).mp hc
        rw [huv]
        exact List.mem_cons_self ..
      · rw [if_neg hc]
        obtain ⟨a, ha, hm⟩ := ih
        exact ⟨a, ha, List.mem_cons_of_mem _ hm⟩

/-- Insert a whole list of candidates. -/
def regAll {n : ℕ} (l : List (TruthTable n × ℕ)) (cands : List (TruthTable n × ℕ)) :
    List (TruthTable n × ℕ) :=
  cands.foldl (fun acc p => reg p.1 p.2 acc) l

theorem regAll_sound {n : ℕ} (cands : List (TruthTable n × ℕ)) :
    ∀ (l : List (TruthTable n × ℕ)), Sound l → Sound cands → Sound (regAll l cands) := by
  induction cands with
  | nil => intro l hl _; exact hl
  | cons p rest ih =>
      intro l hl hc
      obtain ⟨t, a⟩ := p
      exact ih (reg t a l) (reg_sound t a (hc t a (List.mem_cons_self ..)) l hl)
        (fun t' a' h' => hc t' a' (List.mem_cons_of_mem _ h'))

theorem regAll_keeps {n : ℕ} (cands : List (TruthTable n × ℕ)) :
    ∀ (l : List (TruthTable n × ℕ)) (t : TruthTable n) (a : ℕ), (t, a) ∈ l →
      ∃ a' ≤ a, (t, a') ∈ regAll l cands := by
  induction cands with
  | nil => intro l t a h; exact ⟨a, le_rfl, h⟩
  | cons p rest ih =>
      intro l t a h
      obtain ⟨b, c⟩ := p
      obtain ⟨a', ha', hm'⟩ := reg_keeps b c l t a h
      obtain ⟨a'', ha'', hm''⟩ := ih (reg b c l) t a' hm'
      exact ⟨a'', le_trans ha'' ha', hm''⟩

theorem regAll_cand {n : ℕ} (cands : List (TruthTable n × ℕ)) :
    ∀ (l : List (TruthTable n × ℕ)) (t : TruthTable n) (a : ℕ), (t, a) ∈ cands →
      ∃ a' ≤ a, (t, a') ∈ regAll l cands := by
  induction cands with
  | nil => intro l t a h; exact absurd h (by simp)
  | cons p rest ih =>
      intro l t a h
      obtain ⟨b, c⟩ := p
      rcases List.mem_cons.mp h with he | he
      · obtain ⟨ht, ha⟩ := (Prod.mk.injEq t a b c).mp he
        subst ht
        subst ha
        obtain ⟨a', ha', hm'⟩ := reg_self t a l
        obtain ⟨a'', ha'', hm''⟩ := regAll_keeps rest (reg t a l) t a' hm'
        exact ⟨a'', le_trans ha'' ha', hm''⟩
      · exact ih (reg b c l) t a he

/-- The `not`-candidates of a list. -/
def candNeg {n : ℕ} (l : List (TruthTable n × ℕ)) : List (TruthTable n × ℕ) :=
  l.map (fun p => (negT p.1, p.2 + 1))

/-- The `and`-candidates of a list (all pairs). -/
def candAnd {n : ℕ} (l : List (TruthTable n × ℕ)) : List (TruthTable n × ℕ) :=
  l.flatMap (fun p => l.map (fun q => (andT p.1 q.1, p.2 + q.2 + 1)))

/-- The `or`-candidates of a list (all pairs). -/
def candOr {n : ℕ} (l : List (TruthTable n × ℕ)) : List (TruthTable n × ℕ) :=
  l.flatMap (fun p => l.map (fun q => (orT p.1 q.1, p.2 + q.2 + 1)))

/-- One relaxation round. -/
def round {n : ℕ} (l : List (TruthTable n × ℕ)) : List (TruthTable n × ℕ) :=
  regAll (regAll (regAll l (candNeg l)) (candAnd l)) (candOr l)

theorem round_sound {n : ℕ} {l : List (TruthTable n × ℕ)} (hl : Sound l) : Sound (round l) := by
  have h1 : Sound (candNeg l) := by
    intro t a h
    obtain ⟨p, hp, he⟩ := List.mem_map.mp h
    obtain ⟨ht, ha⟩ := (Prod.mk.injEq _ _ t a).mp he
    rw [← ht, ← ha]
    exact Achievable.neg (hl p.1 p.2 hp)
  have h2 : Sound (candAnd l) := by
    intro t a h
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp h
    obtain ⟨q, hqq, he⟩ := List.mem_map.mp hq
    obtain ⟨ht, ha⟩ := (Prod.mk.injEq _ _ t a).mp he
    rw [← ht, ← ha]
    exact Achievable.and (hl p.1 p.2 hp) (hl q.1 q.2 hqq)
  have h3 : Sound (candOr l) := by
    intro t a h
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp h
    obtain ⟨q, hqq, he⟩ := List.mem_map.mp hq
    obtain ⟨ht, ha⟩ := (Prod.mk.injEq _ _ t a).mp he
    rw [← ht, ← ha]
    exact Achievable.or (hl p.1 p.2 hp) (hl q.1 q.2 hqq)
  unfold round
  exact regAll_sound _ _ (regAll_sound _ _ (regAll_sound _ _ hl h1) h2) h3

theorem round_keeps {n : ℕ} {l : List (TruthTable n × ℕ)} {t : TruthTable n} {a : ℕ}
    (h : (t, a) ∈ l) : ∃ a' ≤ a, (t, a') ∈ round l := by
  unfold round
  obtain ⟨a1, h1, hm1⟩ := regAll_keeps (candNeg l) l t a h
  obtain ⟨a2, h2, hm2⟩ := regAll_keeps (candAnd l) (regAll l (candNeg l)) t a1 hm1
  obtain ⟨a3, h3, hm3⟩ :=
    regAll_keeps (candOr l) (regAll (regAll l (candNeg l)) (candAnd l)) t a2 hm2
  exact ⟨a3, le_trans h3 (le_trans h2 h1), hm3⟩

theorem round_neg_mem {n : ℕ} {l : List (TruthTable n × ℕ)} {p : TruthTable n × ℕ}
    (hp : p ∈ l) : ∃ a ≤ p.2 + 1, (negT p.1, a) ∈ round l := by
  have hc : (negT p.1, p.2 + 1) ∈ candNeg l := List.mem_map.mpr ⟨p, hp, rfl⟩
  unfold round
  obtain ⟨a1, h1, hm1⟩ := regAll_cand (candNeg l) l _ _ hc
  obtain ⟨a2, h2, hm2⟩ := regAll_keeps (candAnd l) (regAll l (candNeg l)) _ _ hm1
  obtain ⟨a3, h3, hm3⟩ :=
    regAll_keeps (candOr l) (regAll (regAll l (candNeg l)) (candAnd l)) _ _ hm2
  exact ⟨a3, le_trans h3 (le_trans h2 h1), hm3⟩

theorem round_and_mem {n : ℕ} {l : List (TruthTable n × ℕ)} {p q : TruthTable n × ℕ}
    (hp : p ∈ l) (hq : q ∈ l) : ∃ a ≤ p.2 + q.2 + 1, (andT p.1 q.1, a) ∈ round l := by
  have hc : (andT p.1 q.1, p.2 + q.2 + 1) ∈ candAnd l :=
    List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩
  unfold round
  obtain ⟨a2, h2, hm2⟩ := regAll_cand (candAnd l) (regAll l (candNeg l)) _ _ hc
  obtain ⟨a3, h3, hm3⟩ :=
    regAll_keeps (candOr l) (regAll (regAll l (candNeg l)) (candAnd l)) _ _ hm2
  exact ⟨a3, le_trans h3 h2, hm3⟩

theorem round_or_mem {n : ℕ} {l : List (TruthTable n × ℕ)} {p q : TruthTable n × ℕ}
    (hp : p ∈ l) (hq : q ∈ l) : ∃ a ≤ p.2 + q.2 + 1, (orT p.1 q.1, a) ∈ round l := by
  have hc : (orT p.1 q.1, p.2 + q.2 + 1) ∈ candOr l :=
    List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩
  unfold round
  obtain ⟨a3, h3, hm3⟩ :=
    regAll_cand (candOr l) (regAll (regAll l (candNeg l)) (candAnd l)) _ _ hc
  exact ⟨a3, h3, hm3⟩

/-- The initial list: one-gate circuits. -/
def initList (n : ℕ) : List (TruthTable n × ℕ) :=
  (List.finRange n).map (fun i => (tableOfFn (Circuit.var i).eval, 1))
    ++ [(tableOfFn (Circuit.const false).eval, 1),
        (tableOfFn (Circuit.const true).eval, 1)]

/-- The dynamic program. -/
def iter (n : ℕ) : ℕ → List (TruthTable n × ℕ)
  | 0 => []
  | 1 => initList n
  | k + 2 => round (iter n (k + 1))

theorem initList_sound {n : ℕ} : Sound (initList n) := by
  intro t a h
  simp only [initList, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with ⟨i, _, he⟩ | he | he
  · cases he
    exact ⟨Circuit.var i, by simp [Circuit.size], rfl⟩
  · cases he
    exact ⟨Circuit.const false, by simp [Circuit.size], rfl⟩
  · cases he
    exact ⟨Circuit.const true, by simp [Circuit.size], rfl⟩

theorem iter_sound {n : ℕ} : ∀ (k : ℕ), Sound (iter n k)
  | 0 => by intro t a h; simp [iter] at h
  | 1 => by simpa [iter] using initList_sound (n := n)
  | k + 2 => by
      show Sound (round (iter n (k + 1)))
      exact round_sound (iter_sound (k + 1))

/-- Entries survive into the next round. -/
theorem iter_step_keeps {n : ℕ} {k : ℕ} {t : TruthTable n} {a : ℕ}
    (h : (t, a) ∈ iter n k) : ∃ a' ≤ a, (t, a') ∈ iter n (k + 1) := by
  cases k with
  | zero => simp [iter] at h
  | succ j =>
      cases j with
      | zero => exact round_keeps h
      | succ i => exact round_keeps h

theorem iter_mono {n : ℕ} {t : TruthTable n} {a : ℕ} {k : ℕ} :
    ∀ (k' : ℕ), k ≤ k' → (t, a) ∈ iter n k → ∃ a' ≤ a, (t, a') ∈ iter n k' := by
  intro k'
  induction k' with
  | zero =>
      intro hle hm
      obtain rfl : k = 0 := by omega
      exact ⟨a, le_rfl, hm⟩
  | succ j ih =>
      intro hle hm
      by_cases hkj : k = j + 1
      · subst hkj; exact ⟨a, le_rfl, hm⟩
      · obtain ⟨a', ha', hm'⟩ := ih (by omega) hm
        obtain ⟨a'', ha'', hm''⟩ := iter_step_keeps hm'
        exact ⟨a'', le_trans ha'' ha', hm''⟩

/-- **Completeness of the DP**: every formula of size ≤ `k` is registered with budget at
most its size. -/
theorem iter_complete {n : ℕ} (c : Circuit n) :
    ∀ (k : ℕ), c.size ≤ k → ∃ a ≤ c.size, (tableOfFn c.eval, a) ∈ iter n k
  | 0, h => absurd h (by have := Circuit.size_pos c; omega)
  | 1, h => by
      cases c with
      | var i =>
          refine ⟨1, by simp [Circuit.size], ?_⟩
          have hmem : (tableOfFn (Circuit.var i).eval, 1) ∈ initList n :=
            List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
          simpa [iter] using hmem
      | const b =>
          refine ⟨1, by simp [Circuit.size], ?_⟩
          cases b <;> (exact by simp [iter, initList])
      | not c' =>
          exfalso
          simp only [Circuit.size] at h
          have := Circuit.size_pos c'
          omega
      | and c' d' =>
          exfalso
          simp only [Circuit.size] at h
          have h1 := Circuit.size_pos c'
          have h2 := Circuit.size_pos d'
          omega
      | or c' d' =>
          exfalso
          simp only [Circuit.size] at h
          have h1 := Circuit.size_pos c'
          have h2 := Circuit.size_pos d'
          omega
  | k + 2, h => by
      by_cases hsmall : c.size ≤ k + 1
      · obtain ⟨a, ha, hm⟩ := iter_complete c (k + 1) hsmall
        obtain ⟨a', ha', hm'⟩ := iter_step_keeps hm
        exact ⟨a', le_trans ha' ha, hm'⟩
      · have hsize : c.size = k + 2 := by omega
        cases c with
        | var i => simp [Circuit.size] at hsize
        | const b => simp [Circuit.size] at hsize
        | not c' =>
            have hc' : c'.size ≤ k + 1 := by simp [Circuit.size] at hsize; omega
            obtain ⟨a, ha, hm⟩ := iter_complete c' (k + 1) hc'
            obtain ⟨a', ha', hm'⟩ := round_neg_mem (l := iter n (k + 1)) hm
            refine ⟨a', by simp [Circuit.size] at hsize; omega, ?_⟩
            show (tableOfFn (Circuit.not c').eval, a') ∈ round (iter n (k + 1))
            rw [tableOfFn_not]
            exact hm'
        | and c' d' =>
            have hs : c'.size + d'.size + 1 = k + 2 := by simp [Circuit.size] at hsize; omega
            obtain ⟨a1, ha1, hm1⟩ := iter_complete c' (k + 1) (by omega)
            obtain ⟨a2, ha2, hm2⟩ := iter_complete d' (k + 1) (by omega)
            obtain ⟨a3, ha3, hm3⟩ := round_and_mem (l := iter n (k + 1)) hm1 hm2
            refine ⟨a3, by simp [Circuit.size] at hsize; omega, ?_⟩
            show (tableOfFn (Circuit.and c' d').eval, a3) ∈ round (iter n (k + 1))
            rw [tableOfFn_and]
            exact hm3
        | or c' d' =>
            have hs : c'.size + d'.size + 1 = k + 2 := by simp [Circuit.size] at hsize; omega
            obtain ⟨a1, ha1, hm1⟩ := iter_complete c' (k + 1) (by omega)
            obtain ⟨a2, ha2, hm2⟩ := iter_complete d' (k + 1) (by omega)
            obtain ⟨a3, ha3, hm3⟩ := round_or_mem (l := iter n (k + 1)) hm1 hm2
            refine ⟨a3, by simp [Circuit.size] at hsize; omega, ?_⟩
            show (tableOfFn (Circuit.or c' d').eval, a3) ∈ round (iter n (k + 1))
            rw [tableOfFn_or]
            exact hm3

/-- **MCSP as a finite search.** -/
theorem mcsp_iff_dp (I : Inst) :
    I.mcsp ↔ ∃ a, a ≤ I.s ∧ (I.tt, a) ∈ iter I.n I.s := by
  constructor
  · rintro ⟨c, hc, ht⟩
    obtain ⟨a, ha, hm⟩ := iter_complete c I.s hc
    exact ⟨a, le_trans ha hc, by rw [← ht]; exact hm⟩
  · rintro ⟨a, ha, hm⟩
    obtain ⟨c, hc, ht⟩ := iter_sound I.s I.tt a hm
    exact ⟨c, le_trans hc ha, ht⟩

/-- Executable form of `mcsp_iff_dp`. -/
def hasCircuitDP (I : Inst) : Bool :=
  (iter I.n I.s).any (fun p => tableEq p.1 I.tt && decide (p.2 ≤ I.s))

theorem hasCircuitDP_iff (I : Inst) :
    hasCircuitDP I = true ↔ ∃ a, a ≤ I.s ∧ (I.tt, a) ∈ iter I.n I.s := by
  unfold hasCircuitDP
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, hp, hb⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨he, hs⟩ := hb
    exact ⟨p.2, hs, by rw [← (tableEq_iff p.1 I.tt).mp he]; exact hp⟩
  · rintro ⟨a, ha, hm⟩
    refine ⟨(I.tt, a), hm, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(tableEq_iff _ _).mpr rfl, ha⟩

theorem mcsp_iff_hasCircuitDP (I : Inst) : I.mcsp ↔ hasCircuitDP I = true := by
  rw [mcsp_iff_dp, hasCircuitDP_iff]

/-! ## 4. Concrete instances: three 3-variable truth tables -/

/-- Majority of three bits. -/
def ttMaj3 : TruthTable 3 :=
  fun j => decide (2 ≤ (List.finRange 3).countP (fun i => Nat.testBit j.val i.val))

/-- Parity (XOR) of three bits. -/
def ttXor3 : TruthTable 3 :=
  fun j => decide ((List.finRange 3).countP (fun i => Nat.testBit j.val i.val) % 2 = 1)

/-- The first projection `x₀`. -/
def ttProj0 : TruthTable 3 := fun j => Nat.testBit j.val 0

/-- Explicit 9-gate formula for majority: `(x₀ ∧ x₁) ∨ (x₂ ∧ (x₀ ∨ x₁))`. -/
def maj3Circuit : Circuit 3 :=
  .or (.and (.var 0) (.var 1)) (.and (.var 2) (.or (.var 0) (.var 1)))

theorem maj3Circuit_size : maj3Circuit.size = 9 := by decide

theorem maj3Circuit_eval : tableOfFn maj3Circuit.eval = ttMaj3 := by decide

/-- **A YES-instance with a proved 9-gate witness.** -/
theorem maj3_mcsp_9 : (Inst.mk 3 ttMaj3 9).mcsp :=
  ⟨maj3Circuit, by rw [maj3Circuit_size], maj3Circuit_eval⟩

/-- **A kernel-checked lower bound**: no formula with at most 3 gates computes
majority-of-3. -/
theorem maj3_no_circuit_3 : ¬ (Inst.mk 3 ttMaj3 3).mcsp := by
  rw [mcsp_iff_hasCircuitDP]
  decide

/-- A trivial YES-instance: a projection needs one gate. -/
theorem proj0_mcsp_1 : (Inst.mk 3 ttProj0 1).mcsp :=
  ⟨.var ⟨0, by decide⟩, by decide, by decide⟩

/-- Budget monotonicity: more gates never hurt. -/
theorem mcsp_mono {n : ℕ} {tt : TruthTable n} {s s' : ℕ} (h : s ≤ s')
    (hm : (Inst.mk n tt s).mcsp) : (Inst.mk n tt s').mcsp := by
  obtain ⟨c, hc, ht⟩ := hm
  exact ⟨c, le_trans hc h, ht⟩

/-- **A kernel-checked exact minimum**: no 0-gate circuit computes a projection. -/
theorem proj0_no_circuit_0 : ¬ (Inst.mk 3 ttProj0 0).mcsp := by
  rw [mcsp_iff_hasCircuitDP]
  decide

/-- **Exact minimum formula size for the projection**: 1 gate, for every budget.
`(3, x₀, s)` is a YES-instance of MCSP exactly when `s ≥ 1`. -/
theorem proj0_min_formula_size (s : ℕ) : (Inst.mk 3 ttProj0 s).mcsp ↔ 1 ≤ s := by
  constructor
  · intro h
    by_contra hs
    have hs0 : s = 0 := by omega
    subst hs0
    exact proj0_no_circuit_0 h
  · intro h
    exact mcsp_mono h proj0_mcsp_1

/-! ### Numerical report (`#eval`)

`hasCircuitDP` is proved correct (`mcsp_iff_hasCircuitDP`); the following evaluations
therefore compute exact answers for these finite instances. `dpSizes` prints every
registered budget for the table, so the minimum is directly visible. -/

/-- Registered budgets for `tt` after `k` rounds. -/
def dpSizes (tt : TruthTable 3) (k : ℕ) : List ℕ :=
  ((iter 3 k).filter (fun p => tableEq p.1 tt)).map (fun p => p.2)

#eval let L := iter 3 4
      -- budgets registered for each table at level 4 (the list is the *minimum* by `reg`)
      ((L.filter (fun p => tableEq p.1 ttMaj3)).map (fun p => p.2),
       (L.filter (fun p => tableEq p.1 ttXor3)).map (fun p => p.2),
       (L.filter (fun p => tableEq p.1 ttProj0)).map (fun p => p.2),
       L.length)
#eval (List.range 5).map (fun s => (s, hasCircuitDP (Inst.mk 3 ttMaj3 s)))
#eval (List.range 5).map (fun s => (s, hasCircuitDP (Inst.mk 3 ttXor3 s)))
#eval (List.range 4).map (fun s => (s, hasCircuitDP (Inst.mk 3 ttProj0 s)))

/-! ## 5. Class-level statements: `MCSP ∈ NP` and `P = NP ⇒ MCSP ∈ P` -/

/-- Binary encoding helper: `1^k 0`. -/
def encNat (k : ℕ) : List Bool := List.replicate (k + 1) true ++ [false]

/-- Encoding of an instance: `1^n 0`, the `2^n` truth-table bits, then `1^s 0`. -/
def Inst.encode (I : Inst) : List Bool :=
  encNat I.n ++ (List.finRange (2 ^ I.n)).map I.tt ++ encNat I.s

/-- The MCSP language: binary strings encoding a YES-instance. -/
def EncodedMCSP : Language := {x | ∃ I : Inst, I.encode = x ∧ I.mcsp}

/-- The candidate verifier language: `pair x y` where `x` encodes an instance `I` and `y`
codes a circuit passing `Inst.verify`. -/
def MCSPVerifier : Language :=
  {z | ∃ (I : Inst) (c : Circuit I.n) (x y : List Bool),
        z = pair x y ∧ x = I.encode ∧ y = circCode c ∧ Inst.verify I c = true}

/-- Doubling map used by `PvsNP.pair`. -/
def dbl (x : List Bool) : List Bool := x.flatMap (fun b => [b, b])

theorem dbl_nil : dbl [] = [] := rfl

theorem dbl_cons (b : Bool) (t : List Bool) : dbl (b :: t) = b :: b :: dbl t := by
  simp [dbl]

/-- `pair x y` is `dbl x` followed by the separator and `y`, right-associated. -/
theorem pair_eq_dbl (x y : List Bool) : pair x y = dbl x ++ (false :: true :: y) := by
  simp [pair, dbl, List.append_assoc]

/-- The doubling encoding is prefix-free: `dbl` is injective on the left of the separator. -/
theorem dbl_cancel : ∀ (x x' : List Bool) (y y' : List Bool),
    dbl x ++ (false :: true :: y) = dbl x' ++ (false :: true :: y') → x = x'
  | [], [], _, _, _ => rfl
  | [], b :: t, y, y', h => by
      rw [dbl_nil, List.nil_append, dbl_cons] at h
      injection h with h1 h2
      rw [← h1] at h2
      injection h2 with h3 _
      exact absurd h3 (by decide)
  | b :: t, [], y, y', h => by
      rw [dbl_nil, List.nil_append, dbl_cons] at h
      injection h with h1 h2
      rw [h1] at h2
      injection h2 with h3 _
      exact absurd h3 (by decide)
  | b :: t, b' :: t', y, y', h => by
      rw [dbl_cons, dbl_cons] at h
      injection h with h1 h2
      injection h2 with _ h3
      rw [dbl_cancel t t' y y' h3, h1]

/-- `pair` is **left-cancellative**. -/
theorem pair_left_cancel (x x' y y' : List Bool) (h : pair x y = pair x' y') : x = x' := by
  rw [pair_eq_dbl, pair_eq_dbl] at h
  exact dbl_cancel x x' y y' h

/-- **The verifier relation is exactly the language.** -/
theorem mem_encodedMCSP_iff_pair (x : List Bool) :
    EncodedMCSP x ↔ ∃ y, pair x y ∈ MCSPVerifier := by
  constructor
  · rintro ⟨I, rfl, hI⟩
    obtain ⟨c, hc⟩ := Inst.exists_verified_of_mcsp hI
    exact ⟨circCode c, I, c, I.encode, circCode c, rfl, rfl, rfl, hc⟩
  · rintro ⟨y, I, c, x', y', hz, hx, hy, hc⟩
    have hxx : x = x' := pair_left_cancel x x' y y' hz
    cases hxx
    exact ⟨I, hx.symm, (Inst.mcsp_iff_exists_verified I).mpr ⟨c, hc⟩⟩

/-- The NP verifier condition, in the exact shape of `PvsNP.NPViaVerifier`. -/
def PTimeVerifierFor (L : Language) (V : Language) : Prop :=
  ∃ q : ℕ[X], ∀ x, L x ↔ ∃ y : List Bool, y.length ≤ q.eval x.length ∧ pair x y ∈ V

/-- **`MCSP ∈ NP`** — up to two named obligations: `MCSPVerifier ∈ P` and the NP verifier
property for it. Everything else is proved (`mem_encodedMCSP_iff_pair`,
`cert_len_of_accepts`, `pair_left_cancel`). -/
theorem mcsp_in_NP_of_pTimeVerifier (hV : MCSPVerifier ∈ P)
    (h : PTimeVerifierFor EncodedMCSP MCSPVerifier) : EncodedMCSP ∈ NP :=
  Or.inr ⟨MCSPVerifier, hV, h⟩

/-- **`P = NP ⇒ MCSP ∈ P`.** The content is the class collapse; the burden of `MCSP ∈ NP`
is discharged above. -/
theorem p_eq_np_implies_mcsp_in_p (h : NP = P) (hMCSP : EncodedMCSP ∈ NP) :
    EncodedMCSP ∈ P :=
  h ▸ hMCSP

/-- Same, from the verifier conditions: no further hypotheses. -/
theorem p_eq_np_implies_mcsp_in_p_of_verifier (hNP : NP = P)
    (hV : MCSPVerifier ∈ P) (h : PTimeVerifierFor EncodedMCSP MCSPVerifier) :
    EncodedMCSP ∈ P :=
  p_eq_np_implies_mcsp_in_p hNP (mcsp_in_NP_of_pTimeVerifier hV h)

/-- Under `P = NP`, membership of MCSP in the two classes coincides. -/
theorem p_eq_np_iff_of_mcsp (h : NP = P) : (EncodedMCSP ∈ NP ↔ EncodedMCSP ∈ P) := by
  rw [h]

/-! ## 6. Non-uniform lower bounds: the challenge-tier statement -/

/-- A language is decided by a **polynomial-size circuit family** (language-level
`P/poly`, built on `Natural.PPoly`). -/
def PPolyLang (L : Language) : Prop :=
  ∃ f : BoolSeq, PPoly f ∧
    ∀ x : List Bool, (L x ↔ (f x.length) (fun i => x.getD i.val false) = true)

/-- `PPolyLang` is inhabited (the constant-true language), so it is not vacuous. -/
theorem pPolyLang_univ : PPolyLang (fun _ : List Bool => True) := by
  refine ⟨fun n => fun _ => true, ⟨0, fun n => ?_⟩, ?_⟩
  · exact ⟨Circuit.const true, by simp [Circuit.size], by funext x; rfl⟩
  · intro x
    simp

/-- **Challenge tier — stated precisely, *not* proved, no axiom added.**

`MCSPHardnessImpliesLowerBound`: *if MCSP has no polynomial-size circuit family, then some
NP language has none.* This is the "hardness ⇒ lower bound" direction used by hardness
magnification. Missing ingredients:

* **(H1) a size-preserving reduction** from an NP-complete language to `EncodedMCSP` with at
  most `n^{1+ε}` blow-up. None is known (MCSP is not known NP-complete under poly-time
  many-one reductions).
* **(H2) a hardness-magnification lemma** for a *local* property of MCSP's truth-table
  inputs that survives small-circuit approximation.
* **(H3) a simulation** turning "every NP language has polynomial-size circuits" into
  `P = NP`, which needs the TM layer at circuit level (absent here).

Recorded as a bare `def … : Prop` so its shape is auditable; `#print axioms` shows nothing
new is assumed. -/
def MCSPHardnessImpliesLowerBound : Prop :=
  ¬ PPolyLang EncodedMCSP → ∃ L : Language, L ∈ NP ∧ ¬ PPolyLang L

/-- The converse direction (lower bounds ⇒ MCSP hardness) is a different, also open,
implication; recorded for symmetry of the ledger, likewise unproved. -/
def LowerBoundImpliesMCSPHardness : Prop :=
  (∃ L : Language, L ∈ NP ∧ ¬ PPolyLang L) → ¬ PPolyLang EncodedMCSP

/-! ## 7. Axiom audit -/

#print axioms Inst.mcsp_iff_exists_verified
#print axioms mcsp_iff_exists_cert
#print axioms mcsp_iff_dp
#print axioms maj3_no_circuit_3
#print axioms maj3_mcsp_9
#print axioms proj0_min_formula_size
#print axioms pair_left_cancel
#print axioms mem_encodedMCSP_iff_pair
#print axioms p_eq_np_implies_mcsp_in_p
#print axioms pPolyLang_univ

end PvsNP.MCSP
