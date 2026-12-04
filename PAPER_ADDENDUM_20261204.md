# Addendum, 2026-12-04: Caliber Corrections and Five Machine-Checked Layers

Technical addendum to `PAPER_DRAFT.md`. Artifact `p-vs-np-lean`, Lean 4, toolchain `leanprover/lean4:v4.35.0`, tree at commit `c7bb436`. This document does not replace the draft and does not edit it. It records five corrections and additions, each stated at the strength the kernel actually supports. Every Lean name below was read from the source file named beside it. Names not in the artifact are marked `not formalized` and are never used as if they were theorems.

The addendum exists because the earlier draft used the token "P/poly" in places where the artifact only had a formula-tree model, and because two conditional routes needed their hypotheses audited rather than quoted. Section 1 is the correction that forces a re-reading of earlier claims. Sections 2 to 5 are the layers that survive the correction, written at their true caliber. Section 6 states what this document does not claim.

## 1. Caliber correction: `PPoly` is a formula tree, `PPolyDag` is P/poly

The definition used throughout the early development is in `PvsNP/NaturalProofs.lean`:

```lean
def HasCircuitOfSize (f : BoolFn n) (s : ℕ) : Prop := ∃ c : Circuit n, c.size ≤ s ∧ c.eval = f
def PPoly : Set BoolSeq := {f | ∃ k, ∀ n, HasCircuitOfSize (f n) (n^k + k)}
```

The `Circuit` in that definition is a formula tree. The constructor for a binary gate is `and c d` and it duplicates both subtrees; there is no sharing of a computed value between two consumers. A polynomial-size formula, by the Spira balancing lemma, is exactly a function in NC¹. It is not a polynomial-size circuit family in the P/poly sense. The two classes coincide only if NC¹ equals P/poly, which is open. Therefore every theorem in the artifact whose statement quantifies over `PPoly` is a theorem about NC¹, and the phrase "P/poly" in those statements was wrong by one caliber.

The corrected object is in `PvsNP/PPolyDag.lean`:

```lean
def PPolyDag : Set PvsNP.Natural.BoolSeq :=
  {f | ∃ k : ℕ, ∀ n, HasDagCircuitOfSize (f n) (n ^ k + k)}
```

Here `HasDagCircuitOfSize` is the DAG predicate from `PvsNP/DagModel.lean`, where a gate may read any earlier gate, so sharing is available and fan-out is free. This is the standard P/poly definition.

One direction is machine-checked, with the size unchanged:

```lean
theorem PPoly_subset_PPolyDag : PvsNP.Natural.PPoly ⊆ PPolyDag
```

The proof maps a formula to a DAG by `DagBridge.ofCircuit` and rewrites the size with `DagBridge.size_ofCircuit`, so the polynomial `n^k + k` is literally the same on both sides. No constant is lost.

The converse, `PPolyDag ⊆ PPoly`, is `not formalized`, and the module header is explicit that it must not be assumed. Unfolding a shared DAG into a tree can cost an exponential blowup, and the implication would prove NC¹ = P/poly. The header records this as a comment rather than a theorem precisely so that no downstream proof can consume it by accident.

The consequence for the draft is a reading rule, not a repair. Any sentence of the form "the natural proofs counting statement applies to P/poly" must be restated with `PPolyDag` before it is quoted, and until that restatement is done the sentence is a claim about NC¹. The same rule applies to the easy witness layer, which is why Section 3 and `PvsNP/EasyWitnessDag.lean` use `PPolyDag` in the covering hypothesis. The old results are not false. They are weaker than their labels.

## 2. The monotone model, and how far the lower bound actually reaches

The monotone development in `PvsNP/Monotone.lean` is a formula-tree model without negation. `MCirc n` has variables, one constant gate `constT`, and binary `and` and `or`; there is no `not`. Three structural lemmas carry the whole section.

```lean
theorem dep_card_le (c : MCirc n) : c.dep.card ≤ c.size
theorem eval_congr (c : MCirc n) {x y : Fin n → Bool}
    (h : ∀ j ∈ c.dep, x j = y j) : c.eval x = c.eval y
theorem eval_mono (c : MCirc n) {x y : Fin n → Bool} (h : PointLe x y) :
    c.eval x = true → c.eval y = true
```

`dep` is the set of variables actually read. `dep_card_le` is the counting pivot: a circuit of size `s` depends on at most `s` variables. `eval_congr` says agreement on the dependency set forces agreement on the output, and the header notes that it fails once a `not` gate is added; that failure is exactly where monotonicity enters. `eval_mono` is the pointwise monotonicity of the gate, with `PointLe x y` meaning every true coordinate of `x` is true in `y`.

The linear lower bound is then a two-line consequence:

```lean
theorem or_lower_bound (c : MCirc n) (h : ∀ x, c.eval x = anyTrue x) : n ≤ c.size
```

If a monotone circuit computes the `n`-ary OR, its dependency set must be all of `Fin n`, because dropping a variable would make the all-false assignment and the singleton assignment indistinguishable. Combined with `dep_card_le`, size is at least `n`. A matching separation is proved for the non-monotone side:

```lean
theorem no_mono_circuit_xor : ¬ ∃ c : MCirc 2, ∀ x, c.eval x = xorFn x
```

The Razborov layer in `PvsNP/Razborov.lean` supplies the combinatorial machinery in four tiers. The sunflower alternative is `k_disjoint_or_hitting`: for a family of `k`-subsets, either there are `k` pairwise disjoint members, or there is a hitting set of size at most `k * (k - 1)`. The approximation layer is `approxEval_sound` (a `k`-approximation of a DNF implies the DNF), with the non-vacuous instance `approxEval_one` showing that at `k = 1` approximation and evaluation are equivalent. The size accounting is `circ_approx_size_le`, which bounds the number of approximation terms by `(2 ^ c.size).choose k`; for fixed `k` this is polynomial in `2 ^ size`. The error accounting is `prob_error_le`, a union bound over terms with the exact term probability, and `expect_num_terms`, the double count that produces the same sum as an expectation.

The lower bound that comes out is small and is stated as such:

```lean
theorem clique_lower_bound (c : MCirc 6) (hc : ∀ x, c.eval x = hasTriangle x) : 6 ≤ c.size
theorem clique_size_sandwich :
    (∀ c : MCirc 6, (∀ x, c.eval x = hasTriangle x) → 6 ≤ c.size) ∧
      ∃ c : MCirc 6, (∀ x, c.eval x = hasTriangle x) ∧ c.size = 23
```

The language is CLIQUE₃ on `K₄`, six edge variables, so the bound `6` is exactly the number of edges, and the explicit circuit of size `23` closes the sandwich. This is a linear bound on one fixed instance, not a family bound.

Razborov's `n^{Ω(log n)}` bound is `not formalized`. Two ingredients are missing and both are named in the module header. First, the gate-level approximation size lemma, the one that keeps the approximating family polynomial across a gate of unbounded fan-in; the artifact has only the DNF-level count `(2 ^ size).choose k`. Second, the per-gate expectation decrease for the `k`-th order measure; the artifact has only a single-level union bound. The `k`-th order measure itself, with its monotone switch and its per-gate drift estimate, is `not formalized`. Without those two pieces the argument stops at the linear tier, and the addendum states that plainly rather than quoting the classical exponent.

## 3. The algorithm-to-lower-bound engine, and one vacuous ancestor

The Williams route is in `PvsNP/WilliamsEngine.lean`. Its input object is deliberately free of any conclusion:

```lean
structure CSATSolver (C : RouteWilliams3.CircuitClass) where
  sizeLimit : Nat → Nat
  decide : (n : Nat) → C.Circuit n → Bool
  time : (n : Nat) → C.Circuit n → Nat
  correct : ∀ (n : Nat) (c : C.Circuit n), C.size n c ≤ sizeLimit n →
    (decide n c = true ↔ RouteWilliams3.Satisfiable C n c)
  saving : ∀ (n : Nat) (c : C.Circuit n), C.size n c ≤ sizeLimit n →
    time n c ≤ 2 ^ n / n

def SavingAlgo (C : RouteWilliams3.CircuitClass) : Prop := Nonempty (CSATSolver C)
```

`correct` is soundness and completeness for the size-limited instances; `saving` is the sub-brute-force time bound `2^n / n`. Neither field mentions NEXP, negation, or a lower bound. The only quantitative content is the ratio.

The main theorem has the shape the task asked for, with six named interfaces:

```lean
theorem engine
    (C : RouteWilliams3.CircuitClass) (NT : (Nat → Nat) → RouteWilliams3.BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop) (c : Nat) (hc : 1 ≤ c)
    (Sew Sr : Nat → Nat) (N₀ : Nat)
    (hSaving : SavingAlgo C)
    (hSize : ∀ A : CSATSolver C, ∃ N : Nat, ∀ n : Nat, N ≤ n → Sr n ≤ A.sizeLimit (n ^ c))
    (hW : RouteWilliams3.WitnessSystem NT W)
    (hEW : RouteWilliams3.EasyWitnessCircuits C NT W (fun n => n ^ c) Sew)
    (hRed : RouteWilliams3.SuccinctRefutation C W (fun n => n ^ c) Sew Sr)
    (hFits : ∀ n : Nat, N₀ ≤ n → n + Sew n ≤ 2 ^ (n ^ c) / n ^ c)
    (hGuess : GuessAndSolveEv NT C (fun n => n ^ c))
    (hTier : NEXPTierGapEv NT) :
    ¬ RouteWilliams3.NEXPSubsetC NT C
```

So the slogan `SavingAlgo C → ¬ NEXP ⊆ C` is correct only after the interface list is made explicit: a witness system `hW`, the IKW easy witness lemma in circuit form `hEW`, succinct refutation `hRed`, a size fit `hSize`, a budget fit `hFits`, the guess-and-solve machine interface `hGuess`, and a nondeterministic tier gap `hTier`. Of these, `hSaving` and `hTier` carry the mathematical weight; `hEW`, `hRed`, `hGuess` and `hTier` are `not formalized` as theorems in this artifact. The engine is a reduction, not an unconditional lower bound, and the file header says so.

Two arithmetic facts make the interface non-vacuous on a real class. `saving_lt_two_pow` proves `2 ^ n / n < 2 ^ n` for `n ≥ 2`, so `2^n / n` is a genuine saving at every relevant size. `saving_unitClass` proves `SavingAlgo RouteWilliams3.unitClass` by an explicit solver on the constant-true circuit class, so the hypothesis is inhabited.

The ancestor theorem is a defect we found in our own work and it belongs in the record. `RouteWilliams3.williams_acc0` took as hypothesis

```lean
hFits : ∀ n : Nat, n + Sew n ≤ alg.time (n ^ c)
```

while its own `time_spec` field gives `alg.time 1 ≤ 2 ^ 1 / (1 + 2) ^ alg.saving`, which is `0` because `alg.saving` is positive. At `n = 1` the hypothesis therefore demands `1 + Sew 1 ≤ 0`. It is unsatisfiable. The theorem was vacuously true: a true implication with a false antecedent, carrying no content. The artifact now proves this as a theorem rather than leaving it in prose:

```lean
theorem williams_acc0_hFits_unsat {C : RouteWilliams3.CircuitClass}
    (alg : RouteWilliams3.ACCSATAlgorithm C) (c : Nat) (Sew : Nat → Nat) :
    ¬ (∀ n : Nat, n + Sew n ≤ alg.time (n ^ c))
```

The repair is a change of bound and a change of quantifier. The bound is `2 ^ n / n`, which at `n = 1` is `2` and admits the hypothesis. Every size condition is guarded by `N₀ ≤ n`, which is the standard asymptotic reading and also removes the small-`n` pathologies of `2^n / n < n`. The logical skeleton is the same forty lines; what changed is that it now consumes a satisfiable interface.

A third piece belongs here because the engine's `hTier` is a hierarchy statement. The artifact's machine-checked hierarchy fragment is

```lean
theorem dtime_strict_chain :
    DTIME (fun _ => 0) ⊂ DTIME (fun _ => 1) ∧ DTIME (fun _ => 1) ⊂ DTIME (fun _ => 2)
```

This is a strict chain for constant bounds, witnessed by concrete machines: `emptyTM` decides `{[]}` in one step, and `pairTM` decides the two-bit prefix language in two steps, with `Lpair_not_mem_dtime_one` proving the second inclusion strict. It is a real instance of the diagonal argument, not the general hierarchy theorem. The nondeterministic tier gap that `engine` needs is the interface `NEXPTierGapEv`, and the general theorem behind it is `not formalized`.

## 4. Meta-complexity and magnification

The magnification layer in `PvsNP/Magnification.lean` starts from a size ledger that is proved for every description:

```lean
theorem expand_size (S : SuccCirc) : (expand S).size = 2 ^ S.m
```

A succinct circuit `S` is an index width `m` plus a gate code, and `expand` produces one gate per `m`-bit index, so the explicit DAG has exactly `2 ^ m` gates. The `#eval` instances print `2`, `16` and `1024` gates for `m = 1`, `4` and `10`, and `size_le_two_pow` records the monotone corollary `S.m ≤ n → size ≤ 2 ^ n`. The gap between the description length and the explicit size is therefore a proved identity, not an estimate.

The decision problem is defined on descriptions, which is the NEXP shape:

```lean
def SuccinctSAT (S : SuccCirc) : Prop := ∃ x : Fin S.k → Bool, evalSucc S x = some true
```

The refutation side connects the saving algorithm to the ledger with a strict inequality against the gate count:

```lean
theorem refute_time_lt_gates (S : SuccCirc) {C : RouteWilliams3.CircuitClass}
    (A : WilliamsEngine.CSATSolver C) (hκ : 2 ≤ S.m)
    (cr : C.Circuit S.m) (hsz : C.size S.m cr ≤ A.sizeLimit S.m) :
    A.time S.m cr < (expand S).size
```

The proof rewrites `expand_size` and applies `solver_time_lt_two_pow`; the numeric witness `refute_budget_instance_three` records `2 ^ 3 / 3 < 2 ^ 3`, that is `2 < 8`. The counting machine behind the interface is `guessDesc`, whose acceptance condition is machine-checked in both directions:

```lean
theorem guessDesc_accepts_iff (m N : ℕ) (dec : Fin (2 ^ m) → Bool) :
    AcceptsWithin (guessDesc m N dec) (accSet N) [] (N + 1) ↔
      ∃ i : Fin (2 ^ m), dec i = true
```

So the guess-and-check envelope is not a black box: the machine guesses one of `2 ^ m` descriptions, evaluates the decider, and accepts exactly when some description is accepted.

The magnification statement itself is a target, not a theorem:

```lean
def MagnificationTarget (L : Language) (ε : ℕ) : Prop :=
  (∀ n, ¬ DagModel.HasDagCircuitOfSize (charFn L n) (n ^ (1 + ε))) → ¬ NPSubsetPPolyDag
```

It is a `def ... : Prop` whose body is the open implication from a weak lower bound at exponent `1 + ε` to `NP ⊄ P/poly`. No theorem in the artifact proves it. The conditional result that does exist is `magnification_of_mcsp`, which takes `hNP : L ∈ PvsNP.NP` and `hhard : ¬ LanguageInPPolyDag L` and concludes `¬ NPSubsetPPolyDag`; its `hNP` is one of the artifact's own listed obligations for MCSP. The negative direction `not_lang_ppoly_of_exp_hard` is fully checked: an exponential hardness hypothesis at every degree refutes `LanguageInPPolyDag`. Hardness magnification as a proposition is `not formalized`.

## 5. Proof complexity equivalence, and the exact gap

`PvsNP/ProofComplexityEquiv.lean` proves the two directions of the Cook-Krajicek equivalence at the abstraction level it has, and it isolates the one missing hypothesis.

Direction one needs no extra hypothesis beyond `NP = coNP`:

```lean
theorem NP_eq_coNP_implies_polysize (h : NP = coNP) : PolysizeProofSystem
```

It rewrites `NP` to `coNP` and feeds the unconditional `taut_in_coNP`. Direction two is a machine-checked construction, the verifier built from a proof system plus its length constant:

```lean
theorem NP_TAUT_of_polysize (h : PolysizeProofSystem) : NP TAUT
```

The verifier is `verifierOfProofSystem`; the witness is the pair (formula, proof), so the length bound is checked rather than assumed, and `verifierOfProofSystem_sound` supplies "accepted implies tautology". Composing the two gives

```lean
theorem NP_TAUT_iff_polysize : NP TAUT ↔ PolysizeProofSystem
```

The missing step is named as a definition:

```lean
def CookLevinTAUT : Prop := NP TAUT → ∀ L : Language, coNP L → NP L
```

That is, `TAUT ∈ NP` implies `coNP ⊆ NP`. It is `not formalized`. With it, `NP_eq_coNP_of_CookLevin` and `proof_system_iff_NP_eq_coNP` close the equivalence, so the gap is exactly one named external fact: `TAUT` is coNP-complete together with closure of NP under polynomial-time reductions.

The artifact also proves why that gap cannot be closed inside this abstraction, and this is the most useful negative result in the file. `polysize_unconditional` proves `PolysizeProofSystem` with no hypothesis, using `enumSystem`, whose checker enumerates `2 ^ p` assignments. Consequently `NP_TAUT_unconditional` proves `NP TAUT` with no hypothesis. If `CookLevinTAUT` were also available, `NP_eq_coNP_of_CookLevin_unconditional` would give `NP = coNP`. Since `NP = coNP` is not a theorem, the honest reading is that `PolyBounded` does not encode polynomial-time checkability, and the `NP` of this abstraction is strictly larger than the real one. The formal statement of the equivalence is therefore correct as a shape and unusable as a result until a time-bounded checker is added. The time model itself is `not formalized`.

A structural companion sits in the same artifact and is worth recording at its true strength. `PvsNP/Ladner.lean` proves the padding direction

```lean
theorem padded_P_imp (hclosed : ∀ {A B : Language}, Reduces A B → B ∈ P → A ∈ P)
    {L : Language} {m : ℕ} (h : PolyComputable (fun x => pad x m))
    (hp : padded L m ∈ P) : L ∈ P
```

and reduces the theorem to one isolated obligation:

```lean
def LadnerStep : Prop :=
  ∀ L : Language, L ∈ NP → L ∉ P →
    ∃ L' : Language, L' ∈ NP ∧ L' ∉ P ∧ ¬ Complete NP L'

theorem exists_np_not_p (h : P ≠ NP) : ∃ L : Language, L ∈ NP ∧ L ∉ P
theorem ladner_of_step (hstep : LadnerStep) (h : P ≠ NP) :
    ∃ L' : Language, L' ∈ NP ∧ L' ∉ P ∧ ¬ Complete NP L'
```

`padded_P_imp` is conditional on closure of P under reductions, and `MachineObligations` lists five such facts (poly-time computability of `pad` and `unpadM`, closure of P under reductions, transitivity of reductions, closure of NP under padding), none of which is proved. `LadnerStep`, the lazy diagonalization that picks the padding length against the `m`-th machine, is `not formalized`. The value here is that the padding arithmetic is exact: `pad [true,false] 2` has length `15` and `unpad` recovers the exponent `9`, both by `decide`. The theorem is a shape with a measured instance, not Ladner's theorem.

## 6. What this addendum does not claim

First, it does not claim any result about P/poly. Every statement that quantifies over `PvsNP.Natural.PPoly` is a statement about NC¹, and the only P/poly statements the artifact supports are the ones phrased with `PPolyDag`, of which the checked ones are the inclusion `PPoly_subset_PPolyDag`, the covering hypothesis of `hsmall_of_ppoly`, and the conditional `easy_witness_of_ppoly`. The converse inclusion is not merely unproved, it is open.

Second, it does not claim Razborov's exponential monotone lower bound, nor any `n^{Ω(log n)}` bound for CLIQUE. The checked content is the dependency-set lemma, the linear OR bound, the DNF-level approximation counting, and the `K₄` instance where lower bound `6` and upper bound `23` are both proved. The `k`-th order measure and its per-gate drift are absent.

Third, it does not claim an unconditional Williams engine, a magnification theorem, or any separation. `engine` consumes seven named interfaces of which `hEW`, `hRed`, `hGuess` and `hTier` are unproved; `MagnificationTarget` is a definition; the proof complexity equivalence is blocked on `CookLevinTAUT` and on a time model that would make `PolyBounded` mean polynomial-time checkable. Nothing here proves P ≠ NP or NP ≠ coNP.

## Name index

Every name below was checked against the source tree by grep after this document was written. File paths are relative to the repository root.

| Name | File | Status |
|---|---|---|
| `PPoly` | `PvsNP/NaturalProofs.lean` | definition, formula tree |
| `HasCircuitOfSize` | `PvsNP/NaturalProofs.lean` | definition |
| `PPolyDag` | `PvsNP/PPolyDag.lean` | definition, DAG model |
| `PPoly_subset_PPolyDag` | `PvsNP/PPolyDag.lean` | theorem |
| `dep_card_le` | `PvsNP/Monotone.lean` | theorem |
| `eval_congr` | `PvsNP/Monotone.lean` | theorem |
| `eval_mono` | `PvsNP/Monotone.lean` | theorem |
| `or_lower_bound` | `PvsNP/Monotone.lean` | theorem |
| `no_mono_circuit_xor` | `PvsNP/Monotone.lean` | theorem |
| `k_disjoint_or_hitting` | `PvsNP/Razborov.lean` | theorem |
| `approxEval_sound` | `PvsNP/Razborov.lean` | theorem |
| `approxEval_one` | `PvsNP/Razborov.lean` | theorem |
| `circ_approx_size_le` | `PvsNP/Razborov.lean` | theorem |
| `prob_error_le` | `PvsNP/Razborov.lean` | theorem |
| `expect_num_terms` | `PvsNP/Razborov.lean` | theorem |
| `clique_lower_bound` | `PvsNP/Razborov.lean` | theorem |
| `clique_size_sandwich` | `PvsNP/Razborov.lean` | theorem |
| `CSATSolver` | `PvsNP/WilliamsEngine.lean` | structure |
| `SavingAlgo` | `PvsNP/WilliamsEngine.lean` | definition |
| `engine` | `PvsNP/WilliamsEngine.lean` | theorem, conditional |
| `williams_acc0_hFits_unsat` | `PvsNP/WilliamsEngine.lean` | theorem |
| `saving_lt_two_pow` | `PvsNP/WilliamsEngine.lean` | theorem |
| `saving_unitClass` | `PvsNP/WilliamsEngine.lean` | theorem |
| `hardwire` | `PvsNP/EasyWitnessDag.lean` | theorem |
| `hsmall_of_ppoly` | `PvsNP/EasyWitnessDag.lean` | theorem |
| `easy_witness_of_ppoly` | `PvsNP/EasyWitnessDag.lean` | theorem |
| `expand` | `PvsNP/Magnification.lean` | definition |
| `expand_size` | `PvsNP/Magnification.lean` | theorem |
| `SuccinctSAT` | `PvsNP/Magnification.lean` | definition |
| `MagnificationTarget` | `PvsNP/Magnification.lean` | definition, open target |
| `magnification_of_mcsp` | `PvsNP/Magnification.lean` | theorem, conditional |
| `guessDesc_accepts_iff` | `PvsNP/SuccinctRefute.lean` | theorem |
| `refute_time_lt_gates` | `PvsNP/SuccinctRefute.lean` | theorem |
| `NP_eq_coNP_implies_polysize` | `PvsNP/ProofComplexityEquiv.lean` | theorem |
| `NP_TAUT_of_polysize` | `PvsNP/ProofComplexityEquiv.lean` | theorem |
| `NP_TAUT_iff_polysize` | `PvsNP/ProofComplexityEquiv.lean` | theorem |
| `CookLevinTAUT` | `PvsNP/ProofComplexityEquiv.lean` | definition, gap |
| `polysize_unconditional` | `PvsNP/ProofComplexityEquiv.lean` | theorem |
| `NP_TAUT_unconditional` | `PvsNP/ProofComplexityEquiv.lean` | theorem |
| `dtime_strict_chain` | `PvsNP/TimeHierarchy.lean` | theorem |
| `padded_P_imp` | `PvsNP/Ladner.lean` | theorem, conditional |
| `LadnerStep` | `PvsNP/Ladner.lean` | definition, obligation |
| `exists_np_not_p` | `PvsNP/Ladner.lean` | theorem |
| `ladner_of_step` | `PvsNP/Ladner.lean` | theorem |
| `MachineObligations` | `PvsNP/Ladner.lean` | definition |

Method note. This addendum was written from source reading, not from a fresh build. Each module header records zero `sorry`, zero `admit` and no new axioms; that record was not independently re-run here. The numerical witnesses quoted (`6`, `23`, `2`, `16`, `1024`, `15`, `9`, `2 < 8`) are copied from theorem statements and `#eval` blocks in the files named, not recomputed.
