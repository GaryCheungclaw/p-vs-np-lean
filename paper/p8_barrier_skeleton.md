# A Machine-Checked Skeleton of the Natural Proofs Barrier

## Abstract

We formalize in Lean 4 the logical skeleton of the natural proofs barrier. Every step is machine-checked except one hypothesis: the existence of a pseudorandom function family with the stated circuit-size and advantage parameters. The development isolates that hypothesis in a single named predicate and proves that the remaining premises are jointly satisfiable at n = 2, so the implication is not vacuous. It also records a machine-checked refutation of an earlier cardinality formulation whose third premise is false for every realistic pseudorandom family. We do not break the barrier, we do not separate P from NP, and we claim no new lower bound.

## 1. Introduction

Barrier theorems are the standard tools of complexity theory. A barrier says that a family of proof techniques cannot establish a target separation. The natural proofs barrier of Razborov and Rudich is the canonical example: it explains why combinatorial lower-bound techniques cannot, without extra ideas, separate general circuits.

A barrier is itself a theorem, and can be formalized. The informal statement hides quantifier alternations and several notions, largeness, constructivity, and pseudorandomness, that behave differently once written down. Some turn out weaker than expected, and one natural formulation turns out unusable for a reason invisible on paper.

This paper reports a Lean 4 [dM21] development that formalizes the barrier at a fixed input length, checks the counting arguments, isolates the single unproven hypothesis, and documents one wrong turn. The subject is the shape of the statement: which premises are needed, which are false on the intended instances, and what remains open. The result is a complete implication with every link checked except one named hypothesis.

## 2. The finite setting

All objects live on a fixed layer. For a natural number n, `Fn n` is the type of Boolean functions on n bits, `(Fin n → Bool) → Bool`, with $2^{2^n}$ elements, recorded by `natCard_Fn`. Fixing n turns every statement into finite combinatorics and keeps the development short.

A property at layer n is a predicate on `Fn n`. Largeness is exact counting: `Large P ε` means that at least an ε fraction of all n-bit functions satisfy P. The definition uses `Nat.card` and composes with the counting lemmas. `SmallAt s n f` says that f has a circuit of size at most `s n`, reusing the repository's circuit predicate. Here size counts literals, following the repository's `sizeC`; this note uses no term-count measure. `UsefulAt s n P` says that no member of P has such a circuit.

Constructivity is the weak point, and the source marks it as such. `Constructive P` only asserts that some Boolean-valued decider agrees with P everywhere; it does not model running time. `constructive_trivial` proves that this predicate holds for every property in classical logic. This is a fact about the definition, recorded so that no later argument can treat it as an efficiency condition.

## 3. Why the straightforward cardinality statement fails

The counting core is `proto_barrier`: if P is large with parameter ε, if a finite set G lies entirely outside P, and if the cardinality of G exceeds $(1-\varepsilon)\cdot 2^{2^n}$, then False. The proof uses two facts: members plus non-members exhaust the space, `natCard_add_compl`, and a set inside the complement has cardinality at most the complement, `card_le_compl`. Each hypothesis is used and individually satisfiable.

As a barrier the lemma is unusable, and the formalization proves this. A pseudorandom family is a sequence of sets G_n. At layer n it contains one function, or polynomially many. `where_is_the_gap` shows that whenever `G.card` ≤ $2^n$ and n is at least 2, the cardinality premise is false. The proof compares $2\cdot 2^n = 2^{n+1}$ with $2^{2^n}$ and uses `succ_lt_two_pow`.

At n = 2 the space has 16 elements and the premise asks for more than 8 functions in G; a real family has one. The gap grows doubly exponentially. The statement measures the wrong quantity.

This section is the most useful part of the artifact. It is easy to present a barrier with a cardinality hypothesis, prove it, and move on. Formalization forces the question of whether the hypothesis can hold on the objects the barrier is about. Here it cannot, and the refutation is a short theorem with a concrete numerical instance. A checked negative result about a plausible formulation is worth more than a positive result about one that never applies.

A second diagnostic points the same way. `parity_large_not_useful` takes the property excluding the two-bit parity function and shows that it is large, with density 15/16 (the development checks the weaker largeness statement at 1/2, the exact density is recorded only as a remark), but not useful: the constant-true function belongs to it and has a circuit of size one. `large_not_useful_of_ne` generalizes this to "different from a fixed g". Largeness alone does not imply usefulness, and weak constructivity supplies nothing. The naive triple of largeness, usefulness, and constructivity is not realized by the obvious candidates.

## 4. The advantage version

The repair replaces cardinality of G with a distinguishing advantage. `density P` is the fraction of all n-bit functions satisfying P, `fracIn P G` is the fraction of members of G satisfying P, and `advAgainst P G` is the absolute difference. A decider for P is exactly a distinguisher between the uniform distribution and the uniform distribution on G.

`large_gives_advantage` says that if P is large with parameter ε and G lies entirely outside P, then ε is at most the advantage against G. Largeness gives density at least ε, membership outside gives the fraction inside G equal to zero, and the absolute difference is at least the difference. There is no hypothesis on the size of G. A single function suffices.

The comparison is machine-checked in `advantage_beats_cardinality`. Take P as "the all-zero value is true" and G as the singleton {constFalse}. The cardinality premise of `proto_barrier` is false by `where_is_the_gap`; the advantage lower bound of one half is true by `large_gives_advantage`; the exact value is one half by `adv_out0_constFalse_n2`. Same property, same G, one formulation fails and the other succeeds.

`barrier_advantage`: if δ is below ε, a PolyTime decider decides P, P is large, G lies outside P, and every PolyTime decider has advantage at most δ against G, then False. The last hypothesis is pseudorandomness. `barrier_not_vacuous` shows that at n = 2, δ = 1/4, ε = 1/2 every premise except pseudorandomness holds, and the computed advantage is exactly 1/2. The only failing premise is the intended one.

One hole remains. PolyTime is abstract because the repository has no API for polynomial-time Turing machines, so the formalization cannot state efficiency; it can only assume it. The gap is named `Gap_PolyTimeDecider` and is not proved, so a reader sees the exact assertion separating the skeleton from the real theorem.

## 5. The minimal gap

The next step removes the abstract efficiency predicate. `DecidedByCircuitSize s P` says that there exists a circuit D on $2^n$ inputs, of size at most s, such that evaluating D on the truth table of f returns true exactly when P holds of f. `decidedByCircuit_out0` checks that the property "the value at the all-zero input is true" is decided by a size-one circuit.

Pseudorandomness becomes `PRFExists s G δ`: every circuit of size at most `s n` has advantage at most δ against G. The elimination lemma `prf_kills_advantage_circuit` says that if P is decided by a circuit of size at most `s n` and `PRFExists` holds, then the advantage of P against G is at most δ.

The barrier is now `barrier_minimal_gap`: `PRFExists`, together with δ below ε, largeness of P, G outside P, and a size-s circuit deciding P, implies False. Exactly one hypothesis is unproven, namely pseudorandomness. Everything else is a definition or a checked lemma.

That hypothesis has a definite strength. `PRFExists_iff_forall_versionC` shows by reflexivity that `PRFExists` is the layerwise form of `VersionC`, the indistinguishability caliber: no small circuit separates the uniform distribution on functions from the uniform distribution on G. It is not the single-function caliber A and not the family caliber B. `versionB_iff_versionA` makes B and A equivalent, so B adds nothing, and `versionB_to_versionC` derives C from B by convexity. C does not imply A: `versionC_univ` shows that with G the whole function space the advantage is identically zero, so C holds for every nonnegative δ, while A is false at n = 2, s = 1, δ = 1/4. `prf_strength_table` records n = 2 and n = 3 at s = 1: for δ = 1/2, A, B and C on the full space all hold; for δ = 1/4, A and B fail while C on the full space holds.

`barrier_minimal_gap_nonvacuous` instantiates n = 2, ε = 1/2, s = 1 and exhibits a property and a set for which largeness, the outside condition, and size-one decidability all hold simultaneously. `prfExists_one` proves that `PRFExists` holds with δ = 1 for every family, so the hypothesis is not a disguised False. `not_prfExists_out0` shows that for the constant family `PRFExists` fails whenever δ is below one half, with the failure pinned to pseudorandomness. `no_free_lunch` states the contrapositive shape: the three structural premises imply the negation of `PRFExists`.

## 6. Three escapes

If the barrier applies, any separation attempt must give up something. `BarrierTriple` conjoins largeness, the outside condition, and size-bounded decidability. At n = 2 each conjunct can be dropped while the other two survive.

The SmallEscape route, `small_escape`, takes the singleton property {constFalse}. Its density is 1/16, so it is not large at ε = 1/2, while {constTrue} still lies outside it. `small_escape_breaks` confirms that `BarrierTriple` fails for every size bound.

The NonConstructiveEscape route, `nonconstructive_escape`, takes `Pxor` on two-bit inputs, which holds when truth-table entries zero and one differ. Half of the 16 functions satisfy it, so it is large at ε = 1/2, and {constTrue} lies outside it. No size-one circuit decides it: `not_decidedByCircuitSize_one_xor` enumerates the two constants and four projections and refutes each. The triple fails for s = 1.

The UselessEscape route, `useless_escape`, takes "the all-zero value is true". It is large and size-one decidable, but {constTrue} satisfies it, so the outside condition fails. The property stops distinguishing, and the advantage argument has nothing to grip.

`three_escapes` packages all three existentially at n = 2. `escape_is_a_disjunction` records the logical form: failure of `BarrierTriple` is the disjunction of the three negations. `which_escape_is_real` notes that only the third route keeps largeness and size-bounded decidability, conceding only the outside condition. That matches the algorithmic method in the literature, where a property holds of the target function and fails on small circuits; the formalization checks the shape at n = 2 and claims nothing further.

## 7. An honest downgrade

The NonConstructiveEscape route was originally meant to model a property that is not decidable at all: large, with the family outside it, but decided by no algorithm, so constructivity fails strongly.

That plan does not survive the finite setting. `constructive_trivial` proves that every property on a fixed layer has a Boolean decider in classical logic: the function space is finite, so a decider can be built by cases. There is no undecidable property at a fixed layer. Undecidability is asymptotic, and the development avoids asymptotics, so the strong version cannot be stated.

The response was to change the escape rather than the story. The NonConstructiveEscape route now means "not decidable within the circuit-size budget", formalized as the negation of `DecidedByCircuitSize s P` with s = 1. That is a real, checkable condition, and the XOR property witnesses it. But it is weaker than undecidability, and the paper says so.

We record the downgrade for two reasons. Quietly renaming the section would misrepresent what was proved. And the downgrade is itself a finding: a finite-layer development can express resource bounds but not the absence of an algorithm, so non-constructivity must be phrased as a budget claim. The same caveat applies to `Constructive`, which `constructive_trivial` shows vacuous. Neither weakness is repaired; both are named.

## 8. What this does not show

The development does not prove that pseudorandom function families exist. `PRFExists` is assumed, parameterized by circuit size and advantage, and the claim is only that the rest of the barrier follows from it.

There is no separation, no lower bound, and no statement about P versus NP. The sparsity predicate formalized here is only a size proxy; it does not express computability, and it is not a complexity-class statement. The asymptotic theorem of Razborov and Rudich is not formalized in full generality: `Large` is exact counting at one layer, and pseudorandomness is stated for non-uniform circuits rather than all efficient adversaries. The Lean statement is a skeleton, not the textbook theorem.

The hypothesis is caliber C, which degenerates without a sparsity condition. `versionC_univ` shows that with G the whole function space the advantage is identically zero, so C holds trivially for any nonnegative δ even though A is false at n = 2, s = 1, δ = 1/4. The skeleton's force depends on `OutsideFamily` holding at the same time and on G being a genuine small family.

A sparsity condition is now formalized, but as a size proxy rather than a complexity class. `Sparse G` requires `card (G n)` ≤ $2^n$ at every layer: at most exponentially many functions, not polynomially many, and it constrains neither computability nor uniformity. This is weaker than true polynomial-time sparsity, and the paper does not claim otherwise. `PRFExistsSparse` conjoins `Sparse G` with the layerwise `VersionC`, and `barrier_sparse` proves the skeleton still goes through, since `PRFExistsSparse` implies `PRFExists`. So the barrier does not depend on the degenerate full-space family. That route is blocked at the definition: the full function space is not sparse, because at n = 1 it has 4 functions while `Sparse` allows only $2^1 = 2$ (`sparse_exists_fails_fullset`).

The threshold δ = 1/2 is exact, not a free parameter. `sparse_nonvacuous` exhibits the singleton family `{constFalse n}` at s = 1 and δ = 1/2; `sparse_singleton_needs_half` shows that every δ below 1/2 fails for the same family, because the variable circuit has advantage exactly 1/2 (`prfAdvAt_var`). For a singleton family at size one, one half is the precise boundary.

The axiom footprint does not add strength. The files use only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorry`, `admit`, or user axiom. That certifies the proofs, not the hypotheses: it says nothing about whether `PRFExists` is true, and by `prfExists_one` nothing about whether the predicate is nontrivial.

We make no claim of novelty. We have not surveyed the literature on formalized barrier theorems, and nothing here should be read as a statement about what has or has not been done elsewhere. The contribution is the artifact and the record of its wrong turns.

## 9. Implementation

The development is written in Lean 4 [dM21] against Mathlib [Mathlib20]. The relevant files are:

| File | Lines | Main results |
| --- | --- | --- |
| `PvsNP/NaturalProofsMechanism.lean` | 320 | `Large`, `SmallAt`, `Constructive`, `constructive_trivial`, `proto_barrier`, `where_is_the_gap`, `parity_large_not_useful` |
| `PvsNP/AdvantageBarrier.lean` | 253 | `large_gives_advantage`, `prf_kills_advantage`, `barrier_advantage`, `advantage_beats_cardinality`, `barrier_not_vacuous` |
| `PvsNP/AdvantageBarrierCircuit.lean` | 187 | `DecidedByCircuitSize`, `PRFExists`, `barrier_minimal_gap`, `barrier_minimal_gap_nonvacuous`, `prfExists_one`, `not_prfExists_out0`, `no_free_lunch` |
| `PvsNP/AdvantageBarrierEscapes.lean` | 302 | `small_escape`, `nonconstructive_escape`, `useless_escape`, `three_escapes`, `escape_is_a_disjunction`, `which_escape_is_real` |
| `PvsNP/PRFStrength.lean` | 308 | `VersionA`, `VersionB`, `VersionC`, `versionB_iff_versionA`, `versionB_to_versionC`, `versionC_univ`, `prf_strength_table`, `PRFExists_iff_forall_versionC` |
| `PvsNP/PRFSparse.lean` | 163 | `Sparse`, `PRFExistsSparse`, `sparse_nonvacuous`, `sparse_singleton_needs_half`, `sparse_exists_fails_fullset`, `barrier_sparse`, `gap_after_sparse` |

Each file reports zero `sorry`, zero `admit`, and the standard three axioms. The proof effort is dominated by the finite enumeration in `not_decidedByCircuitSize_one_xor`, which inspects the six size-one circuits. No `native_decide` is used.

## References

[dM21] de Moura, Leonardo; Ullrich, Sebastian. The Lean 4 theorem prover and programming language. Lecture Notes in Computer Science (CADE-28), 625-635, 2021. DOI: 10.1007/978-3-030-79876-5_37

[Mathlib20] The mathlib Community. The Lean mathematical library. Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), 367-381, 2020. DOI: 10.1145/3372885.3373824
