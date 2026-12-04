# Machine-Checked Building Blocks for Proof Complexity

## Abstract

We describe a small, reusable library of machine-checked lemmas in Lean 4 about propositional proof complexity. The library covers four layers: an abstract bridge between a polysize proof system and a collapse of the abstract NP and coNP predicates, a width lower bound for the pigeonhole formulas that is uniform in the number of pigeons but constant, a tight gate count for monotone AND trees, a concrete failure witness for witness extraction from refutations, and a pruning operation that preserves refutation status. None of these results is a new lower bound. The contribution is a checked statement boundary: each lemma says exactly what it consumes and where the real mathematical content would have to enter.

## 1. Introduction

Formalized complexity theory is often sold as a way to verify a headline theorem. This paper is about the less glamorous layer underneath a headline: the small lemmas that later arguments reuse, together with an explicit account of what they do not establish.

The setting is a Lean 4 development, referred to below as the library, that formalizes fragments of propositional proof complexity. The development uses real syntax for CNF formulas, clauses, resolution proofs, assignments, tautology, and the abstract predicates NP and coNP that were built in earlier layers of the same repository. It does not assume any new axiom. Every theorem quoted below is checked with the axiom footprint `propext`, `Classical.choice`, and `Quot.sound`, and none of the files uses `sorry` or `admit`.

The paper has two goals. The first is to present the lemma set as a coherent block that another formalization can import. The second is to be precise about the gap between a checked lemma and a lower bound. Proof complexity is a field where it is easy to formalize the definition of a proof system and then mistake the definition for a theorem. We try to avoid that mistake by attaching a "does not show" clause to every layer.

The results are modest by design. The equivalence is stated in an abstract model where the NP predicate is deliberately too large, and the file itself proves that the polysize proof system side holds unconditionally in that model. The pigeonhole width bound is a constant two for every number of pigeons. The monotone AND bound is tight but lives in a restricted tree model. The extraction result is a negative witness on an eleven step refutation. The pruning result is a structural preservation lemma. Read together, they form a checked skeleton, not a new lower bound.

## 2. What is machine-checked

All statements below are theorems in Lean 4 [dM21] and were checked against the repository's toolchain without additional axioms. The formalization uses Mathlib [Mathlib20] only for basic list and arithmetic infrastructure. The concrete objects are:

- `Formula.CNF`, a list of clauses over natural-number variables;
- `ResProof`, a list of clauses with a `ValidFrom` side condition describing resolution and weakening steps;
- `IsRefutation π φ`, a conjunction of validity of every step and the requirement that the last clause is empty;
- `proofWidth π` and `proofSize π`, the maximum clause width and the total symbol count;
- `NP` and `coNP` as abstract predicates over languages, defined in the earlier `CoNPReal` layer;
- `TAUT`, the set of propositional tautologies, defined semantically by evaluation over all assignments.

The resolution proof format is intentionally small. A step is accepted when it is an axiom of the target formula, or follows from two earlier clauses by a resolution rule with an explicit pivot, or is a weakening of an earlier clause. This is enough to state width and size claims and to run concrete evaluations such as `#eval` on small formulas, without committing to a particular implementation of proof checking.

The library's honesty convention is to put the axiom footprint at the end of each file with `#print axioms`. The relevant files are `ProofComplexityEquiv.lean`, `WidthGeneral.lean`, `AndTight.lean`, `ExtractInstance.lean`, `Normalize.lean`, and `WitnessExtraction.lean`. The footprints reported in those files contain no `sorryAx` and no user-declared axiom.

## 3. Results

### 3.1 The equivalence layer and its deliberate defect

The first layer is a machine-checked version of the standard bridge between a polysize proof system and a collapse of NP and coNP. The bridge is split into two directions, both unconditional:

- `ProofComplexityEquiv.lean:NP_eq_coNP_implies_polysize` states that if the abstract predicates NP and coNP coincide, then there exists a proof system whose every tautology has a short accepted proof, in the precise sense of `PolyBounded`.
- `ProofComplexityEquiv.lean:NP_TAUT_of_polysize` states the converse direction: a polysize proof system puts TAUT into the abstract NP predicate, because a short proof is a short certificate checked by the system's checker.

The forward direction is Cook's construction: from `NP = coNP` and the fact that TAUT is in coNP, one gets TAUT in NP; the NP verifier is then read as a proof system whose proofs are witnesses. The reverse direction is the standard observation that a short proof is a short certificate.

The composed equivalence is `ProofComplexityEquiv.lean:proof_system_iff_NP_eq_coNP`, which takes an explicit hypothesis `CookLevinTAUT` and returns `NP = coNP` if and only if a polysize proof system exists.

The defect is made explicit rather than hidden. The abstract NP predicate in this layer does not model polynomial-time verification. In the file's own words, it is larger than the real NP. Consequently the existence of a polysize proof system is unconditional:

- `ProofComplexityEquiv.lean:polysize_unconditional` exhibits `enumSystem`, a proof system that accepts a proof when the proof enumerates a truth table correctly, and proves that it is `PolyBounded`.
- `ProofComplexityEquiv.lean:NP_TAUT_unconditional` derives `NP TAUT` from that witness without any hypothesis.

This pair is not a bug to be patched by wishful thinking. It is a machine-checked diagnosis: the missing ingredient in the abstraction is polynomial-time checkability of the checker. The file records the consequence as a theorem, `ProofComplexityEquiv.lean:NP_eq_coNP_of_CookLevin_unconditional`, which says that assuming `CookLevinTAUT` yields `NP = coNP` on top of the unconditional `NP TAUT`. Since `NP = coNP` is not known, the theorem is a proof that `CookLevinTAUT` is not derivable in this abstract layer. The gap is exactly the step that a formalization of the standard correspondence must supply.

This is the main reusable asset of the layer: a checked reduction of the equivalence to a single named hypothesis, plus a checked demonstration that the hypothesis cannot be removed without adding time.

### 3.2 Width for the pigeonhole formulas

The second layer concerns resolution width for the standard pigeonhole formulas `php n`, with `n` pigeons and `n - 1` holes. The main theorem is:

- `WidthGeneral.lean:php_needs_width_general`: for every `n` with `2 ≤ n`, every resolution refutation of `php n` has width at least two.

The proof is deliberately minimal. It looks only at the first step of the refutation. In a refutation of `php n`, the first step has two parents that must be axioms of the formula, because no earlier clauses exist. The intermediate lemma `WidthGeneral.lean:php_axiom_step_width` proves that a legal resolution step between any two distinct axioms of `php n` has a conclusion of width at least two. The pigeon axioms are all-positive clauses and the hole axioms are all-negative clauses; the pivot fixes one pigeon and one hole, and after removing the pivot the conclusion contains `n - 1` positive literals plus one negative literal on a different variable, so its width is exactly `n`. The lower bound of two follows by monotonicity of width along the proof.

The bound is sharp. `ExtractInstance.lean` provides an explicit eleven step refutation of `php 2` whose width is exactly two, and `ExtractInstance.lean:php2Refutation_length` and `ExtractInstance.lean:php2Refutation_proofSize` record its step count and symbol count by evaluation.

The honest limitation is the word "constant". Two is a constant, and a constant width lower bound does not imply a size lower bound. The file states the reason in its header: the Ben-Sasson and Wigderson tradeoff [BW01] with axiom width at most `n` gives $2^{2-n}$, which is truncated to zero for `n ≥ 3`. The real theorem in the literature is that the width of `PHP_n` is linear in `n`, which then yields Haken's exponential size bound [Ha85]. The library does not prove the linear width bound and does not claim to approach it. What it does prove is that the first step of any refutation already forces width two, for every `n`, without a chain argument and without any assumption that width grows along the proof. That is a reusable base case, not a lower bound.

A second honest point is recorded in the same file: the naive general principle "axioms have width at least two and there is no complementary unit pair, therefore no width-one refutation" is false in this proof format. `WidthGeneral.lean` gives a machine-checked three step counterexample with every clause of width one. The counterexample exploits weakening and the fact that a width-one clause need not be a unit clause. This is a useful warning for anyone formalizing width arguments: the format matters.

### 3.3 A tight count for monotone AND

The third layer is a small circuit lower bound that is actually tight. The model is `MonotoneCircuit n`: a tree of binary AND gates and input leaves, with no negation, no OR, no unbounded fan-in, and no sharing of subcircuits. In that model:

- `AndTight.lean:and_tight_monotone`: if a monotone circuit computes the AND of all `n` inputs, then `2 * n - 1 ≤ size c`, for every `n`.
- `AndTight.lean:and_tight_sharp`: the bound is attained, so the minimum size is exactly `2n - 1`.

The proof of the lower bound has two ingredients. `AndTight.lean:leaves_ge_vars` shows that every variable must occur at a leaf. The argument is an explicit assignment that sets a single coordinate to false and all others to true: if coordinate `j` is never read, the circuit's value on that assignment equals its value on the all-true assignment, which is true, but the AND of the assignment is false. `AndTight.lean:size_eq_leaves` then uses the tree structure to relate leaves and gates: `leaves = gates + 1` and `size = 2 * leaves - 1`. Combining the two gives `2n - 1`.

This is a real lower bound in its model, and it is tight, which is why it is useful as a calibration point. It is not a lower bound for general circuits. The header of `AndTight.lean` explains why the same counting fails once gates have unbounded fan-in or once the DAG may share subcircuits: leaf count no longer equals variable occurrences, and gate count no longer equals leaf count minus one. The file does not claim to prove a general circuit lower bound. It proves that the restricted model has a clean tight count, and it records the exact structural assumptions that make the count work.

### 3.4 Extraction fails on a concrete refutation

The fourth layer is a negative result about witness extraction. Given a formula and a resolution proof, an extractor tries to read a satisfying assignment from the proof. If the proof is a refutation, no satisfying assignment exists, so the extractor must fail.

- `ExtractInstance.lean:extract_php2_none`: running the partial extractor on the explicit eleven step refutation of `php 2` returns `none`.
- `WitnessExtraction.lean:extract_none_of_refutation` is the general statement: any refutation makes the partial extractor return `none`.

The concrete instance is useful because it is small enough to evaluate. `ExtractInstance.lean:php2_literal_count` records eighteen literals, `ExtractInstance.lean:php2Refutation_proofSize` records fifty-eight symbols, and `ExtractInstance.lean:php2Refutation_measure` records the measure sixty-nine. The negative result is not a lower bound on extraction; it is a checked interface between the syntactic notion of refutation and the semantic notion of unsatisfiability.

### 3.5 Pruning preserves refutations

The fifth layer is a normalization lemma. A resolution proof may contain steps whose conclusion already appeared earlier. `Normalize.lean` defines a pruning operation that removes such redundant steps, and proves:

- `Normalize.lean:prune_isRefutation`: if `π` is a refutation of `φ`, then `prune π` is again a refutation of `φ`.

The proof has two parts. `Normalize.lean:pruneAux_valid` shows that every retained step is still valid from the retained prefix, and `Normalize.lean:lastOut_pruneAux_of_lastOut_nil` shows that pruning preserves the empty last clause. This is a structural lemma that other arguments can use to assume, without loss of generality, that a refutation has no repeated conclusions.

## 4. What this does not show

This paper does not prove any new lower bound. It does not prove that NP is not equal to coNP, and it does not prove that no polysize proof system exists. The equivalence layer is an abstract model in which the polysize side is unconditionally true, and the file proves that fact rather than hiding it.

It does not prove the standard correspondence for polynomial-time checkable proof systems. The missing ingredient is a formalization of polynomial-time computation for the checker. The file isolates that ingredient as `CookLevinTAUT` and proves that it cannot be discharged inside the abstraction.

It does not prove a linear width bound for pigeonhole formulas. The width bound is exactly two, and the file explains why two is not enough to recover Haken's exponential size bound through the Ben-Sasson and Wigderson tradeoff. The linear width theorem remains outside the library.

It does not prove a circuit lower bound for general circuits. The monotone AND count is tight only in a tree model with binary fan-in and no sharing, and the file lists the structural assumptions that would have to be dropped for a general result.

It does not prove that witness extraction is hard. It proves that extraction fails on refutations, with a concrete witness, which is a consistency check rather than a complexity lower bound.

## 5. Related work

The abstract equivalence follows Cook's original connection between proof systems and the NP versus coNP question [Co71]. The pigeonhole formulas are the standard family for resolution lower bounds. Tseitin's work on the complexity of derivations [Ts70] introduced the Tseitin formulas together with exponential lower bounds for regular resolution. Haken proved an exponential resolution lower bound for the pigeonhole principle [Ha85]. Ben-Sasson and Wigderson introduced the width-size tradeoff that explains why a constant width bound carries no size information [BW01]. The broader program of connecting proof complexity to circuit lower bounds and to easy witnesses is represented by Impagliazzo, Kabanets, and Wigderson [IKW02]. Recent work on the consistency of circuit lower bounds for nondeterministic time by Atserias, Buss, and Muller provides a contemporary reference point for the kind of metamathematical statement that a formal library can and cannot settle [ABM23].

The formal infrastructure is Lean 4 [dM21] with Mathlib [Mathlib20]. The library does not depend on any external proof-complexity formalization.

## 6. Reproduction

The files are checked with the repository's pinned toolchain. From the repository root, the following commands check the individual modules:

```
lake env lean PvsNP/ProofComplexityEquiv.lean
lake env lean PvsNP/WidthGeneral.lean
lake env lean PvsNP/AndTight.lean
lake env lean PvsNP/ExtractInstance.lean
lake env lean PvsNP/Normalize.lean
lake env lean PvsNP/WitnessExtraction.lean
```

Each file ends with `#print axioms` commands. The expected footprint is `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`. The small concrete claims, such as the step count and symbol count of the eleven step refutation, are checked by `decide` and can also be inspected with `#eval`.

## 7. Limitations

The largest limitation is semantic. The abstract NP predicate used in the equivalence layer is not the real NP predicate, because the layer does not formalize polynomial time. The file is explicit about this and proves the resulting degeneracy. A reader who wants a formal version of the standard correspondence must supply a time-bounded checker and a reduction closure property; neither is in this library.

The second limitation is quantitative. The width bound is constant, the circuit bound is restricted to trees, and the extraction result is a single concrete refutation. These are useful calibration lemmas, but they are far from the frontier of proof complexity.

The third limitation is architectural. The resolution proof format is one of many possible formats. The pruning lemma and the extraction lemma are proved for this format, and their statements should not be transported to other proof systems without checking the corresponding validity conditions.

Within those limits, the library provides something that is often missing in formalization projects: a checked map of the boundary. Each lemma states its hypothesis, each file states its axiom footprint, and each layer states what it does not show.

## References

[ABM23] Atserias, Albert; Buss, Sam; Müller, Moritz. On the consistency of circuit lower bounds for non-deterministic time. Proceedings of the 55th Annual ACM Symposium on Theory of Computing (STOC 2023), 1257-1270, 2023. DOI: 10.1145/3564246.3585253

[BW01] Ben-Sasson, Eli; Wigderson, Avi. Short proofs are narrow, resolution made simple. Journal of the ACM 48(2), 149-169, 2001. DOI: 10.1145/375827.375835

[Co71] Cook, Stephen A. The complexity of theorem-proving procedures. Proceedings of the 3rd Annual ACM Symposium on Theory of Computing (STOC 1971), 151-158, 1971. DOI: 10.1145/800157.805047

[Ha85] Haken, Armin. The intractability of resolution. Theoretical Computer Science 39, 297-308, 1985. DOI: 10.1016/0304-3975(85)90144-6

[IKW02] Impagliazzo, Russell; Kabanets, Valentine; Wigderson, Avi. In search of an easy witness: exponential time vs. probabilistic polynomial time. Journal of Computer and System Sciences 65(4), 672-694, 2002. DOI: 10.1016/s0022-0000(02)00024-7

[dM21] de Moura, Leonardo; Ullrich, Sebastian. The Lean 4 theorem prover and programming language. Lecture Notes in Computer Science (CADE-28), 625-635, 2021. DOI: 10.1007/978-3-030-79876-5_37

[Mathlib20] The mathlib Community. The Lean mathematical library. Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), 367-381, 2020. DOI: 10.1145/3372885.3373824

[Ts70] Tseitin, G. S. On the complexity of derivation in propositional calculus. Studies in Constructive Mathematics and Mathematical Logic, Part 2, 115-125, 1970. DOI: 10.1007/978-1-4899-5327-8_25
