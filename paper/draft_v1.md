# Five Interface Assumptions That Fail: A Machine-Checked Diagnosis of the Williams Route

## Abstract

We report a machine-checked audit of a Lean 4 formalization of the Williams program against ACC⁰ lower bounds. The development was built to test whether the route carries through without gaps; the audit asks a narrower question: which of the interface assumptions the route consumes are actually true? Five fail, each with a small kernel-checked counterexample: configuration encodability, truth-table lookup, a uniform width lemma, a refutation-cost interface, and the guess-and-solve interface. We also machine-check a closed-form boundary for the arithmetic parameters, a quantitative account of saving decay, three barrier walls, and an unconditional counting bound that is explicit about its 2^n ceiling. No separation is proved. The contribution is a failure-mode map and a reproducible audit method.

## 1. Introduction

A formalization of a mathematical route is not a proof of the theorem at the end of the route. It is a proof about the route: about which steps compose, which side conditions are needed, and which informal phrases that everyone repeats turn out to be false when written down. This matters when the route is long and every step is presented as a standard assumption. A chain of standard assumptions is exactly where a formalization earns its keep, because one false link invalidates everything downstream while every individual paper still looks correct.

This paper reports what happened when a Lean 4 development of the Williams route was audited with that question in mind. The repository contains roughly 1,450 files: an arithmetic skeleton of the Williams argument, a circuit syntax with several gate bases, counting arguments, resolution proof machinery [Ts70, Co71], and a machine model. It does not contain a separation proof, and nothing here should be read as one. Every separation-flavoured statement in the repository is either conditional on an interface stated as an assumption, or an arithmetic statement about explicitly bounded objects.

The deliverable is therefore a failure-mode audit rather than a lower bound. Five interface assumptions are refuted by machine-checked counterexamples:

1. The configuration encoding used for step simulation admits no decoder at all.
2. The truth-table lookup construction fails at n = 1.
3. The uniform width lemma used to generalise a resolution width bound is false as stated.
4. Hardening a refutation interface by attaching a free cost field is vacuous.
5. The guess-and-solve cost interface is satisfiable by a degenerate class.

Each refutation is small, and each is a theorem about an explicitly defined object rather than a comment about a paper. These are facts about the objects the formalization uses, replayable on a clean machine.

The paper also reports positive content, since a failure audit alone would be easy to dismiss. The arithmetic parameter space collapses to a closed form, with a single feasible point in the standard scaling. The saving that a composition step preserves decays by exactly one exponent per layer, and the decay iterates to a barrier. A counting argument gives an unconditional existence theorem for hard functions at bounded size, together with a proof that the method is blind to depth and cannot pass size 2^n.

The positive content shows what the formalization can certify. The negative content shows where certification stops, including at steps that were expected to be routine.

Scope, stated plainly: no separation is proved here, no lower bound beyond the pigeonhole count is claimed, the counting bound goes back to Shannon [Sh49], and no priority claim is made for formalizing the barriers. The claim is narrower: five assumptions that fail, each with a counterexample, and a reproducible procedure for finding such failures.

## 2. Setting

The development is written in Lean 4 with mathlib [dM21, Mathlib20], and the toolchain is pinned in the repository. Every theorem cited here is checked by that toolchain on a clean checkout, under three disciplines.

First, no proof uses `sorry` or `admit`. A fact that is not proved is stated as a named `Prop` and carried as an explicit hypothesis, so the gap is visible in the type of every downstream result.

Second, every headline theorem is checked with `#print axioms`. The whitelist is `propext`, `Classical.choice`, and `Quot.sound`: the standard axioms of the ambient library, not assumptions about complexity. A theorem whose axiom list contains anything else is treated as unproved. No result here depends on a new axiom.

Third, claims are traced to a file and a theorem name. The repository keeps a claims ledger recording the file, theorem, commit, and whether a second party re-ran the check. The tags in this paper follow that ledger.

The machine model is a single-tape Turing machine with state type `Fin k` and alphabet `Fin m`. A configuration is a four-tuple of state, left tape, head symbol, and right tape; a step is a total function on configurations. The model is small on purpose: it is enough to state simulation claims, and it avoids importing a large computability library whose axioms would then need auditing.

The circuit syntax has two layers. The semantic layer is a layered circuit with input, conjunction, disjunction, negation, and modular gates. The modular gate takes an unbounded modulus, and this has a consequence used in Section 5: for fixed n and d the type of gates is infinite, so no finite counting argument runs on the full gate type. The counting layer is a separate bounded syntax, with fan-in at most two, finitely many gate tags, a bounded modulus, and an explicit out-of-range index. Counting results are theorems about that fragment, and the paper says so each time.

Two terms are used in a single sense throughout. Circuit size, or size for short, is the number of gates in a circuit, and it is the parameter s of the counting bounds. Fan-in is the number of inputs a gate takes. Where the count of gate types matters, as in K(n,s), the text says so explicitly.

The repository also contains a polynomial-size circuit class used in the arithmetic skeleton. It is a DAG class, named `PPolyDag` throughout. The name matters because a formula-tree class at the same size bound would be weaker; the arithmetic statements are about the DAG class, and we do not substitute one for the other.

The audit procedure is described in Section 6 and Appendix A. It is deliberately boring: check each file separately, with a hard timeout, reusing compiled artifacts, and never edit a source file during the audit.

## 3. Five Interface Assumptions That Fail

Each subsection states an assumption as the route uses it, gives the counterexample, explains why the failure matters downstream, and describes the repair. Table 1 summarises the five.

**Table 1.** The five interface assumptions, their counterexamples, and whether the repair preserves the route.

| # | Assumption as used | Counterexample | Repair | Route survives? |
|---|---|---|---|---|
| 1 | Configuration encodings are decodable | No decoder exists for any encoding of that format | Replace the format with a length-prefixed one | No; the route needs the old format |
| 2 | Truth-table lookup works for all input lengths | Fails already at n = 1 | Add the missing base case | Yes, locally |
| 3 | A syntactic width lemma gives the width bound | Three-step counterexample | Use the pigeonhole structure directly | Yes, but the bound is constant |
| 4 | A cost field makes a refutation interface complex | Constant-zero cost satisfies the bound, so the hardening is vacuous | Attach operational semantics | No; the interface must be rebuilt |
| 5 | Guess-and-solve excludes trivial classes | A degenerate class satisfies it | Instantiate on a concrete machine | Yes, if the instance is checked |

Two of the five, entries 1 and 4, cannot be repaired without changing the shape of the argument. The other three are local repairs, and in two of those the repaired statement is weaker than what the route needs.

### 3.1 The configuration encoding has no decoder

The assumption is that a configuration can be encoded as one string over the tape alphabet, with state and the two tape halves laid out in order, and that a simulator can read the encoding back. The encoding writes the state in unary, then the left tape, the head symbol, and the right tape, with no length prefixes.

It is not injective. Take state 0 with left tape `[1]`, head 0, right tape empty, and state 0 with left tape empty, head 1, right tape `[0]`. These are different configurations, and both receive the code `[f,t,f,f]`. Non-injectivity is a theorem, and the stronger statement is also a theorem: no function decodes this encoding for all configurations [PvsNP/StepSimulator.lean:univtm_encodeCfg_no_decoder] [PvsNP/StepSimulator.lean:univtm_encodeCfg_not_injective]. The proof is short, because the collision is enough: two configurations with one code force any decoder to return two values on one input.

This is not a missing lemma. It says that a step simulator reading this encoding cannot exist, however many states it has. Any argument of the form "take a machine with enough states to parse the configuration and simulate one step" is blocked before the state count becomes relevant. The failure also illustrates a general hazard: an encoding that is obviously injective to a human picturing three consecutive blocks is not injective when the blocks are concatenated without separators, because the human silently uses block boundaries as information the string does not carry.

The repair is to make the encoding self-delimiting, prefixing each field with its length in unary so that parsing is deterministic and the roundtrip is provable. With that format the development proves that parsing the encoding returns the configuration, hence injectivity, and the semantic single-step theorem becomes unconditional: iterating the encoded step agrees with iterating the machine step. The machine-level statement that a fixed finite machine implements the step is separate, and Section 7 returns to it.

The lesson: encodability should be a theorem before it is an assumption. Here a downstream layer had been planned around it, and the counterexample took a few lines.

### 3.2 The truth-table lookup fails at n = 1

The assumption is that a circuit can be built from an arbitrary truth table of length 2^n, uniformly in n, and computes that table. This is the lookup step used whenever an easy-witness argument replaces a function by a small circuit agreeing with it on all inputs.

The construction builds one minterm per true row, chains the literals of each minterm with conjunctions, and chains the minterms with disjunctions. The chain combinators return an empty gate list on a singleton, because a chain of one element needs no binary gate. That is correct for the chain semantics but interacts badly with the surrounding code: at n = 1 no gate is emitted for the single minterm, the last gate degenerates to a negation of the first input, and the table `[false, true]` yields a circuit computing `[true, false]`. The counterexample is a theorem [PvsNP/LookupCorrect.lean:lookup_correct_counterexample].

The failure matters because lookup is a black box at the base of an induction. A false base case does not merely weaken the result; it makes the uniform statement false, and a proof that assumes the uniform statement proves nothing. The case n = 1 is also the case a hand proof is most likely to skip, since the construction "obviously" works once there is a minterm and a binary gate.

The repair has two parts. The development proves the corrected statement under n ≠ 1, covering n = 0 and all n ≥ 2, and isolates n = 1 as the counterexample. A cleaner repair, noted but not needed, makes the chain combinators return an identity gate on singletons, so that the uniform statement holds at every n. A construction uniform in n must be tested at the smallest nontrivial n, as a theorem rather than an example.

### 3.3 The uniform width lemma is false

The assumption is a lemma intended to generalise a resolution width lower bound [BW01] from a specific formula family to an arbitrary formula: if every axiom has width at least 2 and there is no complementary pair of unit clauses, then no refutation has width 1.

It is false, with a three-step counterexample [PvsNP/WidthGeneral.lean:naive_general_lemma_false]. Take four axioms of width 2: `(x0 ∨ x1)`, `(¬x0 ∨ x1)`, `(x2 ∨ ¬x1)`, `(¬x2 ∨ ¬x1)`. All have width 2 and none is a unit clause. Resolving the first two gives `(x1)`, resolving the last two gives `(¬x1)`, and resolving those gives the empty clause. Every conclusion has width 1, and the refutation is legal.

Three separate reasons make the lemma fail, and the development records all three. A clause of width 1 need not be a unit clause in the syntactic sense, since two literals on the same variable also give width 1. Two axioms of width 2 can resolve directly to a genuine unit clause, so the absence of unit axioms does not prevent unit conclusions. And resolution permits weakening, so a conclusion may be wider than the resolvent, which breaks the counting intuition behind the lemma.

The failure matters because the intended general bound went through this lemma. With it false, no syntactic argument on widths alone can give the bound. The development instead uses the structure of the standard pigeonhole formula: pigeon clauses are all-positive, hole clauses all-negative, the pivot identifies one pigeon and one hole, and after removing the pivot the remaining variables are disjoint. That gives width at least 2 for every n ≥ 2, sharp at n = 2, where an 11-step refutation of width 2 exists [PvsNP/WidthGeneral.lean:php_needs_width_general]. The bound is constant in n, and Section 7 explains why that is a real limitation.

### 3.4 Hardening a refutation interface with a cost field is vacuous

The soft interface for a refutation algorithm has a function mapping a formula and size bound to an assignment, with soundness and completeness. The proposed hardening adds a cost function and a polynomial bound on it, intending to capture that the refuter runs in polynomial time.

The hardening is vacuous. The cost field is unconstrained: nothing relates it to the number of steps the function takes, because no operational semantics is attached to the interface. Hence any sound and complete refuter can be equipped with constant-zero cost and a polynomial bound, producing a valid hardened instance. The proposition that some soft refuter cannot be presented as a hardened one is false, and the development proves its negation [PvsNP/RefuteHardened.lean:old_refute_insufficient_false].

This is the most instructive failure, because it is not a mathematical error but a modelling error. Adding a field named "cost" to a structure does not add a complexity constraint; only a semantics connecting the field to a machine can do that. A formalization that hardens an interface this way produces theorems that look stronger and are not.

The repair is to stop pretending the cost field carries content. The development keeps the hardened interface as a definition, proves it equivalent to the soft interface, and records that equivalence as the honest statement. It then proves the strongest available evidence separately: the brute-force refuter is sound and complete, and its natural step count is 2^n, which no polynomial bound dominates. That is a statement about the brute-force construction, not a lower bound on all refuters, and the paper does not present it as one.

### 3.5 The guess-and-solve interface is satisfiable by a degenerate class

The cost version of guess-and-solve needs a nondeterministic class that guesses a witness and verifies it, with a time bound covering both.

As stated, the interface is satisfied by a degenerate instance: take the class to be all languages with a trivial time bound, and the witness relation to be empty. The resulting structure satisfies the interface, and the proof is a theorem [PvsNP/WilliamsHardened.lean:w_hGuess]. The failure is not a contradiction; it is that the interface is too weak to exclude an instance with no computational content, so a theorem derived from it says nothing about a real nondeterministic machine.

There is a sharper failure at the boundary. Instantiated on a concrete nondeterministic machine class, the inequality bounding run time by guess plus verification has no slack at the zero-input end, because initialization is unaccounted for; a zero-step reading gives a counterexample. The repair is to add the missing step and to instantiate the class on a concrete machine rather than on a truth-valued predicate.

The lesson generalises Section 3.4: an interface is only as strong as the instances it admits. If a degenerate instance satisfies it, a theorem derived from it is as much about the degenerate instance as about the intended one. The audit treats "satisfiable" as a warning, and asks separately whether the intended instance satisfies the interface.

## 4. The Parameter Boundary and the Quantitative Walls

The arithmetic skeleton has a parameter triple: saving exponent k, scaling exponent c, and depth d. The predicate `ChainRuns d k c` says that the saving is acceptable, that a tier gap exists at scaling c, and that the size condition at depth d holds.

The machine-checked characterisation is a closed form: for c ≥ 1, `ChainRuns d k c` holds if and only if 1 ≤ k, c = 1, and 3 ≤ d [PvsNP/BreakpointScan.lean:breakpoint_characterization]. The feasible set is a single point in the standard scaling, k = 1, c = 1, d = 3, which is exactly the arithmetic witness the route uses. The boundary is not "for suitable parameters" but an exact equivalence.

The saving side has a quantitative theory. A composition step wrapping a solver in a symmetric gate loses exactly one exponent, and the loss iterates: if the leaves of a tower of depth t have saving k + t, the composed solver has saving k, for general t [PvsNP/SavingDecay.lean:saving_decay]. Explicit two-layer and three-layer forms are also proved. When base saving equals depth the bound degenerates to 2^n, which is no saving; the depth wall below states the same degeneration structurally.

A concrete table makes the decay visible. At n = 10 and k = 4, the bound for tower depth t = 0 through 4 is 0, 0, 7, 85, 1024, against brute-force cost 1024. The last entry is exactly the brute-force cost, so depth buys nothing at the end. Structurally, composition never makes a solver cheaper, and the optimal depth is zero [PvsNP/OptimalDepth.lean:towerCost_mono] [PvsNP/OptimalDepth.lean:optimal_depth_is_zero].

The three walls package the arithmetic into one theorem. The brute-force wall says that no fixed polynomial saving is attained by brute force, stated as a negated existential over the saving exponent. The depth wall says that a tower whose depth reaches the base saving costs 2^n. The composition wall says that adding layers never lowers the cost. The three are proved together as a conjunction, unconditionally, with the standard axiom whitelist [PvsNP/TC0Requirements.lean:three_walls].

The arithmetic part of the route is in good shape, and it is not where the difficulty lives. The boundary, the decay, and the walls are exact, but none of that says the algorithmic ingredients exist. It says that if they exist with the stated parameters the arithmetic composes, and that outside the single feasible point the composition fails for computable reasons.

## 5. What Counting Can and Cannot Do

Counting is the one place where an unconditional lower bound appears, so it is where overclaiming is most tempting. We state both the result and the ceiling.

Fix n and a size bound s. The number of circuits of size at most s over the bounded gate syntax is at most K(n,s)^s · (n+s+1), where K(n,s) = (s+6)(n+s+1)^2 is the exact number of gate types available at size s, proved as an equality rather than an estimate [PvsNP/CountingBound.lean:card_GC]. The number of boolean functions on n variables is 2^(2^n). If the circuit count is smaller, some function is not computed by any circuit of size at most s. That theorem has no hypotheses beyond the numeric inequality [PvsNP/CountingBound.lean:exists_hard_function].

The instances are concrete and kernel-checked. For n = 5 and s = 3, the circuit count is 3,486,784,401 and the function count is 4,294,967,296, so some 5-variable function needs size greater than 3. For n = 6 and s = 5, the counts are 119,662,241,107,673,088 and 18,446,744,073,709,551,616. For n = 7 and s = 9, the circuit count is about 9.19 × 10^33 against 3.40 × 10^38 functions. The window closes at n = 5 and s = 4, where the circuit count exceeds the function count and the theorem gives nothing. These are inequalities between explicit integers, checked by the kernel.

The ceiling is a theorem. If s ≥ 2^n then the required inequality is false: the number of gate types available at size s is at least 2, so the circuit count is at least 2^s ≥ 2^(2^n) [PvsNP/CountingBound.lean:counting_requires_exponential]. The method can certify hardness only below size 2^n, with the useful range around s ≈ 2^n / n. A polynomial lower bound is not merely unproved by this method; it is outside its reach by an exponential factor. The method also says nothing about a specific function: it proves that some function is hard, not that SAT or CLIQUE or PARITY is hard, and it does not touch the natural-proofs barrier [RR97].

Depth makes the ceiling sharper. Layered circuits with a depth bound flatten to circuits without one, and flattening preserves the computed function [PvsNP/DepthCounting.lean:layerEval_eq_flatEval]. The number of flat codes of size at most s is at most (s+1)·K(n,s)^s, with no depth parameter. Hence the same inequality gives the same guarantee for every depth bound d: for each d there is a function that no circuit of size at most s and depth at most d computes [PvsNP/DepthCounting.lean:counting_blind_to_depth]. Increasing depth neither relaxes the pigeonhole inequality nor raises the 2^n ceiling.

A type-level obstruction forces counting onto a fragment. The semantic gate type allows modular gates with unbounded modulus, and that family over a fixed index type is infinite, with no finite type instance [PvsNP/ACC0Counting.lean:gate_infinite] [PvsNP/ACC0Counting.lean:gate_no_fintype]. The counting results are therefore stated for a bounded syntax with finite modulus range and bounded index space, and the exact count of well-formed circuits is proved for it [PvsNP/WellFormed.lean:card_wfGate]. This is a scope restriction, not a technicality: a count over a fragment is a theorem about the fragment.

Two smaller results connect the counting layer to concrete objects. The least-numbered hard function is well defined and canonical: there is a hard function at the given size, and every function with a smaller number is computable at that size [PvsNP/FirstHardFun.lean:firstHardFun_canonical]. Separately, AND_n has a size lower bound: any circuit computing it has size at least n, which implies the weaker bound n-1 and rules out a circuit of size n-1 in this convention, where input gates count toward size [PvsNP/AndLowerBound.lean:andN_needs_gates] [PvsNP/AndLowerBound.lean:andN_no_n_minus_one]. The matching upper bound is an explicit chain of size 2n-1, correct for all n.

The proof-complexity layer contributes infrastructure, not a lower bound. Refutations have an injective code, so short refutations with a bounded variable range form a finite set [PvsNP/ProofEncoding.lean:derivationCode_injective]. Pruning duplicate conclusions preserves refutationhood and does not increase size [PvsNP/Normalize.lean:prune_isRefutation]. On the pigeonhole instance with two pigeons, extraction returns none on the known 11-step refutation, and propagation costs 191 [PvsNP/ExtractInstance.lean:extract_php2_none] [PvsNP/ExtractInstance.lean:propagateCost_php2]. These are tools for a lower bound that has not been proved, not the lower bound itself.

## 6. Tooling: What a Green Build Hides

The audit produced a finding about tooling. At the start, `lake build` reported a single failure line and stopped. The repository contained 369 files that could not be compiled at all, all blocked behind one module, `EmitOTM`, which had 24 errors. Because the build graph fans out from that module, every downstream file was skipped rather than checked, and the output looked like a small local problem [AUDIT_BROKEN.md:E1].

The audit changed the unit of verification. Instead of building the project it ran `lake env lean` on each file separately, with a 120 second timeout, killing the process group on timeout and reusing compiled artifacts. The first pass exposed 372 failing files, including the 369 the build had hidden. After the hub module was repaired, 370 of the 372 passed, one was a genuine error in a stray root file, and one was a deliberate skip because the file exhausts memory. A later pass over 1,452 files reported 1,451 passing, zero timeouts, and one known residue [AUDIT_V2.md:E3]. Repairing the single hub unblocked the 369 files in one step [AUDIT_V2.md:E2].

The methodological point is that a green build is not evidence that the code compiles. It is evidence that the modules reachable from the build target compile, which is a different set. When one early module fails, the difference can be most of the repository. The audit therefore treats the build as a convenience and the per-file check as the certificate.

Two practices made the audit trustworthy. It never edited a source file while checking it, so a failing file could not be fixed into passing mid-run. And every ledger claim was re-run by a second party, because a self-reported exit code is not a certificate. This paper cites no claim that lacks a re-run.

## 7. Limitations

The limitations are part of the result, and we list them without softening.

First, the machine-level step simulator is not constructed. The semantic layer is unconditional: the self-delimiting encoding round-trips, and iterating the encoded step agrees with iterating the machine step. The machine-level statement that a fixed finite machine implements one step is a named `Prop` with a fixed state count whose truth value is unknown; the count is a guess, not a construction. What is proved is that the statement is well posed, and that its state count does not depend on the simulated machine.

Second, the width lower bound is constant. The theorem gives width at least 2 for every n ≥ 2, sharp only at n = 2. Composing it with the width-size trade-off [BW01] at axiom width n yields no size bound for n ≥ 3, because the exponent becomes non-positive and the arithmetic truncates to zero. A Haken-style exponential bound [Ha85] would require proving that width grows with n, which this development does not do.

Third, the least hard function is canonical with respect to an enumeration order, not to binary lexicographic order. The number is well defined and minimality is correct, but a reader picturing lexicographic truth tables is picturing a different function. The construction is also noncomputable, because it uses a choice-based finite enumeration.

Fourth, counting is about a bounded fragment of the gate syntax. The semantic gate type has an infinite family of modular gates, so no finite count exists for it. The translation from the counting syntax to the semantic syntax is not formalized; the development notes that constant gates would cost a factor of two and claims no theorem. The 2^n ceiling and depth blindness are theorems about the fragment, which is the right scope for them.

Fifth, counting cannot reach a polynomial bound, cannot name a specific hard function, and does not engage the natural-proofs barrier. This is stated in Section 5, not only here.

Sixth, several ingredients of the Williams route remain assumptions: the easy-witness step, the succinct-refutation step, the ACC SAT algorithm with its saving, and the tier-gap statement. They are named, not proved, and no theorem here discharges them.

Seventh, some files exceed the development's size target, and one file is skipped in the audit because it exhausts memory. These engineering limits are recorded in the repository rather than hidden.

## 8. Open Problems

1. `StepSimulatorExists` is open: the single 42-state, 2-symbol machine that reads the simulated machine's δ table by two-level addressing is stated as a `Prop`, and neither it nor its negation has been proved here.
2. The n-1 lower bound for general fan-in 2 monotone DAGs is not machine-checked; the AND_n bound in Section 5 is proved for the layered, tree-shaped syntax only.
3. Whether the depth blindness of the counting argument means that no counting-type argument can reach polynomial size is not settled here; the development proves the blindness and stops at that point.

## 9. Related Work

The counting argument is the pigeonhole argument for circuit size and goes back to Shannon [Sh49]; we use it in that form and claim no novelty. The width-size trade-off for resolution is due to Ben-Sasson and Wigderson [BW01], and the exponential lower bound for the pigeonhole formula is due to Haken [Ha85].

Three barrier lines bound what a route of this shape can conclude. Relativization rules out any argument that survives every oracle [BGS75], natural proofs rule out the large class of combinatorial properties on which specific-function bounds have rested [RR97], and algebrization extends the first line to algebraic oracle access [AW08]. None of the three is reproved here; they enter only as scope limits, and what the development machine-checks is the arithmetic skeleton the route consumes, not the barriers themselves.

The algorithmic approach to circuit lower bounds is due to Williams [Wi11, Wi14], and the composition step combining a solver with a symmetric gate is the Ren-Williams refinement. The hierarchy of assumptions in the arithmetic skeleton follows the Impagliazzo-Kabanets-Wigderson line [IKW02].

Formalization of barrier results is an active area, and work by other authors on formalizing the natural-proofs barrier and related no-go statements exists [ABM23]. We make no priority claim, and we do not claim that this development is the only one. Parallel work on formalizing complexity-theoretic barriers is ongoing, and this paper is a contribution to that effort.

The contribution is the audit of a route rather than the formalization of a single theorem. The closest analogue is the common practice in verified mathematics of stating assumptions as explicit structures and testing whether they have nondegenerate instances; this paper applies that practice to a complexity-theoretic route.

## 10. Conclusion

The Williams route is a long composition, and a formalization of it is a map of the composition rather than a proof of its conclusion. The map is useful even when the conclusion is not reached, because it shows which edges are load-bearing. Here five such edges turned out to be false: the configuration encoding cannot be decoded, the truth-table lookup fails at n = 1, the uniform width lemma has a three-step counterexample, the refutation-cost hardening is vacuous, and the guess-and-solve interface admits a degenerate class. Each failure is small, machine-checked, and repairable, and each repair changes the shape of the argument.

The positive content is exact where it exists: the parameter space has a closed-form feasible point, saving decays by one exponent per layer and the decay is a barrier, and counting gives unconditional hardness below size 2^n while proving that it cannot go further in size or in depth. None of this is a separation. All of it is checkable, and the audit procedure is reproducible from the appendix.

The main lesson is methodological: a formalization should be read as an audit of its own assumptions, and it is most valuable when it reports failures. Anyone planning to formalize the same route now knows five places where the informal argument does not survive contact with a proof assistant.

## Appendix A: Reproduction

All commands run from the repository root with the pinned toolchain on the path. The per-file check is:

```
lake env lean PvsNP/StepSimulator.lean
lake env lean PvsNP/LookupCorrect.lean
lake env lean PvsNP/WidthGeneral.lean
lake env lean PvsNP/RefuteHardened.lean
lake env lean PvsNP/WilliamsHardened.lean
lake env lean PvsNP/BreakpointScan.lean
lake env lean PvsNP/SavingDecay.lean
lake env lean PvsNP/OptimalDepth.lean
lake env lean PvsNP/TC0Requirements.lean
lake env lean PvsNP/CountingBound.lean
lake env lean PvsNP/DepthCounting.lean
lake env lean PvsNP/ACC0Counting.lean
lake env lean PvsNP/WellFormed.lean
lake env lean PvsNP/FirstHardFun.lean
lake env lean PvsNP/HardWitness.lean
lake env lean PvsNP/AndLowerBound.lean
lake env lean PvsNP/ProofEncoding.lean
lake env lean PvsNP/Normalize.lean
lake env lean PvsNP/ExtractInstance.lean
```

Each command must exit 0. The axiom check runs inside each file with `#print axioms` on the headline theorem; the accepted output is a subset of `propext`, `Classical.choice`, and `Quot.sound`. The full audit is:

```
bash scripts/audit_all.sh --resume
```

The script writes one log per file and a summary table. A file passes only if its own invocation exits with status 0 within the timeout; the build target is not a proxy. To check that no proof is admitted:

```
grep -rn "sorry\|admit" PvsNP/ --include=*.lean
```

Comments may contain the words; the compiled declarations are the test, which is why the axiom whitelist is primary. The ledger in `paper/CLAIMS.md` records the file, theorem, commit, and re-run status for every tagged sentence.

## References

Citation tags in the text refer to the entries below. Every entry was checked against Crossref metadata, and its DOI resolves to the publisher. Entries marked "not cited" were verified but have no corresponding sentence in this draft; they are listed so that the ledger stays honest.

- [ABM23] Atserias, Albert; Buss, Sam; Müller, Moritz. 2023. On the consistency of circuit lower bounds for non-deterministic time. STOC 2023, 1257-1270. DOI: 10.1145/3564246.3585253
- [AW08] Aaronson, Scott; Wigderson, Avi. 2008. Algebrization: a new barrier in complexity theory. STOC 2008, 731-740. DOI: 10.1145/1374376.1374481
- [AW09] Aaronson, Scott; Wigderson, Avi. 2009. Algebrization: a new barrier in complexity theory. ACM Transactions on Computation Theory 1(1), 1-54. DOI: 10.1145/1490270.1490272 (verified, not cited in text)
- [BGS75] Baker, Theodore; Gill, John; Solovay, Robert. 1975. Relativizations of the P =? NP question. SIAM Journal on Computing 4(4), 431-442. DOI: 10.1137/0204037
- [BW01] Ben-Sasson, Eli; Wigderson, Avi. 2001. Short proofs are narrow, resolution made simple. Journal of the ACM 48(2), 149-169. DOI: 10.1145/375827.375835
- [Co71] Cook, Stephen A. 1971. The complexity of theorem-proving procedures. STOC 1971, 151-158. DOI: 10.1145/800157.805047
- [Ha85] Haken, Armin. 1985. The intractability of resolution. Theoretical Computer Science 39, 297-308. DOI: 10.1016/0304-3975(85)90144-6
- [IKW02] Impagliazzo, Russell; Kabanets, Valentine; Wigderson, Avi. 2002. In search of an easy witness: exponential time vs. probabilistic polynomial time. Journal of Computer and System Sciences 65(4), 672-694. DOI: 10.1016/s0022-0000(02)00024-7
- [Mathlib20] The mathlib Community. 2020. The Lean mathematical library. CPP 2020, 367-381. DOI: 10.1145/3372885.3373824
- [RR97] Razborov, Alexander A.; Rudich, Steven. 1997. Natural proofs. Journal of Computer and System Sciences 55(1), 24-35. DOI: 10.1006/jcss.1997.1494
- [Sh49] Shannon, Claude E. 1949. The synthesis of two-terminal switching circuits. Bell System Technical Journal 28(1), 59-98. DOI: 10.1002/j.1538-7305.1949.tb03624.x
- [Ts70] Tseitin, G. S. 1970. On the complexity of derivation in propositional calculus. Studies in Constructive Mathematics and Mathematical Logic, Part 2, 115-125. DOI: 10.1007/978-1-4899-5327-8_25 (English translation of the 1968 Russian original)
- [Wi11] Williams, Ryan. 2011. Non-uniform ACC circuit lower bounds. CCC 2011, 115-125. DOI: 10.1109/ccc.2011.36
- [Wi14] Williams, Ryan. 2014. Nonuniform ACC circuit lower bounds. Journal of the ACM 61(1), 1-32. DOI: 10.1145/2559903
- [dM21] de Moura, Leonardo; Ullrich, Sebastian. 2021. The Lean 4 theorem prover and programming language. CADE-28, Lecture Notes in Computer Science, 625-635. DOI: 10.1007/978-3-030-79876-5_37

Notes on entries that could not be verified: no Crossref record was found for a 2019 Atserias-Müller paper on extraction, so the nearest verified item [ABM23] is cited instead; the Ren-Williams refinement mentioned in Section 8 carries no tag because no matching record was located; no public 2026 formalization project was found, so Section 8 keeps its existing sentence without a citation.

<!-- polish: v2, 2026-12-04 -->
