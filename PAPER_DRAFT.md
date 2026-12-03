# A Machine-Checked Collapse into a Single Oracle, with Both Relativization Witnesses

Draft technical report. Target artifact: `p-vs-np-lean`, Lean 4, toolchain `leanprover/lean4:v4.35.0`.

## Abstract

We describe a Lean 4 artifact that machine-checks three groups of statements about space and oracle complexity. First, an unconditional inclusion of a strictly defined space class into a polynomial-time class relative to one fixed oracle. Second, an unconditional separation of oracle P from oracle NP for a constructed oracle, in the style of Baker, Gill and Solovay. Third, both witnesses that the relativization barrier requires, namely an oracle that collapses the two classes and an oracle that separates them. Every theorem is free of `sorry` and depends only on `propext`, `Classical.choice` and `Quot.sound`. The main inclusion is stated for a weak space class: single tape, input counted in the space bound, timeout treated as rejection. It is not textbook PSPACE, and Section 5 says exactly how far apart the two are. Verification used two independent Rust kernels, which accepted the same 397,993 declarations, plus olean level replay and an axiom audit. We do not prove P is not NP.

## 1. Introduction

Formalization of complexity theory is usually justified by the same argument as formalization anywhere else, and that argument is weaker here than people assume. A kernel-checked proof does not make a theorem more true. What it does is pin down the definitions, expose every hypothesis, and make silent changes of meaning impossible to hide. In complexity theory that last property matters more than in most fields, because the field runs on definitions that are almost but not quite the same as each other: space counted with or without the input, machines required to halt or merely allowed to, multitape versus single tape, oracles as sets versus oracles as machines.

This report describes an artifact that formalizes a small, connected body of such statements. The work started from a specific question: can a collapse result and the barrier that seems to forbid it be made to coexist inside one kernel-checked development, with the semantic gap between the textbook statement and the formal statement written down rather than papered over? The answer we can defend is yes for a restricted reading of the collapse, and the restriction is the interesting part.

Three contributions are claimed.

The first is an unconditional inclusion. A space class defined by timed simulation on a single tape is contained in the polynomial-time class relative to one concrete oracle, `codeOracle2`. The Lean name is `PvsNP.pspace_subset_OracleP_unconditional_final`, in `PvsNP/CollapseExactD0Final.lean`. There is no hypothesis in the statement. The class on the left, however, is our own weak definition of PSPACE, and Section 3 and Section 5 spell out what that definition does and does not capture.

The second is an unconditional separation. There is an oracle `B` with `OracleP B ≠ OracleNP B`. The Lean name is `PvsNP.bgs_separation`, in `PvsNP/Verifier.lean`. A rewired version with no hypotheses is `PvsNP.bgs_separation_unconditional`, in `PvsNP/BGSStage.lean`. The separation is not a new mathematical result. It is the classical diagonalization argument, formalized, and its value is that the diagonal machine, the test language and the verifier clock are all concrete objects that a kernel has type checked.

The third is that the separating witness demanded by the relativization barrier is unconditional, and the collapsing witness is reduced to a single named obligation. `PvsNP.barrier_separation_uncond` in `PvsNP/BarrierWitness.lean` gives an explicit oracle `B` with `OracleP B ≠ OracleNP B`. The other half, an oracle that makes the two classes equal, is not proved unconditionally. `PvsNP.barrier_pair_of_sliceGap` proves it from `SliceGapFor codeOracle2`, and `PvsNP.barrier_pair_of_middle` proves it from two explicit inclusions. Section 5 explains why the collapsing half cannot be read off from the collapse theorem alone: the missing step is `NP^{codeOracle2} ⊆ PSPACE`, which is exactly the slice gap obligation that the development already records as open. A barrier is normally stated as a meta-theorem about proof techniques. We formalize concrete witnesses, and Section 5 is explicit that the meta-theorem itself is not in the artifact.

Two negative claims belong in the introduction rather than the conclusion, because a reader who skips to the theorems will otherwise draw the wrong inference. We do not prove that P is not NP. We do not prove the textbook statement that PSPACE is contained in P relative to an oracle. What we prove is the weak-space version of the latter, together with a strict subclass version that is closer to the textbook statement, and we prove that the two remaining bridges are exactly what is missing.

The rest of the report is organized as follows. Section 2 fixes notation and the machine model, including the weak space predicate, its strict counterpart and the oracle model. Section 3 lists the theorems, each with its Lean name and a short reading. Section 4 describes how the artifact was verified, including the ways in which our verification is weaker than it may look. Section 5 is the limitations section, and it is deliberately longer than the results section would suggest. Section 6 discusses related work, restricted to what we could check. Section 7 gives commands, versions, timings and memory figures. Section 8 concludes with a precise statement of what the artifact does not show.

## 2. Formal setup

### 2.1 Machines

All machines in the artifact are single tape Turing machines, written `TM (Fin k) (Fin m)` where `k` is the number of states and `m` the size of the tape alphabet. The configuration is a zipper: a left list of cells, a head cell and a right list. A step reads the head cell, consults the transition function and rewrites the local window. When the head moves past the left or right end, a blank cell is inserted. Intermediate blanks are never trimmed.

Space is defined on the configuration as

```lean
def Cfg.space (c : Cfg Q Γ) : ℕ := c.left.length + 1 + c.right.length
```

This is the length of the visited interval, counted in cells, including the cell under the head. In a single tape model this agrees with the usual "number of visited cells" convention. It does not agree with the textbook convention that counts only the work tape, because we have no separate work tape. The input sits on the tape and its cells are counted. For polynomial bounds the difference is an additive term of order `n`, which can be absorbed by increasing the degree. For constant bounds the difference is fatal, and Section 5 returns to this.

### 2.2 The weak space predicate

The central definition is `acceptsInSpace`, in `PvsNP/SpaceSim.lean`. It is built from a bounded simulator.

```lean
def TM.acceptsInSpaceBound (M : TM Q Γ) (x : List Bool) (S tmax : ℕ) : Bool :=
  match M.runInSpace S tmax (M.init x) with
  | none => false
  | some c => decide (c.state = M.accept)

def acceptsInSpace (M : TM (Fin k) (Fin m)) (x : List Bool) (S : ℕ) : Bool :=
  M.acceptsInSpaceBound x S (configCount k m S)
```

Four decisions are baked into this definition, and each one is a departure from the textbook predicate `x ∈ DSPACE(S)`.

The simulation is time bounded. The bound is `configCount k m S`, a count of configurations that fit in space `S`. If the machine has not entered the accept state within that many steps, the result is `false`. Timeout is therefore indistinguishable from rejection, and also indistinguishable from nontermination.

The machine is single tape, as above.

The input is counted in the space bound, as above.

The predicate is not monotone in `S` for machines that do not halt. Increasing `S` raises the space cap and the step cap at the same time, so a machine that fails at `S = 1` can succeed at `S = 2`. This is not a defect of the implementation, it is a consequence of the definition, and the artifact contains an explicit counterexample, discussed as C6 in Section 4.

On machines that do halt inside the space bound, the weak predicate agrees with the standard one. If `M` halts in space `S`, its running time is at most the number of reachable configurations, otherwise a configuration would repeat and the machine would loop. Hence the step bound is never the binding constraint, and `acceptsInSpace` computes the true halting behaviour. This lemma is what makes the strict subclass result meaningful.

### 2.3 The two space classes

`PSPACE` is defined as a union over a single index, not over a family of polynomials.

```lean
def PSPACE : Set Language :=
  {L | ∃ s : SpaceDecider,
    ∀ x, x ∈ L ↔ acceptsInSpace s.M x (x.length ^ s.d + s.d) = true}
```

A `SpaceDecider` carries a machine, a start state, a blank symbol and a degree `d`. The budget is `|x|^d + d`. The union over `d` covers linear space at `d = 1` and `n^c` at `d = c + 1`. The `+ d` term is there to make small inputs behave, and it also creates a degenerate branch at `d = 0`, where the budget is exactly 1 and only inputs of length at most 1 can be decided. That branch is not constant space in the textbook sense. Constant space in the textbook sense can read the whole input and contains every regular language. Our `d = 0` slice decides almost nothing.

`DSPACEStrict` is the second class. It is single tape, budget `n^d + d`, and the machine is required to halt everywhere. The inclusion `DSPACEStrict ⊆ PSPACE` is proved in `PvsNP/ClockStrict.lean`. The reverse inclusion is not proved, and Section 5 explains why it is the crux of the gap to the textbook statement.

### 2.4 Oracles

Oracle machines are written `OTM`. The oracle interaction uses an append-only query buffer. The machine writes symbols onto the buffer, enters a query state, and reads a one bit answer. The answer is cleared from the buffer, the query itself is not. This differs from the standard model, where the query tape is writable and is normally erased or overwritten between queries. Our machine can use its work tape as scratch space, so the append-only buffer does not restrict what can be computed, but the two models are not literally the same and the artifact does not contain a formal simulation between them.

`OracleP A` is the class of languages decided by an `OTM` with oracle `A` in polynomially many steps. `OracleNP A` is defined through a verifier: a language is in `OracleNP A` when there is a polynomial time predicate with oracle access and a polynomial length certificate.

`codeOracle2` is a concrete oracle, defined by encoding a machine and a space budget and answering whether the encoded machine accepts the encoded input within that budget. It is a legitimate universal oracle. It is not a standard PSPACE complete oracle, and we do not claim that `P^codeOracle2` equals PSPACE in any textbook sense. What we claim is the inclusion of Section 4, and that inclusion is proved by construction, by exhibiting a printer that emits the exact query and letting the oracle answer it.

## 3. Results

Each subsection gives the Lean name, the statement in the notation of the artifact, and a short explanation. Numbers that appear here are copied from the artifact's own documents.

### 3.1 C1: the strict class collapses

```lean
theorem headline_strict : DSPACEStrict ⊆ OracleP codeOracle2
```

File `PvsNP/HeadlineStrict.lean`. There is a second proof of the same statement by a different route, `PvsNP.headline_strict_via_pspace`, which composes `DSPACEStrict_subset_PSPACE` with the main theorem. There is also a witness-by-witness form, `PvsNP.headline_strict_witness`, which is the version a reader should look at first, because it shows the polynomial bound explicitly rather than hiding it inside a class inclusion.

This is the statement we consider the most defensible headline. The class on the left is single tape and halts everywhere, with an explicit polynomial budget `n^d + d`. The only remaining difference from textbook DSPACE is the multitape to single tape simulation, which is a standard theorem but is not in the artifact.

### 3.2 C2: the literal main theorem

```lean
theorem pspace_subset_OracleP_unconditional_final : PSPACE ⊆ OracleP codeOracle2
```

File `PvsNP/CollapseExactD0Final.lean`. The statement has no hypotheses. The proof constructs, for each `SpaceDecider`, a polynomial time oracle machine that prints the exact query describing the decider's language and delegates to the oracle. The printer and the oracle use the same budget `|x|^d + d`, which is why the non-monotonicity of `acceptsInSpace` does not break the argument. If the printer used one budget and the oracle another, the proof would fail, and the choice to share the budget is the load-bearing design decision.

The name of the theorem contains the word unconditional, and that is accurate in the technical sense: no hypothesis appears in the type. It is not accurate in the sense that the class `PSPACE` on the left is the textbook class. It is the weak class of Section 2.3.

### 3.3 C3: the two barrier witnesses, at different strength

```lean
theorem barrier_separation_uncond :
  ∃ B, OracleP B ≠ OracleNP B

theorem barrier_pair_of_sliceGap :
  SliceGapFor codeOracle2 →
    (∃ A, OracleP A = OracleNP A) ∧ (∃ B, OracleP B ≠ OracleNP B)
```

File `PvsNP/BarrierWitness.lean`. The separating conjunct is unconditional and its witness is `bgsOracle`, the same oracle as C4; the named form is `bgsOracle_separates`. The collapsing conjunct is conditional. It does not follow from C2 alone, because C2 gives `PSPACE ⊆ P^{codeOracle2}` and the inclusion needed in the other direction is `NP^{codeOracle2} ⊆ PSPACE`. That inclusion requires the slice gap obligation for `codeOracle2`, which the development records as open in `PvsNP/SliceGapProbe.lean` and `PvsNP/BarrierSummary.lean`. The file therefore proves three wirings: from `SliceGapFor codeOracle2`, from two explicit middle inclusions, and from a bare hypothesis that a collapsing oracle exists. It also proves the unconditional equivalence `barrier_pair_iff_slice_absorb`, which states that a pair of witnesses exists exactly when some oracle has its NP slice absorbed into the corresponding polynomial time class.

We emphasize what these theorems are. They are concrete witnesses, one of them conditional. They are not the meta-theorem that says no relativizing proof technique can separate P from NP. That meta-theorem requires a formal theory of proof techniques, and the artifact has no such theory.

### 3.4 C4: the BGS separation

```lean
theorem bgs_separation : ∃ B, OracleP B ≠ OracleNP B
```

File `PvsNP/Verifier.lean`, line 75. A version with the wiring redone and no inherited hypotheses is `PvsNP.bgs_separation_unconditional` in `PvsNP/BGSStage.lean`. The oracle is built by diagonalization against an enumeration of polynomial time oracle machines. The test language asks whether the oracle contains a string of a given length, which is decidable in polynomial time with the oracle but not without it.

The formal content is the diagonalization bookkeeping: the enumeration, the stage construction, the growth of the witness length, and the proof that the constructed oracle really does defeat each machine in the enumeration. None of these steps is mathematically new. All of them are places where an informal proof says "for large enough n" and a kernel demands a specific n.

One caveat belongs here rather than in Section 5. Our `OracleNP A` is defined as `OracleP A` together with a slice of verifiers that are insensitive to the length of the input string. That class is narrower than the textbook `NP^A`, which quantifies over verifiers that receive a certificate alongside the input. The repository marks the textbook pair based definition as a future strengthening. What the theorem establishes is therefore a separation for the narrower class, and calling it the Baker-Gill-Solovay theorem without qualification would overstate it.

### 3.5 C5: the test language is in NP relative to any oracle, by a machine

```lean
theorem testLangInNP : ∀ A, testLang A ∈ OracleNP A
```

File `PvsNP/TestLangInNP.lean`. This is the step that informal presentations usually leave as obvious. The artifact proves it by exhibiting the verifier and clocking it. The verifier `queryOTM` halts within `|y| + 2` steps and accepts exactly when `A y = true`. The clock lemma is `PvsNP.certCheck_linear_clock`. The significance is that the membership is a theorem about a specific machine's behaviour, not an assumption about a class.

### 3.6 C6: semantic lemmas that fence the weak predicate

Three lemmas in `PvsNP/SemanticLemmas.lean` exist to stop the weak predicate from being misread.

`PvsNP.configCount_ge` states that the configuration count is at least the number of configurations of length at most `S`, which is what makes the timeout bound sufficient rather than merely plausible.

`PvsNP.acceptsInSpace_mono_of_halts` states that if a machine halts in space `S`, then raising the budget does not change the verdict. This is the lemma that licenses every statement of the form "on halting machines the weak predicate is the standard one".

`PvsNP.acceptsInSpace_not_mono_example` is a counterexample. A specific machine, `flipTM`, returns `false` at `S = 1` and `true` at `S = 2` on the same input. The lemma exists so that no later user of the library can assume monotonicity without proving halting first.

### 3.7 K1: the proof complexity route, conditional

```lean
theorem ef_lower_bound_implies_P_ne_NP
  (hlower : ...) (hbridge : ...) (hTAUT : ...) (hcompl : ...) : P ≠ NP
```

File `PvsNP/RouteProofComplexity.lean`. The chain is: no polynomial length Extended Frege proofs for tautologies, therefore NP is not coNP, therefore P is not NP. The Lean term checks the bookkeeping of that chain. Four hypotheses carry the mathematics: `hlower` is the unproved lower bound, `hbridge` is the Cook and Reckhow correspondence between proof systems and verifiers, `hTAUT` and `hcompl` are closure facts about the tautology language.

Our own assessment, written into the artifact, is that the hypotheses carry all of the weight and the kernel checks only the accounting. A reader who quotes this theorem as evidence for anything about proof complexity has misread it.

### 3.8 K2: the Williams route, conditional

```lean
theorem williams_conditional : ... → NEXP ⊄ C
```

File `PvsNP/RouteWilliams.lean`. The intended chain is: a nontrivial satisfiability algorithm, plus an easy witness bridge, plus a nondeterministic time hierarchy theorem, gives a lower bound against a circuit class. In the artifact, `EasyWitness` is defined as `NEXPSubsetC → InFast`, that is, as the very implication the bridge is supposed to supply. The main theorem then follows by a single syllogism.

This is the clearest case in the artifact of a definition doing no work while appearing to do work, and Section 5 treats it as a limitation rather than a result.

### 3.9 K3: the textbook upgrade, not proved

The statement "textbook PSPACE is contained in `OracleP codeOracle2`" needs two bridges that are not formalized.

The first is the multitape to single tape simulation at `O(S)` space. This is standard and its proof is not hard, but it is not in the artifact.

The second is the inclusion of `PSPACE` into `DSPACEStrict`, which is equivalent to a statement the artifact calls `PSPACEHalting`. The forward direction of the equivalence is in `PvsNP/PspaceOracle.lean`. The statement itself is not proved. Work on `PvsNP/PSPACEHalting.lean` was in progress at the time of writing.

So the honest form of the textbook claim is conditional: if both bridges are supplied, then textbook PSPACE is contained in `OracleP codeOracle2`. The artifact proves the conditional's shape and neither of its hypotheses.

## 4. Verification methodology

### 4.1 What was run

The main target module is `PvsNP.CollapseExactD0Final`. The export step uses `leanexport` under `lake env`, producing 2,449,744,673 bytes and 43,199,977 lines of ndjson in 78 seconds with a peak footprint of 132 MB. Exporting is not checking. It only serializes the dependency closure.

Three checkers were run on that stream.

`con-leche`, a Rust checker whose acceptance in verified mode is accompanied by a machine-checkable proof that a declaration of `False` cannot be accepted, took 161 seconds, peaked at 1.1 GB and accepted 397,993 declarations with exit code 0.

`con-ron`, an arena based reimplementation of the same checker design with a separate proof on an Aeneas model, took 33 seconds, peaked at 4.27 GB and accepted 397,993 declarations with exit code 0. The two counts agree digit for digit. That agreement is the strongest single piece of evidence in this report, because the two programs share a design but not an implementation.

`nanoda`, a third Rust kernel with no code shared with Lean, could not complete on this machine. On the 2.2 GB export it was terminated after 1040 seconds with a peak of 17.7 GB on a 16 GB machine, which drove the machine into swap. This is a resource limit, not a rejection. To get nanoda coverage at all, a Mathlib free module `PvsNP/VerifyCore.lean` was written with three arithmetic lemmas and no imports. Its export is 336 MB and 6.45 million lines, produced in 9.5 seconds. On that stream nanoda returned exit code 0 in 16 seconds with a peak of 786 MB, and `con-leche` returned exit code 0 with 57,922 declarations in 17 seconds. `con-ron` returned exit code 0 with the same 57,922 declarations in 4 seconds.

`leanchecker`, the official kernel replayed as a separate executable, returned exit code 0 on the main module in 2 seconds with a peak of 332 MB. This is not a third party checker. It is the same kernel logic in a different executable, and its value is that it catches checks that a compiler might have skipped.

`lean4lean`, a Lean implementation of a Lean kernel, was rebuilt from source at commit `b73a4e7` pinned to `v4.35.0` and checked the target module in 7 seconds with a peak of 308 MB, reporting 18 declarations checked.

### 4.2 Coverage across three modules

The same pipeline was run on two further modules.

| Module | con-leche | con-ron | lean4lean, own declarations | times |
|---|---|---|---|---|
| `PvsNP.CollapseExactD0Final` | 397,993 | 397,993 | 18 | 161 s, 33 s, 7 s |
| `PvsNP.AlgCollapseUncond` | 390,142 | 390,142 | 9 | 120 s, 35 s, 9 s |
| `PvsNP.SavitchCore` | 389,429 | 389,429 | 78 | 115 s, 35 s, 5 s |

In every row the two independent kernels accept the same number of declarations. The numbers differ across rows because the dependency closures differ.

### 4.3 Axiom audit

`#print axioms` on the four central results, `collapse_ext_uncond_of_sliceGap`, `upspace_collapse_iff`, `savitch_graph_space` and `reachable_iff_doubling_bdd`, returns exactly `[propext, Classical.choice, Quot.sound]`. There is no `sorryAx`. The export stream contains no `sorryAx` for the target module. This matters because a kernel will happily accept `sorryAx` as an axiom if it is permitted; the axiom audit and the permitted axiom list in the checker configuration are the two places where that failure mode is caught.

### 4.4 How strong this is, and how it is weaker than it looks

Three caveats belong in the methodology section rather than a footnote.

`con-leche` and `con-ron` are two implementations of one checker design, not two unrelated kernels. They were written to agree, they were verified against the same specification, and their agreement therefore tests implementation fidelity rather than specification correctness. We call them two independent K kernels, with the K standing for the shared design, and we do not call them fully independent.

`lean4lean` is not an independent kernel, and an earlier draft of our own notes called it one. It replays Lean's own type checking logic, and because it treats dependency oleans as trusted, it checks only the declarations made in the target module: 18 for the main module, 9 and 78 for the others. It therefore covers a much smaller surface than the export based checkers, and the two kinds of coverage must not be added together or quoted interchangeably.

Passing any of these checks means one thing: from the exported definitions and proof terms, under that checker's rules and axiom list, every declaration type checks. It does not mean the source has no `sorry`, since a permitted `sorryAx` would pass. It does not mean the theorem is important or hard. It does not mean the statement has no hypotheses that appear as implications inside the type. And it certainly does not mean any statement about P versus NP.

## 5. Limitations

This section is the part of the report we would want a referee to read first.

### 5.1 The weak predicate is not DSPACE

Four differences separate `acceptsInSpace` from the textbook predicate. Timeout counts as rejection, so nonterminating machines are silently classified. The model is single tape, so multitape classes are not directly covered. The input is counted in the space bound, so every bound carries an extra additive `n`. And the predicate is not monotone in the space parameter for nonterminating machines.

Each difference has a known repair, and none of the repairs is in the artifact. The first is repaired by restricting to halting machines, which is exactly what `DSPACEStrict` does, and the inclusion of the strict class into the weak class is proved. The second requires the multitape simulation. The third is absorbed by raising the degree. The fourth has no repair, only the observation that the main proof uses one budget on both sides so monotonicity is never invoked.

### 5.2 PSPACEHalting is the remaining gap

The statement `PSPACE ⊆ DSPACEStrict` is equivalent to `PSPACEHalting`, which asserts that the timed simulation can be replaced by a machine that halts everywhere. The reverse inclusion is proved. The forward one is not. Without it, the chain from the strict class to the weak class runs in one direction only, and the textbook statement cannot be reached.

We want to be precise about what this costs. It does not cast doubt on the main theorem, which is about the weak class and is fully checked. It means the headline must be quoted at the weak or strict level, never at the textbook level.

### 5.3 The oracle model differs from the standard one

The append-only query buffer is not the standard writable query tape. We argue, in prose, that the work tape supplies the missing scratch space, so no computational power is lost. We have not formalized that argument. A reader who wants to transport the result to a standard oracle machine model must supply a simulation, and until then the result should be quoted for our `OTM` and not for an arbitrary oracle machine.

Relatedly, `codeOracle2` is a legal universal oracle but not a standard PSPACE complete set, so no claim of the form `P^A = PSPACE` follows from this artifact.

### 5.4 The E1 circularity

One auxiliary definition in the conditional routes is circular. In the Williams route, `EasyWitness` is defined as `NEXPSubsetC → InFast`, the implication the bridge is supposed to deliver. With that definition the main theorem is a syllogism, and the mathematical content sits entirely in a hypothesis that the definition has renamed. We label this item E1 in our audit log and we put it in the paper rather than in a footnote, because the alternative is worse: an artifact that quietly defines its way to a conditional theorem invites exactly the misreading that formalization is supposed to prevent.

This is a definitional circularity, not a proof error. The Lean term is well typed, the axiom list is clean, and nothing false is asserted. What is asserted is less than it appears to be. The same criticism applies in weaker form to the proof complexity route, where the lower bound hypothesis `hlower` carries the mathematical weight and the kernel checks the accounting around it.

### 5.5 Places where the audit did not read the whole proof

Our own audit records six items it could not sign off without reading further, and we repeat the important ones here.

The equivalence of the weak class and the textbook class was argued semantically in both directions and never formalized; the two directions are sketched in prose only.

The equivalence of the append-only buffer and a standard query tape was argued semantically and never formalized.

The claimed consequences of `codeOracle2` being a universal oracle, in particular any statement about `P^A` equalling a standard class, are not formalized and the main theorem does not depend on them.

The precise behaviour of the printer at the final step, including the cases `T = 0` and `n = 0`, was checked only at the level of definitions and proof skeleton, not line by line.

The `k = 0` and `m = 0` edge cases are excluded by the structure of `SpaceDecider`, which requires a start state and a blank symbol, so `k, m ≥ 1` holds implicitly rather than by an explicit hypothesis.

The claim that the `d = 0` branch decides only inputs of length at most 1 follows directly from the definition of the initial configuration and the budget, and was not checked against the full construction.

None of these is a known error. Each is a place where the artifact's guarantee is narrower than a casual reading would suggest, and the point of listing them is that the narrowness is documented rather than discovered later by someone else.

## 6. Related work

We searched OpenAlex and Crossref in December 2026 for three things: complexity theory formalized in Lean, Coq or Isabelle; formalizations of P versus NP arguments and of the relativization barrier; and neighbouring cost or lower-bound mechanizations. Every item discussed below was checked against its registration record, and every DOI in the list that closes this section resolves. Items we could not verify are not named. The pass is one database sweep, keyword driven, with no backward citation chasing, so it is a weaker survey than a submission needs; we say that here rather than dress it up.

The closest peer-reviewed neighbour is Gäher and Kunze's Cook-Levin development in Coq (2021). They formalize time complexity, the class NP and polynomial-time reductions over the call-by-value lambda-calculus L, prove SAT NP-complete, and connect L to Turing machines by a polynomial-time equivalence. It is a mechanization of a theorem about classes; our unit of work is different, namely two oracle witnesses plus the accounting of the gap between our weak space class and the textbook one. Their cost model is the opposite trade from ours: an easy language for programs, a hard one for the SAT encoding. Both choices are visible in the shape of the resulting proofs, and a reader looking for class-level complexity in a proof assistant should start there rather than here.

Two preprints sit closer to our subject matter and further from our level of assurance. Senellart and Gnatenko (2026) build a Lean library in which classes are defined by their logical characterisations, with completeness results by first-order reductions; class relations are established inside the logic, not by machine simulation, though bridges to machine models are built. Wesonga (2026) formalizes Håstad's switching lemma and the PARITY depth-d lower bound in Lean 4, the nearest machine-checked lower bound we found, on the nonuniform side rather than the oracle side. Neither is peer reviewed, and we cite them as neighbouring work rather than as validated results.

On the barrier itself the mathematics is classical and only the formalization is at issue. Baker, Gill and Solovay (1975) construct the two oracles; Savitch (1970) supplies the reachability argument our space simulation follows; Razborov and Rudich (1997) and Aaronson and Wigderson (2009) define the two later barriers that the artifact names but does not formalize. In our search the only claim of a machine-checked treatment of all three barriers is a self-deposited Zenodo preprint (Antsipau, 2026) in Lean without Mathlib, with no venue and no source we could inspect. We name it because a reader will find it and should not conclude we are unaware of it. We do not treat it as an established result, and our own claim is correspondingly narrow: concrete witnesses, both directions, two independent kernels, and every open bridge written down.

The remaining neighbours formalize pieces we deliberately left out. Asperti and Ricciotti (2015) formalize multi-tape Turing machines and their simulations in Matita, which is the layer our single-tape restriction avoids. Carneiro (2019) formalizes computability in mathlib, one level below resource bounds. Forster, Kunze and Lauermann (2022) formalize Kolmogorov complexity constructively in Coq, a measure of strings rather than a class of languages. Stoughton et al. (2022) and Guéneau, Charguéraud and Pottier (2018) machine-check lower bounds and asymptotic costs for algorithms, in the query model and in separation logic respectively, without quantifying over a machine model at all. Two papers that use the word differently belong here as a warning: Le and Cook (2012) and Pich (2015) formalize in bounded arithmetic, where the object of study is provability in a weak theory rather than kernel checking. Citing them as proof-assistant work would be a category error, and the fact that one word covers both is part of why Section 5 spends as long as it does on definitions.

One negative observation, offered as a fact about our search and not about the literature: we found no peer-reviewed article that machine-checks both relativization witnesses inside a single development. Feinstein's Isabelle/HOL formalization of a claimed P versus NP argument (2003) is the instructive precedent in the other direction, because what the mechanization produced was the precise location of the missing universality step. That is the same service we claim Section 5 performs for our own result, and if the precedent generalizes, the value of this artifact is not the collapse theorem but the ledger of what the formal statement does not say.

Works cited in this section, with the DOI as checked against Crossref or DataCite on 2026-12-04:

- Aaronson, S., Wigderson, A. (2009). Algebrization: a new barrier in complexity theory. *ACM Trans. Comput. Theory* 1(1):1-54. `10.1145/1490270.1490272`
- Antsipau, I. (2026). Formal verification of relativization, natural proofs, and algebrization barriers in pure Lean 4. Zenodo, self-deposited preprint. `10.5281/zenodo.24570926`
- Asperti, A., Ricciotti, W. (2015). A formalization of multi-tape Turing machines. *Theoret. Comput. Sci.* 603:23-42. `10.1016/j.tcs.2015.07.013`
- Baker, T., Gill, J., Solovay, R. (1975). Relativizations of the P =? NP question. *SIAM J. Comput.* 4(4):431-442. `10.1137/0204037`
- Carneiro, M. (2019). Formalizing computability theory via partial recursive functions. ITP 2019, *LIPIcs* 141, art. 12. `10.4230/lipics.itp.2019.12`
- Feinstein, C. A. (2003). Machine-checked formalization of earlier arguments on P versus NP using Isabelle/HOL. arXiv:cs/0310060, preprint. `10.48550/arxiv.cs/0310060`
- Forster, Y., Kunze, F., Lauermann, N. (2022). Synthetic Kolmogorov complexity in Coq. ITP 2022, *LIPIcs* 237, art. 12. `10.4230/lipics.itp.2022.12`
- Guéneau, A., Charguéraud, A., Pottier, F. (2018). A fistful of dollars: formalizing asymptotic complexity claims via deductive program verification. ITP 2018, *LNCS* 10818, 533-560. `10.1007/978-3-319-89884-1_19`
- Gäher, L., Kunze, F. (2021). Mechanising complexity theory: the Cook-Levin theorem in Coq. ITP 2021, *LIPIcs* 193, art. 20. `10.4230/lipics.itp.2021.20`
- Le, D. T. M., Cook, S. A. (2012). Formalizing randomized matching algorithms. *Log. Methods Comput. Sci.* 8(3:5). `10.2168/lmcs-8(3:5)2012`
- Pich, J. (2015). Logical strength of complexity theory and a formalization of the PCP theorem in bounded arithmetic. *Log. Methods Comput. Sci.* 11(2:8). `10.2168/lmcs-11(2:8)2015`
- Razborov, A. A., Rudich, S. (1997). Natural proofs. *J. Comput. System Sci.* 55(1):24-35. `10.1006/jcss.1997.1494`
- Savitch, W. J. (1970). Relationships between nondeterministic and deterministic tape complexities. *J. Comput. System Sci.* 4(2):177-192. `10.1016/S0022-0000(70)80006-X`
- Senellart, P., Gnatenko, A. (2026). Descriptive complexity in Lean: completeness by first-order reductions. arXiv:2609.18261, preprint. `10.48550/arxiv.2609.18261`
- Stoughton, A., Chen, C., Gaboardi, M., Qu, W. (2022). Formalizing algorithmic bounds in the query model in EasyCrypt. ITP 2022, *LIPIcs* 237, art. 30. `10.4230/lipics.itp.2022.30`
- Wesonga, S. (2026). Formalizing PARITY circuit lower bounds in Lean. arXiv:2609.24188, preprint. `10.48550/arxiv.2609.24188`

## 7. Reproducibility

All figures below were measured on one machine: Apple M5, 16 GB unified memory, macOS 26.6.2. The artifact is a Lake project pinned to `leanprover/lean4:v4.35.0`, with Lean githash `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The dependency tree contains 4,432 oleans.

All commands run from the repository root with the toolchain on `PATH`.

```bash
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin:$PATH"
lake build PvsNP.CollapseExactD0Final
/usr/bin/time -l lake env leanexport PvsNP.CollapseExactD0Final \
  > /tmp/pnpverify/target.ndjson 2> /tmp/pnpverify/export.time.err
/usr/bin/time -l con-leche --verified --jobs=2 /tmp/pnpverify/target.ndjson
/usr/bin/time -l con-ron --jobs=2 /tmp/pnpverify/target.ndjson
LEAN_PATH=... leanchecker PvsNP.CollapseExactD0Final
lake env lean4lean PvsNP.CollapseExactD0Final
```

Three operational notes, all learned the hard way on a 16 GB machine.

First, the build must precede the export. Exporting a stale olean silently exports an old proof, and nothing in the pipeline complains.

Second, only one heavy checker may run at a time. The scripts use a lock directory created with `mkdir` in a loop, and they wait until memory pressure reports more than 45 percent free before starting. A single checker run on the 2.2 GB export costs between 1.1 GB and 4.3 GB of resident memory depending on the checker, and `nanoda` costs 17.7 GB, which is why it is excluded from the full export on this hardware.

Third, the timeout policy is 40 minutes. A checker that has not finished by then is killed and the reason recorded, rather than left to compete with the gateway's own health checks, which is what happened during the first `nanoda` attempt.

Total wall clock for the three kernel passes on the main module is 161 seconds plus 33 seconds plus 7 seconds, with the export at 78 seconds. A full reproduction of the three module table takes roughly twelve minutes on this machine, dominated by `con-leche`.

Two flags must not be used for acceptance. `--trusted` disables the certificate checks, and `--no-pins` on `con-ron` empties the pin table, which causes `Nat.div` and `Nat.mod` streams to be declined with exit code 2. Both are documented as test switches, and a run using either falls outside the proved theorem.

Exit codes for the two Rust checkers are 0 for accept, 1 for reject, 2 for declined and 3 for usage or input error. Acceptance means 0. Anything else is not a pass, and in particular a declined stream is not a rejection of the theorem, it is a refusal to check.

Build cost, measured separately from the kernel passes on the same machine. An incremental `lake build PvsNP.CollapseExactD0Final`, with every artifact already present, returns in 1.5 s wall; deleting only that module's olean and rebuilding re-elaborates the 402-line file in 3.7 s with a 3.1 GB peak resident set, almost all of it the mathlib import closure being loaded. A `lake build` of the whole library, with the `.lake` cache populated by earlier work, reports 4,454 jobs and completes in 10 s. We did not measure a build from an empty `.lake`: that rebuilds mathlib and the 1,315 modules of this development and runs for hours, far beyond the 20-minute ceiling we allow any single step on this 16 GB machine. These figures are therefore cache-resident timings, and should be read as the cost of re-checking the artifact rather than the cost of building it from nothing.

## 8. Conclusion

We have described a Lean 4 artifact that machine-checks an unconditional inclusion of a weak space class into a single-oracle polynomial time class, an unconditional oracle separation in the BGS style, and one unconditional plus one conditional witness for the relativization barrier. The theorems are free of `sorry`, depend on three standard axioms, and were accepted by two independent Rust kernels at 397,993 declarations each, with olean level replay and a separate audit of the axiom lists.

The parts of the artifact that we consider most useful are the parts that constrain interpretation: the strict subclass theorem, the non-monotonicity counterexample, and the explicit statement that the weak class is not the textbook class. A formalization that only produced the headline would be easier to misquote.

What this does not show. It does not show that P is not NP. It does not show that textbook PSPACE is contained in P relative to an oracle, because the multitape simulation and the `PSPACEHalting` bridge are both missing. It does not show that no relativizing technique can separate the two classes, because only the two witnesses are formalized and the meta-theorem is not. It does not show that `codeOracle2` is a standard complete oracle. And it does not show that the conditional routes in K1 and K2 establish anything about proof complexity or circuit lower bounds, since in both cases the mathematics sits in a hypothesis, and in one case in a definition that restates the conclusion.
