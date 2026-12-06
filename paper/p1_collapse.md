# An Unconditional Collapse Chain and Four Exact Printers

## Abstract

We describe a machine-checked chain of theorems in Lean 4 that connects three objects: an unconditionally constructed oracle at which the two oracle classes differ, an unconditional inclusion from PSPACE into the polynomial-time oracle class of a second constructed oracle, and a conditional collapse theorem that turns a named machine-level condition about that oracle into equality of the two oracle classes. We also describe four exact printer constructions and one decoder that supply the machine-level content behind the inclusion. The chain is a collapse result, not a difference result, and the remaining hypothesis is named rather than hidden.

## 1. Introduction

Relativized complexity is a graveyard of plausible arguments. The Baker, Gill, and Solovay theorem [BGS75] shows that there are oracles relative to which the two classes coincide and oracles relative to which they differ, so any argument that survives relativization cannot settle the unrelativized question by itself. A formalization of such results is useful precisely because it forces every machine, every budget, and every query convention to be written down.

This paper describes one such formalization, in Lean 4 [dM21], of a collapse chain. The chain has three links. The first link is an unconditional oracle difference: there is an explicitly constructed oracle `stageOracle` for which the two oracle classes are not equal. The second link is an unconditional inclusion: PSPACE is contained in the polynomial-time oracle class of a second constructed oracle, `codeOracle2`. The third link is a conditional collapse: if a specific machine-level condition, `UpspaceSliceGap`, holds for the upspace oracle, then the two oracle classes at that oracle are equal.

The wording matters. The result is a collapse, not a difference. It does not assert that the unrelativized classes are equal, and it does not assert that they are different. It asserts that a particular oracle world has equality, under a hypothesis that is stated as a proposition about a space-bounded machine. The hypothesis is not an axiom and is not hidden inside a definition; it is a named `Prop` with a machine-level reading.

The second contribution is a family of exact printers. An oracle machine in this development answers a query by writing a query string onto its tape, entering a distinguished ask state, and waiting for one bit. The oracle's answer depends on the entire query string, including the budget encoded in it. A printer is a machine that, on input `x` and with a target space decider `s`, stops in the ask state with a buffer that is exactly `codeQuery s x (|x|^d + d)`. "Exactly" means the step count and the buffer are fixed by a closed-form function of `|x|`, not merely bounded by an existential constant. Four printers cover the degree cases `d = 0`, `d = 2`, and `d ≥ 3` in two forms, and a five-symbol decoder supplies the tape-level compaction step that the general printer needs.

The paper is organized around what is checked, not around what is hoped. Section 2 describes the formal setting. Section 3 lists the results with file and theorem names. Section 4 states what the chain does not show. Section 5 relates the work to the classical results. Section 6 gives reproduction commands, and Section 7 lists limitations.

## 2. What is machine-checked

The development is a Lean 4 library with a small trusted base. The relevant files are `BGSStage.lean`, `CollapseExactD0.lean`, `CollapseExactD0Final.lean`, `CollapseExactD2.lean`, `ExactBlockOdo.lean`, `CollapseDecodeMark5.lean`, `CollapseExactBigDSmall.lean`, and `AlgCollapseUncond.lean`.

The basic objects are:

- `Oracle`, a function from bit strings to bits;
- `OracleP A` and `OracleNP A`, the polynomial-time and nondeterministic polynomial-time classes relative to `A`;
- `OTM`, an oracle Turing machine with an explicit ask state, yes state, no state, and a write-back convention;
- `SpaceDecider`, a deterministic machine with a space exponent `d` and a budget of the form `|x|^d + d`;
- `codeQuery s x S`, the query string that encodes machine `s`, input `x`, and budget `S`;
- `codeOracle2`, the oracle that answers true exactly when the query string decodes to a machine, an input, and a budget at which the machine accepts.

The oracle machine model is deliberately concrete. A query is not a mathematical oracle call with zero cost. The machine must print the whole query, including a unary budget, and the oracle is a definable predicate on the printed string. This is what makes the printer constructions non-trivial and what makes the exact step counts meaningful.

Every theorem quoted below is checked with no `sorry`, no `admit`, and no user-declared axiom. The axiom footprint is `propext`, `Classical.choice`, and `Quot.sound`, as reported by `#print axioms` at the end of each file.

## 3. Results

### 3.1 The unconditional oracle difference

The first link is the Baker-Gill-Solovay construction in machine-checked form.

- `BGSStage.lean:bgs_separation_unconditional`: there exists an oracle `A` such that `OracleP A ≠ OracleNP A`.

The proof constructs a stage oracle by diagonalization. The file also provides a slice form, `BGSStage.lean:slice_not_subset_stageOracle`, which says that a particular nondeterministic slice is not contained in the polynomial-time oracle class of the stage oracle. The two theorems are different presentations of the same constructed world. The first is an inequality of classes, the second is a witness language that separates them.

This link is unconditional, but it is not a statement about the unrelativized classes. It says that the construction works: the diagonalization has no remaining obligation. It is the formal counterpart of the classical theorem, and it is used later as a calibration point for what a collapse statement can and cannot mean.

### 3.2 The unconditional PSPACE inclusion

The second link is an inclusion that does not depend on any collapse hypothesis.

- `CollapseExactD0Final.lean:pspace_subset_OracleP_unconditional_final`: `PSPACE ⊆ OracleP codeOracle2`.

The proof goes through a family of exact printers. The high-level shape is: a space-bounded computation can be simulated by an oracle machine that, whenever it needs to know whether a configuration accepts, prints the corresponding query and asks `codeOracle2`. The simulation is polynomial-time in the original space bound, so the whole computation lands in the polynomial-time oracle class. The work is in the printers, because the oracle only answers correctly when the query string carries the exact budget.

The final theorem is assembled from two components. `CollapseExactBigDSmall.lean:pspace_subset_OracleP_of_smallD` reduces the inclusion to a condition `ExactGapSmallD`, and `CollapseExactD0Final.lean:ExactGapSmallD_final` discharges that condition. The name "smallD" refers to the two small degree cases `d = 0` and `d = 2`; the large degree case is handled unconditionally in the same file through a separate construction.

This is the genuinely unconditional part of the chain. It does not assume that the two classes collapse, and it does not assume that the named slice condition holds. It assumes only the machine definitions and the existence of the printers, which are constructed.

### 3.3 The conditional collapse

The third link turns a machine-level condition into equality at a fixed oracle.

- `Collapse.lean:122` 的 `bgs_collapse`（`AlgCollapseUncond.lean` 只 `#check`）: `UpspaceSliceGap → ∃ A, OracleP A = OracleNP A`.

The witness oracle is fixed inside the proof: it is `upspaceOracle`, and the file records the definitional equality `collapseA = upspaceOracle`. The theorem is therefore not an unconditional existence of a collapse world. It is a conditional statement with a named antecedent and a fixed witness.

The antecedent is defined in `Collapse.lean` as `UpspaceSliceGap`:

```
∀ (j : ℕ) (q : ℕ[X]), ∃ s : SpaceDecider,
  ∀ x, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ sliceLang j q
```

In words: every slice language of the upspace oracle is decided by a space-bounded machine whose budget is `|x|^d + d` for its own fixed exponent `d`. This is the machine-level content of the statement that the nondeterministic slice of the oracle is contained in PSPACE. It is not a tautology. The library does not prove it, and the file says so in its header. What the library proves is that if it holds, the collapse follows.

The shape of the chain is therefore:

1. an unconditional oracle difference at one constructed oracle;
2. an unconditional PSPACE inclusion at a second constructed oracle;
3. a conditional equality at the upspace oracle, with the missing ingredient named as `UpspaceSliceGap`.

Step 3 is a collapse. Step 1 is a difference at a different oracle. There is no contradiction between them, and the formalization keeps the two worlds separate by construction.

### 3.4 Four exact printers

The printers are the engineering core of the inclusion. Each printer is a machine that stops in the ask state with a buffer equal to `codeQuery s x S` for a specified budget `S`.

The `d = 0` printer:

- `CollapseExactD0Final.lean:printsExactQueryAt_const1`: for every space decider `s`, there is an oracle machine that prints the query with budget `1` exactly.
- `CollapseExactD0Final.lean:d0OTM_run`: the underlying machine runs for `3|x| + 8 + 1 + |d0Tail s|` steps and reaches a configuration whose buffer is `codeQuery s x 1`.
- `CollapseExactD0Final.lean:chain_gen_exact`: the block emitter has the closed-form step count `3|ys| + 8`, with the empty block case `chain_gen_exact_nil` using exactly eight steps.

The `d = 2` printer:

- `CollapseExactD2.lean:printsExactQueryAt_sq`: for every `s`, there is an oracle machine that prints the query with budget `|x|^2 + 2` exactly.
- `CollapseExactD2.lean:d2OTM_run`: the underlying machine reaches the ask configuration with the quadratic budget.
- `CollapseExactD2.lean:ExactGapD2`: the `d = 2` case of the exact printer condition.

The general printer in unary form:

- `ExactBlockOdo.lean:printsExactQueryAt_odo_unary`: for `d ≥ 3` and `n ≥ 2`, the machine prints the query with budget `|x|^d + d` using a unary encoding of the exponent.
- `ExactBlockOdo.lean:printsExactQueryAt_odo`: the general exit theorem, with an explicit step count built from the copy cost, the tick sum, and the tail length.

The general printer in full form:

- `ExactBlockOdo.lean:odo_run_gen` gives the general run theorem for the block machine, and `ExactBlockOdo.lean:odo_space` gives its space bound.
- `ExactBlockOdo.lean:printsExactQueryAt_odo` is the version used by the inclusion. It composes the `odoTM d` block machine with the code emitter and proves that the composite reaches the ask state with the exact buffer.

The decoder:

- `CollapseDecodeMark5.lean:decodeMarkTM5_run`: a five-symbol machine compacts a data segment of length `m` in `3m² + 6m + 1` steps and reaches an accepting configuration with the compacted output.
- `CollapseDecodeMark5.lean:decodeMarkTM5_run_budget`: the same run is bounded by `8L²` when `m + 2 ≤ L`, giving the quadratic budget used by the general printer.

The five-symbol alphabet is not cosmetic. The file's header records that in a four-symbol alphabet the data bit `false` and the terminator are physically indistinguishable, so a scan phase cannot cross a data `false` without mistaking it for the end of the segment. `CollapseDecodeMark5.lean` separates the data `false` from the terminator and proves the scan behavior by single-step semantics. This is a good example of a formalization forcing a representational decision that an informal description would gloss over.

The four printer cases are the reason the inclusion is unconditional for all space exponents. The `d = 0` and `d = 2` cases have constant and quadratic budgets and are handled by dedicated machines. The `d ≥ 3` case is handled by the block machine with the unary and full exit theorems. The decoder supplies the compaction primitive that the block machine uses.

## 4. What this does not show

This paper does not show that the unrelativized classes are equal or different. The collapse theorem is relative to a fixed oracle and conditional on `UpspaceSliceGap`. The oracle difference theorem is relative to a different oracle and is unconditional. Neither statement can be transported to the unrelativized world without an argument that the library does not provide.

It does not prove `UpspaceSliceGap`. The definition is a machine-level statement about every slice language of the upspace oracle. The library proves that this statement implies a collapse, and it proves the PSPACE half unconditionally, but it does not construct the space deciders required by the definition. The file's header is explicit that this is the remaining gap.

It does not prove that the two oracle classes at `upspaceOracle` are equal. It proves that they are equal if the slice condition holds. The distinction is the whole point of the paper.

It does not claim that the printer constructions are optimal. The step counts are closed-form and sufficient for the inclusion, but the constants are not optimized. The general printer's step count contains a copy cost and a tick sum that are polynomial but not tight.

## 5. Related work

The oracle difference is the Baker-Gill-Solovay theorem [BGS75]. The collapse side is in the same relativized tradition: a collapse at an oracle is not a collapse in the unrelativized world, and the formalization keeps that distinction explicit. The algebrization barrier of Aaronson and Wigderson [AW08, AW09] is the natural next question, because a collapse statement that relativizes is not automatically algebrizing. The library treats the algebrization side separately and does not claim that the collapse chain resolves it.

The formal infrastructure is Lean 4 [dM21] with Mathlib [Mathlib20].

## 6. Reproduction

From the repository root:

```
lake env lean PvsNP/BGSStage.lean
lake env lean PvsNP/CollapseExactD0.lean
lake env lean PvsNP/CollapseExactD0Final.lean
lake env lean PvsNP/CollapseExactD2.lean
lake env lean PvsNP/ExactBlockOdo.lean
lake env lean PvsNP/CollapseDecodeMark5.lean
lake env lean PvsNP/CollapseExactBigDSmall.lean
lake env lean PvsNP/AlgCollapseUncond.lean
```

The final theorem is `PvsNP.pspace_subset_OracleP_unconditional_final` in `CollapseExactD0Final.lean`. The conditional collapse is `PvsNP.bgs_collapse` in `Collapse.lean` (`AlgCollapseUncond.lean` only `#check`s it). Each file ends with `#print axioms`, and the expected footprint is `propext`, `Classical.choice`, and `Quot.sound`.

## 7. Limitations

The main limitation is the named hypothesis. `UpspaceSliceGap` is a real machine-level condition, and the library does not discharge it. A reader who wants an unconditional collapse at the upspace oracle must prove it, and that proof is not a small lemma. It requires constructing space deciders for every slice language with a uniform budget, which is the hard part of the relativized collapse argument.

The second limitation is that the oracle difference and the collapse are at different oracles. This is mathematically correct, but it means the paper cannot be read as a single statement about one world. The two constructions are kept separate on purpose, and the distinction is visible in the theorem statements.

The third limitation is engineering. The printers are large machines with many phases, and their correctness proofs are long. The step counts are sufficient but not optimized. The decoder uses a five-symbol alphabet because a four-symbol alphabet provably cannot distinguish data from terminator in the scan phase, and that representational choice propagates through the printer construction.

Within those limits, the chain is a checked map of a relativized collapse argument: the unconditional parts are unconditional, the conditional part names its hypothesis, and the witness oracle is fixed rather than existentially hidden.

## References

[AW08] Aaronson, Scott; Wigderson, Avi. Algebrization: a new barrier in complexity theory. Proceedings of the 40th Annual ACM Symposium on Theory of Computing (STOC 2008), 731-740, 2008. DOI: 10.1145/1374376.1374481

[AW09] Aaronson, Scott; Wigderson, Avi. Algebrization: a new barrier in complexity theory. ACM Transactions on Computation Theory 1(1), 1-54, 2009. DOI: 10.1145/1490270.1490272

[BGS75] Baker, Theodore; Gill, John; Solovay, Robert. Relativizations of the P =? NP question. SIAM Journal on Computing 4(4), 431-442, 1975. DOI: 10.1137/0204037

[dM21] de Moura, Leonardo; Ullrich, Sebastian. The Lean 4 theorem prover and programming language. Lecture Notes in Computer Science (CADE-28), 625-635, 2021. DOI: 10.1007/978-3-030-79876-5_37

[Mathlib20] The mathlib Community. The Lean mathematical library. Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), 367-381, 2020. DOI: 10.1145/3372885.3373824
