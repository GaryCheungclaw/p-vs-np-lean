# Three Barriers, Checked for Non-Vacuity

## Abstract

We describe a machine-checked treatment of three complexity-theoretic barriers in Lean 4: relativization, natural proofs, and algebrization. The emphasis is not on restating the barriers but on checking that the formal statements are non-vacuous. Relativization is unconditional and comes with an explicit oracle witness. The natural-proofs layer is quantitative, has a machine-checked model of its hypothesis set, and includes a refutation of an earlier vacuous formulation and a no-go theorem for a DAG-closed variant. Algebrization is conditional, with an explicit conditional witness construction. We also state what the development does not establish.

## 1. Introduction

Barrier theorems are meta-mathematical statements. They say that a certain style of proof cannot work, or that a certain property of a complexity class cannot be established by a certain method. Formalizing such a statement is valuable, but a formal statement can be worse than no statement at all: if the hypotheses are unsatisfiable or the conclusion is vacuous, the theorem is true and useless.

This paper is about the non-vacuity problem in a Lean 4 development [dM21] of three barriers. The development contains formal versions of the Baker-Gill-Solovay relativization result [BGS75], the Razborov-Rudich natural proofs framework [RR97], and the Aaronson-Wigderson algebrization barrier [AW08, AW09]. For each barrier, we ask two questions. What exactly is the formal statement? Is there a witness that the statement is doing work?

The answers differ by barrier. Relativization is the cleanest case: the library proves unconditionally that there is an oracle at which the two oracle classes differ, and it exhibits the construction. Natural proofs are the most delicate case: an earlier formulation in the library had a vacuous conclusion, and the development records a machine-checked refutation of that formulation before replacing it with a quantitative version. Algebrization is the most conditional case: the library proves the implication from an algebraically collapsing world to the non-algebrizing of the difference statement, and it builds a conditional witness, but it does not prove that such a world exists.

The paper's contribution is a ledger. For each barrier, we list the enabling witness (a model or an oracle that satisfies the hypotheses) and, where applicable, the disabling witness (a theorem that the hypotheses cannot all hold). The ledger is the answer to the non-vacuity question. A reader who wants to know whether a formal barrier is more than a tautology can look up the corresponding row.

## 2. What is machine-checked

The relevant files are `BarrierSummary.lean`, `CapOracleCollapse.lean`, `BarrierFinal.lean`, and the supporting files `BGSStage.lean`, `SecureDagUnsat.lean`, and `NaturalFix.lean`. The development uses Lean 4 [dM21] and Mathlib [Mathlib20]. The quoted theorems are checked with no `sorry`, no `admit`, and no user-declared axiom; the footprint is `propext`, `Classical.choice`, and `Quot.sound`.

The formal objects are:

- `Oracle`, a function from bit strings to bits, and the relativized classes `OracleP A` and `OracleNP A`;
- `Relativizing P`, a predicate saying that a statement about classes holds at every oracle;
- `Algebrizing P`, the algebraic-oracle analogue;
- `sepStatement`, the statement that the two unrelativized classes differ;
- `Property`, a family of Boolean functions by input length, used for the natural-proofs layer;
- `IndistSmallDag C c n₀`, the distributional indistinguishability hypothesis for a property `C`;
- `SecureAgainstSmallDag C c m`, the DAG-circuit security hypothesis used in the final no-go theorem.

The natural-proofs layer uses a DAG model of circuits, not a formula model. A property is a set of Boolean functions on `m` inputs. The uniform distribution over functions is written `PrU C m`. The hypothesis `IndistSmallDag` says that a small DAG cannot distinguish the property from a random function. This is a formal analogue of the Razborov-Rudich largeness and constructivity conditions, packaged as a distributional statement.

The algebrization layer uses `AlgCollapseWitness A`, a predicate saying that the oracle `A` is an algebraic oracle in the sense of the library, and `AlgCollapseWitness` is used to build a collapse world. The implication theorems are stated in terms of these predicates rather than in terms of an informal notion of algebraic reduction.

## 3. Results

### 3.1 Relativization: unconditional, with an explicit oracle

The relativization layer is the strongest of the three.

- `BarrierSummary.lean:barrier_relativization`: there exists an oracle `B` such that `OracleP B ≠ OracleNP B`.
- `BGSStage.lean:bgs_separation_unconditional`: the same statement, proved by the stage construction.
- `BGSStage.lean:slice_not_subset_stageOracle`: a concrete nondeterministic slice is not contained in the polynomial-time class of the stage oracle.

The proof is unconditional. The oracle is constructed by diagonalization, and the separation is witnessed by a language that is accepted by the nondeterministic oracle machine but not by any polynomial-time oracle machine. The file also provides the interface form and the slice form, so a downstream argument can use whichever presentation it needs.

The non-vacuity witness is the stage oracle itself. The library does not merely say that some oracle exists; it builds one and proves a property of a concrete slice. This is the enabling witness for the relativization row.

There is a second, subtler result in the same layer:

- `BarrierSummary.lean:barrier_collapse_not_relativizing`: the collapse statement is not relativizing.

This is the formal explanation of why the third barrier has to talk about algebraization rather than relativization. The collapse statement fails at the oracle where the two classes differ, so it is not preserved by relativization. The theorem is derived from the unconditional oracle difference.

### 3.2 Natural proofs: quantitative, non-vacuous, and DAG-refuted

The natural-proofs layer is where the non-vacuity problem is sharpest. The library records that an earlier formulation had a vacuous conclusion: the old headline was a `False` statement whose hypotheses were inconsistent. The development refutes the old headline with an explicit universal-property counterexample, `SecureDagUnsat.lean:f1_unconditional_false`, then replaces the old formulation with a quantitative one.

The quantitative theorem is:

- `BarrierSummary.lean:barrier_natural`: under a largeness hypothesis `hL`, a small-DAG test hypothesis `hsize`, the indistinguishability hypothesis `hI`, a lower bound on `m`, and a non-emptiness hypothesis `hne`, the density of the property at level `m` is at least $2^{-cm}$ and its complement is at most $(1/2)\cdot 2^{-cm}$.
- `BarrierSummary.lean:barrier_natural_codensity`: the same content in complement form, stating that the complement of the property has at most an `epsilon` fraction of all functions, with $\mathrm{epsilon} = (1/2)\cdot 2^{-cm}$.

The conclusion is not `False`. It is a pair of inequalities about the uniform distribution. The hypotheses are the formal analogues of largeness, constructivity, and usefulness. The theorem says that if a property is large, has a small DAG test, and is indistinguishable from random by small DAGs, then it cannot be extremely sparse. This is a quantitative statement about a model, not the full Razborov-Rudich meta-theorem.

The non-vacuity witness is:

- `BarrierSummary.lean:barrier_natural_not_vacuous`: there exist a property `C`, a constant `c`, and a threshold `n₀` such that `IndistSmallDag C c n₀` holds.

The file notes that the universal property is a model. This is an enabling witness: it shows that the hypothesis set is satisfiable, so the quantitative theorem is not a statement about an empty class of objects.

The disabling witness is a no-go theorem for a DAG-closed variant:

- `BarrierFinal.lean:no_natural_property_dag_closed_final`: if a property is weakly natural against the non-uniform class and is secure against small DAG circuits from `m = 1` onward, then every function in the non-uniform class leads to a contradiction.

The statement is a refutation of the combined assumptions, not a construction. It says that the DAG-closure version of the natural-proofs hypothesis cannot coexist with weak naturalness. This is the kind of result that a purely statement-level formalization would miss: the formalization of the barrier is consistent, but a stronger closure condition makes the hypothesis set inconsistent.

The layer therefore has both an enabling witness and a disabling witness. The enabling witness shows that the quantitative theorem has models. The disabling witness shows that a natural strengthening is impossible. Together they give a much sharper picture than a bare statement of the barrier.

### 3.3 Algebrization: conditional, with a conditional witness construction

The algebrization layer is conditional, and the paper says so plainly.

- `BarrierSummary.lean:barrier_algebrization`: if there exists an oracle `A` that is an algebraic collapse witness and satisfies `OracleP A = OracleNP A`, then the difference statement is not algebrizing.
- `BarrierSummary.lean:barrier_algebrization_dual`: conversely, if the difference statement is algebrizing, then no algebraic collapse world exists.

The first theorem is the barrier form: an algebraic collapse world would defeat any algebrizing proof of the difference. The second is the dual form: an algebrizing proof would rule out every algebraic collapse world. The two together pin down the logical shape of the barrier.

The library also builds a conditional witness through a capped oracle family:

- `CapOracleCollapse.lean:cap_collapse_witness`: if `capSliceGap D` holds and PSPACE is contained in the polynomial-time class of `capOracle D`, then the two oracle classes at `capOracle D` are equal.
- `CapOracleCollapse.lean:barrier_algebrization_of_capSliceGap`: if `capSliceGap D`, the PSPACE inclusion, and the algebraic-image condition all hold, then the difference statement is not algebrizing.

This is a conditional witness construction. It does not prove that the three hypotheses hold. It proves that if they hold, the algebrization conclusion follows, with the witness oracle fixed to `capOracle D`.

The layer also records a structural difference between the capped family and the original upspace family:

- `CapOracleCollapse.lean:cap_vs_upspace_cost_gap`: in the capped family, every query cost is bounded by `n^D + D`; in the original family, for every exponent `C` there is a query whose cost exceeds `|w|^C`.

This theorem is the machine-checked explanation of why the capped construction is a different family, not a cosmetic variant. It is a cost gap, and it is proved by arithmetic on the query encoding.

The non-vacuity status of the algebrization row is therefore conditional. The implication is checked, the witness construction is checked under its hypotheses, and the cost gap is checked. The existence of an algebraic collapse world is not checked, and the paper does not claim it.

### 3.4 The ledger

The three rows can be summarized as follows.

Relativization: the statement is unconditional, the enabling witness is the stage oracle, and the slice theorem exhibits a language that separates the classes at that oracle. There is no disabling witness because the statement is a theorem about a constructed world.

Natural proofs: the quantitative statement is conditional on a largeness hypothesis, a small-test hypothesis, an indistinguishability hypothesis, and a non-emptiness hypothesis. The enabling witness is the universal property model. The disabling witness is the DAG-closure no-go theorem. The earlier vacuous formulation is refuted in `SecureDagUnsat.lean`.

Algebrization: the statement is conditional on the existence of an algebraic collapse world. The enabling witness is conditional on `capSliceGap`, the PSPACE inclusion, and the algebraic-image condition. The dual theorem is a disabling witness for the existence of such a world under an algebrizing proof. The cost-gap theorem explains why the capped family is genuinely different.

## 4. What this does not show

This paper does not prove that the unrelativized classes are equal or different. The relativization theorem is about an oracle. The natural-proofs theorem is about a model of properties and DAG tests. The algebrization theorem is an implication from a collapse world.

It does not prove the Razborov-Rudich meta-theorem in its full generality. The quantitative theorem is a statement about a specific distributional model. The file is explicit that it does not prove that natural-proofs methods cannot establish the difference; it proves density and complement bounds in the model.

It does not prove that an algebraic collapse world exists. The conditional witness construction is not an existence theorem. The capped family is a construction, but its hypotheses are not discharged.

It does not settle the relationship between the three barriers. The ledger shows that each barrier has a different logical shape, but it does not prove that the barriers are independent or that one implies another.

## 5. Related work

The relativization barrier is the Baker-Gill-Solovay theorem [BGS75]. The natural-proofs barrier is the Razborov-Rudich framework [RR97]. The algebrization barrier is the Aaronson-Wigderson theorem [AW08, AW09]. The circuit lower-bound side of the story, including the non-uniform ACC bounds of Williams, is context for why these barriers matter [Wi11, Wi14]. The consistency question for circuit lower bounds in nondeterministic time is treated by Atserias, Buss, and Muller [ABM23].

To our knowledge, a separate formalization of related barrier statements exists, and it is the closest parallel effort known to us. We have not independently verified it, it is not part of the bibliography of this paper, and we make no claim about its contents. The difference we can speak to is one of scope. That effort, as we understand it, formalizes the barrier statements. This development formalizes the statements and also supplies non-vacuity evidence: an explicit oracle witness for relativization, a satisfiable model for the natural-proofs hypotheses, a machine-checked refutation of an earlier vacuous formulation, and a DAG-closure no-go theorem. We do not claim priority for any of these results. The formal statements themselves are classical, and the additional witnesses are engineering artifacts whose value is that they can be checked.

## 6. Reproduction

From the repository root:

```
lake env lean PvsNP/BGSStage.lean
lake env lean PvsNP/BarrierSummary.lean
lake env lean PvsNP/CapOracleCollapse.lean
lake env lean PvsNP/BarrierFinal.lean
lake env lean PvsNP/SecureDagUnsat.lean
lake env lean PvsNP/NaturalFix.lean
```

The three headline theorems are `PvsNP.barrier_relativization`, `PvsNP.barrier_natural`, and `PvsNP.barrier_algebrization`. The non-vacuity theorem is `PvsNP.barrier_natural_not_vacuous`. The no-go theorem is `PvsNP.BarrierFinal.no_natural_property_dag_closed_final`. Each file ends with `#print axioms`, and the expected footprint is `propext`, `Classical.choice`, and `Quot.sound`.

## 7. Limitations

The first limitation is that the three barriers have different strengths. Relativization is unconditional, natural proofs are quantitative but model-relative, and algebrization is conditional. A reader should not read the ledger as saying that all three are established to the same degree.

The second limitation is the natural-proofs model. The DAG model is a formal analogue of circuit constructivity, but it is not the same as the informal notion in the Razborov-Rudich paper. The quantitative theorem is a theorem about the model, and its hypotheses are chosen to make the proof work.

The third limitation is the algebrization layer. The conditional witness construction depends on three hypotheses that are not discharged. The cost-gap theorem shows that the capped family is different, but difference is not existence.

The fourth limitation is the comparison with parallel work. The parallel formalization is identified but not verified in this paper's bibliography. The comparison is therefore a statement about scope, not a claim about relative quality.

Within those limits, the development provides something that a statement-only formalization does not: a checked account of which barrier hypotheses have models, which have countermodels, and which remain conditional.

## References

[ABM23] Atserias, Albert; Buss, Sam; Müller, Moritz. On the consistency of circuit lower bounds for non-deterministic time. Proceedings of the 55th Annual ACM Symposium on Theory of Computing (STOC 2023), 1257-1270, 2023. DOI: 10.1145/3564246.3585253

[AW08] Aaronson, Scott; Wigderson, Avi. Algebrization: a new barrier in complexity theory. Proceedings of the 40th Annual ACM Symposium on Theory of Computing (STOC 2008), 731-740, 2008. DOI: 10.1145/1374376.1374481

[AW09] Aaronson, Scott; Wigderson, Avi. Algebrization: a new barrier in complexity theory. ACM Transactions on Computation Theory 1(1), 1-54, 2009. DOI: 10.1145/1490270.1490272

[BGS75] Baker, Theodore; Gill, John; Solovay, Robert. Relativizations of the P =? NP question. SIAM Journal on Computing 4(4), 431-442, 1975. DOI: 10.1137/0204037

[dM21] de Moura, Leonardo; Ullrich, Sebastian. The Lean 4 theorem prover and programming language. Lecture Notes in Computer Science (CADE-28), 625-635, 2021. DOI: 10.1007/978-3-030-79876-5_37

[Mathlib20] The mathlib Community. The Lean mathematical library. Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), 367-381, 2020. DOI: 10.1145/3372885.3373824

[RR97] Razborov, Alexander A.; Rudich, Steven. Natural proofs. Journal of Computer and System Sciences 55(1), 24-35, 1997. DOI: 10.1006/jcss.1997.1494

[Wi11] Williams, Ryan. Non-uniform ACC circuit lower bounds. 2011 IEEE 26th Annual Conference on Computational Complexity (CCC 2011), 115-125, 2011. DOI: 10.1109/ccc.2011.36

[Wi14] Williams, Ryan. Nonuniform ACC circuit lower bounds. Journal of the ACM 61(1), 1-32, 2014. DOI: 10.1145/2559903
