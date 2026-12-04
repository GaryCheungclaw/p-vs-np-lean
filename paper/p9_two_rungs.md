# Two Rungs of a Ladder: Machine-Checked PARITY Lower Bounds at Depth Two and Depth Three

## Abstract

We report two machine-checked rungs of a ladder in a Lean 4 development about PARITY. Throughout, size counts literals (the repository's `sizeC`), while the term count counts terms. At depth two, every De Morgan circuit computing PARITY has at least $2^{n-1}$ literals, for every n above zero and every gate shape; at n = 3 both DNF and CNF minima equal 12. For both halves a sharpened form, $n \cdot 2^{n-1}$ with $0 < n$, is also machine checked, on the disjunctive side and on the conjunctive side, and both are attained at n = 3. At depth three, every circuit of depth at most three with strictly alternating gate types and at most two children per gate that computes PARITY has at least $2^{n-1-\lfloor n/2\rfloor}$ literals, for every n at least two. That number is also the term count of the construction, so the bound is attained exactly when size is counted as terms, where `tight_depth3` gives the equality; in literal count the construction is larger than the bound (4, 10, 16, 36, 48, 104, 128 against 1, 2, 2, 4, 4, 8, 8 for n = 2 to 8), so the literal-count bound is not claimed to be tight. Wider gates and non-alternating binary trees of natural width two are not covered. Both rungs are checked with no sorry and only the three default axioms. The depth-two bound is a known result redone; the exact depth-three count is a machine-checked artifact. Neither is a separation result.

## 1. Introduction

Circuit lower bounds are hard to audit: a proof is a page of estimates, a gate-type case split, a counting argument, and a simplification, and each step can hide a factor, an unstated hypothesis, or a boundary case that fails at zero. Formal verification changes the assurance on offer: the statement becomes a type, the proof becomes a term, the kernel checks every inference, and a reader can ask a machine rather than an author.

This note reports two such statements about PARITY, true exactly when an odd number of input bits are true. They are rungs because each is proved completely, including shapes easy to forget. The lower rung is depth two with unbounded fan-in, literals counted individually. The upper rung is depth three with clause width at most two, the smallest width at which depth three is interesting: width one collapses to a shallow formula, and width two is where alternation begins to save terms.

The repository is a ladder in the literal sense. Earlier notes cover an oracle collapse chain (`p1`), barriers checked for non-vacuity (`p2`), a proof-complexity library (`p3`), a universal simulator's boundaries (`p4`), the depth-two bound's disjunctive half (`p5`) and complete form (`p6`), the depth-three construction and count (`p7`), and the natural proofs barrier skeleton (`p8`). This note closes the two rungs at their seams: gate-shape closure at depth two, the exact term count at depth three, and the boundary cases at n = 0 and n = 1 that decide whether the hypotheses are honest. Every claim is already machine-checked; the contribution is the assembly and the accounting of scope.

Two things distinguish the rungs. At depth two the counting is purely combinatorial: a term accepting an odd input and mentioning all variables accepts exactly one input, so distinct odd inputs need distinct terms. At depth three with width two a term is a conjunction of two-literal clauses whose accepting set can be large, and bounding it needs linear algebra over the two-element field: the differences of a majority-closed odd-weight set span a totally isotropic space. The engine is the same, coverage times capacity, but the capacity lemma is combinatorial below and algebraic above; Section 5 makes the contrast precise.

A word on artifact. The depth-two bound $2^{n-1}$ is classical and this note claims no new mathematics there; its value is being checked for general n and every gate shape, with a counterexample showing the second half is not redundant. At depth three the exact count, with a matching unconditional lower bound on the alternating class, is a precise numerical statement we treat as an artifact, asserting nothing about its history.

## 2. Rung one, depth two

The object is an inductive type of De Morgan circuits with unbounded fan-in: `lit i b`, `and cs`, or `or cs` over a list of circuits. Depth is zero at a literal and one more than the maximum child depth at a gate; size counts literals (`sizeC`), while the term count counts terms, and the two measures are kept distinct throughout. Parity is defined through a sum in the two-element field, so `parityFn n x` is true exactly when the number of true coordinates is odd.

The main theorem is `no_small_depth2_full`:

```
theorem no_small_depth2_full {n : ℕ} (hn : 0 < n) (C : Circuit n)
    (hd : depthC C ≤ 2) (hev : evalC C = parityFn n) : 2 ^ (n - 1) ≤ sizeC C
```

Read: for every positive n, every circuit of depth at most two agreeing with parity on every input has at least $2^{n-1}$ literals. Correctness is function equality, so it must be right on all $2^n$ inputs, including those it rejects; there is no normal-form promise, fixed gate alphabet, or fan-in restriction. The theorem was an unproved proposition in the target file, now inhabited by a proof.

The proof splits on the root. The literal case goes through a lemma on circuits of depth at most one. The disjunctive case is `parity_dnf_lower_bound`, the conjunctive case `parity_cnf_lower_bound`; the halves are different arguments, and Section 3 explains why neither subsumes the other.

The disjunctive half is familiar. Suppose a DNF computes parity and a term T accepts x. If T omits coordinate i, T also accepts x with i flipped, because term evaluation reads only the literals present. Both inputs are accepted and have odd weight, but flipping one coordinate changes the weight by one, so one has even weight, a contradiction. Hence every accepting term mentions all n variables, and such a term accepts exactly one input, since every coordinate is fixed. Every odd input must be accepted, distinct inputs need distinct terms, and there are $2^{n-1}$ odd inputs, so there are at least $2^{n-1}$ terms. Each term is nonempty, since an empty term makes the formula constant true, so the literal count is at least the term count.

The conjunctive half is the dual. A clause falsified by x must mention every variable: if it omitted i, flipping i would keep the clause false while changing parity. A clause mentioning all n variables is falsified by exactly one assignment. Every even input must be falsified, distinct even inputs need distinct clauses, so there are at least $2^{n-1}$ clauses, each nonempty, hence at least $2^{n-1}$ literals.

A second proof of the conjunctive half is De Morgan duality: `negDNF` negates every literal, `demorgan_eval` says the result evaluates to the negation of the original, and `size_negDNF` says the literal count is unchanged, so a CNF computing parity becomes a DNF computing even parity and transports back. The two proofs check the counting.

At n = 3 the bound reads 4, true but weak. The minimum literal count of a CNF computing parity on three variables is 12: `cnf_bound_sharp_n3` states that the enumerated minimum equals 12, minimizing over sublists of the eight full maxterms. On the disjunctive side `dnf_sharp3_lower` proves analytically that every DNF needs at least 12 literals, since each accepting term accepts one input, so four odd inputs need four terms of three literals. With an explicit twelve-literal DNF, `minDnfSize3_eq_12` records the minimum as 12. Both sides equal $n \cdot 2^{n-1} = 12$ at n = 3. On the disjunctive side this is now a general statement, `dnf_size_lower_sharp` ($n \cdot 2^{n-1} \leq \mathrm{size}\,D$ for every n > 0 and every DNF computing parity), so the factor n is not lost there; the conjunctive side is now covered by the same general statement, `cnf_size_lower_sharp` ($n \cdot 2^{n-1} \leq \mathrm{cnfSize}\,C$ for every n > 0 and every CNF computing parity), with `both_sides_sharp` placing the two side by side; the bound itself is unconditional, though reading a live clause as exactly n literals needs the clause-level hypothesis `cl.Nodup`.

Three auxiliary results locate the bound among neighbours. `parity_dt_depth` shows any decision tree computing parity has depth at least n. `dnf_degree_le` bounds the degree of the polynomial of a DNF by terms times width, giving n at most that product, vacuous on full-width terms and so weaker than the direct count. `parity_gf3_degree` shows that over the three-element field parity's polynomial has degree exactly n, the seed of the algebraic argument above.

## 3. Why both halves are needed

A depth-two circuit with a disjunction at the root and literal children is a DNF; with a conjunction it is a CNF, and neither family contains the other. The repository contains an explicit witness, `cnfWitness`, the circuit `and [or [lit 0 true, lit 1 false]]`: a single clause with two literals. Its depth is 2 and the decidable predicate `isDNF` evaluates to false on it. The theorem `depth2_not_iff_dnf` turns this into a negative statement: it is not the case that for all n and all circuits C, depth at most two is equivalent to being DNF shaped.

The consequence is immediate: a development proving the bound only for disjunction-rooted circuits proves it for a proper subclass, and the conjunction-rooted half needs its own counting. That is why the halves are separate files and the final theorem dispatches on the root into literal, conjunction, and disjunction. A structural bridge, `isDNF_of_depth_or`, states that a disjunction-rooted circuit of depth at most two satisfies `isDNF`, so the DNF development is reused there. The analogous statement for conjunction-rooted circuits is false, so no single predicate covers both halves.

The rung is thus closed, not merely proved: shapes are exhausted, the counterexample shows exhaustion necessary, and the n = 3 sharpness numbers are recorded on both sides. Completeness means checking the theorem, the witness, and the two enumerated equalities.

## 4. Rung two, depth three

The upper rung changes the representation. A term is a list of clauses, a clause a list of literals, a formula a list of terms; the abbreviations are `Term3` and `DNF3`, and width is the maximum clause length. This is the alternating shape OR of AND of OR.

The construction pairs x_0 with x_1, x_2 with x_3, and so on, with the singleton x_{n-1} if n is odd. The number of blocks is `blk n`, the ceiling of n/2. Each block carries one bit, the inequality of its entries for a pair and the variable for a singleton, and the input's parity equals that of the number of one-bits. A term is fixed by a set S of blocks required to have bit one and the rest zero; each block contributes at most one clause of width at most two. The formula `parity3Gen n` is the disjunction of the terms indexed by odd subsets of the block set.

Two theorems certify it. `parity3Gen_computes` states the formula equals parity on every input and every n; `parity3Gen_terms` states its term count is `2 ^ (blk n) / 2`, the number of odd subsets, which for n at least one is $2^{\lceil n/2\rceil-1}$. At n = 0 the computed count is zero, the true minimum, while the exponent formula reads one; Section 6 records the divergence.

Depth three is not cosmetic: gate patterns multiply. A depth-three circuit can nest gates without strict alternation, and associativity makes such nesting shallower than its syntax suggests, so normalization merges a gate with a child of the same type. `evalC_norm` states normalization agrees on every input, `sizeC_norm` that the literal count is unchanged, an equality. The shape theorem `normal_form3` says that for every circuit of depth at most three, the normalized circuit has depth at most two, or is DNF shaped, or is CNF shaped; the proof splits on the root, OR giving DNF and AND giving CNF. The corollary `depth3_all_shapes` gives existence of a representative with the same behaviour, no more literals, and one of the three shapes.

Algebra enters in the capacity of a single term. A width-two term is a conjunction of two-literal clauses, so its accepting set is the solution set of a two-CNF, closed under coordinatewise majority, since a two-literal clause fails at one assignment of its two coordinates and three satisfying assignments cannot have that as their majority. `maj_coord_id` gives the field form; summing coordinates, `inner_eq_parity_sum` expresses an inner product as a difference of weights. Translating the set by one of its points preserves cardinality and makes any two differences orthogonal; bilinearity extends this to the span, `span_isotropic`. A totally isotropic subspace lies in its orthogonal complement, whose dimension sums with it to n, and `dim_le_half` gives dimension at most n/2. The set injects into a space of at most $2^{n/2}$ points, so `card_le` bounds it. The Boolean form, `capacity_le_uncond`, bounds a width-two odd-only term by $2^{n/2}$, n/2 read as integer division, with no hypothesis on n.

With the capacity the count is a division. `oddCount` states exactly $2^{n-1}$ inputs have odd parity. `count_lower_bound` states that if every term accepts at most C inputs and all odd inputs are covered, then $2^{n-1}$ is at most terms times C. Taking C as $2^{\lfloor n/2\rfloor}$ gives at least $2^{n-1-\lfloor n/2\rfloor}$ terms: `depth3_lower_sharp`, with n at least two, and `depth3_lower_sharp_pos`, the same bound with n at least one. The two share a proof, and the weaker hypothesis costs nothing.

The exponents agree for every n at least one ($n-1-\lfloor n/2\rfloor = \lceil n/2\rceil-1$), so the lower bound equals the construction's count with no gap. `tight_depth3` records the equality: for n at least two the term count equals $2^{n-1-\lfloor n/2\rfloor}$. For n from two through seven the common value is 1, 2, 2, 4, 4, 8; at n = 8 it is 8. The construction attains the bound at every n, and the separation from depth two grows: at n = 16 the depth-two bound is 32768 while the depth-three count is 128.

More theorems close the shapes. `PvsNP.Depth3Capstone.cnf3_lower_uncond` is the CNF half: for n at least two, every CNF3 object of width at most two computing parity has at least $2^{n-1-\lfloor n/2\rfloor}$ clauses, with no conditional hypothesis. Its proof negates all literals, flips one variable, and applies the disjunctive bound to the resulting DNF3 object of the same length.

For arbitrary gate shapes two routes exist, and neither dominates. The direct route, `PvsNP.NatWidthBridge.coverage_bridge`, has the cleaner hypothesis: for n at least two, every circuit of depth at most three, with every gate at most two children and gate types strictly alternating, that computes parity has at least $2^{n-1-\lfloor n/2\rfloor}$ literals. Its engine is `alt_normA`, which says that on an alternating circuit `normA c = c`, so the shape theorem applies unchanged; the packaged hypothesis is `CoveredNat` and the direct form is `PvsNP.NatWidthBridge.depth3_natWidth2_alt_uncond`. It is non-vacuous: `xor2` at n = 2 meets all premises and the bound fires as 1 at most 4.

The normalization route, `PvsNP.Depth3Capstone.depth3_all_gates_uncond`, replaces alternation with `widthOK (normA c)`: after normalization every gate whose children are all literals has at most two children, upper fan-in unrestricted. That is not natural width two, and the two are incomparable. `tree4`, a binary OR tree with two children per gate, has natural width two but normalizes to a four-wide gate and fails the hypothesis (`tree4_norm_fails`), so `nat_implies_hw_false` holds; `wideRoot` has a four-child root, satisfies the hypothesis, and lacks natural width two. The theorem does not cover all width-two circuits, though its class is nonempty: `dnfEnc4` at n = 4 reads (true, 3, 96) and the theorem fires with 2 at most 96; `parity3Gen` is inside.

## 5. The shared engine

Both rungs run the same two-step engine. Step one is coverage: the function has a known number of accepting inputs, and every accepting input must be covered by some object. Step two is capacity: each object covers at most some number of accepting inputs, so the number of objects is at least the accepting count divided by the capacity. The accepting count is $2^{n-1}$ in both cases, by definition below and by `oddCount` above. What differs is the capacity lemma, and the difference is not cosmetic.

At depth two the capacity of a term is one: a term mentioning all n variables fixes every coordinate and accepts one input. The argument is a sentence about literal omission, and the bound is combinatorial, with no algebra, field, or linear map. The conjunctive side is dual, with capacity one, a clause mentioning all variables being falsified by one assignment.

At depth three with width two the capacity is not one: the term (x0 or x1) and (not x0 or not x1) accepts exactly the two odd assignments on two variables, and larger terms accept more. Bounding the capacity needs majority closure, and majority closure needs a field to become linear algebra. The chain from `maj_coord_id` through `inner_eq_parity_sum` to `span_isotropic`, `dim_le_half`, `card_le`, and finally `capacity_le_uncond` is the algebraic replacement for the one-sentence capacity of depth two. The capacity $2^{\lfloor n/2\rfloor}$ is the largest size of a totally isotropic subspace, and the dimension halving is why the depth-three bound saves a square root.

The contrast explains the ladder's shape. Depth two is where counting alone suffices, with answer $2^{n-1}$. Depth three at width two needs a capacity theorem that is itself a piece of linear algebra, with answer $2^{\lceil n/2\rceil-1}$, the square root up to a factor. Depth four and beyond at constant width would need another engine, a switching or restriction argument, and this note does not go there; the two rungs here are those on which the engine can be described completely and checked.

If at depth three a term could accept $2^{n-1}$ inputs, the bound would collapse to a constant. The saving comes from the quadratic constraint a width-two term imposes, whose quantitative form is the isotropic dimension bound; on the lower rung the term may be as wide as it likes, at the price of pinning every coordinate, and the two ends of the trade-off are capacity one and capacity $2^{n/2}$.

## 6. Boundaries

A theorem over positive n is only as honest as its treatment of zero, and both rungs need the exclusion. At n = 0 there is one input, the empty assignment, and parity is false on it. The empty disjunction has depth one, zero literals, and is false there, so it computes parity with zero literals. This is `depth2_bound_false_at_zero`: it exhibits the empty OR and shows the conclusion false at zero, since $2^{0-1}$ is one. The hypothesis is necessary in the strict sense; dropping it admits a circuit meeting every premise and violating the conclusion.

The same failure occurs one level up. `depth3_bound_false_at_zero` takes the formula to be the empty list: every clause has length at most two and every accepted input is odd, vacuously, and every odd input is covered, since no input is odd at n = 0, which is `odd_zero`. The conclusion would read one at most zero, which is false. So the empty DNF meets every premise and violates the conclusion at n = 0; the exclusion belongs to the theorem. The expressions separate here: `boundary_numbers` records the computed form `2 ^ (blk 0) / 2` as zero, the true minimum, while the exponent form `2 ^ (0 - 1 - 0 / 2)` is one. The development uses the computed form for the count and a positive hypothesis for the bound, so they never disagree.

At n = 1 the rungs are tight, not merely permitted. `depth2_n1_sharp` exhibits a single literal, depth at most two and size one, equal to parity on the one input, so $2^{1-1}$ is attained exactly. On the upper rung the minimum term count is one, proved both ways: `one_lower` shows any width-two DNF3 object meeting the premises has at least one term, and `one_upper` exhibits the construction at n = 1 with one term, width at most two, and pointwise equality with parity. The exponent form `2 ^ (1 - 1 - 1 / 2)` is one, so construction and bound coincide.

One asymmetry: `depth3_lower_sharp_pos` carries n at least one, exactly the true range, since it fails at n = 0; the all-gates and CNF theorems carry n at least two, conservative, since the proof runs for n at least one and n = 1 is settled separately with value one. We keep n at least two because that is how the shape theorem composes with the count in the repository, and n = 1 is already a theorem. Read the composite hypothesis as convenient.

The boundary treatment is thus three-layered: zero is excluded by a counterexample on each rung, one is included with an exact value and matching bounds, and the general hypothesis is the weakest proved. We do not claim the composite optimal, only that the asserted range is fully covered, both endpoints decided by explicit theorems.

## 7. What this does not show

Two classes are not covered, and the exclusions are exact. One is non-alternating binary trees: `tree4` has two children per gate but is not alternating, and `normA` flattens it to a four-wide gate, so the normalization hypothesis fails although the natural width is two; `tree4_norm_fails` records this and yields `nat_implies_hw_false`, so `widthOK (normA c)` is not implied by natural width two. The second is literal gates of width 3 or more: the canonical n = 4 PARITY DNF, 8 terms of 4 literals at depth 2 and size 32, computes parity and fails `widthOK`, and conjoining it with a trivially true gate gives depth 3 and still fails. The two routes are incomparable rather than nested: `tree4` satisfies natural width two but not `widthOK (normA c)`, while `wideRoot` satisfies `widthOK (normA c)` but not natural width two. Since `normA` only merges a gate with a same-type child and never splits one, it can turn a width-satisfying circuit into a failing one, so this is a real technical premise, not formal decoration. We repeat the qualification in the abstract and here. The capacity theorem has $2^{\lfloor n/2\rfloor}$ on the right because a two-CNF constrains each pair of coordinates; a wide clause constrains less, so the same argument does not apply.

The note gives no AC0 bound at arbitrary depth: no reproof for constant-depth unbounded-fan-in circuits, no switching lemma, no restriction argument, none of the size bounds such an argument yields. Neither rung composes into the general constant-depth theorem, because the capacity lemma does not iterate.

The note does not touch ACC0: nothing about modular gates, Williams-style bounds, or the algebraic techniques those require. The three-element field appears only as a cross-check on the degree of the parity polynomial.

The note proves no separation: no statement about P versus NP, non-uniform classes, or proof-complexity bounds beyond the counting bounds recorded. What is asserted is a pair of numerical lower bounds for a specific function in specific models, with matching constructions, all machine-checked.

The note makes no claim about the origin of the bounds beyond the cited sources: the depth-two bound is a known result redone, the exact depth-three count an artifact of this development whose appearance elsewhere we do not assert. Nor does the note claim the ladder is complete: rungs above depth three at width two, and at depth three with larger width, are outside the checked statements. The claim is local, two rungs closed within their scope, with boundaries and sharpness numbers recorded.

## 8. Related work

Counting arguments in circuit and proof complexity have a long record. Shannon's synthesis paper [Sh49] established the counting perspective on circuit size; the counting of assignments falsified by clauses goes back to Tseitin's work on the complexity of derivations [Ts70] and to Haken's resolution lower bound [Ha85], with the narrow-proofs viewpoint developed by Ben-Sasson and Wigderson [BW01]; Cook's treatment of the complexity of theorem proving [Co71] is the usual setting for these bounds. We mention these only to locate the technique; the note does not survey the area, and the statements here concern parity in the De Morgan circuit model, not resolution.

The formal side is Lean 4 [dM21] with Mathlib [Mathlib20], using the standard library for finite sets, sums, and the two-element field, and no external circuit-complexity formalization. The three default axioms, propositional extensionality, classical choice, and quotient soundness, are the only axioms the main theorems depend on.

Within the repository, `p5` and `p6` cover the depth-two bound and `p7` the depth-three construction, shape theorem, and capacity argument. This note adds the all-gates closure and boundary theorems, and states the scope of each so the rungs read side by side.

## 9. Implementation

The development is Lean 4 [dM21] with Mathlib [Mathlib20], with no `sorry` and no `admit`. The main theorems depend only on the three default axioms: propositional extensionality, classical choice, and quotient soundness. The enumerated numerical equalities, such as the n = 3 minima and the construction counts, are checked with `decide` in the kernel and not with `native_decide`. The files involved are:

| Result | File |
|---|---|
| `no_small_depth2_full` | `PvsNP/CnfParity.lean` |
| `parity_dnf_lower_bound` | `PvsNP/ParityDnf.lean` |
| `parity_cnf_lower_bound` | `PvsNP/CnfParity.lean` |
| `live_dim_zero`, `dnf_size_lower_sharp` | `PvsNP/DnfCubeBridge.lean` |
| `live_dim_zero_cnf`, `cnf_size_lower_sharp`, `both_sides_sharp` | `PvsNP/CnfSharp.lean` |
| `demorgan_eval`, `size_negDNF` | `PvsNP/Duality.lean` |
| `cnfWitness`, `depth2_not_iff_dnf` | `PvsNP/Target.lean` |
| `cnf_bound_sharp_n3`, `minCnfSize3` | `PvsNP/CnfParity.lean` |
| `dnf_sharp3_lower`, `minDnfSize3_eq_12` | `PvsNP/DnfSharp3.lean` |
| `parity_dt_depth` | `PvsNP/DecisionTree.lean` |
| `dnf_degree_le` | `PvsNP/DegreeVsSize.lean` |
| `parity_gf3_degree` | `PvsNP/Gf3Parity.lean` |
| `parity3Gen_computes`, `parity3Gen_terms` | `PvsNP/Parity3Construct.lean` |
| `evalC_norm`, `sizeC_norm` | `PvsNP/Depth3Normalize.lean` |
| `normal_form3`, `depth3_all_shapes` | `PvsNP/Depth3Normalize.lean` |
| `maj_coord_id`, `inner_eq_parity_sum` | `PvsNP/MajorityParity.lean` |
| `span_isotropic`, `dim_le_half` | `PvsNP/MajorityParity.lean` |
| `card_le`, `capacity_le_uncond` | `PvsNP/MajorityParity.lean` |
| `depth3_lower_sharp_pos` | `PvsNP/Boundary.lean` |
| `PvsNP.Depth3Capstone.cnf3_lower_uncond` | `PvsNP/Depth3LowerCNF.lean` |
| `PvsNP.Depth3Capstone.depth3_all_gates_uncond` | `PvsNP/Depth3AllGates.lean` |
| `PvsNP.Depth3Capstone.tight_depth3` | `PvsNP/Depth3LowerCNF.lean` |
| `PvsNP.NatWidthBridge.coverage_bridge` | `PvsNP/NatWidth2Bridge.lean` |
| `PvsNP.NatWidthBridge.depth3_natWidth2_alt_uncond` | `PvsNP/NatWidth2Bridge.lean` |
| `one_lower`, `one_upper` | `PvsNP/Boundary.lean` |
| `depth2_bound_false_at_zero` | `PvsNP/Boundary.lean` |
| `depth3_bound_false_at_zero` | `PvsNP/Boundary.lean` |
| `boundary_numbers` | `PvsNP/Boundary.lean` |

The development is small enough to survey in one sitting. Its value is not a new separation but two closed rungs: depth two for every gate shape with the split shown necessary, and depth three for alternating circuits with two children per gate, with an exact count and matching bound. A reader who doubts any of these can ask the kernel.

## References

[dM21] de Moura, Leonardo; Ullrich, Sebastian. 2021. The Lean 4 theorem prover and programming language. Lecture Notes in Computer Science (CADE-28), 625-635. DOI: 10.1007/978-3-030-79876-5_37

[Mathlib20] The mathlib Community. 2020. The Lean mathematical library. Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), 367-381. DOI: 10.1145/3372885.3373824

[Sh49] Shannon, Claude E. 1949. The synthesis of two-terminal switching circuits. Bell System Technical Journal 28(1), 59-98. DOI: 10.1002/j.1538-7305.1949.tb03624.x

[Ts70] Tseitin, G. S. 1970. On the complexity of derivation in propositional calculus. Studies in Constructive Mathematics and Mathematical Logic, Part 2, 115-125. DOI: 10.1007/978-1-4899-5327-8_25

[Ha85] Haken, Armin. 1985. The intractability of resolution. Theoretical Computer Science 39, 297-308. DOI: 10.1016/0304-3975(85)90144-6

[BW01] Ben-Sasson, Eli; Wigderson, Avi. 2001. Short proofs are narrow, resolution made simple. Journal of the ACM 48(2), 149-169. DOI: 10.1145/375827.375835

[Co71] Cook, Stephen A. 1971. The complexity of theorem-proving procedures. Proceedings of the 3rd Annual ACM Symposium on Theory of Computing (STOC 1971), 151-158. DOI: 10.1145/800157.805047
