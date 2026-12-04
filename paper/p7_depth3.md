# Depth Three, Width Two: A Machine-Checked PARITY Construction and an Exact Term Count

## Abstract

We report a Lean 4 development about depth-three De Morgan circuits of width at most two that compute PARITY. For every n at least one we give an explicit formula with $2^{\lceil n/2\rceil-1}$ terms, proved correct on all inputs, and a CNF-shaped dual of the same term count; at n = 0 the same construction is the empty formula, which has zero terms and is exactly optimal there. Every depth-three circuit also rewrites, without increasing its literal count, into one of three shapes: depth at most two, DNF-shaped, or CNF-shaped. The matching lower bound is unconditional: every width-two DNF-shaped depth-three formula computing parity needs at least $2^{n-1-\lfloor n/2\rfloor}$ terms, for every n at least one. The Lean statement carries the hypothesis 1 ≤ n, and at n = 1 the minimum is one term, exactly $2^{1-1-1/2}=1$ with the exponent read in the natural numbers, where subtraction truncates and $1/2=0$, so the hypothesis covers a case that is attained rather than merely permitted. For every n at least one, $n-1-\lfloor n/2\rfloor=\lceil n/2\rceil-1$, so the bounds coincide and the construction is exactly optimal in term count, at even and odd n alike. The hypothesis is not slack: at n = 0 the empty DNF satisfies every premise of the lower bound while the bound would claim one term, so the statement is false at the boundary and the exclusion belongs to the theorem. The proof runs through a capacity bound: a width-two term accepting only one parity accepts at most $2^{\lfloor n/2\rfloor}$ points, because its differences span a totally isotropic space of dimension at most half. All statements are machine-checked, with no sorry and only the three default axioms.

## 1. Introduction

The companion note closes depth two completely: every De Morgan circuit of depth at most two computing PARITY has at least $2^{n-1}$ literals, for every n at least one and every shape at that depth. The hypothesis is forced there as well: at n = 0 the empty OR has depth one, zero literals, and computes parity, which is `depth2_bound_false_at_zero`. The next rung is depth three with width two, each clause at most two literals. How few terms does such a formula need, and can optimality be proved?

This note answers both questions for every n: at n = 0 the minimum is zero terms, attained by the empty formula, and for n at least one the sharp count is $2^{\lceil n/2\rceil-1}$. A term count for an explicit construction is a theorem about one object; a lower bound quantifies over all of them. The lower bound here holds for every n at least one, for every width-two DNF-shaped formula computing parity exactly, with no hypothesis beyond width, correctness, and the nonempty input range. Earlier drafts carried a capacity assumption about single terms; Section 5 proves it, so no assumption remains.

Depth three is not cosmetic. At depth two a circuit is a DNF or a CNF, and the earlier note exhibits a depth-two circuit that is neither, so both halves needed separate proofs. At depth three the gate patterns multiply, and Section 3 shows all of them reduce to three canonical shapes without size increase, a reduction that is machine-checked rather than stipulated.

A term is a conjunction of clauses, a clause a disjunction of literals, and width the maximum clause length. A DNF-shaped circuit is an OR of ANDs of ORs, written ∨∧∨; its dual, ∧∨∧, is CNF-shaped. Size counts literals, the term count counts terms, and the two measures are kept distinct wherever both appear.

## 2. The construction

Pair the variables: x_0 with x_1 in block 0, x_2 with x_3 in block 1, and so on, with the singleton x_{n-1} if n is odd. The number of blocks is $\mathrm{blk}\,n=\lceil n/2\rceil$.

Each block carries one bit: for a pair block i the inequality x_{2i} ≠ x_{2i+1}, for a singleton the variable itself. The input's parity equals the parity of the number of blocks with bit one, since a pair adds one exactly when its entries differ. That is the bridge lemma of the correctness proof.

A term is fixed by a set S of blocks required to have bit one, the rest bit zero. For a pair block, (x_{2i} ∨ x_{2i+1}) and (¬x_{2i} ∨ ¬x_{2i+1}) express bit one; the two mixed clauses express bit zero. A singleton costs one literal; every term has width at most two.

The formula is the disjunction of the terms indexed by odd subsets S of the block set; it is true exactly when the set of blocks with bit one is odd, hence on odd-parity inputs, which is `parity3Gen_computes` for every n. Its term count is the number of odd subsets of a set of size $\lceil n/2\rceil$, namely $2^{\lceil n/2\rceil-1}$ for n at least one, which is `parity3Gen_terms`, stated as `(parity3Gen n).length = 2 ^ (blk n) / 2`. The two expressions agree at every n at least one. At n = 0 the computed count is 0, which is the true minimum, while the exponent formula of Section 6 reads 1; `boundary_numbers` records the divergence and the development uses the computed count. For n = 1 through 8 this gives 1, 1, 2, 2, 4, 4, 8, 8.

At n = 4 there are two blocks and the odd subsets are {0} and {1}, so two terms. The term for S = {0} is

```
(x0 ∨ x1) ∧ (¬x0 ∨ ¬x1) ∧ (x2 ∨ ¬x3) ∧ (¬x2 ∨ x3)
```

and S = {1} swaps the blocks. At n = 6 there are three pair blocks, four odd subsets, six clauses per term.

Since $2^{\lceil n/2\rceil-1}$ is exponentially smaller than $2^{n-1}$ for n at least 6, the construction refutes any claim of a $2^{n-1}$ term requirement; Section 6 shows the count is also a minimum.

## 3. All gate shapes reduce to three

A depth-three circuit may nest gates without strict alternation, for instance an OR whose child is an OR whose child is an AND. Associativity makes that shallower than its syntax suggests, and normalization merges a gate with a child of the same type.

`evalC_norm` states that the normalized circuit agrees on every input, and `sizeC_norm` that the literal count is unchanged, an equality rather than an inequality. The shape theorem is `normal_form3`: for every circuit c with depthC c ≤ 3, the normalized circuit has depth at most two, or is DNF-shaped (∨∧∨), or is CNF-shaped (∧∨∧). The proof splits on the root: an OR root gives the DNF case, an AND root the CNF case.

The corollary `depth3_all_shapes` states existence: for every c of depth at most three there is d with the same input-output behaviour, no more literals, and one of the three shapes; same behaviour is function equality by extensionality, and the size clause is `sizeC d ≤ sizeC c`.

Consequently, bounding the three shapes bounds every depth-three, width-two formula: any circuit is replaced by a no-larger representative. The strictly alternating shapes are the only genuinely depth-three patterns. One caveat: normalization is a theorem about circuits, while the counting is about the triple-list representation, so the counting theorems take a shape representative, not an arbitrary list.

## 4. The CNF half

A CNF-shaped depth-three circuit is an AND of ORs of ANDs. Its data are the same as a DNF3 object, a list of lists of lists of literals, read with dualized connectives: outer list a conjunction, middle a disjunction, inner a conjunction. One type represents both halves, distinguished by evaluation function.

De Morgan duality is a rewrite. `demorgan3` states that evaluating the literal-wise negation of a DNF3 object under the CNF reading gives the negation of its DNF evaluation. `demorgan3_dnf` gives the converse direction, used for reductions. Literal-wise negation preserves clause width.

The numeric check covers n = 2 through 6: at each n the term count and the clause count of the dual agree, with values 1, 2, 2, 4, 4. The agreement is not arranged by hand: the dual is the same list with negated literals, equal in length at every level. The evaluation also checks each side equals parity on all inputs at these sizes.

The CNF half matters because a DNF-only lower bound would leave open a cheaper AND-rooted shape. At depth two the companion note shows this is real; at depth three the shape theorem reduces the question to the two alternating shapes.

## 5. The capacity of a single term

A width-two term is a conjunction of clauses of at most two literals, so its accepting set is the solution set of a 2-CNF. Such a set is majority closed: a width-two clause fails at exactly one assignment of its two coordinates, and three satisfying assignments cannot have that assignment as their majority, since two would already falsify it.

The counting theorem is `card_le`. Let A be a finite majority-closed set of field vectors, all of odd weight, and let e be in A. For a and b in A, `maj_coord_id` reads (a_i - e_i)(b_i - e_i) = e_i - m_i, where m is the coordinatewise majority of a, b and e. Summing over coordinates (`inner_eq_parity_sum`) gives the inner product of a - e and b - e as the difference of the weights of e and m. Both are odd, the second because m lies in A, so the difference is zero. Translation by e is injective, so the translated set has the same cardinality and every two of its points are orthogonal.

Bilinearity extends this to the span: the span is totally isotropic (`span_isotropic`). A totally isotropic subspace W of the standard form satisfies W contained in its orthogonal complement, and $\dim W+\dim W^{\perp}=n$ by nondegeneracy. `dim_le_half` gives $\dim W\le n/2$, hence at most $\lfloor n/2\rfloor$. Since A injects into a space of at most $2^{\lfloor n/2\rfloor}$ points, $|A|\le 2^{n/2}$.

The Boolean statement is `capacity_le_uncond`: a width-two term accepting only odd inputs accepts at most $2^{n/2}$ of them, with n/2 read as integer division. The passage to field vectors preserves majority closure and weight parity, the two hypotheses of `card_le`. No hypothesis on n remains. The bound is attained at n = 2 by (x0 ∨ x1) ∧ (¬x0 ∨ ¬x1), which accepts the two odd points and $2 = 2^{2/2}$; this is `n2_attained`, and a `#eval` prints 2.

Two remarks. The argument uses only that the points share one parity, not which: for even points the two weights are both even and the difference is zero. The dimension step holds at every n at once.

## 6. The count is exact

The construction has $2^{\lceil n/2\rceil-1}$ terms for n at least one. `depth3_lower_sharp_pos` states the matching bound: for n at least one, every DNF3 object D of width at most two whose terms accept only odd inputs and cover every odd input has at least $2^{n-1-\lfloor n/2\rfloor}$ terms. Its Lean hypothesis is `1 ≤ n`; the earlier `depth3_lower_sharp` carries `2 ≤ n` with the same proof, so the stronger form costs nothing. No extra hypothesis beyond width and coverage is left over. `oddCount` gives exactly $2^{n-1}$ odd inputs; `count_lower_bound` says that if every term accepts at most C inputs and the odd inputs are covered, then $2^{n-1}$ ≤ |D| times C. Section 5 supplies C = $2^{\lfloor n/2\rfloor}$, so |D| ≥ $2^{n-1-\lfloor n/2\rfloor}$.

The two exponents agree. For every n at least one, $n-1-\lfloor n/2\rfloor = \lceil n/2\rceil-1$: at even n both sides are n/2 - 1, at odd n both are (n-1)/2. Hence the lower bound equals the construction's count, and there is no gap, at even n or at odd n. For n = 2 to 8, (n, lower, upper) is

```
(2,1,1) (3,2,2) (4,2,2) (5,4,4) (6,4,4) (7,8,8) (8,8,8)
```

The odd-n entries are where the earlier version lost its factor of two: at n = 5 it concluded 2, the truth is 4. The values agree with the earlier note's search table, now a corollary.

The weaker corollary `depth3_lower_uncond`, with $2^{\lfloor n/2\rfloor-1}$ terms, follows from the sharp form and is strictly weaker for odd n at least 3.

Scope. The statement is about the DNF-shaped half. The CNF-shaped half is its dual. Negating literals turns a CNF3 object into a DNF3 object of the same lengths with complementary evaluation (`demorgan3_dnf`), and flipping one coordinate turns the complement of parity back into parity, preserving width and top-level count. At n = 4 the CNF half is checked directly by `cnf3_parity_lower4`. For general n the same argument applies to the negated object, whose accepting sets are even, and the Section 5 identity gives the same bound with both weights even. So both alternating shapes carry $2^{\lceil n/2\rceil-1}$ for n at least one; the DNF half is machine-checked at every n at least one, the CNF half in Lean at n = 4.

The construction attains its count at every n, including n = 0, where the count is zero, so the result is not merely asymptotic. At n = 1 it has one term and the lower bound is one term as well (`one_upper`, `one_lower`). At n = 2 the lower side is attained by the single term (x0 ∨ x1) ∧ (¬x0 ∨ ¬x1). At n = 3 the count is 2, matching the construction.

### The boundary at n = 0

At n = 0 there is one input, the empty assignment, and parity is false on it. The minimum term count is zero, and the empty DNF attains it: it evaluates to false on the only input (`empty_dnf_parity_at_zero`), so it computes parity, and zero is the least possible length. The exponent bound read in ℕ gives $2^{0-1-0/2} = 2^0 = 1$, one more than the truth.

The failure at n = 0 is a counterexample, not an inconvenience. `depth3_bound_false_at_zero` takes D to be the empty list: every clause has length at most two, since there are no terms; every accepted input is odd, since there are no terms; every odd input is covered, since no input is odd at n = 0 (`odd_zero`); and the conclusion reads 1 ≤ 0. So the hypothesis of `depth3_lower_sharp_pos` is necessary in the strict sense: dropping it admits a formula that meets every premise and violates the conclusion.

The two counting expressions separate exactly here. `boundary_numbers` records blk 0 = 0, $2^{\mathrm{blk}\,0}/2 = 0$, $2^{0-1-0/2} = 1$, and $2^{1-1-1/2} = 1$, every exponent evaluated in the natural numbers, so $0-1=0$ and $1/2=0$. The computed form $2^{\mathrm{blk}\,n}/2$ returns the true minimum at n = 0, the exponent form does not, and this is why Section 2 states the count as $2^{\mathrm{blk}\,n}/2$ and why the lower bound carries 1 ≤ n. At n = 1 both forms read 1, the exact minimum, with matching upper and lower bounds (`one_upper`, `one_lower`). The range 1 ≤ n is the exact range of the theorem, with both endpoints tight.

The same boundary appears one level down. `depth2_bound_false_at_zero` exhibits the empty OR: depth one, zero literals, equal to parity at n = 0, so the depth-two bound also holds only for n at least one, and `depth2_n1_sharp` shows that n = 1 attains $2^{1-1} = 1$ exactly.

## 7. Implementation

The development is Lean 4 [dM21] with Mathlib [Mathlib20], with no `sorry` and no `admit`. The sharp bound, the capacity theorem and the boundary statements depend only on the three default axioms: propositional extensionality, classical choice, quotient soundness. Neither `MajorityParity.lean` nor `Boundary.lean` uses `native_decide`. Results used above:

| Result | File | Statement |
|---|---|---|
| `parity3Gen_computes` | `PvsNP/Parity3Construct.lean` | equals parity on every input, every n |
| `parity3Gen_terms` | `PvsNP/Parity3Construct.lean` | term count is $2^{\mathrm{blk}\,n}/2$, $\mathrm{blk}\,n=\lceil n/2\rceil$ |
| `evalC_norm`, `sizeC_norm` | `PvsNP/Depth3Normalize.lean` | normalization keeps evaluation pointwise and literal count exact |
| `normal_form3` | `PvsNP/Depth3Normalize.lean` | depth ≤ 3 normalizes to depth ≤ 2, DNF3, or CNF3 |
| `depth3_all_shapes` | `PvsNP/Depth3Normalize.lean` | a shape representative exists, no size increase |
| `demorgan3`, `demorgan3_dnf` | `PvsNP/Cnf3Parity.lean` | negation rewrites DNF3 and CNF3 evaluation |
| `cnf3_parity_lower4` | `PvsNP/Cnf3Parity.lean` | n = 4, CNF3 width-two formula needs at least two clauses |
| `oddCount` | `PvsNP/Depth3LowerGeneral.lean` | exactly $2^{n-1}$ inputs have odd parity |
| `count_lower_bound` | `PvsNP/Depth3LowerGeneral.lean` | coverage plus per-term capacity bound the term count |
| `maj_coord_id`, `inner_eq_parity_sum` | `PvsNP/MajorityParity.lean` | coordinate identity; inner product as a weight difference |
| `span_isotropic` | `PvsNP/MajorityParity.lean` | translated accepting set spans a totally isotropic space |
| `dim_le_half` | `PvsNP/MajorityParity.lean` | a totally isotropic subspace has dimension at most n/2 |
| `card_le` | `PvsNP/MajorityParity.lean` | majority-closed and one parity gives $|A|\le 2^{n/2}$ |
| `capacity_le_uncond` | `PvsNP/MajorityParity.lean` | width-two odd-only term accepts at most $2^{n/2}$ |
| `depth3_lower_sharp` | `PvsNP/MajorityParity.lean` | $2^{n-1-\lfloor n/2\rfloor}$ terms ≤ D.length, unconditional, hypothesis `2 ≤ n` |
| `depth3_lower_sharp_pos` | `PvsNP/Boundary.lean` | the same bound with hypothesis `1 ≤ n` |
| `one_lower`, `one_upper` | `PvsNP/Boundary.lean` | n = 1, minimum term count is exactly 1 |
| `depth3_bound_false_at_zero` | `PvsNP/Boundary.lean` | at n = 0 the empty DNF meets every premise and has 0 < 1 terms |
| `boundary_numbers` | `PvsNP/Boundary.lean` | blk 0 = 0, $2^{\mathrm{blk}\,0}/2 = 0$, $2^{0-1-0/2} = 1$, $2^{1-1-1/2} = 1$ |
| `depth3_lower_uncond` | `PvsNP/MajorityParity.lean` | the weaker corollary $2^{\lfloor n/2\rfloor-1}$ terms ≤ D.length |
| `n2_attained` | `PvsNP/MajorityParityExample.lean` | n = 2 attains $2 = 2^{2/2}$ |

`MajorityParity.lean` is 320 lines and `Boundary.lean` is 300. `MajorityParity.lean` and `Boundary.lean` compile with `lake env lean` at exit code zero, and `#print axioms` on the main theorems lists only propext, Classical.choice and Quot.sound.

The tables in Sections 2, 4 and 6 are produced by `#eval`, so the numbers are reproducible, not transcribed by hand.

The earlier statement `depth3_lower_general` and the n = 4 instance `n4_instance` remain in the tree, superseded by `depth3_lower_sharp`, which derives the capacity bound internally. No result here depends on a capacity or counting hypothesis; the only side conditions are the ranges stated in each theorem.

## 8. What this does not show

This note does not give an $\mathsf{AC}^0$ lower bound for PARITY. That requires an approximation or restriction argument bounding how well a small depth-three formula can agree with parity on most inputs, and nothing here addresses agreement on most inputs; the theorems are about exact computation on all inputs.

It does not separate complexity classes. No statement mentions polynomial time, circuit size as a function of input length, or any class inclusion or exclusion. A term-count bound for one function at one depth is far from a separation, and the paper makes no such claim.

It does not extend beyond width two or beyond depth three. Depth four, clauses of width three, unbounded fan-in, and formulas that compute parity only on most inputs are outside the statement; the capacity argument does not apply to width three, whose accepting sets need not be majority closed.

It makes no claim of novelty. The construction pairs variables and enumerates odd subsets; the capacity argument is a standard majority-closure computation. The contribution is the artifact: kernel-checked statements with no leftover capacity hypotheses, an exact count where earlier versions had a factor of two open, and a settled boundary at n = 0 and n = 1.

## References

[dM21] de Moura, Leonardo; Ullrich, Sebastian. The Lean 4 theorem prover and programming language. Lecture Notes in Computer Science (CADE-28), 625-635, 2021. DOI: 10.1007/978-3-030-79876-5_37

[Mathlib20] The mathlib Community. The Lean mathematical library. Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), 367-381, 2020. DOI: 10.1145/3372885.3373824
