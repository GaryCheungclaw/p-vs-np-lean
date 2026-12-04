# Depth Three, Width Two: A Machine-Checked PARITY Construction and a Conditional Lower Bound

## Abstract

We report a Lean 4 development about depth-three De Morgan circuits of width at most two that compute PARITY. For every n we give an explicit circuit with 2^(⌈n/2⌉-1) terms, proved correct on all inputs, and a CNF-shaped dual of the same size. We also prove that every depth-three circuit rewrites, without increasing its literal count, into one of three shapes: depth at most two, DNF-shaped, or CNF-shaped, so mixed gate patterns collapse. The lower bound is conditional. Assuming that a single width-two term accepts at most 2^(⌈n/2⌉) inputs, at least 2^(⌊n/2⌋-1) terms are needed, and at n = 4 the bound is unconditional. The capacity hypothesis has a paper proof but is not formalized.

## 1. Introduction

The companion note closes depth two completely: every De Morgan circuit of depth at most two computing PARITY on all inputs has at least 2^(n-1) literals, for every n, both roots and every shape at that depth. The next rung is depth three with width two, each clause at most two literals. How few terms does such a formula need, and can optimality be proved?

This note answers the constructive question for all n and the lower-bound question only conditionally, as stated again in Section 6. A construction with a proved term count is a theorem about an explicit object; a lower bound quantifies over all objects of a type, and the general version here rests on a capacity hypothesis proved on paper but not in the assistant.

Depth three is not cosmetic. At depth two a circuit is a DNF or a CNF, and the earlier note exhibits a depth-two circuit that is neither, so both halves needed separate proofs. At depth three the patterns multiply: OR of OR of AND, AND of AND of OR, OR of AND of OR, AND of OR of AND, and mixtures inside a level. Section 3 shows all reduce to three canonical shapes without size increase, so a bound for the canonical shapes is not weaker. That reduction is machine-checked, not a convention.

A term is a conjunction of clauses, a clause a disjunction of literals, and width the maximum clause length. A DNF-shaped circuit is an OR of ANDs of ORs, written ∨∧∨; its dual, ∧∨∧, is CNF-shaped. Term counts are the measure here.

## 2. The construction

Pair the variables: x_0 with x_1 in block 0, x_2 with x_3 in block 1, and so on, with the singleton x_{n-1} if n is odd. The number of blocks is blk n = ⌈n/2⌉.

Each block carries one bit. For a pair block i it is the inequality x_{2i} ≠ x_{2i+1}; for a singleton it is the variable itself. The parity of the input equals the parity of the number of blocks with bit one: a pair adds one exactly when its entries differ, and the singleton adds its own value. That is the bridge lemma the correctness proof runs through.

A term is fixed by a set S of blocks required to have bit one, the rest bit zero. For a pair block, the two width-two clauses (x_{2i} ∨ x_{2i+1}) and (¬x_{2i} ∨ ¬x_{2i+1}) express bit one, and (x_{2i} ∨ ¬x_{2i+1}) and (¬x_{2i} ∨ x_{2i+1}) express bit zero. A singleton costs one literal. Every term has width at most two.

The formula is the disjunction of the terms indexed by the odd subsets S of the block set; it is true exactly when the set of blocks with bit one is odd, hence exactly on odd-parity inputs. That is `parity3Gen_computes`, for every n and every input.

The number of terms is the number of odd subsets of a set of size ⌈n/2⌉, namely 2^(⌈n/2⌉-1), which is `parity3Gen_terms`, stated as `(parity3Gen n).length = 2 ^ (blk n) / 2`. For n = 2 through 8 this gives 1, 2, 2, 4, 4, 8, 8.

At n = 4 there are two blocks and the odd subsets are {0} and {1}, so two terms. The term for S = {0} is

```
(x0 ∨ x1) ∧ (¬x0 ∨ ¬x1) ∧ (x2 ∨ ¬x3) ∧ (¬x2 ∨ x3)
```

and the term for S = {1} swaps the blocks. At n = 6 there are three pair blocks, four odd subsets, and six clauses per term.

Since 2^(⌈n/2⌉-1) is exponentially smaller than 2^(n-1) for n at least 6, the construction refutes any claim that such formulas need 2^(n-1) terms. It says nothing about optimality; the count is what the construction produces, not a minimum.

## 3. All gate shapes reduce to three

A depth-three circuit may nest gates without strict alternation, for instance an OR whose child is an OR whose child is an AND. Associativity makes such a pattern shallower than its syntax suggests, and normalization removes this slack.

Normalization merges a gate with a child of the same type, flattening the child's children into the parent. `evalC_norm` states that the normalized circuit agrees with the original on every input, and `sizeC_norm` states that the literal count is unchanged, an equality rather than an inequality.

The shape theorem is `normal_form3`. For every circuit c with depthC c ≤ 3, the normalized circuit has depth at most two, or is DNF-shaped (∨∧∨), or is CNF-shaped (∧∨∧). A literal root falls under depth at most two, since a literal has depth zero. The proof splits on the root: an OR root gives the DNF case, an AND root the CNF case.

The corollary `depth3_all_shapes` states existence: for every c of depth at most three there is d with the same input-output behaviour, no more literals, and one of the three shapes. Same behaviour is function equality by extensionality, and the size clause is `sizeC d ≤ sizeC c`.

Consequently, bounding the three shapes bounds every depth-three, width-two formula, because any circuit can be replaced by a no-larger shape representative computing the same function. The strictly alternating shapes are the only genuinely depth-three patterns; mixtures are depth two in disguise.

One caveat: normalization is a theorem about circuits, while the counting is about the triple-list representation of DNF3 and CNF3. The bridge is the shape predicate, which the counting theorems take as a hypothesis. No claim is made that an arbitrary list of lists is well formed, only that the normalized circuit lands in one predicate.

## 4. The CNF half

A CNF-shaped depth-three circuit is an AND of ORs of ANDs. Its data are the same as a DNF3 object, a list of lists of lists of literals, read with dualized connectives: outer list a conjunction, each middle list a disjunction, each inner list a conjunction. The development represents both halves with one type and distinguishes them by evaluation function.

De Morgan duality is a rewrite. `demorgan3` states that evaluating the literal-wise negation of a DNF3 object under the CNF reading gives the negation of its DNF evaluation. `demorgan3_dnf` gives the converse direction, used for reductions: evaluating the negation of a CNF3 object under the DNF reading negates its CNF evaluation. Literal-wise negation preserves clause width, so a width-two object stays width-two.

The numeric check covers n = 2 through 6. At each n the term count of the construction and the clause count of its dual agree, with values 1, 2, 2, 4, 4. The agreement is not arranged by hand: the dual is the same list with negated literals, equal in length at every level. The evaluation also checks, on all inputs at these sizes, that each side equals parity.

The CNF half matters because a lower bound for DNF-shaped circuits alone would leave open the possibility that the AND-rooted shape is cheaper. At depth two the companion note shows this is real, with a circuit CNF-shaped and not DNF-shaped. At depth three the shape theorem reduces the question to the two alternating shapes.

## 5. The gap

The conditional lower bound is 2^(⌊n/2⌋-1) terms; the construction gives 2^(⌈n/2⌉-1). For n = 2 to 8, (n, lower, upper) is

```
(2,1,1) (3,1,2) (4,2,2) (5,2,4) (6,4,4) (7,4,8) (8,8,8)
```

For even n the two exponents coincide. That is `matches_upper_even`, an arithmetic identity: when n is even, n/2 - 1 = (n+1)/2 - 1 in natural-number division. For odd n the lower bound is exactly half the upper bound, a factor of two confined to odd n.

The lower bound itself is `depth3_lower_general`. It assumes every term accepts at most 2^((n+1)/2) inputs, that is 2^(⌈n/2⌉), and that the terms cover every odd-parity input, and concludes at least 2^(n/2-1) terms. The counting step is `count_lower_bound`, which is unconditional: if each term accepts at most C points and the odd points are covered, then the odd count, which is 2^(n-1) by `oddCount`, is at most the term count times C. `oddCount` is unconditional and holds for all n at once: exactly half the inputs have odd parity, by pairing each input with its flip of one coordinate.

At n = 4 the capacity hypothesis is discharged, because the imported lemma bounds a width-two term that accepts only odd inputs by four points, which is 2^(⌈4/2⌉). The instance `n4_instance` is unconditional, given that the formula is width-two, accepts only odd inputs, and covers all odd inputs, and it gives at least two terms. The construction has two terms at n = 4, so there the sides meet.

For general n the capacity hypothesis is not formalized. A paper proof is recorded in the project notes under the label T2.2, not in Lean. A width-two term is a conjunction of clauses of size at most two, so its accepting set is the solution set of a 2-CNF, which is closed under coordinatewise majority. Suppose all points of such a set A have the same parity, and fix e in A. Differences a - e over the two-element field span a space V, and a ↦ a - e is injective, so |A| ≤ 2^d with d the dimension of V. Any two differences have zero inner product: coordinatewise the product of the two difference bits is the base point's bit minus the majority point's bit, whose sum is zero because both are odd. Hence V is totally isotropic and d ≤ ⌊n/2⌋, so |A| ≤ 2^(⌊n/2⌋), stronger than the hypothesis above.

If this argument is formalized, the gap closes for all n. Feeding 2^(⌊n/2⌋) into the counting step gives 2^(n-1-⌊n/2⌋), which equals 2^(⌈n/2⌉-1), the construction's term count, so even and odd n would match. Until then the odd case has a factor-two gap, and closing it is engineering work on a known paper argument, not a new idea.

Machine evidence short of proof: exhaustive enumeration of width-two term truth sets for n up to 7 finds no set exceeding the bound. Enumeration is not a proof, and the development does not present it as one.

## 6. What this does not show

This note does not prove a general depth-three lower bound. The general statement is conditional on the capacity hypothesis, and only n = 4 is unconditional. The conditional theorem covers only circuits whose terms meet that hypothesis, which the paper argument is meant to supply but the development does not.

It does not give an AC^0 lower bound for PARITY. That requires an approximation or restriction argument bounding how well a small depth-three formula can agree with parity on most inputs, and nothing here addresses agreement on most inputs; the theorems are about exact computation on all inputs.

It does not separate complexity classes. No statement mentions polynomial time, circuit size as a function of input length, or any class inclusion or exclusion. A term-count bound for one function at one depth is far from a separation, and the paper makes no such claim.

It makes no claim of novelty. The construction is an exercise in pairing variables and enumerating odd subsets, and the capacity argument is a standard majority-closure computation. The contribution, such as it is, is the artifact: kernel-checked statements with conditional parts labelled as conditional. It also does not address literal counts, depth-width tradeoffs beyond width two, or other functions.

## 7. Implementation

The development is Lean 4 [dM21] with Mathlib [Mathlib20], with no `sorry` and no `admit`. The general-n theorems depend only on the three default axioms: propositional extensionality, classical choice, and quotient soundness. The unconditional n = 4 instance reuses a capacity lemma proved by `native_decide`, so it carries the compiled-evaluation axiom that tactic introduces; this is noted, not hidden. Results used above:

| Result | File | Statement |
|---|---|---|
| `parity3Gen_computes` | `PvsNP/Parity3Construct.lean` | construction equals parity on every input, every n |
| `parity3Gen_terms` | `PvsNP/Parity3Construct.lean` | term count is 2^(blk n)/2, with blk n = ⌈n/2⌉ |
| `evalC_norm` | `PvsNP/Depth3Normalize.lean` | normalization preserves evaluation pointwise |
| `sizeC_norm` | `PvsNP/Depth3Normalize.lean` | normalization preserves the literal count exactly |
| `normal_form3` | `PvsNP/Depth3Normalize.lean` | depth ≤ 3 normalizes to depth ≤ 2, DNF3, or CNF3 |
| `depth3_all_shapes` | `PvsNP/Depth3Normalize.lean` | a shape representative exists with no size increase |
| `demorgan3` | `PvsNP/Cnf3Parity.lean` | negation turns DNF3 evaluation into CNF3 negation |
| `demorgan3_dnf` | `PvsNP/Cnf3Parity.lean` | the converse rewrite used for reductions |
| `oddCount` | `PvsNP/Depth3LowerGeneral.lean` | exactly 2^(n-1) inputs have odd parity |
| `count_lower_bound` | `PvsNP/Depth3LowerGeneral.lean` | coverage plus per-term capacity bound the term count |
| `depth3_lower_general` | `PvsNP/Depth3LowerGeneral.lean` | conditional lower bound 2^(n/2-1) |
| `matches_upper_even` | `PvsNP/Depth3LowerGeneral.lean` | even n: lower exponent equals upper exponent |
| `n4_instance` | `PvsNP/Depth3LowerGeneral.lean` | unconditional: at least two terms at n = 4 |

The growth table for n = 2 through 8 and the dual-side table for n = 2 through 6 are produced by `#eval` in the respective files, so the numbers in Sections 2 and 4 are reproducible, not transcribed by hand. The modules build together with exit code zero at the integrating commit.

The only unproved assumption in the implementation is the capacity hypothesis. It appears as an explicit argument named `hcap` in the lower-bound theorem and is never postulated as an axiom, so a reader can see exactly which conclusions are unconditional and which are relative to it.

## References

[dM21] L. de Moura and S. Ullrich. The Lean 4 theorem prover and programming language. CADE-28, LNCS, 2021.

[Mathlib20] The mathlib Community. The Lean mathematical library. CPP 2020.
