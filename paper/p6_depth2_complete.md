# Depth Two, Both Halves: A Machine-Checked PARITY Lower Bound for All Gate Shapes

## Abstract

We describe a machine-checked proof, in Lean 4, that every De Morgan circuit of depth at most two that computes PARITY on all n inputs has at least $2^{n-1}$ literals, for every n > 0 and every gate shape at that depth. The development covers both halves: disjunction at the root and conjunction at the root, the second proved both directly and by De Morgan reduction to the former. At n = 3 both minimum values are checked theorems with value 12. For the disjunctive half the literal bound has a sharper machine-checked form, $n \cdot 2^{n-1} \leq \mathrm{size}\,D$ (`dnf_size_lower_sharp`), which is attained at n = 3 as $12 = 3 \cdot 4$; the $2^{n-1}$ recorded in this note is a corollary of it. The conjunctive side is now the same: `cnf_size_lower_sharp` gives $n \cdot 2^{n-1} \leq \mathrm{cnfSize}\,C$, and `both_sides_sharp` records the two sides together, with the honest qualification that reading a live clause as exactly n literals needs `cl.Nodup`, since without it only $n \leq \mathrm{length}$ holds. This is a verification result about a known bound. It is not a separation result and not new mathematics.

## 1. Introduction

Circuit lower bounds are hard to audit. A typical proof is a page of estimates with a restriction step, a case analysis over gate types, and a final calculation; each can hide a gap. Formal verification offers different assurance: the statement is a type, the proof is a term, and a kernel checks every step. This note reports one such checked statement, deliberately small.

The subject is PARITY, true exactly when an odd number of input bits are true. The model is a De Morgan circuit with unbounded fan-in, depth at most two, literals counted individually. The claim is that no such circuit computes PARITY with fewer than $2^{n-1}$ literals, for every n > 0. This is a classical counting bound, and the paper claims no new mathematics. The contribution is the machine-checked artifact: a Lean 4 development proving the statement for general n and every gate shape at that depth, with no axioms beyond the three Lean and Mathlib use by default. It is not new mathematics, and the paper makes no claim about who proved the statement earlier.

Three reasons. The statement boundary is exact: quantification is over the inductive circuit type, not a compiler's normal form, so there is no gap between the object proved about and the object a complexity theorist means. The proof has two halves that are often conflated, and the development contains a counterexample showing that depth two is not the same as being DNF shaped, so the second half is not optional. And the counting skeleton recurs in stronger restriction arguments, so checking it once at small scale makes it reusable.

The paper is a companion to a shorter note covering only the disjunctive half. Here both halves are present, the sharpness numbers are stated on both sides, the one gap that remains, the general equality with the minimum, is made explicit, and three weaker routes are recorded with the factor by which they lose.

## 2. The theorem

Syntax. `Circuit n` has three constructors: `lit i b` for a literal, `and cs` for a conjunction of a list of circuits, and `or cs` for a disjunction. Depth is defined so that a literal has depth 0 and a gate adds one to the maximum depth of its children. Size counts literals (`sizeC`): the size of a literal is 1, and a gate sums the sizes of its children. The term count is a different measure, counting terms rather than literals, and the two are kept distinct throughout.

Parity. `parityFn n x` is the Boolean parity of the input, defined arithmetically through a sum in ZMod 2, so that the value is true exactly when the number of true coordinates is odd.

Theorem (`CnfParity.no_small_depth2_full`):

```
theorem no_small_depth2_full {n : ℕ} (hn : 0 < n) (C : Circuit n)
    (hd : depthC C ≤ 2) (hev : evalC C = parityFn n) : 2 ^ (n - 1) ≤ sizeC C
```

Read: for every positive n, every circuit of depth at most two that agrees with parity on every input has at least $2^{n-1}$ literals. The hypothesis is function equality, so the circuit must be correct on all $2^n$ inputs, including those it rejects. There is no normal-form promise, no fixed gate alphabet, and no fan-in restriction. The bound counts literal occurrences, not gates.

The statement was a `def : Prop` named `NoSmallDepth2` in Target.lean, left unproved. CnfParity.lean closes it: `NoSmallDepth2_holds` has that type, so the definition is inhabited by a proof rather than an assumption.

## 3. Why both halves are needed

A depth-two circuit with an OR root and literal children is a DNF; with an AND root, a CNF. The families differ, and neither contains the other. `Target.cnfWitness` is the circuit `.and [.or [.lit 0 true, .lit 1 false]]`, a single clause with two literals. Its depth is 2 and `isDNF` evaluates to false. The theorem `depth2_not_iff_dnf` turns this into a negative statement: it is not the case that for all n and all C, depth at most two is equivalent to being DNF shaped.

So a development that proves the lower bound only for OR-rooted circuits proves it for a proper subclass of the depth-two circuits. The AND-rooted half is not a corollary of the OR-rooted half by inspection; it needs its own counting. In the repository the two halves live in different files, ParityDnf.lean and CnfParity.lean, and the final theorem dispatches on the root constructor into three cases: literal, conjunction, disjunction. The literal case is discharged by a lemma about circuits of depth at most one, which can compute parity only when n = 1.

A structural bridge, `isDNF_of_depth_or`, states that an OR-rooted circuit of depth at most two satisfies the decidable predicate `isDNF`, which lets the DNF development be reused. It also explains why the counterexample matters: the analogous statement for AND-rooted circuits is false, so no single predicate and no single counting argument covers both halves.

## 4. Proof sketch

### The DNF half

Suppose D computes parity and term T accepts x. If T omits coordinate i, it also accepts x with i flipped, since term evaluation reads only the literals present. Then both inputs are accepted by D and both have odd weight, but flipping one coordinate changes the weight by one. Contradiction. Hence every accepting term mentions all n variables.

A term that mentions all n variables accepts exactly one input, since every coordinate is fixed by one of its literals. Every odd input must be accepted by some term, and distinct inputs require distinct terms, so the number of terms is at least the number of odd inputs, which is $2^{n-1}$. Each term is nonempty, because an empty term would make D constantly true, so the literal count is at least the term count. This is `parity_dnf_lower_bound`; the Boolean variant `parity_dnf_lower_bound_bool` follows by rewriting with `beq_iff_eq`.

### The CNF half

Dually, let C be a CNF computing parity. A clause falsified by x must mention every variable: if it omitted i, flipping i would keep the clause false while changing parity, so the CNF would disagree with parity on one of the two inputs. A clause mentioning all n variables is falsified by exactly one assignment. Every even input must be falsified by some clause, and distinct even inputs need distinct clauses, so there are at least $2^{n-1}$ clauses. Each clause is nonempty, so the literal count is at least $2^{n-1}$. This is `parity_cnf_lower_bound`.

### De Morgan as a second proof of the same half

The second proof negates every literal, keeps the list structure, and reads the result as a DNF; `negDNF` is that operation. `dnf_negDNF_eval` states that this DNF evaluates to the negation of the original CNF, and `size_negDNF` states that the literal count is unchanged. `demorgan_eval` records the same identity in the other direction.

A CNF computing parity becomes a DNF computing even parity. `dnf_even_bound` proves the even-parity DNF bound by flipping one coordinate via `even_odd_symmetric`, and transports it back along the size equality. The result is `cnf_lower_from_dnf`. The proofs are independent: one counts falsified assignments, the other counts accepted assignments of a negated formula. Keeping both checks the counting.

## 5. Sharpness, and the factor that is lost

At n = 3 the bound reads $2^2 = 4$. The minimum literal count of a CNF computing PARITY on three variables is 12, and this is a theorem: `cnf_bound_sharp_n3` states `minCnfSize3 = 12`. The definition minimizes over all 256 sublists of the eight full maxterms, evaluating each candidate on all eight inputs. On the DNF side the corresponding statement is also a theorem now: `dnf_sharp3_lower` proves every DNF computing PARITY on three variables has at least 12 literals, by the analytic argument that each accepting term must mention all three variables and therefore accepts a single input, so four odd inputs need four terms. Combined with the explicit 12 literal DNF this gives `minDnfSize3_eq_12`. Both sides therefore equal $n \cdot 2^{n-1} = 12$ at n = 3, in agreement with `minDnfSize3_eq_12`; the value is also attained at n = 1 and n = 2.

The factor n is not left inside the argument, but no general equality is claimed. `live_dim_zero` states that for every DNF `D` computing PARITY, and every live term `T` of `D`, the cube of `T` is zero-dimensional: a cube of dimension at least one contains an even point as well as an odd one, so a term of such a `D` that accepts an odd input cannot leave a coordinate free. The premise cannot be dropped: at n = 2 the DNF `D = [[(0, true)]]` has a live term of dimension one, because that `D` does not compute PARITY; this is a counterexample to the unconditional reading only, not to the theorem. Under the hypothesis every live term mentions all n variables and has at least n literals (`live_length_ge`), while `live_card_ge` gives at least $2^{n-1}$ live terms. Counting literals over the live terms, `n_mul_live_le_size` states $n \cdot L \leq \mathrm{size}\,D$ where L is the number of live terms, and `dnf_size_lower_sharp` records the general bound $n \cdot 2^{n-1} \leq \mathrm{size}\,D$ for every n > 0 and every DNF `D` computing PARITY. The factor n comes from the single step that every live term is full width; an equality with the minimum is not proved in general, and the only machine-checked equalities are at n = 1, 2, and 3. The earlier $2^{n-1}$ is its corollary, being weaker; for n at least 2 the intermediate form $2^n \leq \mathrm{size}\,D$ also follows. At n = 3 the bound is attained by the explicit twelve-literal DNF, $12 = 3 \cdot 2^{2}$. This sharpened statement is machine checked, not read off the argument.

The conjunctive side is the dual, with one qualification that belongs in the statement. `live_dim_zero_cnf` records that in a CNF computing PARITY every live clause mentions all n variables, a clause that omitted a coordinate being falsified by two assignments of opposite parity. Counting literals over the $2^{n-1}$ even inputs gives `cnf_size_lower_sharp`, the same bound $n \cdot 2^{n-1} \leq \mathrm{cnfSize}\,C$ for every n > 0 and every CNF `C` computing PARITY, and `both_sides_sharp` records the disjunctive and conjunctive forms together. The qualification is that a live clause has at least n literals (`live_length_ge`), not exactly n: exactly n requires the extra hypothesis `cl.Nodup`, that the clause contain no repeated literal, which is what `live_length_eq_of_nodup` uses. Without it a clause can pad itself with repetitions and only $n \leq \mathrm{length}$ is available. This is a hypothesis on the clause, not a gap in the counting, and the general equality with the minimum is still unproved on this side; 12 is attained at n = 3 by `sharp_cnf_n3`.

The number 12 is therefore not a counterexample: the weak theorem asserts $4 \leq 12$, which is true, and the sharp theorem asserts $12 \leq \mathrm{size}\,D$, met with equality by the explicit DNF.

## 6. Three independent weak routes

Three other developments reach the same function differently. Each, read as a statement about literal count, produces a linear constraint rather than an exponential one, and the exact loss is worth recording.

(a) Polynomial degree over GF(3). `parity_gf3_degree` states that parity over ZMod 3 has total degree exactly n, while `gf3_vs_f2` records that over ZMod 2 it is linear, with a representative of degree at most 1. `dnf_degree_le` bounds the degree of a DNF with m terms of width at most w by m * w, and `degree_size_tradeoff` concludes n ≤ m * w. The constraint is on the product of term count and width, not on the literal count.

(b) Decision trees. `parity_dt_depth` states that any decision tree computing parity has depth at least n, and `parity_dt_leaves` states that it has at least $2^{n-1}$ leaves. The leaf bound is as strong as the counting bound, but it is a statement about leaves of a tree, and the translation to literals goes the wrong way: `dt_to_dnf` proves that the DNF obtained by unfolding a tree has at most leaves * depth literals, which is an upper bound. An upper bound on size and a lower bound on leaves compose to nothing about literal count. The file says so explicitly: a decision tree is not a circuit, and converting depth into size is a switching lemma, not formalized here.

(c) Tree-shaped depth two. `dt_to_dnf_depth2` specializes the unfolding to trees of depth at most two, where the DNF has at most 2 * leaves literals. Again an upper bound, so this route also stops at a product constraint.

The comparison is machine checked: `why_weak` proves 4 < $2^3$, 8 < $2^7$, 16 < $2^{15}$, so at n = 4, 8, 16 the linear floor is strictly below $2^{n-1}$. At n = 16 the numbers are 16 and 32768, a factor of 2048. The point is not to criticize routes that suit other models, but to show how far apart the numbers are on the same function.

## 7. What this does not show

This section is part of the claim, not a disclaimer appended to it.

It does not prove a depth-three bound. The counting does not extend naively: `parity4two_computes` exhibits a depth-three object with two terms, each of width two, computing PARITY on four variables, and `parity_needs_terms_false` proves that the natural generalization, that every width-two depth-three formula needs $2^{n-1}$ terms, is false, since this one uses 2 terms and 2 < 8. Hence depth two is a natural stopping point. Conditional depth-three statements do exist in the development (`vertex_cover_lower` derives a bound from an explicit vertex cover of the width-two clauses), but they carry an assumption on the circuit and are not depth-three lower bounds.

It does not place PARITY outside AC0, does not prove any separation, and says nothing about P versus NP, polynomial-size families, or a dag-based polynomial-size class.

It does not claim the sharp constant for every depth-two circuit. The general theorem for all gate shapes records $2^{n-1}$; the sharp form $n \cdot 2^{n-1}$ is machine checked for DNFs computing PARITY (`dnf_size_lower_sharp`) and, through the DNF-shaped circuit bridge, yields $2^n \leq \mathrm{sizeC}$ for n at least 2. On the conjunctive side `cnf_size_lower_sharp` gives the same sharp form, and `both_sides_sharp` states the two together for every n > 0; there the clause-level hypothesis `cl.Nodup` is what turns the lower bound on lengths into an exact count of n literals per live clause.

The paper claims no novelty in the mathematics and no exhaustiveness of the literature: the only references are the Lean 4 and Mathlib papers.

Finally, the statement concerns the circuit type of Target.lean, with unbounded fan-in and literals as leaves. It does not automatically transfer to other encodings, to formulas whose size counts gates, or to arithmetic circuits.

## 8. Implementation notes

The development uses Lean 4 [dM21] and Mathlib [Mathlib20]. There is no `sorry`, no `admit`, and no user-declared axiom in the files cited. `#print axioms` on the main theorems reports only `propext`, `Classical.choice`, and `Quot.sound`. Every theorem quoted above compiles with exit code zero in the repository.

The exponent uses truncated subtraction, which is why the statement carries `0 < n`: without it, $2^{n-1}$ is 0 at n = 0 and the inequality is trivial.

The correspondence between files and theorems is as follows.

| Theorem | File | Content |
|---|---|---|
| `parity_dnf_lower_bound` | ParityDnf.lean | DNF lower bound, general n |
| `parity_cnf_lower_bound` | CnfParity.lean | CNF lower bound, general n |
| `live_dim_zero`, `n_mul_live_le_size`, `dnf_size_lower_sharp`, `dnfShape_size_lower` | DnfCubeBridge.lean | live terms are zero-dimensional; $n \cdot 2^{n-1} \leq \mathrm{size}\,D$; $2^n \leq \mathrm{sizeC}$ |
| `live_dim_zero_cnf`, `cnf_size_lower_sharp`, `both_sides_sharp` | CnfSharp.lean | live clauses are full width; $n \cdot 2^{n-1} \leq \mathrm{cnfSize}\,C$; both sides together |
| `no_small_depth2_full` | CnfParity.lean | all circuits of depth at most two |
| `cnf_bound_sharp_n3` | CnfParity.lean | `minCnfSize3 = 12` |
| `isDNF_of_depth_or` | Target.lean | OR root implies DNF shape |
| `cnfWitness`, `depth2_not_iff_dnf` | Target.lean | depth two is not DNF only |
| `demorgan_eval`, `dnf_negDNF_eval`, `size_negDNF`, `even_odd_symmetric`, `dnf_even_bound`, `cnf_lower_from_dnf` | Duality.lean | De Morgan and the second proof of the CNF half |
| `parity_dt_depth`, `parity_dt_leaves`, `dt_to_dnf` | DecisionTree.lean | tree route |
| `dnf_degree_le`, `degree_size_tradeoff`, `why_weak` | DegreeVsSize.lean | GF(3) route |
| `parity_gf3_degree`, `gf3_vs_f2` | Gf3Parity.lean | degree n over GF(3), degree 1 over F2 |
| `and_degree`, `or_degree` | AndDegree.lean | AND and OR have degree exactly k |
| `parity4two_computes`, `parity_needs_terms_false` | CoverTradeoff.lean | depth-three counterexample |

The development is small enough to be read in one sitting, which is the point. Its value is not the theorem, which is classical, but that the theorem, its two proofs, its counterexample, and its sharpness numbers live in one machine-checked object: a reader who doubts any of them can ask the kernel instead of the author.

## References

[dM21] de Moura, Leonardo; Ullrich, Sebastian. The Lean 4 theorem prover and programming language. Lecture Notes in Computer Science (CADE-28), 625-635, 2021. DOI: 10.1007/978-3-030-79876-5_37

[Mathlib20] The mathlib Community. The Lean mathematical library. Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), 367-381, 2020. DOI: 10.1145/3372885.3373824
