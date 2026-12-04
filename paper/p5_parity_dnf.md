# A Machine-Checked DNF Lower Bound for PARITY

## Abstract

We describe a machine-checked proof, in Lean 4, that any DNF which computes PARITY on all n inputs has at least $2^{n-1}$ literals, for every n > 0. The proof is short: flipping one bit flips the sum, so any term that accepts an input must mention every variable, and such a term accepts at most one input. The theorem states $2^{n-1}$ and no more. At n = 3 exhaustive enumeration over the 256 subsets of full minterms gives 12 literals, which is n times larger than the checked bound, and this gap is stated here rather than hidden. Nothing in the paper is a separation result.

## 1. Introduction

Circuit and formula lower bounds are usually presented as theorems about a whole class, and formalizing them means formalizing the class. This note does something smaller. It takes one function, PARITY, one model, depth-two DNF with literals counted individually, and one bound, and it checks the bound for a general number of variables in a proof assistant.

There are two reasons to write down such a small result. The statement boundary is exact: the theorem quantifies over every DNF of every arity, not over a normal form or a canonical construction, and the hypothesis is pointwise equality with the parity predicate on all 2^n inputs. And the counting pattern inside the proof is the pattern that larger restriction arguments repeat.

The honest framing matters more than the result. The checked bound is weaker than the sharp classical bound by a factor of n, the enumeration at n = 3 shows exactly that factor, and the file does not claim to reprove the sharp bound.

All theorems quoted below were checked in the repository with no `sorry` and no user-declared axiom; the files `PvsNP/ParityDnf.lean`, `PvsNP/Dnf.lean`, and `PvsNP/Restriction.lean` compile with exit code zero. The development uses Lean 4 [dM21] and Mathlib [Mathlib20] for finite sums and cardinality.

## 2. The theorem and its proof

The syntax is deliberately minimal. A literal is a pair `(i, b)` with `i : Fin n` and `b : Bool`, meaning "variable i has value b". A term is a list of literals, and a DNF is a list of terms: a term is true when all its literals are true, and a DNF is true when some term is true. The size of a DNF is the total number of literals, the sum of the term lengths; this definition appears at `PvsNP/Dnf.lean:69` and is the quantity bounded below.

PARITY is defined arithmetically rather than combinatorially. Let

```
psum x = sum over i of (if x i then 1 else 0),  computed in ZMod 2
```

so that `psum x = 1` exactly when the number of true bits of x is odd. The target statement, `parity_dnf_lower_bound` at `PvsNP/ParityDnf.lean:193`, is:

```
0 < n -> (forall x, dnfEval x D = true <-> psum x = 1) -> 2^(n-1) <= size D
```

The hypothesis is pointwise equivalence on every input, so the DNF is not allowed to be correct only on the inputs it happens to accept. A Boolean-valued variant, `parity_dnf_lower_bound_bool` at line 271 of the same file, states the conclusion for a DNF that agrees with the Boolean function `parity x = (psum x == 1)`; it is derived from the earlier theorem by rewriting `beq_iff_eq`, so the two statements carry the same content.

The proof has three moves, and each is a separate named lemma.

The initial move is that flipping a single coordinate changes the parity. The lemma `psum_flip` states `psum (flip i x) = psum x + 1` in ZMod 2. Its proof goes through `psum_update`, which expresses the sum after a point update as the old sum plus the old bit plus the new bit; the two contributions cancel except for one, and `CharTwo.add_self_eq_zero` finishes the arithmetic.

The second move is that a term which accepts an input must mention every variable (`term_mentions_all`). Suppose a term T accepts x but never reads some coordinate i. Then T also accepts `flip i x`, because a term looks only at the literals it contains. If T belongs to a DNF that computes parity, both inputs are accepted, so both have odd weight by the hypothesis. But `psum_flip` says their parities differ by one, contradicting `zero_ne_one` in ZMod 2. The argument needs a coordinate that exists, which is why the statement carries `0 < n`.

The third move is that such a term accepts at most one input. This is `term_unique`: if T mentions every variable, and T accepts both x and y, then for each i there is a literal `(i, b)` in T, and `List.all_eq_true` forces `x i = b` and `y i = b`, hence `x = y`. Read together with the previous lemma, every term that accepts anything accepts exactly one input, and it costs at least one literal per variable.

The counting is then mechanical. Every odd input is accepted by some term, because the DNF computes parity there; so the map from odd inputs to their accepting terms hits at least $2^{n-1}$ distinct terms. The file builds this as an injection into the set of term witnesses (`termWitness_eq_some` shows the witness of an accepting term is the input itself), chains cardinalities through `Finset.card_image_le` and `List.toFinset_card_le`, and bounds the term count by the total size using the fact that no term is empty. Emptiness is excluded separately: an empty term is true everywhere, so a DNF containing one would accept the all-false input, whose sum is zero. Finally an explicit injection `Fin m -> Bool` into the odd inputs of `Fin (m+1)`, built by prepending a bit chosen with `psum_cons_special`, gives the count $2^{n-1}$ without a binomial identity.

## 3. Sharpness at n = 3

The theorem claims $2^{n-1}$. At n = 3 that is 4; the true minimum is 12, and the file makes the difference visible.

The standard construction is written down as `parityDNF3`: one full minterm for each of the four odd inputs, each minterm containing all three literals, for 12 in total. Three `#eval` commands report its term count, its size, and that it agrees with parity on all eight inputs.

Then the file enumerates. `allMinterms3` is the list of all eight full minterms, and `(allMinterms3.sublists.filter computesParity3).map size` evaluates the literal count of every one of the 256 sublists that passes the eight-point check. The source comment records the outcome as a unique minimum of 12, that is, n * $2^{n-1}$ with n = 3. So at n = 3 the true optimum is three times the number the theorem states.

It is worth being clear about what the enumeration covers. It ranges over subsets of the full minterms only, so by itself it establishes optimality inside a restricted family. The general statement is not restricted: `term_mentions_all` says any accepting term must mention every variable, so it has at least n literals, and `term_unique` says each accepting term covers one input. Combining those lemmas with the count of odd inputs yields size at least n * $2^{n-1}$ for every DNF computing parity, which is exactly what the enumeration exhibits. That sharper chain is not the statement the file proves; the checked theorem deliberately stops at $2^{n-1}$.

## 4. What this does not show

The result is about depth two. It says nothing about circuits of unbounded depth, nothing about branching programs, and nothing about parity having linear-size circuits of depth three in richer bases.

The result is not an AC^0 lower bound. AC^0 is constant-depth, polynomial-size circuits with unbounded fan-in AND, OR, and NOT, and the parity bound for that class is a different theorem with a different proof, built on random restrictions and the switching lemma. The development contains a seed of that machinery in `PvsNP/Restriction.lean`, where `restrict_or_becomes_const` at line 229 proves that a random restriction with the standard weight forces an AND of k distinct literals to become constant with probability `1 - (3/4)^k`, rewritten as `(4^k - 3^k) / 4^k`. That lemma is stated for general k and has the shape a switching-lemma argument needs; it is not combined here with anything to produce a circuit bound.

The result is not a separation. It does not show that P differs from NP, it does not show that parity requires superpolynomial size in any general model, and it does not touch whether parity has small circuits in a class that contains unbounded fan-in parity gates.

The result is also not a claim about the literature. We do not know whether the same finite statement has been checked in another proof assistant, and nothing here is a novelty claim.

## 5. Relation to the classical bound

The classical analysis of parity in DNF is exact. Every term of a DNF that computes parity must be a full minterm, because a term missing a variable covers a pair of inputs of opposite parity; so the DNF has exactly one term per odd input, giving $2^{n-1}$ terms and n * $2^{n-1}$ literals, and the construction attains it. Both halves are present in the development, as `term_mentions_all` and the minterm construction, but the checked theorem records only the weaker number.

The gap is a gap in bookkeeping, not in mathematics. The tighter bound would need each accepting term to have length at least n, which follows from `term_mentions_all` by counting the distinct coordinates mentioned, and would then need the sum over accepting terms bounded below term by term. The present file takes the cheaper route: length at least one per term, times at least $2^{n-1}$ terms. That avoids any argument about distinctness of literals inside a term, at the price of a bound that is off by n.

Relative to the general theory of circuit lower bounds, this is a toy instance of the restriction method: a base case with a fully checked statement boundary, useful as a template for the counting pattern (accepting term, unique witness, cardinality chain).

## 6. Reproduction

The three relevant files are `PvsNP/Dnf.lean`, `PvsNP/ParityDnf.lean`, and `PvsNP/Restriction.lean`. Each compiles with `lake build` and reports exit code zero. The numeral checks in Section 3 are ordinary `#eval` commands at the end of `ParityDnf.lean`, so the enumeration can be re-run without a harness. No `sorry`, `admit`, or user-declared axiom appears in these files.

## 7. Limitations

Three limitations matter. The bound is not tight, and the factor is exactly n, not a constant. The enumeration uses only full minterms, so it is a check inside a restricted family, even though the theorem covers all DNFs. And the restriction lemma is a single probability computation, not a switching lemma: it says what happens to one AND under one random restriction, and does not compose restrictions across levels, which is what an AC^0 argument would need.

## References

[dM21] de Moura, Leonardo; Ullrich, Sebastian. The Lean 4 theorem prover and programming language. Lecture Notes in Computer Science (CADE-28), 625-635, 2021. DOI: 10.1007/978-3-030-79876-5_37

[Mathlib20] The mathlib Community. The Lean mathematical library. Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), 367-381, 2020. DOI: 10.1145/3372885.3373824
