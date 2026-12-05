# Draft — Sections 1, 2, 5 and 6 (English)

Status: prose draft only. Companion to `paper/draft_s34.md` (Sections 3 and 4). Every theorem name below was resolved by `grep -E "^(theorem|lemma|def) +<name>\b"` on this working tree; every status is the one recorded in `paper/WIDTH_ASSESSMENT.md`. No `lake` or `lean` was invoked while writing this file.

Binding contribution statement (verbatim from `paper/CLAIMS.md` §0):

> "We machine-check finite, exact depth-2 counting statements and their witnesses in Lean 4; the combinatorial bounds themselves are classical or dominated by known coding-theory bounds (Krotov–Potapov 2021), so the contribution is the formalization, not the mathematics."

---

## 1 Introduction

A depth-two circuit over unbounded-fanin conjunctions and disjunctions is a DNF or a CNF, and its exact complexity on a single function is one of the few places in circuit complexity where the optimum is known. For PARITY every term must mention all `n` variables, so each accepting term pins one odd-weight point, and the DNF has at least `2^(n-1)` terms and `n · 2^(n-1)` literals, with the full DNF attaining the bound (Xu 2021, Proposition 2.4).

This paper works on the dual side. A clause of width at most 3 forbids a subcube of codimension at most 3; a set `A` of odd-weight points is definable by a width-3 CNF exactly when every point outside `A` lies in such a subcube that misses `A`. The object is the largest cardinality `cap3(n)` of a definable `A`, and the question is its value for small `n`. Both the parity term count and `cap3(n)` are finite and exact: for each `n` there is a number, for several `n` it is known, and each value is supported by a finite witness a reader can check point by point.

Our contribution is formalization, not new mathematics. Every cited statement is a Lean 4 theorem with no `sorry`, and the axiom audit is recorded in the appendix. The scope sentence, quoted without change from `paper/CLAIMS.md` §0, is:

> "We machine-check finite, exact depth-2 counting statements and their witnesses in Lean 4; the combinatorial bounds themselves are classical or dominated by known coding-theory bounds (Krotov–Potapov 2021), so the contribution is the formalization, not the mathematics."

Three things are delivered. The body of machine-checked statements includes the parity term bound `2^(n-1) ≤ d.length` (`parity_dnf_terms_lower_bound`), the structural facts behind it (`term_mentions_all`, `term_pins_all`), the exact capacities 6, 8 and 16 (`maxCapacity3_4_eq`, `maxCapacity3_5_eq`, `maxCapacity3_6_eq`), the upper bound 47 at `n = 8` (`cap8_le_47`), and the projection of every definable odd set to a 3-fold radius-1 packing (`packing3_image_projN`).

The second item is a certificate for `n = 7`. The lower bound 24 is a Lean theorem with an explicit 12-clause witness (`maxCapacity3_7_ge`). The matching upper bound 24 is not a Lean theorem: it comes from a complete enumeration over 16 size classes and 175,744,896 candidate pairs, recorded with SHA-256 digests in `paper/n7_certificate.md`. Inside Lean the interval is `24 ≤ cap3(7) ≤ 26` (`maxCapacity3_7_bounds_26`), and the two endpoints are reported with their evidence types in one sentence, because they are not the same kind of evidence.

The third item is the embedding into coding theory. The same theorem `packing3_image_projN` shows that `cap3(n)` is at most the multifold packing number `P_3^2(n-1,1)` of Krotov and Potapov (2021), and `card_le_of_packing_bound` turns the inclusion into a conditional bound that consumes the literature value as a single explicit hypothesis. The inclusion is machine-checked; the numeric bound is not formalized, so the interface is not an independent upper bound.

The honesty boundary is part of the results. Nothing here is a new combinatorial bound, an AC⁰ lower bound, or a separation result, and no statement is made for general `n`. The machine-checked upper bounds at `n = 9` through `13` are dominated by the published packing formula and are reported only as records of a method (Section 5); the value at `n = 7` rests on an enumeration, and at `n = 8` only an interval is known (Section 6).

**What this section can claim.** We machine-check a finite family of exact depth-2 counting statements and their witnesses — the parity term count `2^(n-1)`, the capacities 6, 8 and 16, the upper bound 47 at `n = 8`, and the projection of every definable odd set into a 3-fold radius-1 packing — and we attach to each number the type of evidence that supports it.

---

## 2 Formal framework

### 2.1 Syntax and evaluation

A **literal** is a variable index with a polarity, `inductive Lit | pos (i : ℕ) | neg (i : ℕ)` (`PvsNP/Dnf.lean:33`). A **term** is a list of literals read as a conjunction, `abbrev Term := List Lit` (`:39`); a **DNF** is a list of terms read as a disjunction, `abbrev DNF := List Term` (`:42`). Width is length. Evaluation is total on `ℕ → Bool`: `litEval` (`:58`), `termEval` (`:63`, `List.all`), `dnfEval` (`:66`, `List.any`). A term is a list, so it may repeat a literal.

A **circuit** is `structure Circuit` with `nodes`, `fanin` and `depth` (`PvsNP/ACC0Syntax.lean:145`); `Circuit.WellFormed` (`:162`) records the usual arity, level and topological-order conditions. The translation to DNF is `toDNF : Circuit → Option DNF` (`PvsNP/CircuitDnfBridge.lean:195`), returning `none` at a modular gate; `toDNF_correct` (`:199`) gives `dnfEval x d = circuitEval C x` whenever `toDNF C = some d`, with no well-formedness hypothesis.

### 2.2 Points, the odd half, and definability

Points are encoded as `Finset Nat` by binary expansion. `oddSet n` (`PvsNP/Depth2ParityEndToEnd.lean:64`) is the odd-weight half in the Boolean encoding; `OddSetN n` (`PvsNP/EvenCovered.lean:103`) is the same half numerically, with `EvenSetN n` its complement. A subcube of codimension at most 3 is a coordinate set `S` with `|S| ≤ 3`; `CoveredN n A x` (`:120`) says some such `S` pins `x` and avoids `A`; `Definable3N n A` (`:127`) says every point outside `A` is covered. The last is a definition, not a theorem: it is the formal statement that `A` is the model set of a width-3 CNF. Following `paper/definition_align.md` §2.1, `cap3(n)` is the maximum `|A|` over `A ⊆ OddSetN n` with `Definable3N n A`.

### 2.3 Restrictions: `strictAliveB` against `residWidth`

A **restriction** is a partial assignment, `abbrev Partial := ℕ → Option Bool` (`PvsNP/Restriction.lean:47`), with `none` meaning unassigned; `litVal` (`:50`), `restrictTerm` (`:70`) and `restrictDNF` (`:75`) are three-valued.

Two notions of survival coexist, and their difference is why the restriction chain stops where it does. The semantic notion `survivesB ρ T` (`PvsNP/SurvivalUnionBound.lean:58`) holds when no assigned coordinate contradicts the polarity a literal requires, `∀ i ∈ T.supp, ρ i ≠ some (!(T.pol i))` (`survivesB_iff`, `:61`); it is polarity-sensitive, and a fully assigned term whose values satisfy its literals survives.

The syntactic notion `strictAliveB ρ T` (`PvsNP/RestrictionExpectation.lean:34`) holds only when every support coordinate is still unassigned, `∀ i ∈ T.supp, ρ i = none` (`strictAliveB_iff`, `:37`). It ignores polarity and is all-or-nothing: assigning one coordinate, even to the value the literal wants, kills the term. Hence `strictAliveB` implies `survivesB`, not conversely.

The numeric refinement is `residWidth ρ T` (`PvsNP/FssResidual.lean:63`), the count of unassigned support coordinates. It lies in `[0, T.width]` (`residWidth_le_width`, `:67`) and attains the width exactly on strictly alive terms: `residWidth ρ T = T.width ↔ ∀ i ∈ T.supp, ρ i = none` (`residWidth_eq_width_iff`, `:73`). So `strictAliveB` is the indicator of the top value of `residWidth`; the two are related by an equality test, not by an inequality of content.

The consequence matters. A wide-term count computed with `strictAliveB` measures only terms with no assigned coordinate; if it is zero, each wide term has at least one assigned coordinate, so residual width is at most `w - 1`, not at most a threshold `t`. A bound "residual width `≤ t`" needs iteration with a decreasing threshold, which is not formalized; the arithmetic it would need is `residWidth + assignedIn = T.width` (`PvsNP/IteratedShrink.lean:113`). Section 6 therefore records the restriction layer as one union-bound step, not as a switching lemma.

### 2.4 Counting identities

Two identities carry every capacity row. The pointwise bound `nbN_le_three` (`PvsNP/PigeonholeN.lean:165`): if `A ⊆ OddSetN n` is definable, every even point has at most three `A`-neighbours at distance 1. The double count `n_mul_card_eq_sum` (`:260`): `∑ u ∈ EvenSetN n, nbN n A u = n * A.card`. Together they give `card_le_of_definableN` (`:269`), `n * A.card ≤ 3 * 2^(n-1)`, and `card_le_div_of_definableN` (`:291`), `A.card ≤ 3 * 2^(n-1) / n`. The half-face split `sum_half0`/`sum_half1` (`PvsNP/PigeonholeHalf.lean:181`, `:187`) yields the one-unit gains at `n = 7, 9, 10, 11`. This bound is not a contribution: it is the formal counterpart of equation (1) of Krotov–Potapov (2021) with `q = 2`, `r = 1`, `λ = 3`.

### 2.5 Packings

`Packing3 k B` (`PvsNP/PackingBridge.lean:61`) says every closed radius-1 ball in `Q_k` holds at most three points of `B`; `projN x = x / 2` (`:50`) drops the last bit. `packing3_image_projN` (`:239`): for `1 ≤ n`, `A ⊆ OddSetN n` and `Definable3N n A`, the image `A.image projN` is a `Packing3 (n-1)` set. `card_le_of_packing_bound` (`:313`) derives `A.card ≤ M` from the hypothesis that every such packing has cardinality at most `M` — the literature bound, the one item here not formalized.

**What this section can claim.** We fix the syntax and semantics used below, separate `strictAliveB` from `survivesB`, relate both to `residWidth` by an exact equality on the top value, and machine-check the double count `n * |A| ≤ 3 * 2^(n-1)`.

---

## 5 Relation to prior work

**Xu (2021).** The classical statement is exact and stronger than what we check. Xu (arXiv:2109.13917, Proposition 2.4) states that every DNF computing `PAR_n` has every term of width `n` and at least `2^(n-1)` terms, hence `n · 2^(n-1)` literals, and that this is tight; the same holds for CNF. Our `parity_dnf_terms_lower_bound` gives the term count `2^(n-1)` and nothing about literals. The ingredients for the literal count are present — `term_mentions_all` forces width `n` on every accepting term — but the stronger statement is not the one checked. The machine-checked statement is weaker than the classical literal bound: a formalization record, not a contribution to the mathematics of parity.

**Håstad (1986).** The switching lemma is the engine behind the classical AC⁰ lower bound for parity, and it concerns the decision-tree depth of a function after a random restriction. The restriction layer of §2.3 machine-checks one union-bound step: if the expected number of surviving wide terms is below one, some restriction kills all of them. That step has no encoding argument, no composition of restrictions, and no mechanism deriving a threshold from circuit size. It is therefore not a switching lemma, and no AC⁰ lower bound is claimed. The gap is recorded, not papered over.

**Krotov–Potapov (2021).** Multifold packings of radius-1 balls in Hamming graphs are exactly what `Packing3` formalizes, and Theorem 4 supplies the numeric bounds. The reduction is `cap3(n) ≤ P_3^2(n-1,1)`, whose inclusion half is `packing3_image_projN`. Substituting `λ = 3` into Theorem 4 gives the comparison below; the literature column is our substitution into the published formula, not a tabulated value in the paper.

| `n` | our machine-checked bound | Theorem 4 with `λ = 3` | verdict |
|---:|---:|---:|---|
| 9 | 84 | 80 | dominated |
| 10 | 152 | 149 | dominated |
| 11 | 278 | 273 | dominated |
| 12 | 512 | 512 | tie |
| 13 | 944 | 896 | dominated |

The formula is at least as strong in every row, with equality at `n = 12`. Our machine-checked upper bounds at `n = 9` through `13` are therefore dominated: records of a method, not results of this paper, and no row is offered as a bound of ours. The one cell outside the formula's range is `n = 8`, where the comparison is between different quantities: 48 is the exact optimum over all 3-fold radius-1 packings of `Q_7`, attained by an explicit set, while 47 bounds the strictly narrower class of width-3-CNF-definable odd sets. Since the objects differ, 47 is not a strength comparison with 48 and not a correction of the published value; it is the machine-checked maximum of a subclass, with the truth inside `[36, 47]` unknown.

In graph theory the same condition is the 3-limited packing number (Gallant–Gunther–Hartnell 2010; Samadi 2016).

**What this section can claim.** We machine-check the term-count half of Xu's exact parity bound, and that every width-3-CNF-definable odd set projects into a Krotov–Potapov 3-fold radius-1 packing; the bounds at `n = 9` through `13` are dominated by the published formula, and `n = 8` compares different classes, not two strengths of one bound.

---

## 6 Limitations and scope

**Finite `n` only.** Every capacity statement is about one fixed `n`. The half-face argument is formalized per `n` in separate files, and there is no general-`n` face-split theorem; the pattern behind the one-unit gains at `n = 7, 9, 10, 11` is a reading of those files, not a theorem about all `n`; no asymptotic statement follows, and none is claimed.

**Asymmetric evidence above `n = 6`.** The values 6, 8 and 16 at `n = 4, 5, 6` have both endpoints machine-checked. At `n = 7` the lower bound 24 is a Lean theorem and the upper bound 24 is a complete enumeration outside Lean: 16 size classes, 175,744,896 candidate pairs, zero sets of size 25, a positive control at size 24, and SHA-256 digests. It is reproducible but not a kernel-checked proof, so `cap3(7) = 24` is not stated as a Lean theorem; Lean gives `[24, 26]`. At `n = 8` both endpoints are machine-checked but only as an interval `[36, 47]`, with no interior value excluded; at `n ≥ 9` only intervals are known. Its scale is a limit: re-running the 175-million-pair Python check needs more than a Lean toolchain.

**What we exclude, and how.** We explicitly exclude three classes of statements from the results. One is vacuous: a conditional whose hypothesis has no non-degenerate instance, or is discarded in the proof, so it says nothing about the case it names. One is tautological: a conclusion true of every object, such as a cardinality inequality repeating `|filter| ≤ |universe|`. The third is overclaiming: a true theorem whose stated or implied scope exceeds what is proved, including presenting a method record as a bound of this paper or an enumerated constant as a machine-checked theorem. The ledger in `paper/WIDTH_ASSESSMENT.md` assigns one of five statuses per item, and only the two admissible statuses are cited in Sections 3 and 4: two items are vacuous, one tautological, eight overclaims, none a result here.

**External bounds left unformalized.** Three inputs are used but not proved. The numeric packing bound `P_3^2(n-1,1)` is an explicit hypothesis of `card_le_of_packing_bound`, so the interface is conditional. The literal count `n · 2^(n-1)` of Xu's Proposition 2.4 is not formalized; only the term count is. The switching lemma of Håstad (1986) is not formalized, and the restriction layer stops at one union-bound step with the two survival predicates of §2.3 unbridged. Beyond these there is no coding argument, no depth bound, no AC⁰ lower bound, and no separation statement; the paper does not address the P versus NP question.

**What this section can claim.** We state each number with its evidence type and its scope, exclude three classes of statements by an explicit status ledger, and name the three external bounds consumed as hypotheses rather than proved.

---
