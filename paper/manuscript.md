# Machine-Checked Exact Depth-2 Counting: Parity Terms and the Width-3 Capacity

*Manuscript assembled from the approved section drafts (`paper/draft_s34.md`, `paper/draft_s1256.md`). Section text is carried over verbatim; only heading levels and the bridging sentences listed in the commit message differ.*

## Binding contribution statement

Verbatim from `paper/CLAIMS.md` §0:

> "We machine-check finite, exact depth-2 counting statements and their witnesses in Lean 4; the combinatorial bounds themselves are classical or dominated by known coding-theory bounds (Krotov–Potapov 2021), so the contribution is the formalization, not the mathematics."

---

## Terminology and notation

Every term below is defined once, in the section named in the last column; later sections use it without re-definition.

| term | meaning in this paper | definition (section, file) |
|---|---|---|
| Circuit | record with `nodes`, `fanin`, `depth`; `Circuit.WellFormed` adds the arity, level and topological-order conditions | §2.1, `PvsNP/ACC0Syntax.lean:145` |
| DNF | list of terms read as a disjunction; a term is a list of literals read as a conjunction | §2.1, `PvsNP/Dnf.lean:42`, `:39` |
| term | conjunction of literals; its width is its list length (a term is a list, so it may repeat a literal) | §2.1, `PvsNP/Dnf.lean:39` |
| restriction | partial assignment `Partial := ℕ → Option Bool`, `none` meaning unassigned | §2.3, `PvsNP/Restriction.lean:47` |
| `strictAliveB` | syntactic survival: every support coordinate of the term is still unassigned | §2.3, `PvsNP/RestrictionExpectation.lean:34` |
| `residWidth` | number of unassigned support coordinates of a term under a restriction | §2.3, `PvsNP/FssResidual.lean:63` |
| `Definable3N` | every point outside `A` is covered by a subcube of codimension at most 3 that avoids `A` | §2.2, `PvsNP/EvenCovered.lean:127` |
| `Packing3` | every closed radius-1 ball in `Q_k` holds at most three points of the set | §2.5, `PvsNP/PackingBridge.lean:61` |

Notation: `cap3(n)` is the largest cardinality of a set `A ⊆ OddSetN n` with `Definable3N n A` (§2.2); `P_3^2(n-1,1)` is the Krotov–Potapov multifold packing number (§5). Theorem and definition names are always set in `code`; numeric values always carry their evidence type (machine-checked theorem, enumeration, or hypothesis).

## 1 Introduction

A depth-two circuit over unbounded-fanin conjunctions and disjunctions is a DNF or a CNF, and its exact complexity on a single function is one of the few places in circuit complexity where the optimum is known. For PARITY every term must mention all `n` variables, so each accepting term pins one odd-weight point, and the DNF has at least `2^(n-1)` terms and `n · 2^(n-1)` literals, with the full DNF attaining the bound (Xu 2021, Proposition 2.4).

This paper works on the dual side. A clause of width at most 3 forbids a subcube of codimension at most 3; a set `A` of odd-weight points is definable by a width-3 CNF exactly when every point outside `A` lies in such a subcube that misses `A`. The object is the largest cardinality `cap3(n)` of a definable `A`, and the question is its value for small `n`. Both the parity term count and `cap3(n)` are finite and exact: for each `n` there is a number, for several `n` it is known, and each value is supported by a finite witness a reader can check point by point.

Our contribution is formalization, not new mathematics. Every cited statement is a Lean 4 theorem with no `sorry`; the consolidated axiom audit is `paper/axiom_audit.md` (in preparation; see Appendix A for what it must cover), and the existing existence/citation index is `paper/citation_audit.md`. The scope sentence, quoted without change from `paper/CLAIMS.md` §0, is:

> "We machine-check finite, exact depth-2 counting statements and their witnesses in Lean 4; the combinatorial bounds themselves are classical or dominated by known coding-theory bounds (Krotov–Potapov 2021), so the contribution is the formalization, not the mathematics."

Three things are delivered. The body of machine-checked statements includes the parity term bound `2^(n-1) ≤ d.length` (`parity_dnf_terms_lower_bound`), the structural facts behind it (`term_mentions_all`, `term_pins_all`), the exact capacities 6, 8 and 16 (`maxCapacity3_4_eq`, `maxCapacity3_5_eq`, `maxCapacity3_6_eq`), the upper bound 47 at `n = 8` (`cap8_le_47`), and the projection of every definable odd set to a 3-fold radius-1 packing (`packing3_image_projN`).

The second item is a certificate for `n = 7`. The lower bound 24 is a Lean theorem with an explicit 12-clause witness (`maxCapacity3_7_ge`). The matching upper bound 24 is not a Lean theorem: it comes from a complete enumeration over 16 size classes and 175,744,896 candidate pairs, recorded with SHA-256 digests in `paper/n7_certificate.md`. Inside Lean the interval is `24 ≤ cap3(7) ≤ 26` (`maxCapacity3_7_bounds_26`), and the two endpoints are reported with their evidence types in one sentence, because they are not the same kind of evidence.

The third item is the embedding into coding theory. The same theorem `packing3_image_projN` shows that `cap3(n)` is at most the multifold packing number `P_3^2(n-1,1)` of Krotov and Potapov (2021), and `card_le_of_packing_bound` turns the inclusion into a conditional bound that consumes the literature value as a single explicit hypothesis. The inclusion is machine-checked; the numeric bound is not formalized, so the interface is not an independent upper bound.

The honesty boundary is part of the results. Nothing here is a new combinatorial bound, an AC⁰ lower bound, or a separation result, and no statement is made for general `n`. The machine-checked upper bounds at `n = 9` through `13` are dominated by the published packing formula and are reported only as records of a method (Section 5); the value at `n = 7` rests on an enumeration, and at `n = 8` only an interval is known (Section 6).

**What this section can claim.** We machine-check a finite family of exact depth-2 counting statements and their witnesses — the parity term count `2^(n-1)`, the capacities 6, 8 and 16, the upper bound 47 at `n = 8`, and the projection of every definable odd set into a 3-fold radius-1 packing — and we attach to each number the type of evidence that supports it.

---

## 2 Formal framework

Section 1 fixes the object; the next section fixes the syntax, the odd half, the two survival predicates and the two counting identities that every later section reuses.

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

## 3 Depth-2 counting: parity

With the framework fixed, we turn to the parity side, where the term count is exact.

### 3.1 Formal framework

This subsection restates the definitions of §2.1–§2.3 so that §3 can be read on its own; nothing new is introduced here.

A **literal** is a variable index together with a polarity: `Lit` is the inductive type with constructors `pos (i : ℕ)` and `neg (i : ℕ)` (`PvsNP/Dnf.lean:33`). A **term** is a list of literals, `abbrev Term := List Lit` (`PvsNP/Dnf.lean:39`), read as their conjunction; a **DNF** is a list of terms, `abbrev DNF := List Term` (`PvsNP/Dnf.lean:42`), read as their disjunction. The width of a term is its list length. Semantics are total functions on `ℕ → Bool`: `litEval` (`PvsNP/Dnf.lean:58`), `termEval` (`PvsNP/Dnf.lean:63`, conjunction via `List.all`), and `dnfEval` (`PvsNP/Dnf.lean:66`, disjunction via `List.any`). Because a term is a list rather than a set, it may repeat a literal; this is why the statement proved below is about the set of coordinates a term *mentions*, not about its length (see §3.2).

A **circuit** is the record `structure Circuit` with fields `nodes : List Node`, `fanin : Nat`, and `depth : Nat` (`PvsNP/ACC0Syntax.lean:145`). Nodes are listed in topological order and carry a level; `Circuit.WellFormed` (`PvsNP/ACC0Syntax.lean:162`) requires every gate's arity to be at most `fanin`, every node's level to be below `depth`, and every reference to point to an earlier node of strictly smaller level. Evaluation is `circuitEval` (`PvsNP/CircuitDnfBridge.lean:85`). The translation from circuits to DNF is `toDNF : Circuit → Option DNF` (`PvsNP/CircuitDnfBridge.lean:195`); it maintains a value DNF and a negated-value DNF at every node (De Morgan), and returns `none` when a modular gate is met. Its correctness is total: `toDNF_correct` (`PvsNP/CircuitDnfBridge.lean:199`) states `dnfEval x d = circuitEval C x` whenever `toDNF C = some d`, with no well-formedness hypothesis.

A **restriction** is a partial assignment, `abbrev Partial := ℕ → Option Bool` (`PvsNP/Restriction.lean:47`). The value of a literal under a restriction is `litVal` (`PvsNP/Restriction.lean:50`); restricting a conjunction is `restrictTerm` (`PvsNP/Restriction.lean:70`) and restricting a disjunction is `restrictDNF` (`PvsNP/Restriction.lean:75`), both three-valued, with `none` meaning "not determined". These definitions are the restriction interface used in the artifact; no switching lemma is claimed.

### 3.2 The exact structure of a parity term

Write `oddSet n` for the set of Boolean points of odd Hamming weight (`PvsNP/Depth2ParityEndToEnd.lean:64`). Two counting facts drive everything. `even_card_eq_odd_card` (`:92`) gives equal cardinalities of the even and odd halves for `n > 0`, and `oddSet_card` (`:108`) evaluates the odd half at `2^(n-1)`.

The structural fact is `term_mentions_all` (`:130`): if a term accepts a point of odd weight while the DNF computes parity, then every coordinate `j < n` occurs in `termVars t`. The mechanism is the standard one: a term that omits coordinate `j` accepts both `x` and its flip at `j`, and those two points have opposite parity, so the DNF would be wrong on one of them. The companion `term_pins_all` (`:171`) turns this into uniqueness: under the same parity hypothesis, a term can accept at most one point. Together they say that every accepted odd point has a term of its own, and no term is shared.

### 3.3 Main results

`parity_dnf_terms_lower_bound` (`PvsNP/Depth2ParityEndToEnd.lean:206`) states: for `n > 0`, if a DNF `d` agrees pointwise with parity on all `2^n` inputs, then `2^(n-1) ≤ d.length`. The proof is a counting argument, not an induction on `n`: the map sending an odd point to a term that accepts it is defined by choice, `term_pins_all` makes it injective on the odd set, and `oddSet_card` supplies the cardinality `2^(n-1)`. The inequality is between the number of odd points and the number of terms; no statement is made about literal counts here. *Audit note.* This theorem is not indexed in `paper/citation_audit.md`: that file indexes identifiers drawn from `LEDGER.md`, `WIDTH_ASSESSMENT.md`, `CAPACITY_SECTION.md`, `LADDER.md` and `ARTIFACT.md`, not from this manuscript, and its 19-row axiom table has no entry for the parity chain. A consolidated `#print axioms` record covering every statement cited here is pending in `paper/axiom_audit.md`.

`parity_terms_exponential` (`:241`) lifts the same count to the circuit side and, deliberately, carries no depth or fan-in hypothesis: from `toDNF C = some d` and `∀ x, circuitEval C x = parityN n x`, it concludes `2^(n-1) ≤ d.length`. The only bridge used is `toDNF_correct`; the depth-2 reading is supplied by the surrounding discussion, not by the theorem. Two further variants in the same file carry explicit `depth ≤ 2` and `fanin ≤ 2` hypotheses; they are recorded in the artifact but **we do not rely on them** in this paper, and no claim below depends on a depth-2 normal form.

The numeric calibration is `xor_bound_tight` (`:277`): for the seven-gate circuit `xorCircuit`, `toDNF` produces `xorDNF` with exactly two terms, and the bound at `n = 2` is also two. The theorem is the conjunction `2^(2-1) ≤ xorDNF.length ∧ xorDNF.length = 2`, so the reader can check that the inequality is attained and not merely satisfied. `xor_terms_bound` (`:272`) is the inequality half on its own.

### 3.4 Relation to the literature

The classical statement is exact and stronger. Xu (2021, arXiv:2109.13917, Proposition 2.4) states that every DNF computing `PAR_n` must have every term of width `n` and at least `2^(n-1)` terms, hence `n · 2^(n-1)` literals, and that this is tight. Our machine-checked conclusion is the term count `2^(n-1)`; the literal count `n · 2^(n-1)` is not formalized in this artifact. The same proof script contains the ingredients for the stronger count — `term_mentions_all` already forces width `n` on every accepting term — but the stronger statement is not the one checked, and we do not report it as checked. **Our machine-checked statement (`2^(n-1)` terms) is weaker than the classical `n · 2^(n-1)` literal bound**, and this is a formalization record, not a contribution to the mathematics of parity.

**What this section can claim.** We machine-check, without gaps, that any DNF computing parity on `n > 0` variables has at least `2^(n-1)` terms, that the circuit-to-DNF translation preserves evaluation, and that the bound is attained at `n = 2`; this is the weak half of Xu's classical `n · 2^(n-1)` literal bound.

---

## 4 Finite exact values for the width-3 capacity

The parity count is one half of the depth-2 picture; the other half is the width-3 capacity, whose small values are exact.

### 4.1 The object `cap3(n)` and its embedding into packings

Points of the cube are encoded as `Finset Nat` by binary expansion. `OddSetN n` (`PvsNP/EvenCovered.lean:103`) is the odd-weight half. A subcube of codimension at most 3 is a coordinate set `S` with `|S| ≤ 3`; `CoveredN n A x` (`:120`) says some such `S` pins `x` and avoids every point of `A`, and `Definable3N n A` (`:127`) says every point outside `A` is covered — equivalently, `A` is the model set of a CNF whose clauses all have width at most 3. Following `paper/definition_align.md` §2.1, `cap3(n)` is the maximum cardinality of a set `A ⊆ OddSetN n` with `Definable3N n A`.

The link to coding theory is an inclusion. `packing3_image_projN` (`PvsNP/PackingBridge.lean:239`) proves that for `1 ≤ n`, `A ⊆ OddSetN n` and `Definable3N n A`, the projection `A.image projN` is a `Packing3 (n-1)` set, where `projN x = x / 2` (`:50`) drops the last bit and `Packing3 k B` (`:61`) says every closed radius-1 ball in `Q_k` holds at most three points of `B`. Hence `cap3(n) ≤ P_3^2(n-1,1)`, the Krotov–Potapov packing number. The converse fails: a packing bounds ball loads only, while `Definable3N` also constrains points at distance 3, 5, and so on. The interface `card_le_of_packing_bound` (`:313`) takes the literature bound as an explicit hypothesis; it is conditional and never used here as an independent bound. In the fixed wording of `paper/CLAIMS.md`: "We also machine-check that every width-3-CNF-definable odd set projects to a 3-fold radius-1 packing, which embeds our finite capacities into the packing bounds of Krotov–Potapov (2021)."

### 4.2 The small exact values

For `n = 4, 5, 6` both endpoints are machine-checked, giving `cap3 = 6, 8, 16` (`maxCapacity3_4_eq`, `maxCapacity3_5_eq`, `maxCapacity3_6_eq`). At `n = 6` the pigeonhole bound is attained; at `n = 5` the upper bound needs two moment identities and two Cauchy–Schwarz steps before a modulo-3 contradiction closes the case `|A| = 9`. These rows calibrate what follows and coincide with the packing optima for `n ≤ 7`.

### 4.3 `n = 7`: machine-checked lower bound, enumerated upper bound

The lower bound is a Lean theorem with an explicit witness: `maxCapacity3_7_ge` (`PvsNP/Width3Capacity7Witness.lean:48`) gives 12 width-3 clauses whose model set is exactly 24 odd-weight points, checked by `decide`. The clauses cover all remaining `128 - 24 = 104` points (64 even, 40 odd), with no uncovered point. Inside Lean the interval is `24 ≤ cap3(7) ≤ 26`, packaged as `maxCapacity3_7_bounds_26` (`PvsNP/Width3Capacity7Face.lean:229`), the upper half being `maxCapacity3_7_le_26` (`:220`).

The upper bound 24 is not a Lean theorem. It comes from the complete enumeration in `tools/n7_audit.py`, documented in `paper/n7_certificate.md`: the problem is reduced to `L_3(Q_6)`, the cube splits as `Q_4 × Q_2` into four slices, and 120 admissible size vectors are filtered by four inequalities of the form `5 n_0 + n_1 + n_2 ≤ 48`. Of these, 104 are eliminated algebraically and the remaining 16 cases are fully enumerated: 175,744,896 candidate pairs, 644,160 pointwise checks, zero sets of size 25. A positive control at size 24 in case `(6,6,6,6)` finds a solution, so the zero at 25 is not an artefact. The certificate records SHA-256 digests, among them

| object | SHA-256 |
|---|---|
| 120 size vectors | `1251594b26267ffe14d7eb646069e420277c1a98292b3db92ec1bf921ec94e7b` |
| 16 retained vectors | `5072c416d8d83f3aacfe6b1c7b17720375057a5d9a011cd8143e67143dc0672f` |
| total pairs | `2e2d0574cb4026e2abb3d63f37a7d244af14cbad2723f4cf45859f4577c20062` |

Thus `cap3(7) = 24`, but the endpoints have different evidence types: lower bound Lean-checked, upper bound a complete enumeration, reproducible and hash-verifiable, not a Lean theorem.

### 4.4 `n = 8`: 47 against 48, on a strictly narrower class

Both endpoints are machine-checked: `36 ≤ cap3(8) ≤ 47`. The lower bound is `maxCapacity3_8_ge` (`PvsNP/Width3Capacity8Witness.lean:106`), an explicit 16-clause witness with 36 models. The upper bound is `cap8_le_47` (`PvsNP/Width3Capacity8Face47.lean:157`): the linear face split gives only 48 (`cap8_le_48`, `PvsNP/Width3Capacity8Face.lean:195`) and cannot do better, but `|A| = 48` forces every even point to have exactly three `A`-neighbours, hence forces `A` to be a specific 48-point set `S`; then `e_{t_1} ⊕ e_j` with `j ∉ T` has five `A`-neighbours. The last unit comes from equality-case rigidity, not counting.

The number 48 is not an error in the literature. Krotov–Potapov's Theorem 4(d), equivalently Theorem 5(d) with `λ = 3`, gives `P_3^2(7,1) ≤ 48`, and 48 is attained by an explicit set of 48 distinct points in which every radius-1 ball has load exactly 3 (integer verification in `paper/definition_align_evidence.json`). Thus 48 is the exact optimum of the wider class of 3-fold radius-1 packings, while 47 bounds the strictly narrower class of width-3-CNF-definable odd sets. **These are not the same quantity**, so 47 is not an improvement of 48: strengthening "3-fold packing" to "width-3-CNF-definable" lowers the maximum by at least one at `n = 8`. The optima coincide for `n ≤ 7` (6, 8, 16, 24) and separate here; the obstruction is explicit: lifting the 48-point packing to `Q_8` fails definability at all 208 non-members, and at `x = 0` any covering subcube needs `|T| = 5`. The value inside `[36, 47]` is unknown.

### 4.5 `n = 9` to `13`: records dominated by the published formula

For these sizes our machine-checked upper bounds are records of a method, not results of this paper. Substituting `λ = 3` into Krotov–Potapov's Theorem 4 gives the comparison below (the literature column is our substitution, not a tabulated value):

| `n` | our machine-checked bound | Theorem 4 with `λ = 3` | verdict |
|---:|---:|---:|---|
| 9 | 84 | 80 | dominated |
| 10 | 152 | 149 | dominated |
| 11 | 278 | 273 | dominated |
| 12 | 512 | 512 | tie |
| 13 | 944 | 896 | dominated |

The published formula is at least as strong in every row, with equality at `n = 12`. None of these numbers is a bound of this paper. The half-face argument gains exactly one over the pigeonhole bound at `n = 9, 10, 11` and nothing at `n = 12`; no general-`n` face-split theorem is formalized.

**What this section can claim.** We machine-check the exact capacities 6, 8 and 16 at `n = 4, 5, 6`, the lower bound 24 at `n = 7` with a reproducible complete enumeration pinning the value, and the interval `[36, 47]` at `n = 8`; and every definable odd set projects into a 3-fold radius-1 packing, so `cap3(n) ≤ P_3^2(n-1,1)`.

## 5 Relation to prior work

Sections 3 and 4 contain the machine-checked statements; this section sets them against the three works they touch.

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

The results above are bounded, and this section says how.

**Finite `n` only.** Every capacity statement is about one fixed `n`. The half-face argument is formalized per `n` in separate files, and there is no general-`n` face-split theorem; the pattern behind the one-unit gains at `n = 7, 9, 10, 11` is a reading of those files, not a theorem about all `n`; no asymptotic statement follows, and none is claimed.

**Asymmetric evidence above `n = 6`.** The values 6, 8 and 16 at `n = 4, 5, 6` have both endpoints machine-checked. At `n = 7` the lower bound 24 is a Lean theorem and the upper bound 24 is a complete enumeration outside Lean: 16 size classes, 175,744,896 candidate pairs, zero sets of size 25, a positive control at size 24, and SHA-256 digests. It is reproducible but not a kernel-checked proof, so `cap3(7) = 24` is not stated as a Lean theorem; Lean gives `[24, 26]`. At `n = 8` both endpoints are machine-checked but only as an interval `[36, 47]`, with no interior value excluded; at `n ≥ 9` only intervals are known. Its scale is a limit: re-running the 175-million-pair Python check needs more than a Lean toolchain.

**What we exclude, and how.** We explicitly exclude three classes of statements from the results. One is vacuous: a conditional whose hypothesis has no non-degenerate instance, or is discarded in the proof, so it says nothing about the case it names. One is tautological: a conclusion true of every object, such as a cardinality inequality repeating `|filter| ≤ |universe|`. The third is overclaiming: a true theorem whose stated or implied scope exceeds what is proved, including presenting a method record as a bound of this paper or an enumerated constant as a machine-checked theorem. The ledger in `paper/WIDTH_ASSESSMENT.md` assigns one of five statuses per item. Sections 3 and 4 cite only items carrying the two admissible statuses (可背书 and 条件式); the remaining ledger entries — two vacuous, one tautological, eight overclaims — are listed here precisely so that none of them is mistaken for a result of this paper.

**External bounds left unformalized.** Three inputs are used but not proved. The numeric packing bound `P_3^2(n-1,1)` is an explicit hypothesis of `card_le_of_packing_bound`, so the interface is conditional. The literal count `n · 2^(n-1)` of Xu's Proposition 2.4 is not formalized; only the term count is. The switching lemma of Håstad (1986) is not formalized, and the restriction layer stops at one union-bound step with the two survival predicates of §2.3 unbridged. Beyond these there is no coding argument, no depth bound, no AC⁰ lower bound, and no separation statement; the paper does not address the P versus NP question.

**What this section can claim.** We state each number with its evidence type and its scope, exclude three classes of statements by an explicit status ledger, and name the three external bounds consumed as hypotheses rather than proved.

---

## Appendix A Reproducibility

The numerical claims split into two classes by evidence type. Only the first can be re-checked without Lean; the second is Lean-side and needs the toolchain.

**Class 1 — re-checkable without Lean (`reproduce.sh`).**

- The enumeration-engine regression on `n = 4, 5, 6` (expected 6, 8, 16) and the `n = 7` anchor `L_3(Q_6) = 24` (`paper/REPRODUCE.md`; `tools/n7_regression.py`).
- The certificate recomputation: six SHA-256 digests must equal those committed in `paper/n7_certificate.json`, covering the 120 admissible size vectors, the 16 retained vectors and the total pair count (`paper/n7_certificate.md`, §4.3 table).
- The full solver-free enumeration for `|A| = 25` in `Q_6`: 175,744,896 candidate pairs, 644,160 pointwise checks, zero hits (`paper/n7_certificate.md`).

The script never invokes `lake` or `lean` and never writes inside the repository; all output goes under `/tmp/pnp_repro` (`paper/REPRODUCE.md`).

**Class 2 — requires Lean; no script recomputes these.**

- The per-`n` upper bounds `47` at `n = 8` and `84 / 152 / 278 / 512 / 944` at `n = 9 … 13` are Lean theorems or Lean-checked intervals, not enumeration outputs (`paper/WIDTH_ASSESSMENT.md` §0; `cap8_le_47` at `PvsNP/Width3Capacity8Face47.lean:157`, the rest in `PvsNP/Width3Capacity{9,10,11,12,13}Face.lean`).
- The exact values `6, 8, 16` at `n = 4, 5, 6` and the lower bounds used throughout §4 are Lean theorems (`paper/WIDTH_ASSESSMENT.md` §0, rows `n = 4 … 8`).
- The parity chain of §3 (`parity_dnf_terms_lower_bound`, `term_mentions_all`, `term_pins_all`, `oddSet_card`) is Lean-only (`PvsNP/Depth2ParityEndToEnd.lean`).

To verify the Lean side, the entry point is `paper/axiom_audit.md` (待生成): its required content is a `#print axioms` table over every statement this paper cites (not only the 19 rows of `paper/citation_audit.md`) plus the constant-level dependency-closure probe `PvsNP/DepProbe.lean`, run by `tools/dep_probe.sh`. The status ledger remains `paper/WIDTH_ASSESSMENT.md`; existence and location checks remain `paper/citation_audit.md`.

Thus each number is traceable to one of three evidence types — a Lean theorem, a complete enumeration with a committed certificate, or an explicit hypothesis — and this Appendix states which type applies to which number and names the command only for the enumeration type.
