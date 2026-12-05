# Draft — Sections 3 and 4 (English)

Status: prose draft only. Every theorem name below was resolved by grep on this working tree, and every status is the one recorded in `paper/WIDTH_ASSESSMENT.md`.

Binding contribution statement (verbatim from `paper/CLAIMS.md` §0):

> "We machine-check finite, exact depth-2 counting statements and their witnesses in Lean 4; the combinatorial bounds themselves are classical or dominated by known coding-theory bounds (Krotov–Potapov 2021), so the contribution is the formalization, not the mathematics."

---

## 3 Depth-2 counting: parity

### 3.1 Formal framework

A **literal** is a variable index together with a polarity: `Lit` is the inductive type with constructors `pos (i : ℕ)` and `neg (i : ℕ)` (`PvsNP/Dnf.lean:33`). A **term** is a list of literals, `abbrev Term := List Lit` (`PvsNP/Dnf.lean:39`), read as their conjunction; a **DNF** is a list of terms, `abbrev DNF := List Term` (`PvsNP/Dnf.lean:42`), read as their disjunction. The width of a term is its list length. Semantics are total functions on `ℕ → Bool`: `litEval` (`PvsNP/Dnf.lean:58`), `termEval` (`PvsNP/Dnf.lean:63`, conjunction via `List.all`), and `dnfEval` (`PvsNP/Dnf.lean:66`, disjunction via `List.any`). Because a term is a list rather than a set, it may repeat a literal; this is why the statement proved below is about the set of coordinates a term *mentions*, not about its length (see §3.2).

A **circuit** is the record `structure Circuit` with fields `nodes : List Node`, `fanin : Nat`, and `depth : Nat` (`PvsNP/ACC0Syntax.lean:145`). Nodes are listed in topological order and carry a level; `Circuit.WellFormed` (`PvsNP/ACC0Syntax.lean:162`) requires every gate's arity to be at most `fanin`, every node's level to be below `depth`, and every reference to point to an earlier node of strictly smaller level. Evaluation is `circuitEval` (`PvsNP/CircuitDnfBridge.lean:85`). The translation from circuits to DNF is `toDNF : Circuit → Option DNF` (`PvsNP/CircuitDnfBridge.lean:195`); it maintains a value DNF and a negated-value DNF at every node (De Morgan), and returns `none` when a modular gate is met. Its correctness is total: `toDNF_correct` (`PvsNP/CircuitDnfBridge.lean:199`) states `dnfEval x d = circuitEval C x` whenever `toDNF C = some d`, with no well-formedness hypothesis.

A **restriction** is a partial assignment, `abbrev Partial := ℕ → Option Bool` (`PvsNP/Restriction.lean:47`). The value of a literal under a restriction is `litVal` (`PvsNP/Restriction.lean:50`); restricting a conjunction is `restrictTerm` (`PvsNP/Restriction.lean:70`) and restricting a disjunction is `restrictDNF` (`PvsNP/Restriction.lean:75`), both three-valued, with `none` meaning "not determined". These definitions are the restriction interface used in the artifact; no switching lemma is claimed.

### 3.2 The exact structure of a parity term

Write `oddSet n` for the set of Boolean points of odd Hamming weight (`PvsNP/Depth2ParityEndToEnd.lean:64`). Two counting facts drive everything. `even_card_eq_odd_card` (`:92`) gives equal cardinalities of the even and odd halves for `n > 0`, and `oddSet_card` (`:108`) evaluates the odd half at `2^(n-1)`.

The structural fact is `term_mentions_all` (`:130`): if a term accepts a point of odd weight while the DNF computes parity, then every coordinate `j < n` occurs in `termVars t`. The mechanism is the standard one: a term that omits coordinate `j` accepts both `x` and its flip at `j`, and those two points have opposite parity, so the DNF would be wrong on one of them. The companion `term_pins_all` (`:171`) turns this into uniqueness: under the same parity hypothesis, a term can accept at most one point. Together they say that every accepted odd point has a term of its own, and no term is shared.

### 3.3 Main results

`parity_dnf_terms_lower_bound` (`PvsNP/Depth2ParityEndToEnd.lean:206`) states: for `n > 0`, if a DNF `d` agrees pointwise with parity on all `2^n` inputs, then `2^(n-1) ≤ d.length`. The proof is a counting argument, not an induction on `n`: the map sending an odd point to a term that accepts it is defined by choice, `term_pins_all` makes it injective on the odd set, and `oddSet_card` supplies the cardinality `2^(n-1)`. The inequality is between the number of odd points and the number of terms; no statement is made about literal counts here.

`parity_terms_exponential` (`:241`) lifts the same count to the circuit side and, deliberately, carries no depth or fan-in hypothesis: from `toDNF C = some d` and `∀ x, circuitEval C x = parityN n x`, it concludes `2^(n-1) ≤ d.length`. The only bridge used is `toDNF_correct`; the depth-2 reading is supplied by the surrounding discussion, not by the theorem. Two further variants in the same file carry explicit `depth ≤ 2` and `fanin ≤ 2` hypotheses; they are recorded in the artifact but **we do not rely on them** in this paper, and no claim below depends on a depth-2 normal form.

The numeric calibration is `xor_bound_tight` (`:277`): for the seven-gate circuit `xorCircuit`, `toDNF` produces `xorDNF` with exactly two terms, and the bound at `n = 2` is also two. The theorem is the conjunction `2^(2-1) ≤ xorDNF.length ∧ xorDNF.length = 2`, so the reader can check that the inequality is attained and not merely satisfied. `xor_terms_bound` (`:272`) is the inequality half on its own.

### 3.4 Relation to the literature

The classical statement is exact and stronger. Xu (2021, arXiv:2109.13917, Proposition 2.4) states that every DNF computing `PAR_n` must have every term of width `n` and at least `2^(n-1)` terms, hence `n · 2^(n-1)` literals, and that this is tight. Our machine-checked conclusion is the term count `2^(n-1)`; the literal count `n · 2^(n-1)` is not formalized in this artifact. The same proof script contains the ingredients for the stronger count — `term_mentions_all` already forces width `n` on every accepting term — but the stronger statement is not the one checked, and we do not report it as checked. **Our machine-checked statement (`2^(n-1)` terms) is weaker than the classical `n · 2^(n-1)` literal bound**, and this is a formalization record, not a contribution to the mathematics of parity.

**What this section can claim.** We machine-check, without gaps, that any DNF computing parity on `n > 0` variables has at least `2^(n-1)` terms, that the circuit-to-DNF translation preserves evaluation, and that the bound is attained at `n = 2`; this is the weak half of Xu's classical `n · 2^(n-1)` literal bound.

---

## 4 Finite exact values for the width-3 capacity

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
