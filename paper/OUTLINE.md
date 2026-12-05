# OUTLINE.md · manuscript skeleton (no prose)

Scope: this file is an outline and a citation map only. It contains no paper text to be shipped verbatim except the one contribution sentence, which is copied byte for byte from `paper/CLAIMS.md` §0 (itself copied from `paper/novelty_check.md` §7).

Baseline: HEAD `e3d733a`. All theorem names below were resolved by `grep -E "(theorem|lemma|def) +<name>\b" PvsNP/*.lean` on this working tree. No `lake`/`lean` was invoked. File and line references are taken from `paper/citation_audit.md`, which greps the same tree independently.

Audit sources (all already committed): `paper/CLAIMS.md`, `paper/WIDTH_ASSESSMENT.md` (36-row status ledger, `vacuity_audit.md` commit `b1d61e1`, `novelty_check.md` commit `5a4e191`), `paper/vacuity_audit.md`, `paper/novelty_check.md`, `paper/cap8_audit.md`, `paper/n7_certificate.md` + `.json`, `paper/citation_audit.md`.

Citation labels used in the outline: `[KP21]`, `[Xu21]`, `[Ga10]`, `[Sa16]`, `[Ju12]`. Bibliographic data for `[KP21]`, `[Ga10]`, `[Sa16]` is in `paper/novelty_check.md` §4 and §5. `[Xu21]` is arXiv:2109.13917. None of these three entries is in `paper/references.md` yet; see §10.4.

---

## 0 Contribution sentence (verbatim, do not edit)

> "We machine-check finite, exact depth-2 counting statements and their witnesses in Lean 4; the combinatorial bounds themselves are classical or dominated by known coding-theory bounds (Krotov–Potapov 2021), so the contribution is the formalization, not the mathematics."

Binding consequences for every section:

1. The object is finite and depth 2. No general `n` theorem is claimed.
2. The mathematics is either classical or dominated by `[KP21]`. The claim is the machine-checked artifact.
3. No separation result and no claim about the P versus NP question appears anywhere in the manuscript.
4. Capability wording stays at "machine-checked record" for every numeric row that `[KP21]` dominates.

---

## 1 Introduction

What this section says. Sets up the finite object: DNF terms of width at most 3 read as 3-CNF clauses, the capacity of a 3-CNF definable subset of the odd-weight points of `{0,1}^n`, and the parity literal lower bound as the depth-2 counting question behind it. States the method in one paragraph: all cited results are Lean 4 theorems with no `sorry`, and the axiom audit is in Appendix A. Closes with the honesty boundary from §0 and a pointer to the three headline numbers: 16 at n=6, the upper bound 47 at n=8, and `2^(n-1)` literals for parity.

Theorems cited (pointers only, proofs live in §3 and §4): `parity_dnf_terms_lower_bound`, `maxCapacity3_6_eq`, `cap8_le_47`.

Literature: `[Xu21]` for the classical parity statement, `[KP21]` for the coding-theory frame that dominates the capacity ladder.

---

## 2 Formal framework

What this section says. Fixes syntax and semantics: DNF/CNF evaluation, Hamming weight and parity, the odd and even halves `OddSetN` / `EvenSetN`, subcubes and the cover predicate, and the 3-CNF definability predicate `Definable3N`. Proves the two counting identities that every later section reuses: the global double count `n * |A| = sum of A-neighbour counts over even points`, and the half-face split by one coordinate. States the general pigeonhole bound and its divisibility form, and says plainly that this bound is the formal counterpart of the `[KP21]` radius-1 ball-packing inequality, not a contribution of this paper.

Theorems cited: `definable_of_term` (definability from a concrete term), `nb_le_of_definable` (pointwise neighbour bound), `n_mul_card_eq_sum` (global double count), `nbN_le_three` (pointwise bound in the general-`n` encoding), `evenSetN_card`, `sum_nbN`, `card_le_of_definableN`, `card_le_div_of_definableN`, `sum_half_general`, `sum_half0`, `sum_half1`.

Definition, not theorem, to be introduced here and never cited as a result: `Definable3_7` (it is a `def`).

Literature: `[KP21]` equation (1) as the general form of the pigeonhole bound; `[Ju12]` at book level only (no chapter or page number is asserted anywhere).

---

## 3 Depth-2 counting: parity

### 3.1 Exact structure of a parity term

What this subsection says. Every term that accepts an odd-weight point must mention every coordinate, hence each term pins a single point, so the term count equals the number of accepted points. Gives the concrete two-variable witness and the tight bound used later.

Theorems cited: `term_mentions_all`, `term_pins_all`, `oddSet_card`, `even_card_eq_odd_card`, `xor_terms_bound`, `xor_bound_tight`.

### 3.2 Literal lower bound

What this subsection says. Derives `2^(n-1)` as a literal-count lower bound for any DNF computing parity, and lifts it to the circuit side. States in the same paragraph that the classical tight statement is `n * 2^(n-1)` literals (`[Xu21]` Proposition 2.4), that the same proof in the artifact already yields the stronger count, and that only the weaker count is machine-checked here.

Theorems cited: `parity_dnf_terms_lower_bound`, `parity_terms_exponential`.

### 3.3 Circuit to DNF bridge

What this subsection says. Defines the total translation from a fanin-bounded circuit to a DNF and proves it correct on a concrete instance, then derives the structural fact that a parity circuit forces a wide term. `no_small_depth2_circuit` is mentioned once as the contrapositive of the same statement and is explicitly not presented as an independent result.

Theorems cited: `toDNF_correct`, `circuit_parity_implies_wide`, `no_small_depth2_circuit` (remark only).

### 3.4 One restriction step, and where it stops

What this subsection says. Formalizes the expectation computation for a single random restriction: the survival probability of a term, the expected drop in wide-term count, and the existence of a restriction that kills all wide terms when the expectation is below one. Also records the negative calibration at the instance where the expectation equals one, so the reader sees the method stop rather than misread it as a switching lemma.

Theorems cited: `term_survive_prob`, `wide_expected_decrease`, `kill_wide_exists`, `kill_all_wide_of_small`, `kill_persists`, `perTerm_gt_one`, `wide_gt_one`, `numeric_eight_not_lt`, `instance_ok_nonvacuous`, `badCount_three_one_le`.

Literature: `[Xu21]` Theorem 2.3 for what a real switching lemma states, and §3 of `paper/novelty_check.md` for the three missing ingredients (encoding argument, composition, size-to-threshold selection). The outline must not describe this subsection as a switching lemma.

---

## 4 Finite exact values for the width-3 capacity

### 4.1 n=4, 5, 6: exact values, machine-checked at both ends

What this subsection says. Gives the exact capacities 6, 8 and 16 with both inequalities proved. For n=5 it walks the mean and second-moment computation plus the two Cauchy–Schwarz steps and the final modulo 3 contradiction; for n=6 the one-line pigeonhole with equality. Each lower bound is an explicit clause set whose model set is verified pointwise.

Theorems cited: `maxCapacity3_4_eq`, `maxCapacity3_5_ge`, `maxCapacity3_5_le`, `maxCapacity3_5_eq`, `maxCapacity3_6_ge`, `maxCapacity3_6_le`, `maxCapacity3_6_eq`, `capacity_le_eight`, `n5_upper_le`, `sum_nb`, `sq_nb`, `sq_ident`, `pair_count`, `pair_weight`, `witness_models5`, `witness_odd5`, `witness_models6`, `witness_odd6`, `degenerate_n5_sharp`, `degenerate_n6`, `count_bound_degenerates`.

### 4.2 n=7: machine-checked lower bound, enumerated upper bound

What this subsection says. The lower bound 24 is a Lean theorem with an explicit 12-clause witness. The Lean interval is `[24, 26]`; the upper bound 24 comes from a complete Python enumeration, reproduced with hashes in Table 2, and is labelled as enumeration, not as a Lean theorem. The subsection states the evidence type of each endpoint in the sentence that reports the number.

Theorems cited: `maxCapacity3_7_ge`, `maxCapacity3_7_le_26`, `maxCapacity3_7_bounds_26`, `witness_models7`, `witness_odd7`.

### 4.3 n=8: the one competitive cell

What this subsection says. Both endpoints are machine-checked: 36 from an explicit 16-clause witness, 47 from the structural argument that 48 is unreachable. Explains why the linear face split alone stops at 48 and why the last unit needs the rigidity of the equality case. States that 47 is an upper bound and that the truth inside `[36, 47]` is unknown.

Theorems cited: `maxCapacity3_8_ge`, `cap8_le_47`, `cap8_le_48`, `witness8_models`, `A8_card`, `nb_eq_three`, `face_forced`, `Sset_card`, `exists_Sset_eq`, `faceEven_card_three`, `face_system_sharp`, `face_split_no_strict`.

### 4.4 n=9 to 12: lower bounds only

What this subsection says. Reports the explicit witnesses 64, 96, 136 and 198 as machine-checked lower bounds, and reports the upper bounds only as machine-checked records of a method, with an explicit forward reference to §7 saying they are not results of this paper. Notes that the half-face argument gains exactly one at n = 9, 10 and 11, gains nothing at n = 12, and that no general-`n` version of it is formalized.

Theorems cited: `maxCapacity3_9_ge`, `maxCapacity3_10_ge`, `maxCapacity3_11_ge`, `maxCapacity3_12_ge`, `face_beats_pigeonhole`.

### 4.5 What the numbers do and do not imply

What this subsection says. Explains that plugging the capacity into the counting lower bound degenerates: at n=4 and n=5 the resulting term bound is 2, so the capacity theorem carries no asymptotic information on its own. This is the reason the paper claims formalization rather than a lower-bound method.

Theorems cited: `count_bound_degenerates`, `degenerate_n5_sharp`, `degenerate_n6`.

---

## 5 Relation to the literature

What this section says. States the reduction `cap3(n) <= P_3^2(n-1, 1)` and records that its inclusion half is now machine-checked in `PvsNP/PackingBridge.lean`: `packing3_image_projN` proves that every width-3-CNF-definable odd set projects to a 3-fold radius-1 packing (three concrete instances at n=5,6,7 are checked by `decide`), and `card_le_of_packing_bound` wraps that into an interface which consumes the literature bound as a single explicit hypothesis. The wording stays at "the containment is machine-checked": the numerical bound `P_3^2(n-1,1)` itself is not formalized, so this is not a new theorem and not a new bound. It is one of the few formalized statements in this paper with no direct counterpart in the literature, and that is exactly its modest value: it makes the containment relation checkable rather than asserted. Reproduces Table 3 and reads it honestly: n=4 and n=6 tie at exact values; n=7, 9, 10, 11 and 13 are dominated by the published formula; the one cell outside the range the published formula already covers is n=8 (47 against 48), recorded as a machine-checked value, not as an improvement. Closes with the naming: the object is the 3-limited packing number of the hypercube in the graph theory literature and a multifold radius-1 packing in coding theory.

Theorems cited: `packing3_image_projN` and `card_le_of_packing_bound` (the machine-checked inclusion and its interface), `card_le_of_definableN` (the formal side of the general bound), `cap8_le_47` (the one cell outside the range already covered by the published formula), `perTerm_gt_one` (negative calibration showing the restriction route does not reach a bound at the tested instance).

Literature: `[KP21]` Theorem 4 and Table I, `[Xu21]` Proposition 2.4, `[Ga10]` and `[Sa16]` for the limited-packing name, `[Ju12]` at book level.

Wording constraints for this section: every dominated row is called a "machine-checked record", never a bound of this paper; the n=7 value is called "lower bound machine-checked, upper bound enumerated"; `packing3_image_projN` is described as machine-checking the inclusion, never as a new theorem; no comparison of strength with the literature is made, because the objects differ (sets here, multisets there) and the numbers are method-specific; no priority claim of any kind is made, and the phrase about unsearched literature is "we did not find", not a priority statement.

---

## 6 Limitations and scope

What this section says. Four limitations, each with its evidence: (i) finite `n` only, with the half-face argument formalized per `n` and no general theorem; (ii) the n=7 upper bound is an enumeration and the n=8 value is an interval, so no exact value above n=6 is claimed as a Lean theorem; (iii) the restriction chain stops at one union-bound step, and the two "kill" semantics in the repository (`strictAliveB` versus `survivesB`) are not bridged, so no composition with the canonical-tree machinery exists; (iv) there is no coding argument, no depth bound, no AC0 lower bound, and no separation statement.

Theorems cited: `face_split_no_strict` and `face_system_sharp` (the linear method provably stops at 48 for n=8), `restricted_vars_le` and `fss_step` and `iterated_kill` (named here only to explain why the chain stops, cross-referenced to §7 where they are barred from the results), `no_small_depth2_circuit` (remark only).

Literature: `[Xu21]` Theorem 2.3, `[KP21]` Theorem 4.

---

## Appendix A Reproducibility

A.1 Axiom audit. Table 5 lists the 19 theorems checked with `#print axioms` in GitHub Actions, all returning exactly `propext, Classical.choice, Quot.sound`. This is the machine-checked basis for the "no `sorry`" claim and must be cited whenever that claim appears.

A.2 Enumeration certificate. `tools/n7_certificate.py` regenerates Table 2 and the six sha256 values in `paper/n7_certificate.json`. The header of Table 2 states script, Python and numpy versions, pair count 175,744,896, exact count 644,160, hits 0.

A.3 Theorem index. Table 6 maps every theorem name used in the manuscript to its file and audit status, so a referee can grep each one.

A.4 Known documentation defect. `paper/CAPACITY_SECTION.md` cites `nb_le_of_definableN`, which does not exist; the real name is `nb_le_of_definable`. The manuscript uses the real name. This is recorded in `paper/citation_audit.md` Table 3 and is the only such defect.

---

# Part II: outline apparatus (not part of the manuscript)

## 7 Do-not-write list (11 items, from the 36-row status ledger)

None of the items below may be stated as a result, a theorem of this paper, or a contribution. Where an item is a true theorem, the only permitted use is as an internal lemma with the stated caveat, or as a negative record in §6.

### 7.1 Vacuous (2): the hypothesis has no non-degenerate instance and the depth hypothesis is unused in the proof

| # | Name | Status | Required handling |
|---|---|---|---|
| V1 | `depth2_parity_needs_wide_term` | vacuous | Must not be stated as a depth-2 result. For n >= 2 no instance exists; `hWF`, `hdepth`, `hfan` are discarded in the proof. |
| V2 | `depth2_parity_exponential` | vacuous | Same. Only an n=1 trivial instance exists. |

### 7.2 Tautology (1): true for every object, zero information

| # | Name | Status | Required handling |
|---|---|---|---|
| T1 | `restricted_vars_le` | tautology | `freeVars rho <= k` holds for every `rho`. Must not appear as a lemma that carries content. |

### 7.3 Overclaims (8): true statements whose stated or implied scope exceeds what is proved

| # | Name | Status | Required handling |
|---|---|---|---|
| O1 | `cap(7) = 24` presented as a Lean theorem (`tools/n7_audit.py`) | overclaim | Only "lower bound machine-checked, upper bound enumerated". Lean gives `[24, 26]` via `maxCapacity3_7_bounds_26`. |
| O2 | `cap9_le_84` | overclaim | Machine-checked record only. `[KP21]` gives 80. Never a bound of this paper. |
| O3 | `cap10_le_152` | overclaim | Record only. `[KP21]` gives 149. |
| O4 | `cap11_le_278` | overclaim | Record only. `[KP21]` gives 273. |
| O5 | `cap12_le_512`, `cap13_le_944` | overclaim | Records only. `[KP21]` gives 512 (tie) and 896 (stronger at n=13). |
| O6 | `fss_step` | overclaim | Part (a) is usable as a lemma; part (b) is the tautology T1, and the file header claim that width is pushed below the threshold is not proved. Do not restate the header claim. |
| O7 | `iterated_kill` | overclaim | The threshold never changes, so nothing is iterated. Do not present as an FSS iteration. |
| O8 | `badWeight_le_perTermSum`, `badWeight_le_wideCount`, `badWeight_le_widthMul` | overclaim | Three notations for one existing inequality, all instance values above 1. Do not count as progress; at most one line in §6 as a negative record. |

### 7.4 Restricted-use items (claimable, but not as independent results)

`no_small_depth2_circuit` is a true theorem and is the contrapositive of `circuit_parity_implies_wide`. It may appear once as a remark. It must not be counted as a separate step or a separate result.

---

## 8 Tables and figures

| ID | Content | Source of the numbers | Rendering source |
|---|---|---|---|
| Table 1 | cap3(n) for n = 4 to 11: both endpoints, evidence type, audit status | `paper/WIDTH_ASSESSMENT.md` §0 master table and §1; every cell names its theorem; the n=7 upper endpoint comes from `paper/n7_certificate.json` | to be typeset from those two files, not retyped by hand |
| Table 2 | n=7 enumeration certificate: 16 size vectors with pairs, filter, exact, hits, plus sha256 block | `paper/n7_certificate.json` (generated by `tools/n7_certificate.py`) | `paper/n7_certificate.md` §3 and §6 |
| Table 3 | Literature comparison: cap3(n) against `P_3^2(n-1,1)` from `[KP21]` Theorem 4, with a numeric side-by-side column and no verdict on which is better, because the objects differ (sets here, multisets there) | `paper/novelty_check.md` §6 (values obtained by substituting into the published formula) | same section, 10 rows |
| Table 4 | The 36-row status ledger, reproduced in the appendix as the audit trail | `paper/WIDTH_ASSESSMENT.md` §0.1 | same section |
| Table 5 | Axiom audit, 19 theorems, allowed set `propext, Classical.choice, Quot.sound` | `paper/citation_audit.md` Table 2, GitHub Actions runs 47535204821 and 47535721968 | same table |
| Table 6 | Theorem index: name, file, status | `paper/citation_audit.md` Table 1 plus §7 of this file | this file, Appendix A.3 |

No figures. Every result in the paper is a finite table or a finite witness; a plot would add no information and would invite an asymptotic reading that the artifact does not support.

---

## 9 Three likely referee questions

Q1. "Aren't all of these bounds classical or weaker than published results?"
A1. Yes, and the contribution sentence says so; the only cell not covered by the published formula is the n=8 upper bound 47, and the rest are reported as machine-checked records.

Q2. "You write cap3(7) = 24, but the upper bound is a Python enumeration. Why should I believe it?"
A2. We do not claim it as a Lean theorem: the lower bound is `maxCapacity3_7_ge`, Lean itself gives only `[24, 26]` via `maxCapacity3_7_bounds_26`, and the upper bound is a complete enumeration with a reproducible script and six sha256 values, reported as enumeration in the same sentence.

Q3. "Does the restriction chain give an AC0 lower bound?"
A3. No: it is one union-bound step with an explicit existence statement (`kill_all_wide_of_small`), it has no encoding argument and no composition, and `perTerm_gt_one` records that the bound exceeds 1 at the tested instance.

---

## 10 Verification log

10.1 Name resolution. Every backticked theorem name in §1 to §7 and in Table 6 was resolved by grep against `PvsNP/*.lean` at HEAD `e3d733a`. Zero misses. Supporting lemmas that are not rows of the 36-row ledger are marked "supporting" in Table 6 and are cited only as dependencies.

10.2 Status coverage. The outline cites all 25 `可背书` rows of `paper/WIDTH_ASSESSMENT.md` §0.1 and no row from the other three status classes except inside §7.

10.3 Banned phrasing scan. A keyword scan over this file for the three barred claim phrasings returned no hits. The only occurrence of the word "novelty" is in the filename `paper/novelty_check.md`.

10.4 Reference entries to add before drafting. `paper/references.md` has no entry for `[KP21]`, `[Xu21]`, `[Ga10]` or `[Sa16]`. Bibliographic data to use, copied from `paper/novelty_check.md`: Krotov and Potapov, IEEE Transactions on Information Theory 67(6):3585-3598, DOI 10.1109/TIT.2020.3046260; Xu, arXiv:2109.13917; Gallant, Gunther and Hartnell, Discrete Applied Mathematics 158(12):1357-1364, DOI 10.1016/j.dam.2009.04.014; Samadi, Discrete Optimization, DOI 10.1016/j.disopt.2016.08.002. Do not add a Håstad or Thapen entry unless the primary text is checked; `paper/novelty_check.md` §8 explains why.

10.5 Entry-level caution. `paper/novelty_check.md` §8 item 4 records that a literature search for a prior Lean or Coq formalization of the parity DNF bound returned nothing. The manuscript may write "we did not find", never a priority claim.

---

## Appendix A.3 Theorem index (Table 6)

Status column: `claim` means a `可背书` row of the 36-row ledger; `support` means a dependency lemma verified by grep but not independently status-classified; `barred` means listed in §7.

| Name | File | Status |
|---|---|---|
| `definable_of_term` | `PvsNP/Width3Capacity7.lean:189` | support |
| `nb_le_of_definable` | `PvsNP/Width3Capacity7.lean:83` | support |
| `n_mul_card_eq_sum` | `PvsNP/PigeonholeN.lean:260` | support |
| `nbN_le_three` | `PvsNP/PigeonholeN.lean:165` | support |
| `evenSetN_card` | `PvsNP/PigeonholeN.lean:148` | support |
| `sum_nbN` | `PvsNP/PigeonholeN.lean:193` | support |
| `card_le_of_definableN` | `PvsNP/PigeonholeN.lean:269` | claim (row 15) |
| `card_le_div_of_definableN` | `PvsNP/PigeonholeN.lean:291` | claim (row 15) |
| `sum_half_general` | `PvsNP/PigeonholeHalf.lean:147` | support |
| `sum_half0` | `PvsNP/Width3Capacity10Face.lean:179` | support |
| `sum_half1` | `PvsNP/Width3Capacity10Face.lean:204` | support |
| `term_mentions_all` | `PvsNP/Depth2ParityEndToEnd.lean` | claim (row 21) |
| `term_pins_all` | `PvsNP/Depth2ParityEndToEnd.lean` | claim (row 21) |
| `oddSet_card` | `PvsNP/Depth2ParityEndToEnd.lean` | claim (row 21) |
| `even_card_eq_odd_card` | `PvsNP/Depth2ParityEndToEnd.lean` | claim (row 21) |
| `xor_terms_bound` | `PvsNP/Depth2ParityEndToEnd.lean` | claim (row 22) |
| `xor_bound_tight` | `PvsNP/Depth2ParityEndToEnd.lean` | claim (row 22) |
| `parity_dnf_terms_lower_bound` | `PvsNP/Depth2ParityEndToEnd.lean` | claim (row 16) |
| `parity_terms_exponential` | `PvsNP/Depth2ParityEndToEnd.lean` | claim (row 17) |
| `no_small_depth2_circuit` | `PvsNP/Depth2ParityEndToEnd.lean` | claim (row 20), remark only |
| `toDNF_correct` | `PvsNP/CircuitDnfBridge.lean:199` | claim (row 32) |
| `circuit_parity_implies_wide` | `PvsNP/CircuitDnfBridge.lean:270` | claim (row 33) |
| `term_survive_prob` | `PvsNP/RestrictionExpectation.lean:84` | claim (row 34) |
| `wide_expected_decrease` | `PvsNP/RestrictionExpectation.lean:155` | claim (row 35) |
| `kill_wide_exists` | `PvsNP/KillWideTerms.lean:69` | claim (row 23) |
| `numeric_eight_not_lt` | `PvsNP/KillWideTerms.lean` | claim (row 24) |
| `kill_all_wide_of_small` | `PvsNP/FssAssembly.lean:69` | claim (row 25) |
| `kill_persists` | `PvsNP/FssAssembly.lean` | claim (row 28) |
| `perTerm_gt_one` | `PvsNP/SwitchingPerTerm.lean` | claim (row 31) |
| `wide_gt_one` | `PvsNP/SwitchingPerTerm.lean` | claim (row 31) |
| `instance_ok` | `PvsNP/SwitchingInstance.lean:150` | claim (row 36, degenerate instance) |
| `instance_ok_nonvacuous` | `PvsNP/SwitchingInstance.lean:164` | claim (row 36) |
| `badCount_three_one_le` | `PvsNP/SwitchingInstance.lean:141` | claim (row 36) |
| `maxCapacity3_4_eq` | `PvsNP/Width3Capacity.lean:258` | claim (row 1) |
| `maxCapacity3_5_ge` | `PvsNP/Width3Capacity5.lean:195` | claim (row 2) |
| `maxCapacity3_5_le` | `PvsNP/Width3Capacity5Eq.lean:147` | claim (row 2) |
| `maxCapacity3_5_eq` | `PvsNP/Width3Capacity5Eq.lean:157` | claim (row 2) |
| `maxCapacity3_6_ge` | `PvsNP/Width3Capacity6Witness.lean:35` | claim (row 3) |
| `maxCapacity3_6_le` | `PvsNP/Width3Capacity6.lean:206` | claim (row 3) |
| `maxCapacity3_6_eq` | `PvsNP/Width3Capacity6Witness.lean:46` | claim (row 3) |
| `maxCapacity3_7_ge` | `PvsNP/Width3Capacity7Witness.lean:48` | claim (row 4) |
| `maxCapacity3_7_le_26` | `PvsNP/Width3Capacity7Face.lean:220` | claim (row 5) |
| `maxCapacity3_7_bounds_26` | `PvsNP/Width3Capacity7Face.lean:229` | claim (row 5) |
| `maxCapacity3_8_ge` | `PvsNP/Width3Capacity8Witness.lean:106` | claim (row 7) |
| `cap8_le_47` | `PvsNP/Width3Capacity8Face47.lean:157` | claim (row 8) |
| `cap8_le_48` | `PvsNP/Width3Capacity8Face.lean:195` | claim (row 9) |
| `maxCapacity3_9_ge` | `PvsNP/Width3Capacity9Witness.lean:117` | claim (row 14) |
| `maxCapacity3_10_ge` | `PvsNP/Width3Capacity10Witness.lean:123` | claim (row 14) |
| `maxCapacity3_11_ge` | `PvsNP/Width3Capacity11Witness.lean:130` | claim (row 14) |
| `maxCapacity3_12_ge` | `PvsNP/Width3Capacity12Witness.lean:142` | claim (row 14) |
| `capacity_le_eight` | `PvsNP/Width3Capacity5Eq.lean:29` | support |
| `n5_upper_le` | `PvsNP/Width3Capacity5Upper.lean:178` | support |
| `sum_nb` | `PvsNP/Width3Capacity5Moments.lean:79` | support |
| `sq_nb` | `PvsNP/Width3Capacity5Moments.lean:156` | support |
| `sq_ident` | `PvsNP/Width3Capacity5Upper.lean:88` | support |
| `pair_count` | `PvsNP/Width3Capacity5Moments.lean:100` | support |
| `pair_weight` | `PvsNP/Width3Capacity5Moments.lean:143` | support |
| `nb_eq_three` | `PvsNP/Width3Capacity8Face47.lean:72` | support |
| `face_forced` | `PvsNP/Width3Capacity8Face47.lean:99` | support |
| `Sset_card` | `PvsNP/Width3Capacity8Face47Card.lean:182` | support |
| `exists_Sset_eq` | `PvsNP/Width3Capacity8Face47Card.lean:208` | support |
| `faceEven_card_three` | `PvsNP/Width3Capacity8Face47Card.lean:132` | support |
| `face_system_sharp` | `PvsNP/Width3Capacity10Face.lean:295` | support |
| `face_split_no_strict` | `PvsNP/Width3Capacity8Face.lean:255` | support |
| `face_beats_pigeonhole` | `PvsNP/Width3Capacity10Face.lean:288` | support |
| `witness_models5` | `PvsNP/Width3Capacity5.lean:190` | support |
| `witness_odd5` | `PvsNP/Width3Capacity5.lean:192` | support |
| `witness_models6` | `PvsNP/Width3Capacity6Witness.lean:24` | support |
| `witness_odd6` | `PvsNP/Width3Capacity6Witness.lean:29` | support |
| `witness_models7` | `PvsNP/Width3Capacity7Witness.lean:36` | support |
| `witness_odd7` | `PvsNP/Width3Capacity7Witness.lean:42` | support |
| `witness8_models` | `PvsNP/Width3Capacity8Witness.lean:73` | support |
| `A8_card` | `PvsNP/Width3Capacity8Witness.lean:80` | support |
| `degenerate_n5_sharp` | `PvsNP/Width3Capacity5Eq.lean:167` | support |
| `degenerate_n6` | `PvsNP/Width3Capacity6.lean:216` | support |
| `count_bound_degenerates` | `PvsNP/Width3Capacity.lean:284` | support |
| `depth2_parity_needs_wide_term` | `PvsNP/Depth2ParityEndToEnd.lean` | barred (V1) |
| `depth2_parity_exponential` | `PvsNP/Depth2ParityEndToEnd.lean` | barred (V2) |
| `restricted_vars_le` | `PvsNP/FssAssembly.lean` | barred (T1) |
| `cap9_le_84` | `PvsNP/Width3Capacity9Face.lean:196` | barred (O2) |
| `cap10_le_152` | `PvsNP/Width3Capacity10Face.lean:230` | barred (O3) |
| `cap11_le_278` | `PvsNP/Width3Capacity11Face.lean:230` | barred (O4) |
| `cap12_le_512` | `PvsNP/Width3Capacity12Face.lean:227` | barred (O5) |
| `cap13_le_944` | `PvsNP/Width3Capacity13Face.lean:226` | barred (O5) |
| `fss_step` | `PvsNP/FssAssembly.lean:101` | barred (O6) |
| `iterated_kill` | `PvsNP/FssAssembly.lean:227` | barred (O7) |
| `badWeight_le_perTermSum` | `PvsNP/SwitchingPerTerm.lean:49` | barred (O8) |
| `badWeight_le_wideCount` | `PvsNP/SwitchingPerTerm.lean` | barred (O8) |
| `badWeight_le_widthMul` | `PvsNP/SwitchingPerTerm.lean` | barred (O8) |
