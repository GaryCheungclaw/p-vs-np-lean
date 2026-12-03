# RELATED_WORK.md — verified literature for §6

Method: OpenAlex search API (`api.openalex.org/works?search=`), then per-record metadata
verification against Crossref (`api.crossref.org/works/<DOI>`) or DataCite
(`api.datacite.org/dois/<DOI>`), plus a `doi.org` HEAD check that the DOI resolves.
Date of search: 2026-12-04. Rule applied: no entry below is written from memory; every
title, year, venue, author list and DOI was read back from a registration agency record.

Vocabulary used in the "relation" column:
- **同类** = formalizes complexity theory (classes, machines with resource bounds, reductions).
- **相邻** = formalizes a neighbouring notion (computability, cost analysis, lower bounds for a
  specific model) or discusses the same barrier meta-mathematics without kernel-checking it.
- **背景** = canonical mathematical source that the artifact formalizes; not a formalization.

---

## A. Canonical sources the artifact builds on (背景)

**1. Baker, T., Gill, J., Solovay, R. (1975).** *Relativizations of the P =? NP question.*
SIAM Journal on Computing 4(4):431–442. DOI `10.1137/0204037`.
Constructs oracles A and B with P^A = NP^A and P^B ≠ NP^B, i.e. the diagonalization that
relativizes. — 背景. Our `bgs_separation` / `barrier_separation_uncond` are a formalization of
the second half; the `bgs` name prefix in the artifact comes from here.

**2. Savitch, W. J. (1970).** *Relationships between nondeterministic and deterministic tape
complexities.* Journal of Computer and System Sciences 4(2):177–192.
DOI `10.1016/S0022-0000(70)80006-X`.
NSPACE(S) ⊆ DSPACE(S²) via graph reachability on configurations. — 背景. The artifact's
`SavitchCore` is the configuration-graph reachability argument in this style, used for the
space simulation.

**3. Razborov, A. A., Rudich, S. (1997).** *Natural Proofs.* Journal of Computer and System
Sciences 55(1):24–35. DOI `10.1006/jcss.1997.1494`.
Defines natural proofs and shows they cannot separate P from NP if strong one-way functions
exist. — 背景. Named in the artifact's natural-proofs material; **not** formalized.

**4. Aaronson, S., Wigderson, A. (2009).** *Algebrization: A new barrier in complexity theory.*
ACM Transactions on Computation Theory 1(1):1–54. DOI `10.1145/1490270.1490272`.
Extends relativization to algebraic oracle access and exhibits the limits of the resulting
technique. — 背景. Discussed as the third barrier; **not** formalized.

## B. Complexity theory inside a proof assistant (同类)

**5. Gäher, L., Kunze, F. (2021).** *Mechanising Complexity Theory: The Cook-Levin Theorem in
Coq.* ITP 2021, LIPIcs vol. 193, art. 20. DOI `10.4230/lipics.itp.2021.20`.
Formalizes time complexity, the class NP and polynomial-time reductions over the call-by-value
λ-calculus L, proves NP-completeness of SAT, and connects L to Turing machines through a
polynomial-time equivalence. — 同类, and the closest peer-reviewed neighbour. It mechanises a
*theorem* about classes; we mechanise *oracle witnesses* and the gap accounting between weak and
textbook space. Their choice of λ-calculus as the cost model is the opposite trade from our
single-tape machine: they get easier program verification and pay with a harder SAT encoding.

**6. Senellart, P., Gnatenko, A. (2026).** *Descriptive Complexity in Lean: Completeness by
First-Order Reductions.* arXiv:2609.18261. DOI `10.48550/arxiv.2609.18261`. Preprint.
A Lean library where classes are defined by their logical characterizations on finite structures,
with 73 completeness results over 14 classes, hardness by first-order reductions, and bridges to
(non)deterministic Turing machines. — 同类. Adjacent in target (class-level complexity in Lean) and
opposite in method: no machine simulation is used to relate classes. Relevant to us because it
shows the class-relation layer can be built without the simulation layer we spent the effort on,
and because NL = coNL appears there as a proved class identity while our SliceGap obligation
stays open.

**7. Wesonga, S. (2026).** *Formalizing PARITY Circuit Lower Bounds in Lean.* arXiv:2609.24188.
DOI `10.48550/arxiv.2609.24188`. Preprint.
Formalizes Håstad's switching lemma and the exp(Ω_d(n^{1/(d−1)})) PARITY lower bound for
depth-d formulas and DAG circuits in Lean 4, plus a bounded-fan-in formula family witnessing
NC¹ ⊄ AC⁰. — 同类. This is the nearest thing we found to a machine-checked *lower bound*; ours is
an oracle separation rather than a circuit bound, and their development is the natural place a
reader should look for the nonuniform side.

**8. Feinstein, C. A. (2003).** *Machine-Checked Formalization of Earlier Arguments on P versus
NP Using Isabelle/HOL.* arXiv:cs/0310060. DOI `10.48550/arxiv.cs/0310060`. Preprint.
Formalizes an earlier SUBSET-SUM-based argument in Isabelle/HOL, and in doing so separates its
combinatorial core from the universality principle needed to extend it to all deterministic
algorithms. — 同类 (same question), but the finding is negative and methodological. Instructive
for us: the formalization's product was the *location of the missing step*, which is exactly the
role we claim for Section 5 of the draft.

**9. Antsipau, I. (2026).** *Formal Verification of Relativization, Natural Proofs, and
Algebrization Barriers in Pure Lean 4.* Zenodo. DOI `10.5281/zenodo.24570926`. Self-deposited,
**not peer-reviewed**; no Mathlib; we could not inspect the artifact.
Claims a unified machine-checked treatment of the three barriers in Lean 4.35.0 with only standard
kernel axioms. — 同类 and the closest overlap with our barrier section, which is why it is named
here. We cite it as a claim, not as a result: there is no venue, no review, and no linked source
that we could check. Our contribution should be read as narrower and checkable (concrete oracle
witnesses, both directions, two independent kernels), not as prior to it.

## C. Neighbouring formalizations (相邻)

**10. Asperti, A., Ricciotti, W. (2015).** *A formalization of multi-tape Turing machines.*
Theoretical Computer Science 603:23–42. DOI `10.1016/j.tcs.2015.07.013`.
A Matita development of multi-tape Turing machines, including the machine variants and their
simulations. — 相邻. This is the layer we deliberately did not build: we fix one tape and one
alphabet shape and accept that textbook simulation lemmas are outside the artifact.

**11. Carneiro, M. (2019).** *Formalizing Computability Theory via Partial Recursive Functions.*
ITP 2019, LIPIcs vol. 141, art. 12. DOI `10.4230/lipics.itp.2019.12`.
Extends mathlib with primitive and partial recursive functions, a universal machine and the
undecidability of halting. — 相邻. Same proof assistant, one level down: no resource bounds, so
nothing in it can be reused for a class inclusion.

**12. Forster, Y., Kunze, F., Lauermann, N. (2022).** *Synthetic Kolmogorov Complexity in Coq.*
ITP 2022, LIPIcs vol. 237, art. 12. DOI `10.4230/lipics.itp.2022.12`.
Constructive, machine-checked Kolmogorov complexity, with undecidability of randomness and
uncomputability of the complexity function. — 相邻. A complexity measure formalized constructively,
but a measure of strings, not a class of languages.

**13. Le, D. T. M., Cook, S. A. (2012).** *Formalizing Randomized Matching Algorithms.*
Logical Methods in Computer Science 8(3:5). DOI `10.2168/lmcs-8(3:5)2012`.
Formalizes two RNC² bipartite matching algorithms inside the theory VPV for polytime reasoning. —
相邻. "Formalization" here means provability in a bounded arithmetic theory, not kernel checking;
a different sense of the word, and worth distinguishing explicitly when citing it.

**14. Pich, J. (2015).** *Logical strength of complexity theory and a formalization of the PCP
theorem in bounded arithmetic.* Logical Methods in Computer Science 11(2:8).
DOI `10.2168/lmcs-11(2:8)2015`.
Formalizes the PCP theorem in PV₁, plus the (n,d,λ)-graph properties it needs. — 相邻. Same
remark as above: bounded arithmetic, not a proof assistant; the interest is the proof-theoretic
strength, which is a question our artifact does not touch.

**15. Stoughton, A., Chen, C., Gaboardi, M., Qu, W. (2022).** *Formalizing Algorithmic Bounds in
the Query Model in EasyCrypt.* ITP 2022, LIPIcs vol. 237, art. 30. DOI `10.4230/lipics.itp.2022.30`.
Adversary-based lower and upper bound games in the query model, applied to search and
comparison-based sorting. — 相邻. Machine-checked lower bounds, but for a restricted model
(queries), not for a time or space class.

**16. Guéneau, A., Charguéraud, A., Pottier, F. (2018).** *A Fistful of Dollars: Formalizing
Asymptotic Complexity Claims via Deductive Program Verification.* ITP 2018, LNCS 10818, 533–560.
DOI `10.1007/978-3-319-89884-1_19`.
Verifies functional correctness and worst-case asymptotic cost of higher-order imperative programs
simultaneously, with a formal O notation and multivariate bounds. — 相邻. Cost analysis of
programs; it never quantifies over a machine model or defines a class.

---

## D. Considered and rejected

| Candidate | Why rejected |
|---|---|
| "Formalization of a general method to construct hard languages w.r.t. a complexity class in Isabelle/HOL" (2026) | OpenAlex record has no DOI; could not verify existence beyond the index entry. |
| "TCS formalizations: sunflowers, metric TSP integrality gap, IP = PSPACE, Toda, PCP" (Zenodo, 2026) | DOI resolves, but the deposit is attributed to a name we cannot match to an artifact or affiliation, and no source link is given; claims not checkable. |
| "A Formal Proof of the P != NP ... Staircase Geometry (λ_staircase)" (Zenodo, 2026) | Author field is a pseudonym ("hmzz"), no artifact, no venue. |
| "P vs NP — Conditional Resolution Certificate" (Zenodo, 2026) | Self-deposited claim of a resolution; no checkable development. |
| "Lean 4 Machine-Verified Proof of P = NP via the Pedigree Polytope Membership Problem" (arXiv:2606.03194) | Real paper with DOI, but it is a claimed resolution via a specific polytope, not formalized class theory or a barrier; out of scope for this section. |
| "A Lean certified proof of the Twin Prime Conjecture" (Zenodo, 2026) | Off-topic; appears in keyword noise. |
| "A Universal Turing Machine with 21 Instructions" (Zenodo, 2026) | Off-topic (small universal machines, no complexity classes). |
| "The Halting Problem for Four-State Two-Symbol Reversible Turing Machines" (Zenodo, 2026) | Off-topic. |
| "On the Computational Complexity of Problems: Formalizing Sensitivity to Uncertainty..." (arXiv:2610.05385) | Uses "formalizing" in the ordinary-language sense; not a proof-assistant development. |
| Several 2026 Zenodo "P = NP proof" deposits surfaced by the P-vs-NP query | No artifact, no review; excluded wholesale rather than case by case. |

Counts: 16 kept (4 背景, 5 同类, 7 相邻), 10 rejected.
