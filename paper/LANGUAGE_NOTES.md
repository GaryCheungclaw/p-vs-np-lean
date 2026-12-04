# LANGUAGE_NOTES — English / notation audit of p6, p7, p8, p9

Scope: `p9_two_rungs.md` (main submission candidate), `p8_barrier_skeleton.md`,
`p6_depth2_complete.md`, `p7_depth3.md`.
Base commit: **45a2f41**.
**This file is advisory only. No paper file and no `.lean` file was modified; no build was run.**
Line numbers refer to the `.md` files as of 45a2f41.

Verdict summary: p8 is the cleanest (4 items, mostly cosmetic). p9 has the most
terminology drift because it merges p6+p7 vocabulary into one document. p6 and p7
each contain one internal contradiction / notation slip worth fixing before submission.

---

## 1. Terminology consistency (term table)

Five real groups. "Real" = a reader can reasonably wonder whether two words mean two things.
Anything I judged defensible-but-thin is marked *(minor)* and put at the end.

### T1. "size" means two different things — **highest priority**

| Where | Text | Meaning in that sentence |
|---|---|---|
| p6 L19 | "Size counts literals: the size of a literal is 1" | size = literal count (`sizeC`) |
| p6 L30 | "The bound counts literal occurrences, not gates" | same |
| p9 L5 | "matches this bound exactly when **size is counted as terms**" | size = term count |
| p9 L5 | "when **size is counted as literals** the construction is larger" | size = literal count |

Problem: the Lean function is `sizeC` and it counts **literals** (p6 L19, p9 L27 `2 ^ (n - 1) ≤ sizeC C`).
p9 then uses the bare word "size" for a *different* measure (terms). Anyone reading the
paper next to the code will read "size" as `sizeC` = literals and get the sentence backwards.
Suggestion: reserve **size** for `sizeC` (literal count) everywhere, and in p9 L5 write
"when the measure is the **term count**" / "when the measure is the **literal count**".
Also p7 L5 "a CNF-shaped dual of the same size" — same size as what? (term count; says so
only implicitly). Make it "of the same term count".

### T2. gate shape / gate type / gate pattern — three words, no stated distinction

| Word | Occurrences |
|---|---|
| gate shape | p9 L5, L13, L17, L70, L151; p6 L13 (×2); p7 L37 (heading "All gate shapes reduce to three") |
| gate type | p9 L72 ("gate types strictly alternating"), L60 ("a child of the same type"); p6 L9 ("case analysis over gate types") |
| gate pattern | p9 L60 ("gate patterns multiply"), L13?; p7 L13 ("the gate patterns multiply") |

In p6/p9 "gate shape" = which constructor sits where (root OR vs AND, arbitrary fan-in);
in p9 L72 "gate type" = OR vs AND; "gate pattern" is used loosely for both.
Fix: pick **gate shape** as the umbrella term (it is in both titles), define it once at
first use as "the choice and arrangement of gate constructors", and use **gate type**
only when you mean the label OR/AND. Replace "gate patterns multiply" (p9 L60, p7 L13)
with "the number of gate shapes grows".

### T3. `DNF shaped` vs `DNF-shaped`

| Form | Where |
|---|---|
| `DNF shaped`, `CNF shaped` (no hyphen) | p9 L46, L60; p6 L13, L36 |
| `DNF-shaped`, `CNF-shaped` (hyphen) | p7 L5 (×3), L11, L41, L83 |

Same adjectival use, two spellings, split by file: p9 and p6 are consistently *un*hyphenated,
p7 consistently hyphenated. Standardise on **DNF-shaped** (hyphenated attributive adjective)
and change the four occurrences in p9 L46/L60 and p6 L13/L36.

### T4. ceiling/floor notation: `⌈n/2⌉` vs `ceil(n/2)`

| Form | Where |
|---|---|
| `⌈n/2⌉`, `⌊n/2⌋` (unicode) | p7 L5, L19, L25, L63, L71, L73, L83, L93, L104 (9 + 12 occurrences) |
| `ceil(n/2)`, `floor(n/2)` (ASCII text) | p9 L58, L64, L80, L82 (×2) — 11 occurrences total |

p9 never uses ⌈⌉/⌊⌋ and p7 never uses ceil()/floor(). Pick the unicode form
(matches the PDF's unicode font and reads better in running prose) and convert p9.

### T5. hypothesis wording for "n ≥ 1"

| Form | Where |
|---|---|
| "n at least one" | p7 (14×), p9 (5×) |
| "n at least two" | p9 (7×) |
| "n > 0" | p6 L5, L11 |
| "positive n" | p6 L30, p9 L30 |
| "0 < n" | p6 L98, p9 L30 |
| "1 ≤ n", "2 ≤ n" | p7 L89, L93, L104, L118 (as Lean hypotheses) |
| "every n above zero" | p9 L5 |

Seven phrasings for two hypotheses. Keep the Lean symbol form (`1 ≤ n`, `2 ≤ n`) where
you are quoting a hypothesis verbatim, and one prose form ("for every n ≥ 1") everywhere
else. At minimum, p6 uses three different prose phrasings for the *same* hypothesis
(L5 "n > 0", L11 "n > 0", L30 "positive n") — unify to one.

### Minor (defensible, listed for completeness)
- **T6.** "term" means conjunction-of-literals at depth 2 (p9 L34, p6 L46) and
  conjunction-of-clauses at depth 3 (p9 L54 "A term is a list of clauses"). This is
  standard practice but p9 introduces both inside 40 lines without a warning. One
  half-sentence in p9 §4 ("term now denotes a conjunction of clauses, one level up")
  removes the stumble.
- **T7.** British/American mix: `behaviour` (p9 L60, p7 L43) + `normalization`/`normalize`
  (-ize, US) + `modelling`-style forms absent. Pick -ize + behaviour (Oxford) or go full US.
- **T8.** "machine checked" unhyphenated once (p6 L78) vs `machine-checked` 12× elsewhere.
  L78 is predicative ("is machine checked") so it is grammatical; still, hyphenate for uniformity.
- **T9.** "literals counted individually" (p6 L11, p9 L11) vs "counts literal occurrences"
  (p6 L30) vs "literal count" — three ways to say the same measure. Harmless; unify if bored.

---

## 2. Sentence-level suggestions (15)

Only where the sentence is (a) ambiguous, (b) reads like translated notes, or (c) grammatically off.
Each: original → suggested. **Suggestions only; nothing edited.**

**S1 — p9 L13.** "The repository is a ladder in the literal sense."
→ "The repository really is built as a ladder: each earlier note is one rung." (`literal sense`
is self-defeating — the ladder is a metaphor, so calling it literal reads as an error.)

**S2 — p9 L13.** "This note closes the two rungs at their seams: gate-shape closure at depth two,
the exact term count at depth three, and the boundary cases at n = 0 and n = 1 that decide
whether the hypotheses are honest."
→ "This note finishes the two rungs where they were left open: gate-shape closure at depth two,
the exact term count at depth three, and the n = 0 and n = 1 boundary cases that decide whether
the hypotheses are honest." ("closes … at their seams" is opaque on first read; "finishes …
where they were left open" carries the same content.)

**S3 — p9 L17.** "A word on artifact."
→ "A word on the artifact." (bare "on artifact" reads as machine-translated telegraph.)

**S4 — p9 L30.** "The theorem was an unproved proposition in the target file, now inhabited by a proof."
→ "The theorem was an unproved `Prop` in the target file; it now has a proof term."
("inhabited" is correct type theory but the passive "was … now inhabited" is easy to misparse
as "occupied".)

**S5 — p9 L50.** "The rung is thus closed, not merely proved: shapes are exhausted, the
counterexample shows exhaustion necessary, and the n = 3 sharpness numbers are recorded on both sides."
→ "The rung is thus closed in scope, not merely proved: every shape is covered, the
counterexample shows that covering all shapes is necessary, and the n = 3 sharpness numbers
are recorded on both sides." ("closed, not merely proved" contradicts itself unless "closed"
is spelled out as "closed in scope".)

**S6 — p9 L56.** "A term is fixed by a set S of blocks required to have bit one and the rest zero;
each block contributes at most one clause of width at most two."
→ "A term is determined by a set S of blocks that must carry bit one, every other block
carrying zero; each block contributes at most one clause of width at most two."
("fixed by" is ambiguous with "repaired"; the new clause boundary also removes a 40-word run-on.)

**S7 — p9 L94.** "Read the composite hypothesis as convenient."
→ "The composite hypothesis is therefore a convenience, not a limitation."
(As written the imperative has no subject and reads like a note to self.)

**S8 — p9 L100.** "… so this is a real technical premise, not formal decoration."
→ "… so the premise is doing real work, not bookkeeping." ("formal decoration" is an idiom
that non-native readers will read as "LaTeX formatting".)

**S9 — p9 L108.** "the exact depth-three count an artifact of this development whose appearance
elsewhere we do not assert."
→ "the exact depth-three count is an artifact of this development, and we make no claim about
where else it may appear." (Missing verb; the appositive garden-paths the reader into
"count … whose appearance".)

**S10 — p8 L9.** "The natural proofs barrier of Razborov and Rudich (version information unverified)
is the canonical example…"
→ "The natural proofs barrier of Razborov and Rudich [RR97] is the canonical example…"
The parenthetical is a data-quality flag that leaked from the notes into the prose, and it is
the *only* citation in the paper without a reference entry. Either add the entry or drop the flag
and say "(reference not verified against the published version)" once, in a footnote.
**This is the single most conspicuous machine-artifact in the four papers.**

**S11 — p6 L13.** "Three reasons." (whole sentence)
→ "Three considerations motivate the artifact." A two-word paragraph opener reads like an
outline stub; it is also the only place in the four papers with a sentence this short.

**S12 — p6 L5.** "disjunction at the root and conjunction at the root, the second proved both
directly and by De Morgan reduction to the former."
→ "… the conjunction half proved both directly and by De Morgan reduction to the disjunction half."
("the second … the former" forces the reader to re-scan; there are three referents in play.)

**S13 — p6 L96.** "Every theorem quoted above compiles with exit code zero in the repository."
→ "Every theorem quoted above type-checks without error." ("compiles with exit code zero" is
build-log language in a mathematics paper, and it claims something about a specific machine
state that a reader cannot reproduce from the PDF.)

**S14 — p7 L59.** "… three satisfying assignments cannot have that assignment as their majority,
since two would already falsify it."
→ "… three satisfying assignments cannot have that assignment as their coordinatewise majority,
since any two of them already falsify the clause." ("it" can be read as the majority or the clause;
also "that assignment … as their majority" needs "coordinatewise" to be well-defined.)

**S15 — p7 L83.** "the DNF half is machine-checked at every n at least one, the CNF half in Lean
at n = 4."
→ "the DNF half is machine-checked for every n ≥ 1, while the CNF half is machine-checked in Lean
only at n = 4." (Comma splice plus ellipsis hides the asymmetry, which is the point of the sentence.)

That is 15. Deliberately excluded: bare comma splices that need no discussion (p7 L79 "at n = 5 it
concluded 2, the truth is 4"; p7 L67 "The dimension step holds at every n at once"), and purely
idiomatic choices that are a matter of taste (p8 L67 "nothing to grip").

### Readability (dimension 4), folded in here
- **R1 — p7 L5.** The abstract is a single ~230-word paragraph of eight sentences, several of
  them 45+ words with an em-dash condition ("The Lean statement carries the hypothesis 1 ≤ n,
  and at n = 1 the minimum is one term, exactly 2^(1-1-1/2) = 1, so the hypothesis covers a case
  that is attained rather than merely permitted"). Split at "The proof runs through a capacity
  bound" into a second paragraph, and break the n=0 counterexample sentence out on its own.
  p9's abstract (L5) has the same problem at ~200 words but is one notch better; p6 L5 and
  p8 L5 are fine.
- **R2 — p9 L9.** One sentence with a four-item list, a second "and", and a trailing relative
  clause ("… and each step can hide a factor, an unstated hypothesis, or a boundary case that
  fails at zero"). Break into two.
- **R3 — p9 L100 and p9 L72.** Two 200-word paragraphs that each carry three separate claims
  (what is not covered, why the premise is real, what the capacity is). Split each at "The two
  routes are incomparable".
- **R4 — passive stacking.** Worst offenders: p9 L13 ("is proved", "are covered", "is already
  machine-checked" in four consecutive clauses), p8 L13 ("is reported", "are checked", "is
  isolated"). Converting the first clause of each to active ("p5 and p6 prove…") fixes the texture.
- **R5 — p6 L46.** "Then both inputs are accepted by D and both have odd weight, but flipping one
  coordinate changes the weight by one. Contradiction." The intermediate step ("so one of the two
  has even weight") is exactly what a reader needs and is missing; the bare "Contradiction."
  lands before the reader has assembled it.

---

## 3. Over-assertions (claims to soften)

Ranked by risk. None of these uses a banned word; each is a phrasing that promises more than the
theorem delivers, and a referee will circle it.

| # | Where | Text | Why it over-reaches | Safer wording |
|---|---|---|---|---|
| O1 | p6 L11 | "**What is new is the artifact**: a Lean 4 development proving the statement for general n…" | Directly contradicted 79 lines later by p6 L90 "**It claims no novelty**". A referee who reads both will treat the whole novelty paragraph as unreliable. | "The contribution is the artifact: …" (drop the word "new"), or delete L90's disclaimer and keep one consistent statement. |
| O2 | p6 L96 | "Every theorem quoted above **compiles with exit code zero in the repository**." | Build-state claim, not a mathematical one; unverifiable from the PDF, and stale the moment a file moves. | "Every theorem quoted above type-checks, with `#print axioms` reporting only the three default axioms." (the axiom half *is* checkable and is the real content) |
| O3 | p7 L139 | "… an exact count where earlier versions had a factor of two open, and **a settled boundary** at n = 0 and n = 1." | "settled" reads as "we have closed this question for the field", whereas what is settled is one boundary case of one theorem. | "… and both boundary cases at n = 0 and n = 1 decided." |
| O4 | p9 L13 + L50 | "This note **closes the two rungs** at their seams" / "The rung is thus **closed, not merely proved**" | "closes/closes a rung" is the paper's own metaphor but reads, to anyone outside the repo, as a completeness claim about depth two/three. Compounded by L50 "shapes are **exhausted**". | "finishes" / "closes the two rungs **in the scope stated**"; and at L50, "every gate shape at depth two is covered by a case" instead of "shapes are exhausted". |
| O5 | p7 L45 | "The **strictly alternating shapes are the only genuinely** depth-three patterns." | "genuinely" + "only" asserts a classification the paper does not prove as a theorem (it follows from a normalization argument whose converse is not stated). | "After normalization, the strictly alternating shapes are the only patterns whose depth is genuinely three." |
| O6 | p8 L31 | "This section is **the most useful part of the artifact**." and "A checked negative result … **is worth more than** a positive result about one that never applies." | First is a value judgement stated as fact (p6 L82 makes the same move with "This section is part of the claim"); second is a general methodological ranking asserted without argument. | "This section is, in our view, the most useful part of the artifact." / "A checked negative result about a formulation that can never hold seems to us worth more than a positive result about one that never applies." |
| O7 | p8 L69 | theorem name `which_escape_is_real` | The prose carefully hedges ("claims nothing further"), but the *name* asserts that one escape is "real" — a name is what people cite. | Rename to `escape_keeps_largeness_and_decidability`, or add "(so named for the regime, not for a claim of realism)". |
| O8 | p8 L13 | "The result is a **complete implication** with every link checked except one named hypothesis." | "complete" is doing rhetorical work; the skeleton is complete *as an implication*, but two of its predicates (`Constructive`, `PolyTime`) are admittedly vacuous/abstract (p8 L21, L45). | "The result is an implication whose every link is checked except one named hypothesis." |
| O9 | p7 L35 | "the construction **refutes any claim** of a 2^(n-1) term requirement" | "any claim" is unrestricted; strictly it refutes such claims *for width-two DNF-shaped depth-three formulas*. | "the construction refutes any claim that width-two depth-three formulas need 2^(n-1) terms." |
| O10 | p9 L17 | "its value is being checked **for general n and every gate shape**" | True, but the reader will supply "therefore the depth-two question is closed" — which p9 L108 explicitly disclaims for the ladder as a whole. Only needs the same "in this model" qualifier used elsewhere. | "… for general n and every gate shape at depth two, in this circuit model." |

**Not** over-assertions, checked and left alone: p8 L5 and L95 ("we do not break the barrier…
we make no claim of novelty"), p9 L106 ("The note proves no separation"), p6 L90, p7 L139 first
half. p8 is disciplined about this throughout; the problem is concentrated in p6 L11/L96 and the
"closes/settled" family in p9/p7.

---

## 4. Notation and number suggestions

### N1. `2^(n-1)` is literally printed as "2^(n-1)" in the PDF — **highest priority, affects all four papers**

The PDFs are produced by pandoc → LaTeX, and I confirmed in the generated sources:

- `out/p9.tex` L85: `at least 2\^{}(n-1) literals` → prints as **2^(n-1)**
- `out/p7.tex` L85: `2\^{}(⌈n/2⌉-1)` → prints as **2^(⌈n/2⌉-1)**

`\^{}` is a literal caret, not an exponent. So every exponent in these papers appears as
ASCII text with a caret and parentheses: no superscript, no math font, no italic *n*. In a
typeset PDF this is the most visible quality problem in the set, and it is systematic
(40+ occurrences in p9 alone). Recommendation: use real math, `$2^{n-1}$`,
`$2^{\lfloor n/2\rfloor}$`, `$2^{\lceil n/2\rceil-1}$`, `$2^{2^n}$`. If you want to keep the
sources readable as plain Markdown, `2^{n-1}` (braces instead of parens) at least survives
pandoc's `tex_math_dollars`-free mode as `2\^{}\{n-1\}` — still bad. **Only real math fixes it.**

### N2. `2^(2^n)` renders as `2\^{}(2\^{}n)` — double literal caret

p8 L17, L25, L27. In the PDF this is "2^(2^n)", i.e. a caret inside a caret, with no visual
hierarchy: the reader cannot tell which exponent is which. This is the one place where the
plain-text form is genuinely *wrong* rather than merely ugly. Must be `$2^{2^n}$`.

### N3. exponent written with Lean spacing in prose

`2 ^ (1 - 1 - 1 / 2)` (p9 L92), `2 ^ (0 - 1 - 0 / 2)` (p9 L90), `2 ^ (blk 0) / 2` (p9 L90,
p7 L93), `2 ^ (blk n) / 2` (p9 L58) — these are pasted from Lean source, with spaces around
`^` and `/`. Everywhere else the prose uses the compact `2^(n-1)`. Pick one prose form
(compact) and let code blocks keep Lean spacing. Also `1 / 2` in prose will be read as one half,
not integer division — say `⌊n/2⌋` or "(integer division)" once.

### N4. `n/2` without a floor in a formula that needs one

| Where | Text | Issue |
|---|---|---|
| p9 L66 | "for n at least two the term count equals `2^(n-1-n/2)`" | For odd n, n−1−n/2 is not an integer; the true statement is `2^(n-1-⌊n/2⌋)`. As printed it is not well-formed maths (it happens to be right in Lean because ℕ-division is floor). |
| p7 L63 | "Since A injects into a space of at most `2^(⌊n/2⌋)` points, `|A| ≤ 2^(n/2)`." | Switches from ⌊n/2⌋ to n/2 inside one sentence, and the second is not an integer for odd n. |
| p7 L65, p9 L62 | "with n/2 read as integer division" | Correct *if* the convention is stated — but p7 L63 has already used both forms before the convention appears. |

Fix: state the convention once ("all divisions in exponents are integer divisions, written ⌊·⌋"),
then use `⌊n/2⌋` in every formula. p9 L66 and p7 L63 then read correctly.

### N5. multiplication: `*`, `⋅`, and the word "times"

- p8 L25: `(1 - ε) * 2^(2^n)` — ASCII star as a product in running prose.
- p8 L27: `2 * 2^n = 2^(n+1)` — same.
- p9 L40, p6 L62/L64: "n times 2^(n-1)", "n * 2^(n-1) = 12" — one paper uses the word, another the star.
Unify to `\cdot` (or `×`) in display formulas and the word "times" only in prose. Do not mix
`*` and "times" for the same quantity — p6 does both (L62 `n * 2^(n-1)`, L64 "The factor is exactly n").

### N6. digits vs spelled-out numbers

Small integers are spelled in some places and numeric in others, sometimes in one sentence:

| Where | Mixed usage |
|---|---|
| p9 L40 | "four odd inputs need four terms of **three** literals" vs p9 L100 "8 terms of **4** literals" |
| p9 L72 | "a **four**-child root" vs p9 L100 "width **3** or more" |
| p6 L62 | "all **256** sublists of the **eight** full maxterms" (digits + word in one clause) |
| p9 L5 | "4, 10, 16, 36, 48, 104, 128 against 1, 2, 2, 4, 4, 8, 8 for n = 2 to 8" — all digits, good; but the same numbers appear as "1, 2, 2, 4, 4, 8" + "at n = 8 it is 8" at p9 L66 (word "eight"? no — digits, fine) |

Recommendation (house style, cheap to apply): digits for anything that is a computed value or
appears alongside a variable (`4 terms`, `2 blocks`, `n = 4`); words only for counts under ten
that are not computed (`two halves`, `three shapes`, `four rungs`). By that rule p9 L40's
"four odd inputs need four terms of three literals" becomes "4 odd inputs need 4 terms of 3
literals" — or leave the rhetorical "two halves / three shapes" family as words, which is what
the papers mostly do already.

### N7. `n` vs `N`

No `N` used as a variable anywhere in the four papers (0 occurrences) — **no problem**. Lean's
`ℕ` appears only inside the quoted theorem statement (p6 L26, p9 L26), which is correct.

### N8. minor: `ε`/`δ` and `1/2` vs `½`

p8 uses unicode `ε`, `δ` consistently (good). p8 L43 writes "δ = 1/4, ε = 1/2" while L41 writes
"one half" and L91 "1/2" and "one half" in the same paragraph ("every δ below 1/2 fails …
advantage exactly 1/2 … one half is the precise boundary"). Unify to `1/2` in formulas and
"one half" only in running prose, not both in one sentence.

---

## Files with no significant issues

**p8_barrier_skeleton.md** is close to clean: none of T1–T5 apply (it uses no circuit-measure
vocabulary), it contributes 1 sentence item (S10), 3 over-assertions (O6, O7, O8, all in the
"self-assessment" register), and 2 notation items (N2, N5). Its prose is the best of the four;
the `(version information unverified)` parenthetical (S10) is the only thing that looks like an
unfinished artifact rather than a paper. If only one paper can be fixed before submission, fix
the exponents (N1/N2) in p9 and p8 and the `size` clash (T1) in p9 — those three are visible to
a referee within one page.
