# Technical Progress Report, 2026-12-04

Repository: `projects/frontier/p-vs-np-lean` (Lean 4 + Mathlib).
All file paths below are relative to the repository root.

## 1. Scope

This report records one day of formalization work inside a Lean 4 repository: circuit counting
bounds, a bounded ACC⁰ fragment, a resolution width bound, an extraction-cost instance, a
normalization lemma, and one step of a universal-machine encoding. It does not announce a
complexity-theoretic separation, and **no new mathematical theorem is claimed**. Every statement
listed here is either a classical counting argument (Shannon 1949), a structural lemma about
objects defined in this repository, or a negative result about one of our own encodings.

## 2. What was machine-checked

The table lists results whose files were compiled with `lake env lean <file>` and returned exit
code 0, with zero `sorry`, zero `admit`, and no new `axiom` beyond
`{propext, Classical.choice, Quot.sound}`.

| Theorem | File | Statement (one line) |
|---|---|---|
| `card_GC` | `PvsNP/CountingBound.lean` | The gate type `GC n s` has exactly `(s+6)(n+s+1)^2` elements. |
| `card_codes` | `PvsNP/CountingBound.lean` | Circuit codes of size exactly `s` number `K(n,s)^s (n+s+1)`. |
| `exists_hard_function` | `PvsNP/CountingBound.lean` | If `K(n,s)^s (n+s+1) < 2^(2^n)`, some `n`-variable Boolean function has no circuit of size `≤ s`. Pigeonhole, no extra hypothesis. |
| `counting_requires_exponential` | `PvsNP/CountingBound.lean` | If `2^n ≤ s`, the counting inequality is false for every `n`. |
| `counting_blind_to_depth` | `PvsNP/DepthCounting.lean` | The same inequality certifies hardness against every depth bound `d` at once. |
| `card_BGate` | `PvsNP/ACC0Counting.lean` | The bounded mod-gate fragment has exactly `(5+M)(n+s+1)^2` gates. |
| `acc0_counting_limit` | `PvsNP/ACC0Counting.lean` | The `s < 2^n` ceiling persists for the ACC⁰ fragment. |
| `gate_no_fintype` | `PvsNP/ACC0Counting.lean` | The full `Gate n d` type admits no `Fintype` instance. |
| `eval_two_forms` | `PvsNP/HardWitness.lean` | Every two-input circuit of size `≤ 1` computes one of four functions: two constants, `x₀`, `x₁`. |
| `exists_hard_witness_any_depth` | `PvsNP/HardWitness.lean` | At `(n,s) = (2,1)`, conjunction is a hard witness at every depth. |
| `php_needs_width_general` | `PvsNP/WidthGeneral.lean` | For `n ≥ 2`, every resolution refutation of `php n` has width at least 2. |
| `prune_isRefutation` | `PvsNP/Normalize.lean` | Deleting repeated non-empty conclusions preserves refutationhood. |
| `proofSize_ge_distinct` | `PvsNP/Normalize.lean` | For legal derivations, the number of distinct conclusions is at most the symbol count. |
| `parseCfg_cfgBits` | `PvsNP/StepSimulator.lean` | The configuration encoding decodes back to the original configuration. |
| `stepBits_iterate` | `PvsNP/StepSimulator.lean` | `T` bit-level steps equal the encoding of `M.run T c`, with no state-count hypothesis. |
| `firstHardFun_canonical` | `PvsNP/FirstHardFun.lean` | The least-index hard function is hard, and every smaller index is computable. |

## 3. Falsified interface conditions

Five components that looked usable were refuted by machine-checked counterexamples. Each was
removed from the trusted path rather than patched silently.

1. `UnivTM.encodeCfg` as a decodable configuration encoding. The configurations
   `⟨0,[1],0,[]⟩` and `⟨0,[],1,[0]⟩` both encode to `[f,t,f,f]`, so no decoder exists
   (`univtm_encodeCfg_no_decoder`, `PvsNP/StepSimulator.lean`). The encoding has no length
   prefixes; a one-step simulator cannot be built on it at all, which forced the new `cfgBits`
   format.
2. `lookup_correct` as a universal statement. With `n = 1` and table `[false,true]` the
   construction returns `[true,false]` (`lookup_correct_counterexample`,
   `PvsNP/LookupCorrect.lean`). The chain builders emit no gate for a singleton list, so the last
   gate degenerates to a negation. The repaired statement excludes `n = 1`.
3. The naive width lemma: "all axioms have width at least 2 and there is no complementary pair of
   unit clauses, hence no width-1 refutation". Four axioms of width 2 with no unit clause admit a
   three-step refutation whose conclusions all have width 1 (`naive_general_lemma_false`,
   `PvsNP/WidthGeneral.lean`). The lower bound therefore has to use the actual PHP encoding
   structure, not a generic syntactic criterion.
4. `proofSize (prune π) = (clauseSet π).card`. For `π = [stepUnit]` the symbol count is 2 while
   the distinct-clause count is 1 (`PvsNP/Normalize.lean`, section P10.5). `proofSize` counts
   symbols, not steps, so only the two-sided sandwich `card ≤ proofSize (prune π) ≤ proofSize π`
   is provable.
5. The claim that the old refutation interface is "insufficient" (`old_refute_insufficient`). Its
   negation is proved: any soft interface can be presented as a hard one by attaching `cost ≡ 0`
   (`poly_cost_is_free`, commit `62712ac`). Hardness must be a property of the machine's running
   time, not a free record field.

## 4. Quantitative results

All numbers below were printed by `#eval` or closed by `norm_num` in the cited file.

* `K(5,3) = 729` and `729³ · 9 = 3,486,784,401 < 2^32 = 4,294,967,296`, so some 5-variable
  function needs more than 3 gates (`hard_5_3`, `PvsNP/CountingBound.lean`).
* The depth-free bound is `4 · 729³ = 1,549,681,956 < 2^32`, for every depth `d`
  (`PvsNP/DepthCounting.lean`).
* Layered code counts at `n=5, s=3` grow with depth: `387,952,660`, `1,939,230,398`,
  `5,816,626,122`, `13,570,353,229` for `d = 1..4`, while the flat code count stays at
  `387,952,660`. These four values are formula re-evaluations, not theorems
  (`PvsNP/DepthCounting.lean` section 8, commit `988288d`).
* `Kacc0(5,3,4) = 729` and again `729³ · 9 < 2^32` in the bounded ACC⁰ fragment
  (`PvsNP/ACC0Counting.lean`).
* The bounded gate type has `146` elements at `(n,s) = (2,1)` and `302` at `(2,2)`; the number of
  two-gate circuits is `302² = 91,204` (`PvsNP/HardWitness.lean`).
* The encoding of the sample configuration has length `13` (`PvsNP/StepSimulator.lean`).
* `propagateCost (php 2) = 191 = 2·81 + 27 + 2` (`propagateCost_php2`,
  `PvsNP/ExtractInstance.lean`).
* `analysisCost php2Refutation (php 2) = 520 = 58 + 11·2·21` (`analysisCost_php2_value`,
  `PvsNP/ExtractInstance.lean`), against a provable bound of `8·79² = 49,928`
  (`analysisCost_php2_square_value`). The looser reading with the step count as `|π|` gives
  `8·21² = 3,528`. The measured value is far below both.
* `php 2` has a 9-clause, 11-step, width-2 refutation, and extraction on it returns `none`
  (`extract_php2_none`, `PvsNP/ExtractInstance.lean`).
* The Williams ledger has 13 entries; 9 are derived from theorems and 4 are formula
  re-evaluations (`PvsNP/WilliamsLedger.lean`, commit `4885165`).
* Repository audit at commit `741d092`: 1451 of 1452 compiled files return exit code 0, one
  leftover root file fails, one file is skipped as a memory hazard (`scripts/audit_all.sh`,
  commit `603a5aa`).

`andN` was not verified in this round and is therefore not reported.

## 5. Honest limitations

1. **The counting method stops at exponential size.** `counting_requires_exponential` proves that
   the hypothesis fails once `s ≥ 2^n`, which is roughly the scale `2^n/n`. Polynomial-size lower
   bounds are out of reach, and no specific function (SAT, CLIQUE, PARITY) is identified.
2. **The ACC⁰ fragment is a truncated fragment.** `Gate` allows unbounded moduli and fan-in, so it
   is an infinite type with no `Fintype` instance (`gate_no_fintype`). Counting is performed on
   moduli `m ≤ M+1` with fan-in 2 only. The translation from the counting gate type to `Gate` is
   not formalized; a constant gate costs two gates, which would introduce a factor 2.
3. **The width lower bound is identically 2.** `php_needs_width_general` has no dependence on `n`.
   Substituting width 2 into the Ben-Sasson and Wigderson tradeoff yields `2^(2-n)`, truncated to 0
   for `n ≥ 3`, so no size lower bound follows. The literature value `w(PHP_n) = n` is not proved
   here and this work is not close to it.
4. **`StepSimulatorExists` is still open.** Only the semantic layer is unconditional; the machine
   layer is a named `Prop` with `Kstep = 42`, and 42 is a guess. No such machine was constructed.
   If a construction needs 60 states, the constant changes and every theorem keeps its shape.
5. **`firstHardFun` uses index order, not lexicographic order.** The order is the fixed
   enumeration from `Fintype.equivFin`, which is canonical but not the binary lexicographic order
   of truth tables. Also `FirstHardFunNotConstructive` is defined as `True`; it is a placeholder
   anchor and must not be cited as a result.
6. **The witness result is small.** The kernel proof covers only `(n,s) = (2,1)`. The count of six
   computable functions at `s=2` is `#eval` enumeration evidence, and the window closes at `s=3`,
   where conjunction becomes computable with three gates.
7. **Pigeonhole gives existence only.** Nothing here points at a specific function, and the
   natural-proofs barrier is untouched.

## 6. Reproduce

```bash
lake env lean PvsNP/CountingBound.lean
lake env lean PvsNP/WidthGeneral.lean
bash scripts/audit_all.sh
```

Replace the first two paths with any file from the table above. For axiom hygiene, append
`#print axioms <theorem_name>` and check that the output is contained in
`[propext, Classical.choice, Quot.sound]`.
