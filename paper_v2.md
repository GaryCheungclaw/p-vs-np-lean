# A Machine-Checked BGS-Style Collapse and Three Barrier Statements

Working draft (v2), 4 December 2026, revises v1 after `AUDIT_paper_v1.md`.
Repository state: commit `d884508`, toolchain `leanprover/lean4:v4.35.0`.
All citations are of the form `PvsNP/File.lean:line` and were re-checked by grep at `d884508` (not at an earlier baseline; v1's claim of checking at `3a66e0a` was false for files added later).

## 0. Changes from v1

Fatal, all six: (F1) baseline commit restored to a commit that contains every cited file; (F2) the `d ≥ 3` case now cites `printsExactQueryAt_big`/`ExactGapBigD_uncond`, not the `d = 0` printer; (F3) the Q24 capstone no longer borrows Q18's lap theorem; (F4) the counter ceiling is stated as three separate numbers instead of one contradictory `k`; (F5) 417/424 direction reversed to match `corrected_general`; (F6) the relativization claim demoted to the BGS separation half plus non-relativization of the collapse family.

Important, all eleven: (I1) `lake build` reported with job count and commit; (I2) §8 commands replaced by ones that actually print something; (I3) §5 states the A45 grain (bit vector / block readout / state code), not cell-by-cell for the machine; (I4) four missing hypotheses written in (`scanInv`, `k+1 < 15`, `18 ≤ w`, the other two fields of `ReadsWithin`); (I5) a barrier-predicate table added to §2; (I6) `421` replaced by the machine-checked `codes_disjoint`; (I7) 96/50/149 attributed to the outline table, distinct from `HEADLINES.md`; (I8) 65280 labelled arithmetic; (I9) non-vacuity relabelled as satisfiability; (I10) abstract/§1 contradiction removed; (I11) missing standard material added (related formalizations, dependency list, repo-wide axiom audit, proof sketches for §4–§5, "support" claim deleted).

## Abstract

We report a Lean 4 formalization of four things: an unconditional inclusion `PSPACE ⊆ P^A` for an explicit code oracle `A`; a BGS-style collapse theorem, conditional on one named premise, concluding `∃ A, P^A = NP^A`; the BGS separation half, `∃ B, P^B ≠ NP^B`, proved unconditionally; and formal statements about three barrier families — the separation half of relativization together with the non-relativization of the collapse family, natural proofs (quantitative density and codensity under explicit hypotheses), and algebrization (conditional, with one registered open problem). We also describe a Savitch machine line with exact step ledgers and width ceilings, and a DAG compilation with polynomial size and semantic agreement at bit-vector / block-readout granularity. Nothing here proves `P ≠ NP`, separates the two classes in the unrelativized sense, or removes a barrier: every statement either is unconditional, carries an explicit hypothesis, or is recorded as an open problem.

## 1. Introduction

The question whether `P = NP` is untouched by oracle constructions, but oracle constructions are where the subject's methodological constraints are sharpest. Baker, Gill and Solovay showed that there are oracles relative to which the two classes coincide and oracles relative to which they separate. Any proof technique insensitive to oracle attachment cannot settle the question in either direction. Later work identified two further barrier families: natural proofs and algebrization.

This paper reports a machine-checked development, not a new complexity-theoretic theorem. Its subject is what can be made explicit: informal barrier arguments quantify over "all proof techniques" and rarely write down their simulation overheads; a proof assistant forces the quantifiers to be instantiated and the overheads counted.

Contributions, each tied to named declarations.

1. An unconditional inclusion `PSPACE ⊆ OracleP codeOracle2` (`pspace_subset_OracleP_unconditional_final`, `PvsNP/CollapseExactD0Final.lean:388`).
2. A conditional collapse: from a named slice-decider premise, an oracle world with `P^A = NP^A` (`bgs_collapse`, `PvsNP/Collapse.lean:122`; `exists_collapse_of_sliceGap`, `PvsNP/RelativizationBarrier.lean:182`).
3. The separation half, unconditionally: some oracle separates the formalized classes (`bgs_separation`, `PvsNP/Verifier.lean:75`).
4. The relativization material in the two pieces that are actually formalized: the separation half above, and the statement that the collapse family is not relativizing (`collapseFamily_not_relativizing`, `PvsNP/RelativizationAudit.lean:78`), assembled into a three-field record (`relativizationBarrier`, `PvsNP/RelativizationPackage.lean:49`).
5. Quantitative natural-proof statements, with the largeness hypothesis consumed and a satisfiability witness for the hypothesis set (`barrier_natural`, `PvsNP/BarrierSummary.lean:68`; `not_vacuous`, `PvsNP/NaturalFix.lean:95`).
6. Algebrization as a conditional statement, with the missing existence claim registered as a `def : Prop`, not postulated (`barrier_algebrization`, `PvsNP/BarrierSummary.lean:114`; `alg_collapse_world_exists`, `PvsNP/AlgBarrierConditional.lean:251`).
7. Two engineering lines, logically independent of the collapse theorems: a Savitch machine with exact step counts and width ceilings (§4), and a space-time DAG compiler with polynomial size (§5). No theorem links either line to the collapse results; v1's phrase that they "support the above" is withdrawn.

The boundaries matter as much as the contents. This development does not prove `P ≠ NP` and does not produce an unconditional collapse. For relativization it formalizes the BGS separation (one oracle world where the classes differ) and the fact that the collapse family is not a relativizing family; it does **not** formalize the meta-statement "no relativizing proof can settle P vs NP", and the phrase "relativizing proof" has no definition in the repository (`relativizing_ne_collapseFamily`, `PvsNP/RelativizationAudit.lean:84`, says only that a relativizing statement is not the collapse family). The natural-proof material is a quantitative statement about a specified property family, not the Razborov–Rudich meta-theorem. The algebrization material is conditional; its antecedent is open.

## 2. Formal setup

Languages are sets of Boolean strings (`Language`, `PvsNP/TuringMachine.lean:25`). A machine is a record with finite alphabets, start/accept/reject states, a blank symbol, an input embedding, and `δ : Q → Γ → Q × Γ × Dir` (`TM`, `PvsNP/TuringMachine.lean:33`). A configuration stores the state and a tape zipper `(left, head, right)` (`Cfg`, `:42`). `step` fixes halting configurations; `run M n c` iterates it, so step counts are definitional and kernel-evaluable.

A space decider packages a machine with an exponent: `SpaceDecider` carries `k`, `m`, `M : TM (Fin k) (Fin m)` and `d : ℕ` (`PvsNP/SpaceSim.lean:77`). Acceptance within a space bound runs the machine for at most `configCount k m S` steps and checks the space never exceeds `S` (`acceptsInSpace`, `:64`). Then

`PSPACE := {L | ∃ s : SpaceDecider, ∀ x, x ∈ L ↔ acceptsInSpace s.M x (|x|^s.d + s.d) = true}`

(`PvsNP/SpaceSim.lean:130`) — the polynomial budget is part of the definition.

Oracle machines extend the model with query/yes/no states and a write alphabet; `OracleP A` is time-`p(|x|)` decidability with oracle `A` (`PvsNP/Relativization.lean:115`). The nondeterministic side is the verifier-slice form, `OracleNP A = OracleP A ∪ OracleNPSlice A` (`:141`), weaker than the pairing form of `NP^A`; all collapse statements here concern this definition.

For the DAG line, a `BitTM` is a one-bit local rule with a selector constraint, `δ c heq halt = if halt then c else if heq then !c else c` (`PvsNP/CellDagFamily.lean:61`). A `Dag` is a list of gates with a backward-edge well-formedness predicate; evaluation is `evalList`.

Barrier predicates (previously used undefined; one line each):

| Name | Where | Meaning |
|---|---|---|
| `Algebrizing S` | `PvsNP/AlgStatement.lean:59` | `S A → S (algOracleBit p nbits m f)` for every `A`, prime `p`, widths and every `f : (Fin m → Bool) → Bool` |
| `AlgebrizingPos S` | `PvsNP/AlgWorldSeparation.lean:30` | the same shape restricted to positive-width algebraic oracles |
| `AlgebrizingSharp S` | `PvsNP/AlgSharp.lean:73` | sharp (exact-overhead) variant of the above |
| `AlgebrizingOn F S` | `PvsNP/AlgCollapseWorld.lean:274` | transport only along `F`-admissible oracle families |
| `AlgebrizingOnAlg S` / `AlgebrizingOnAlgAsked M t` | `PvsNP/AlgAW.lean:79`, `:103` | transport into the `algOracleBit` image; machine-level asked-query variant |
| `sepStatement` | `PvsNP/AlgBarrierConditional.lean:59` | the oracle-indexed family `fun A => OracleP A ≠ OracleNP A` |
| `AlgCollapseWitness A` | `PvsNP/AlgBarrierConditional.lean:71` | `A = algOracleBit p nbits m f` with `0 < nbits` |
| `Property` | `PvsNP/NaturalProofs.lean:109` | `(n : ℕ) → Set (BoolFn n)` |
| `PrU C n` | `PvsNP/NaturalDensity.lean:24` | uniform density of `C n` |
| `Large C` | `PvsNP/NaturalMinimal.lean:27` | `∃ c n₀, ∀ n ≥ n₀, 2^(-c·n) ≤ PrU C n` |
| `Fast` | `PvsNP/NaturalProofsA29.lean:57` | the concrete property whose layers are the functions with small DAG circuits |
| `testFn C m`, `HasDagCircuitOfSize f s` | `PvsNP/NaturalBarrier.lean:49`, `PvsNP/DagModel.lean:471` | the test function; "`f` has a DAG circuit of `s` gates" |
| `IndistSmallDag C c n₀` | `PvsNP/NaturalRepair.lean:271` | `C` is indistinguishable from random by size-`2^(c·m)` DAG tests (`TestSmallDag`, `PvsNP/NaturalSecureDag.lean:34`) |

Two machine-side abbreviations, used in §4: `LapCloseable w k` is `realTM18b.run (lapCostW w k) (startKw w k) = startKw w (k+1)` (`PvsNP/Round15Stuck.lean:62`) — the five-bit / parametric machine; `RealLap k` is `realTM24.run (22 + lapCostW 4 k) (C k) = C (k+1)` (`:66`) — the four-bit hardwired machine. They are different machines and their lap theorems are not interchangeable.

## 3. The collapse theorem

### 3.1 Unconditional inclusion

The root is

`pspace_subset_OracleP_unconditional_final : PSPACE ⊆ OracleP codeOracle2`
(`PvsNP/CollapseExactD0Final.lean:388`).

The oracle `codeOracle2` decodes a string that encodes a machine, an input and a unary budget, and answers whether that machine accepts that input within that budget (`PvsNP/CodeOracleRoute.lean:99`). Injectivity is proved, so a query string determines its decoded data (`codeQuery_inj`, `:82`); the budget lemma `codeQuery_budget_lt_length` (`:114`) keeps the oracle inside the simulation budget.

The route is exact query printing: at a prescribed time the simulated machine's query must be produced exactly. The obligation is split by the space exponent `d`, and each case is discharged by a different machine:

- `d = 0`: `printsExactQueryAt_const1 : PrintsExactQueryAt s (fun _ => 1)` — the constant-`1` budget printer (`PvsNP/CollapseExactD0Final.lean:344`).
- `d = 1`: `ExactGapD1` (`PvsNP/CollapsePrinterExact.lean:91`), an alias of `printsExactQuery_of_one`.
- `d = 2`: part of `ExactGapSmallD`, the obligation `∀ s, (s.d = 0 ∨ s.d = 2) → PrintsExactQuery s` (`PvsNP/CollapsePrinterExact.lean:83`), discharged by `ExactGapSmallD_final` (`PvsNP/CollapseExactD0Final.lean:384`).
- `d ≥ 3`: `printsExactQueryAt_big (hd : 3 ≤ s.d)` (`PvsNP/CollapseExactBigDSmall.lean:720`), packaged unconditionally as `ExactGapBigD_uncond : ExactGapBigD` (`:752`); the big-`d` machine is where the long-input dispatch lives.

The assembly step is `pspace_subset_OracleP_of_smallD (hA : ExactGapSmallD)` (`PvsNP/CollapseExactBigDSmall.lean:760`), which consumes both obligations; with both discharged the inclusion has no remaining parameter. (v1 attributed `d ≥ 3` to the `d = 0` printer; that was wrong, and the big-`d` construction was missing.)

Two remarks. First, this is an inclusion, not an equality. Second, no existence claim is assumed; the axiom audit (§8) finds nothing beyond `propext`, `Classical.choice`, `Quot.sound`.

### 3.2 The premise

The collapse is stated with respect to slices. `SliceGapFor A` says that for every slice index `j` and every polynomial `q` there is a single oracle-free space decider with budget `|x|^s.d + s.d` deciding the corresponding slice language of `A` (`PvsNP/TqbfRoute.lean:130`). The machine-independent form used in the proof is `UpspaceSliceGap`, the same statement for the upspace oracle (`PvsNP/Collapse.lean:109`). From it,

`bgs_collapse (hSlice : UpspaceSliceGap) : ∃ A, OracleP A = OracleNP A`
(`PvsNP/Collapse.lean:122`).

The proof: every language in `OracleNP A` is either in `OracleP A` or is a slice, and `OracleP.exists_enum` supplies a slice index for each relativized decider, after which the slice deciders pull the slices back into `OracleP A`. The content of the theorem is exactly the premise.

On `codeOracle2` the halves separate. `pspace_subset_OracleNP_codeOracle2 : PSPACE ⊆ OracleNP codeOracle2` (`PvsNP/RelativizationBarrier.lean:172`) injects §3.1 into the first summand. The assembly step `oracleNP_eq_oracleP_of_sliceGap` (`:163`) takes a slice premise plus an inclusion and concludes equality; specializing gives `oracleP_eq_oracleNP_codeOracle2_of_sliceGap (h : SliceGapFor codeOracle2)` (`:177`) and `exists_collapse_of_sliceGap` (`:182`). The contrapositive is recorded but adds no content (`not_sliceGapFor_codeOracle2_of_no_collapse`, `:188`).

The one place where the halves meet is

`sliceGapFor_iff_collapse_codeOracle2_of_spaceInterp (hSI : SpaceInterp codeOracle2) (hrel : RelativeDecidersInP codeOracle2) : SliceGapFor codeOracle2 ↔ OracleP codeOracle2 = OracleNP codeOracle2`
(`PvsNP/SliceGapProbe.lean:247`).

The forward direction is the collapse above; the backward direction needs two machine-level bricks (a space interpretation and a relativized-decider closure), neither proved. A one-directional chain avoiding them is `forward_chain_of_sliceGap` (`:258`). Honest summary: one direction is unconditional at one end, conditional at the other.

## 4. The Savitch machine line

The counter is a block of `w` bits; reading the block decodes a number, incrementing wraps modulo `2^w`. The arithmetic layer is machine-free: `wrap_at_cap` (`PvsNP/BlockWrap.lean:58`), `not_saturating` (`:75`), `wrap_periodic` (`:90`). The bridge is `readout_eq_wrap`, which identifies the machine readout with `wrap w m` under `m + 1 < 2^w` (`PvsNP/BlockWrapMachine.lean:89`), plus `machine_at_cap` (`:105`) and `machine_not_saturating` (`:117`).

Two ceilings hold for arbitrary width. `end_lap_fails_general (w) (hw : 0 < w) : ¬ LapCloseable w (2^w - 1)` (`PvsNP/BlockCeiling.lean:304`, with the machine-level rejection `run_top_lap_rej`, `:258`); `penultimate_general (w) (hw : 0 < w) : ¬ LapCloseable w (2^w - 2)` (`PvsNP/MainTableTrace.lean:290`). Three distinct numbers must not be conflated here:

- the largest counter value the machine can **reach** is `2^w - 2` (`run_prefix`, `PvsNP/SavitchFullLedger.lean:61`, allows prefixes `m ≤ 2^w - 2`);
- the last lap that **closes normally** is `k = 2^w - 3`: `lap_closed (hk : k + 1 < 2^w - 1)` (`PvsNP/SavitchLapClosed.lean:327`) needs `k ≤ 2^w - 3`;
- the values `2^w - 2` and `2^w - 1` are both **excluded by theorem** (the two ceilings above), not by observation.

(v1 wrote "usable lap counts are `k ≤ 2^w - 2`", which contradicts its own `penultimate_general` by one.) The readout itself is fine: `top_read_general` shows the all-ones block reads back correctly and `2^w` reads as zero (`PvsNP/BlockCeiling.lean:328`).

The four-bit capstone is `savitch_capstone`, with premises `0 < w`, `w = 4`, `k + 1 < 2^w - 1` and a band precondition, concluding state `127`, block `some k`, and step count `221 + prefixCost 4 k + 22k` (`PvsNP/SavitchCapstone.lean:123`). `capstone_k_le_14` weakens the hypothesis to `k + 1 < 2^w`, i.e. `k ≤ 14` (`PvsNP/SavitchK14.lean:130`); `steps_bound_14 : total24 14 ≤ 305 * 14^2` (`:144`); exact value `total24 14 = 713` (`:148`); small cases `total24 1 = 255`, `total24 2 = 289`, `total24 3 = 325` (`PvsNP/SavitchBlockReset.lean:175`–`:177`).

The five-bit capstone is `capstone_w5 (k) (hk : k ≤ 30)` (`PvsNP/CapstoneW5.lean:113`), same three conclusions. Polynomial bounds: `totalW5 1 = 12` (`:125`), `steps_poly_w5 : totalW5 k ≤ 12 * k^2` (`:193`), and the linear bound `prefixCost5_le : totalW5 k ≤ 20 * k` (`:183`). The quadratic is tight only at `k = 1`; at `k = 30` it gives `10800` against a measured `404`, so it is a crude ceiling, and the linear one is the informative bound.

The endpoint ledger is decomposed, and its direction matters. `totalW5 k = prefixCost 5 k` (`:66`), so `totalW5 31 = 424` is the **closed-form lap sum** (the naive accumulation), while `totalW5Edge := 417` (`:69`, `totalW5Edge_eq`, `:172`) is the **measured** handoff cost, equal to `prefixCost 5 30 + 13` (`corrected_at_w5`, `PvsNP/StepLedgerGap.lean:264`). Hence `naive_ne_actual : 424 ≠ 417` (`:215`) and `edge_gap : totalW5 31 - totalW5Edge = 7` (`PvsNP/CapstoneW5.lean:178`): the formula **overcounts** by 7, and the machine is 7 steps *shorter* than the formula. 417 is therefore a measurement, not an upper bound. The general statement is the equality `corrected_general (hw : 0 < w) : prefixCost w (2^w - 1) = (prefixCost w (2^w - 2) + (w + 8)) + (w + 2)` (`PvsNP/StepLedgerGap.lean:258`) — naive = corrected + `(w + 2)`; at `w = 5` this is `424 = (404 + 13) + 7`. `gap_decompose` (`:191`) and `gap_is_seven` (`:218`) split the 7. No closed form for the rewind segment exists: `endpoint_rewind_premise_fails` refutes the uniformity hypothesis at the endpoint because the head sits on a blank (`:128`).

The tape precondition is `BandOK`, a width lower bound plus a non-blank rewind corridor (`PvsNP/BandPrecondition.lean:63`). It holds for the main configuration (`band_ok_main`, `:73`) and fails for the five-cell toy, where the lap breaks (`band_precondition_needed`, `:79`; `band_not_ok_breaks`, `PvsNP/BandSuffices.lean:172`). `min_band_width` gives the lower bound `11 ≤ bandWidth` (`:144`); it does not by itself assert minimality, and we do not claim it. The rewind is eleven steps by structural induction over an invariant, not by evaluation: `scan_steps_eq_11 (hinv : scanInv c)` (`PvsNP/RewindInductive.lean:185`). Sufficiency for arbitrary band length needs the precondition plus an end-of-lap checkpoint (`suffices_any_c`, `PvsNP/BandAnyC.lean:282`); the checkpoint-free version is refuted (`suffices_any_c_false`, `:328`). Band readout alone cannot determine the phase: configurations with identical band contents but phase codes `127` and `2003` are indistinguishable on the band (`band_only_impossible`, `:359`; `num_127_ne_2003`, `:382`). One lap takes 34 steps (`run34_C0`, `PvsNP/BandAnyWidth.lean:517`). For arbitrary width `w ≥ 11` one lap runs (`halts_any_w`, `:596`), and a chain of `k` laps runs **with `k + 1 < 15` fixed** (`lap_chain_any_w (hw : 11 ≤ w) (hk : k + 1 < 15)`, `:609`) — "arbitrary" applies to the width, not to `k`.

The read-set hypothesis is `ReadsWithin c`, a three-field structure (`PvsNP/ReadSetBound.lean:84`): `bound` (every lap read offset `≤ 10`), `blank0` (offset 0 is blank, the rewind brake), `corridor` (offsets `1..10` all non-blank, so the rewind pays one step per cell). Only the first cannot be derived from `δ`; the other two are facts about what `δ` actually reads. From `ReadsWithin cLap` follow the band precondition (`band_ok_follows`, `:123`) and `arbitrary_width_full (h : ReadsWithin cLap) (h18 : 18 ≤ w) : BandOK (cfW w) ∧ bandWidth (cfW w) = w` (`:160`) — arbitrary width **at least 18**. For the concrete machine the bound is established by evaluation, `read_max_cLap : listMax (lapReads cLap) = 10` (`:179`), and the toy gives eleven (`read_max_sLap`, `:185`).

Two widths agree in number but not in term. The four-bit capstone lives on `realTM24 : TM Q24 Alph` with `Q24` a hardwired sum type (`PvsNP/SavitchBlockReset.lean:56`); the five-bit capstone and the parametric theorem live on `realTM18b : TM Q18 Alph`, `Q18 = Fin 160` (`PvsNP/SavitchCombined.lean:55`). The state spaces differ in cardinality, but the checked statement is not the arithmetic: `codes_disjoint` proves the reset-phase code is `3000` while every `Q18` state satisfies `s.val < 160` (`PvsNP/Q24VsQ18.lean:158`) — the reset and write-back phases have no `Q18` counterpart at all. (v1's `421 ≠ 160` has no theorem; it was a file-header comment and is withdrawn.) The map `collapse : Q24 → Q18` is not injective (`collapse_not_injective`, `:148`). The inclusion `iota : Q18 → Q24` commutes with the transition except at `127`, the lap seam, where `Q24` inserts its write-back phase (`lift_commutes`, `:76`–`:78`; `lift_diverges`, `:86`).

What the two lines share is the main table and the formula, not the machine. `same_formula (n) : 2^(n+1) - 2 = 2 * (2^n - 1)` (`PvsNP/Q24VsQ18.lean:177`), with the two instances `bound4 : 2^4 - 2 = 14` (`:166`) and `bound5 : 2^5 - 2 = 30` (`:168`), gap `16` (`:171`), and `same_number_two_machines (hk : k ≤ 14)` proving on **both** machines, in one statement, state `127` and block readout `some k` (`:188`). The step counts differ by the write-back phase: `lap_steps_differ : (22 + lapCostW 4 k) - lapCostW 4 k = 22` (`:183`). The per-lap difference is therefore `22`, and the total difference is not `22` per lap all the way down: `total_gap_vs_q18 (k) : total24 k - (200 + prefixCost 4 k) = resetCost + 22 * k` with `resetCost = 21` (`PvsNP/Q24Extra22.lean:101`; `reset_not_in_lap`, `:108`, records `resetCost = 21 ∧ resetCost ≠ 22`). So the Q24 line costs `21 + 22k` more than the Q18 prefix — a one-off 21-step reset plus a 22-step write-back per lap. The 22 decomposes as interface `1` + scan `6` + in-block `4` + rewind `11` (`extra22_decomp`, `:67`). (v1 said "22 per lap" flatly; that missed the one-off 21.)

The two lines walk the same state-code sequence `116, 110, 114, 44, 32, 84` with a one-step index shift, and land on the same code `84` — but the statement `same_trace_both` (`PvsNP/MainTableW5.lean:152`) compares the **handoff laps** `k = 14` / `k = 30`, first six states, not normal laps.

## 5. The DAG line

The space-time compiler turns a local update rule into a layered circuit. For the selector-constrained `BitTM` the nine-gate cell block is fixed: `cellDagGen_size` (nine gates) and `cellDagGen_value` (the block evaluates to the rule's output) (`PvsNP/CellDagFamily.lean:97`, `:122`). The limitation is a theorem: any two `BitTM`s have the same transition function (`nine_gates_only_one_rule`, `PvsNP/GateCountBound.lean:39`), so four-input rules are out of reach at nine gates (`four_input_needs_more`, `:74`). The `65536 - 256 = 65280` figure (`uncovered_count`, `:111`, with `card_ignoring_third : 2^8 = 256` at `:105`) is arithmetic — the shadow of `four_input_needs_more`, not an independent structural result, and the file's own docstring says "table count < 65536" is false.

For an arbitrary four-input Boolean rule the block grows to 106 gates: `sizeBound_four : sizeBound 4 = 106` (`PvsNP/GeneralLocalRule.lean:110`), correct for every rule and input (`anyRuleDag_ok`, `:162`). The full grid has `106 * t * (2t + 1)` gates (`fullDagGen_size`, `PvsNP/SpaceTimeDagGen.lean:224`), is well formed (`fullDagGen_wellformed`, `:292`), and satisfies `≤ 318 * t^2` (`dag_poly_size`, `PvsNP/DagEndToEnd.lean:52`) with slack `106t(t-1)` (`poly_size_slack`, `:62`). At `t = 1` the count is `318`, which is neither `27` nor `106` (`threeOneEight_ne_twentyseven`, `PvsNP/SpaceTimeDagGen.lean:337`; `threeOneEight_ne_oneTwoSix`, `PvsNP/DagEndToEnd.lean:156`).

Semantics, with the grain stated precisely. `dag_eval_agrees` (`PvsNP/DagEndToEnd.lean:84`) is cell-by-cell, but its subject is an **arbitrary four-input local rule**, not the Savitch machine: for every rule, time `t`, layer `1 ≤ l ≤ t` and cell `i < 2t+1`, reading gate 105 of cell `i` at layer `l` equals the model value. `dag_end_to_end` (`:103`) packages well-formedness, the size bound and that agreement.

The only machine→DAG result is in `PvsNP/SavitchDag.lean` (card A45), and its alignment grain is coarser: **bit vector (bit-by-bit readout) / block readout (a number) / state code**, explicitly *not* the machine's tape cell-by-cell (`SavitchDag.lean:8`–`:14`; the break is at "machine step semantics → local rule" — the 18-state `δ` decides what each step writes, so there is no single `f` sweeping the tape). Concretely: `savitchAsDag w` has `w` layers of `212 = 2 · 106` gates, so `(savitchAsDag 4).gates.length = 848 ≠ 424 = 106 · 4` and `212 ≠ 106`; `lap_dag_correct` proves that for `0 < w` and `k + 1 < 2^w - 1`, after the machine's `lapCostW w k` steps the state code is `127` and the block reads `some (k+1)`, and the DAG's bit vector decodes to the same `k+1`. Two constructions, same readout, different granularity. (v1's unqualified "row-by-row" is withdrawn: for the machine line there is no row-level theorem.)

Two caveats of this paper's own (not repository theorems). The 106-gate semantics is the four-input rule semantics; the 106-gate block is not claimed to refine the nine-gate `BitTM` block. And the polynomial bounds on the nine-gate line (`size_poly`, `PvsNP/PolySizeTheorem.lean:51`; `desc_poly`, `:106`; `eval_poly`, `:155`) are stated for that line and not transferred.

## 6. The three barriers

Reported in three tiers, by whether the conclusion depends on an unproved existence claim.

**Tier 1, unconditional.** `barrier_relativization : ∃ B, OracleP B ≠ OracleNP B` (`PvsNP/BarrierSummary.lean:45`) is `bgs_separation` (`PvsNP/Verifier.lean:75`), by diagonalization; the diagonalization lemma carries an explicit depth hypothesis (`exists_oracle_diag`, `PvsNP/QueryDiag.lean:237`), discharged in the unconditional instance. That is the BGS separation half. The second piece is `collapseFamily_not_relativizing : ¬ Relativizing collapseFamily` (`PvsNP/RelativizationAudit.lean:78`), resting on `not_relativizing_iff_exists_counterexample` (`:56`); it says the collapse family is not a relativizing family, i.e. equivalently that some oracle separates it — not more. What is **not** formalized: "no relativizing proof settles P vs NP". The repository has no definition of "relativizing proof", and `relativizing_ne_collapseFamily` (`:84`) says only that a relativizing statement is not the collapse family. The three-field record `RelativizationBarrier` (`PvsNP/RelativizationPackage.lean:37`; instance `relativizationBarrier`, `:49`) contains (i) the conditional collapse, (ii) `upspaceOracle` not being in the `algOracleBit` image, (iii) unboundedness of the native query family — **none of the three is a relativization statement**, and it is not a "barrier package" in the informal sense. Its scope statement is `main_scope : ¬ ∃ D, BoundedPresentation D` (`:59`), from `bounded_not_free` (`PvsNP/OraclePresentation.lean:44`) and `upspace_not_in_image` (`PvsNP/AlgImageUpspace.lean:166`). The third barrier then concerns algebrization, as recorded by `barrier_collapse_not_relativizing` (`PvsNP/BarrierSummary.lean:127`).

Natural proofs are unconditional in the narrow sense that their hypotheses are theorem hypotheses. `barrier_natural` (`PvsNP/BarrierSummary.lean:68`) gives density `≥ 2^(-c·m)` and complement `≤` half of it; `barrier_natural_codensity` gives the complement in the form `ε · 2^(2^m)` (`:81`). What replaces v1's "non-vacuity is proved": `not_vacuous` = `repair_satisfiable` (`PvsNP/NaturalFix.lean:95`) proves the hypothesis set is **satisfiable**, witnessed by `C ≡ univ`, where the density bound `2^(-cm) ≤ 1` is automatic — consistency, not evidence that the quantitative bound is useful. The largeness hypothesis is genuinely consumed (`headline_dedevacuated`, `PvsNP/NaturalFix.lean:60`; `headline_codensity`, `:82`). The Razborov–Rudich meta-theorem is not formalized; `no_natural_proof_for_Fast` is about one concrete property (`PvsNP/NaturalProofsPackage.lean:64`), with `not_large_general` the negative half for that family (`PvsNP/NaturalDensityA31.lean:116`).

**Tier 2, conditional.** `barrier_algebrization` concludes `¬ Algebrizing sepStatement` from the hypothesis that some oracle is both an algebraic-collapse witness and collapsing (`PvsNP/BarrierSummary.lean:114`); its dual concludes non-existence of such a world from algebrizability (`:121`). Underlying: `algebrization_barrier_of_alg_collapse_world` (`PvsNP/AlgBarrierConditional.lean:160`), `no_alg_collapse_of_algebrizing` (`:182`). `AlgCollapseWitness` (`:71`) requires `0 < nbits` — degenerate constant oracles are excluded on purpose. Both are implications; neither antecedent is proved.

**Tier 3, open.** `alg_collapse_world_exists : Prop` (`PvsNP/AlgBarrierConditional.lean:251`), with unrestricted shape `unrestricted_collapse_barrier` (`:257`) and the easy bridge `alg_collapse_world_exists_implies_unrestricted` (`:262`). Not assumed, not proved, not axiomatized. Image-shape constraints: every algebraic witness answers `false` on the empty string (`algCollapseWitness_nil_false`, `PvsNP/AlgCollapseWorld.lean:97`) and is supported on a single query length (`algCollapseWitness_single_length`, `:103`), so an oracle answering `true` at the empty string, or at two lengths, is excluded (`:110`, `:120`). The empty oracle is a witness (`emptyOracle_is_witness`, `:187`). Under neutrality the gap is exactly `P = NP` (`neutral_collapse_iff_P_eq_NP`, `:205`; `gap_weighs_exactly_P_eq_NP`, `:333`), which locates the difficulty rather than removing it.

## 7. Limitations and open problems

1. **`ReadsWithin` is an assumption** (`PvsNP/ReadSetBound.lean:84`), in all three fields. The `bound` field cannot be derived: no symbolic object for read offsets exists, so it is verified by evaluation (`:179`) and refuted for the toy (`:185`).
2. **The endpoint rewind has no closed form.** `corrected_general` is an **equality** (naive = corrected + `w + 2`), not an upper bound (`PvsNP/StepLedgerGap.lean:258`); the rewind premise fails at the endpoint (`:128`), so the segment is enumerated.
3. **`alg_collapse_world_exists` is open**; the structural counterexamples are partial. The reduction to `P = NP` needs `ImageOracleNeutral` (`PvsNP/AlgCollapseWorld.lean:202`), itself unproved, splitting into an oracle-simulation inclusion and a pairing-decoder construction.
4. **`Q24` and `Q18` are not unified.** Different machines (`PvsNP/SavitchBlockReset.lean:56`; `PvsNP/SavitchCombined.lean:55`); the checked separation is `codes_disjoint` (`3000` vs `< 160`, `PvsNP/Q24VsQ18.lean:158`) and non-injectivity of `collapse` (`:148`). Same main table, same formula `2^w - 2`, same state-code trace; numbers agree (`same_number_two_machines`, `:188`), terms do not (`21 + 22k`, `PvsNP/Q24Extra22.lean:101`).
5. **The space budget is not uniform in input length.** The refuted statement is `GapHSpaceReal` (`gapHSpaceReal_false_len1000`, `PvsNP/SavitchSpaceBudgetMono.lean:109`): at input length 1000 the budget `374` is below the 1000-cell initial configuration. `HSpace` (`PvsNP/SavitchSliceGapFinal.lean:51`) is a different definition and is not the refuted one.
6. **Counting is over the outline table, not over Lean declarations.** `PAPER_OUTLINE.md` §9 counts rows: 96 proved, 50 with premises, 2 definitions, 1 registered open, 149 rows total (the outline's own header said 53/14; a row recount gave 96/50, and the discrepancy is reported there). The generated audit `HEADLINES.md` counts differently — 41 files, 427 parsed headline rows. The two numbers are not comparable.
7. **Scope.** The natural-proof results are not Razborov–Rudich; the algebrization results are conditional; no statement here says `P ≠ NP` or that a barrier has been removed.

## 8. Reproducibility

Toolchain pinned by `lean-toolchain` to `leanprover/lean4:v4.35.0`; mathlib revision pinned by `lake-manifest.json`. Full build from a clean clone:

```
export PATH="$HOME/.elan/bin:$PATH"
lake build          # EXIT 0, 4432 jobs, at commit a0b9d9a
```

That count was verified at `a0b9d9a` (the commit that restored `DagCompile.lean`, previously imported but never tracked, so clean clones failed). The two commits after it add one file each and were checked per file:

```
lake env lean PvsNP/Q24VsQ18.lean   # EXIT 0
lake env lean PvsNP/CollapseExactD0Final.lean   # EXIT 0, 10 lines of axiom output
```

Axiom audit, stated accurately: eight of the cited files (`BarrierSummary`, `Collapse`, `QueryDiag`, `Relativization`, `SpaceSim`, `TqbfRoute`, `TuringMachine`, `Verifier`) contain **no** `#print axioms` command — v1's claim that "each cited file ends with `#print axioms`" was false, and its example grep returns nothing on `BarrierSummary.lean`. The audit points are (a) the 9430 `#print axioms` commands in `PvsNP/*.lean`, and (b) the generated table:

```
python3 tools/gen_headlines.py     # -> HEADLINES.md
```

which parses 427 headline rows from 41 files and reports the axiom column for each; every row is within `{propext, Classical.choice, Quot.sound}`, and none contains `sorryAx`. Individual checks print to stdout, e.g.

```
grep -n "#print axioms" PvsNP/AlgCollapseWorld.lean | head
lake env lean PvsNP/AlgCollapseWorld.lean
```

Name existence can be checked directly:

```
grep -n "theorem bgs_collapse " PvsNP/Collapse.lean    # :122
```

## Appendix A. Number table

| Number | Source | Meaning |
|---|---|---|
| 305 | `steps_bound_14`, `PvsNP/SavitchK14.lean:144` | `total24 14 ≤ 305 * 14^2` |
| 12 | `steps_poly_w5`, `PvsNP/CapstoneW5.lean:193`; `totalW5_one`, `:125` | quadratic ceiling; `totalW5 1 = 12` (tight only at `k = 1`) |
| 106 | `sizeBound_four`, `PvsNP/GeneralLocalRule.lean:110` | gates per cell, arbitrary four-input rule |
| 318 | `fullDagGen_size`, `PvsNP/SpaceTimeDagGen.lean:224` | `106 · 1 · 3 = 318` at `t = 1` |
| 15 / 31 | `cap_four`, `PvsNP/BlockCeiling.lean:444`; `cap_five`, `:445` | `2^4 - 1`, `2^5 - 1` (arithmetic, not evidence) |
| 11 | `scan_steps_eq_11`, `PvsNP/RewindInductive.lean:185` (needs `scanInv c`) | rewind length |
| 34 | `run34_C0`, `PvsNP/BandAnyWidth.lean:517` | steps per lap |
| 424 | `totalW5 31 = prefixCost 5 31` (`PvsNP/CapstoneW5.lean:66`) | **naive closed-form sum** |
| 417 | `totalW5Edge`, `PvsNP/CapstoneW5.lean:69`; `corrected_at_w5`, `PvsNP/StepLedgerGap.lean:264` | **measured** handoff cost, `= 404 + 13` — not an upper bound |
| 7 | `edge_gap`, `PvsNP/CapstoneW5.lean:178` | `424 - 417`, the formula's overcount |
| 14 / 30 | `capstone_k_le_14`, `PvsNP/SavitchK14.lean:130`; `capstone_w5`, `PvsNP/CapstoneW5.lean:113` | lap bounds from `2^w - 2` |
| 21 + 22k | `total_gap_vs_q18`, `PvsNP/Q24Extra22.lean:101` | Q24 excess over the Q18 prefix: one-off 21 + 22 per lap |
| 848 / 212 | `SavitchDag.lean:13` | DAG gates at `w = 4` vs `424`; per-layer gates vs `106` |

Supplementary: `713` (`PvsNP/SavitchK14.lean:148`), `404` (`PvsNP/CapstoneW5.lean:135`), `127`/`2003` (`PvsNP/BandAnyC.lean:359`, `:382`), `16` (`PvsNP/ParamBlockMachine.lean:182`), `3000`/`160` (`PvsNP/Q24VsQ18.lean:158`).

## References

- T. Baker, J. Gill and R. Solovay, "Relativizations of the P =? NP question", 1975.
- S. Cook, "The complexity of theorem-proving procedures", 1971.
- A. Razborov and S. Rudich, "Natural proofs", 1997.
- W. Savitch, "Relationships between nondeterministic and deterministic tape complexities", 1970.
- S. Aaronson and A. Wigderson, "Algebrization: a new barrier in complexity theory", 2009.
- Related mechanized work (for comparison, not formalized here): the Coq Cook–Levin formalization, the Isabelle AFP complexity entries, and the Lean/mathlib combinatorial libraries this development builds on (`lake-manifest.json`).
