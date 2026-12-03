# A Machine-Checked BGS-Style Collapse and Three Barrier Statements

Working draft (v1), 3 December 2026; revised in response to the adversarial audit (`AUDIT_paper_v1.md`).
Repository state: commit `77aaf4d`, toolchain `leanprover/lean4:v4.35.0`.
Citations are of the form `PvsNP/File.lean:line` and were re-grepped at `77aaf4d`. Two cited files, `PvsNP/Q24VsQ18.lean` and `PvsNP/SavitchDag.lean`, were added by that commit, so citations into them could not have been checked at the earlier baseline `3a66e0a`.

## Abstract

We report a Lean 4 formalization of four things: an unconditional inclusion `PSPACE ⊆ P^A` for an explicit self-delimiting code oracle `A`; a BGS-style collapse theorem, conditional on one named premise, concluding `∃ A, P^A = NP^A`; the opposite half of the BGS picture, `∃ B, P^B ≠ NP^B`, proved unconditionally; and formal statements about the three classical barriers - the BGS separation half for relativization (unconditional; the meta-statement that no relativizing proof settles the question is not formalized), natural proofs (quantitative density and codensity bounds under explicit hypotheses), and algebrization (conditional, with one registered open problem). We also describe a machine-level Savitch construction with exact step ledgers and width ceilings, and a DAG compilation with polynomial size and per-cell semantic agreement for the local-rule model, with the machine-to-DAG bridge stated at state-code and block-readout granularity. Nothing in this development proves `P ≠ NP`, separates the two classes in the unrelativized sense, or removes a barrier: every statement below either is unconditional, carries an explicit hypothesis, or is recorded as an open problem.

## 1. Introduction

The question whether `P = NP` is untouched by oracle constructions, but oracle constructions are where the subject's methodological constraints are sharpest. Baker, Gill and Solovay showed that there are oracles relative to which the two classes coincide and oracles relative to which they separate. Any proof technique that is insensitive to oracle attachment - relativizing techniques - therefore cannot settle the question in either direction. Later work identified two further barrier families: natural proofs, and algebrization. The three together delimit a large part of what present-day methods can and cannot do.

This paper is a report on a machine-checked development, not a new complexity-theoretic theorem. Its subject matter is what can be made explicit: informal barrier arguments quantify over "all proof techniques" and rarely write down their simulation overheads, while a proof assistant forces the quantifiers to be instantiated and the overheads to be counted. The result is narrower than the informal statements and more informative about where the content sits.

The contributions are the following, each tied to named declarations.

1. An unconditional inclusion `PSPACE ⊆ OracleP codeOracle2`, where `codeOracle2` is a self-delimiting code oracle (`pspace_subset_OracleP_unconditional_final`, `PvsNP/CollapseExactD0Final.lean:388`).
2. A conditional collapse: from a named slice-decider premise, an oracle world with `P^A = NP^A` (`bgs_collapse`, `PvsNP/Collapse.lean:122`; `exists_collapse_of_sliceGap`, `PvsNP/RelativizationBarrier.lean:182`).
3. The separation half, unconditionally: some oracle separates the classes (`bgs_separation`, `PvsNP/Verifier.lean:75`).
4. A relativization-barrier package assembled from three independently checked fields, plus the statement that the collapse family itself does not relativize (`relativizationBarrier`, `PvsNP/RelativizationPackage.lean:49`; `collapseFamily_not_relativizing`, `PvsNP/RelativizationAudit.lean:78`).
5. Quantitative natural-proof statements, with the largeness hypothesis actually consumed and a non-vacuity witness (`barrier_natural`, `PvsNP/BarrierSummary.lean:68`; `not_vacuous`, `PvsNP/NaturalFix.lean:95`).
6. Algebrization as a conditional statement, with the missing existence claim registered as a `def : Prop`, not postulated (`barrier_algebrization`, `PvsNP/BarrierSummary.lean:114`; `alg_collapse_world_exists`, `PvsNP/AlgBarrierConditional.lean:251`).
7. Two engineering lines that support the above: a Savitch machine with exact step counts and width ceilings (§4), and a space-time DAG compiler with polynomial size and semantic agreement (§5).

The boundaries matter as much as the contents. This development does not prove `P ≠ NP`, does not produce an unconditional collapse, and does not eliminate any barrier. The relativization barrier is formalized in the direction that is provable - the separation of some oracle world - while the collapse statement retains its hypothesis. The natural-proof material is a quantitative statement about a specific property family, not the Razborov-Rudich meta-theorem. The algebrization material is conditional; its antecedent is open.

## 2. Formal setup

Languages are sets of Boolean strings (`Language`, `PvsNP/TuringMachine.lean:25`). A machine is a record with finite state and tape alphabets, start, accept and reject states, a blank symbol, an input embedding, and a transition function `δ : Q → Γ → Q × Γ × Dir` (`TM`, `PvsNP/TuringMachine.lean:33`). A configuration stores the state and a tape zipper `(left, head, right)`, with `left` written nearest-cell-first (`Cfg`, `PvsNP/TuringMachine.lean:42`). `step` fixes halting configurations and otherwise applies `δ`; `run M n c` iterates `step` `n` times. Because the model is written out rather than borrowed, step counts are definitional and can be evaluated by the kernel.

A space decider packages a machine with an exponent: `SpaceDecider` carries `k`, `m`, `M : TM (Fin k) (Fin m)` and `d : ℕ` (`PvsNP/SpaceSim.lean:77`). Acceptance within a space bound is defined by running the machine for at most `configCount k m S` steps and checking that the space never exceeds `S`, so the bound is a genuine space bound rather than a time bound in disguise (`acceptsInSpace`, `PvsNP/SpaceSim.lean:64`). Then

`PSPACE := {L | ∃ s : SpaceDecider, ∀ x, x ∈ L ↔ acceptsInSpace s.M x (|x|^s.d + s.d) = true}`

(`PvsNP/SpaceSim.lean:130`). The polynomial space budget is thus part of the definition, not an assumption attached later.

Oracle machines extend the model with query, yes and no states and a write alphabet; `OracleP A` is the set of languages decided in time `p(|x|)` by such a machine with oracle `A` (`PvsNP/Relativization.lean:115`). The nondeterministic side is the verifier-slice form: `OracleNP A = OracleP A ∪ OracleNPSlice A`, where a language is in `OracleNPSlice A` if there are a verifier `W ∈ OracleP A` and a polynomial `q` such that `x ∈ L` iff some certificate `y` of length `q(|x|)` lies in `W` (`PvsNP/Relativization.lean:141`). This is weaker than the pairing form of `NP^A` and is the project-wide definition; all collapse statements here concern this definition.

For the DAG line, a `BitTM` is a one-bit local rule with a selector constraint: `δ c heq halt` must equal `if halt then c else if heq then !c else c` (`PvsNP/CellDagFamily.lean:61`). A `Dag` is a list of gates over a fixed gate alphabet with a backward-edge well-formedness predicate; evaluation is `evalList` over an input assignment.

## 3. The collapse theorem

### 3.1 Unconditional inclusion

The root of the development is

`pspace_subset_OracleP_unconditional_final : PSPACE ⊆ OracleP codeOracle2`
(`PvsNP/CollapseExactD0Final.lean:388`).

The oracle `codeOracle2` reads a string that self-delimits a machine, an input and a unary space budget, and answers whether that machine accepts that input within that budget (`PvsNP/CodeOracleRoute.lean:99`). Injectivity of the encoding is proved, so a query string determines its decoded data (`codeQuery_inj`, `PvsNP/CodeOracleRoute.lean:82`). The point of this oracle is that answering a query costs space polynomial in the query length, which keeps the oracle inside the simulation budget.

The route is exact query printing: to simulate a space decider inside `P^A` one must produce, at a prescribed time, the exact query the simulated machine would ask. The chain-configuration printer that emits the query is `chain_gen_exact`, stated with an explicit nonzero-symbol hypothesis (`PvsNP/CollapseExactD0Final.lean:240`). The exponents are then split by size, and each range is closed separately. The `d = 0` case, and together with it `d = 2`, form the obligation `ExactGapSmallD` (`PvsNP/CollapsePrinterExact.lean:83`), discharged by `ExactGapSmallD_final` (`PvsNP/CollapseExactD0Final.lean:384`); the budget-`1` printer behind the `d = 0` half is `printsExactQueryAt_const1` (`PvsNP/CollapseExactD0Final.lean:344`). The case `d = 1` is closed by `ExactGapD1` (`PvsNP/CollapsePrinterExact.lean:91`). The case `d ≥ 3` is closed independently and unconditionally by `printsExactQueryAt_big (hd : 3 ≤ s.d)` (`PvsNP/CollapseExactBigDSmall.lean:720`), packaged as `ExactGapBigD_uncond` (`PvsNP/CollapseExactBigDSmall.lean:752`). `pspace_subset_OracleP_of_smallD` (`PvsNP/CollapseExactBigDSmall.lean:760`) composes the remaining small-exponent obligation with the unconditional big-`d` half, and `pspace_subset_OracleP_unconditional_final` (`PvsNP/CollapseExactD0Final.lean:388`) is the unconditional root.

Two remarks. First, this is an inclusion, not an equality: it places all of `PSPACE` inside one relativized polynomial-time class. Second, no existence claim is assumed, and the axiom audit reports only `propext`, `Classical.choice` and `Quot.sound` (§8).

### 3.2 The premise

The collapse side is stated with respect to slices. For an oracle `A`, `SliceGapFor A` says that for every slice index `j` and every polynomial `q` there is a single oracle-free space decider with polynomial budget `|x|^s.d + s.d` that decides the corresponding slice language of `A` (`PvsNP/TqbfRoute.lean:130`). The machine-independent form used in the collapse proof is `UpspaceSliceGap`, the same statement with the slice language of the upspace oracle (`PvsNP/Collapse.lean:109`).

From that premise the development derives

`bgs_collapse (hSlice : UpspaceSliceGap) : ∃ A, OracleP A = OracleNP A`
(`PvsNP/Collapse.lean:122`).

The proof is short once the slice deciders exist: every language in `OracleNP A` is either already in `OracleP A` or is a slice, and the slice deciders put the slices back into `OracleP A`. The content of the theorem is therefore exactly the premise.

On `codeOracle2` the two halves of the implication separate cleanly. The `PSPACE` half is unconditional:

`pspace_subset_OracleNP_codeOracle2 : PSPACE ⊆ OracleNP codeOracle2`
(`PvsNP/RelativizationBarrier.lean:172`),

obtained by injecting the unconditional inclusion of §3.1 into the first summand of `OracleNP`. The general assembly step is `oracleNP_eq_oracleP_of_sliceGap`, which takes a slice premise and an inclusion `PSPACE ⊆ OracleP A` and concludes `OracleNP A = OracleP A` (`PvsNP/RelativizationBarrier.lean:163`). Specializing it yields

`oracleP_eq_oracleNP_codeOracle2_of_sliceGap (h : SliceGapFor codeOracle2) : OracleP codeOracle2 = OracleNP codeOracle2`
(`PvsNP/RelativizationBarrier.lean:177`),

and hence `exists_collapse_of_sliceGap` (`PvsNP/RelativizationBarrier.lean:182`). The contrapositive is also recorded, but adds no content: if no oracle collapses then the slice premise fails at `codeOracle2` (`not_sliceGapFor_codeOracle2_of_no_collapse`, `PvsNP/RelativizationBarrier.lean:188`).

The only place where the unconditional half meets the conditional half is the equivalence

`sliceGapFor_iff_collapse_codeOracle2_of_spaceInterp (hSI : SpaceInterp codeOracle2) (hrel : RelativeDecidersInP codeOracle2) : SliceGapFor codeOracle2 ↔ OracleP codeOracle2 = OracleNP codeOracle2`
(`PvsNP/SliceGapProbe.lean:247`).

Its forward direction is the collapse above; its backward direction needs two machine-level bricks, a space interpretation and a relativized-decider closure, neither of which is proved in the repository. The one-directional chain that avoids them is also available and is stated as a conjunction of four consequences of the slice premise (`forward_chain_of_sliceGap`, `PvsNP/SliceGapProbe.lean:258`). The honest summary: one direction is unconditional at one end and conditional at the other; the converse needs two further premises.

## 4. The Savitch machine line

The engineering line builds a concrete machine whose counter block is `w` bits wide, and proves exact lap counts. The counter is stored as a block of `w` bits on the tape; reading the block decodes it as a number, and incrementing it wraps modulo `2^w`. The arithmetic layer is independent of the machine: `wrap_at_cap` states that a full block wraps to zero for every positive width (`PvsNP/BlockWrap.lean:58`); `not_saturating` states that the wrap is a genuine wrap and not a saturation (`PvsNP/BlockWrap.lean:75`); `wrap_periodic` gives period `2^w` (`PvsNP/BlockWrap.lean:90`). The bridge to the machine is `readout_eq_wrap`, which identifies the machine's block readout with `wrap w m` under `m + 1 < 2^w` (`PvsNP/BlockWrapMachine.lean:89`), together with `machine_at_cap`, the statement that lap `2^w` reads zero (`PvsNP/BlockWrapMachine.lean:105`), and `machine_not_saturating` (`PvsNP/BlockWrapMachine.lean:117`).

Two ceilings are proved for arbitrary width. `end_lap_fails_general (w) (hw : 0 < w) : ¬ LapCloseable w (2^w - 1)` says the top lap does not close: the run ends in a rejecting state that is a fixed point (`PvsNP/BlockCeiling.lean:304`, with the machine-level rejection lemma `run_top_lap_rej`, `PvsNP/BlockCeiling.lean:258`). `penultimate_general (w) (hw : 0 < w) : ¬ LapCloseable w (2^w - 2)` says the lap before it also fails, because the block it would write is the all-ones block (`PvsNP/MainTableTrace.lean:290`). Here `LapCloseable w k` abbreviates the equation `run (lapCostW w k) (startKw w k) = startKw w (k+1)` (`PvsNP/Round15Stuck.lean:62`). Consequently the largest counter value the machine can reach is `2^w - 2` (`run_prefix` needs `m ≤ 2^w - 2`, `PvsNP/SavitchFullLedger.lean:61`), while the last lap that closes normally is `k = 2^w - 3`: `lap_closed` requires `k + 1 < 2^w - 1` (`PvsNP/SavitchLapClosed.lean:327`). Both `2^w - 2` and `2^w - 1` are excluded by theorem rather than by observation. The readout itself is not at fault: `top_read_general` shows that the all-ones block reads back correctly and that `2^w` reads as zero (`PvsNP/BlockCeiling.lean:328`).

The four-bit capstone is `savitch_capstone`, with premises `0 < w`, `w = 4`, `k + 1 < 2^w - 1` and a band precondition, concluding that the machine returns to state `127`, that the written block reads `some k`, and that the step count equals `221 + prefixCost 4 k + 22k` (`PvsNP/SavitchCapstone.lean:123`). `capstone_k_le_14` weakens the hypothesis to `k + 1 < 2^w`, i.e. `k ≤ 14` (`PvsNP/SavitchK14.lean:130`), and `steps_bound_14` gives `total24 14 ≤ 305 * 14^2` (`PvsNP/SavitchK14.lean:144`), with the exact value `total24 14 = 713` (`PvsNP/SavitchK14.lean:148`). Small cases are evaluated: `total24 1 = 255`, `total24 2 = 289`, `total24 3 = 325` (`PvsNP/SavitchBlockReset.lean:175`, `:176`, `:177`). On the parametric machine `realTM18b` the laps `k ≤ 13` at width `4` are covered by `w4_normal_laps : ∀ k : Fin 14, LapCloseable 4 k.1` (`PvsNP/Round15Stuck.lean:213`); note that `LapCloseable` is defined on `realTM18b` (`PvsNP/Round15Stuck.lean:62`), so this is not evidence about the `realTM24` capstone above: the `Q24`-side counterpart is `RealLap` (`PvsNP/Round15Stuck.lean:66`) with `realLap_14` (`PvsNP/Round15Stuck.lean:138`). The number `14` is the same on both sides, the machines are not.

The five-bit capstone is `capstone_w5 (k) (hk : k ≤ 30)`, concluding state `127`, block `some k`, and a step count equal to the sum of the per-lap costs (`PvsNP/CapstoneW5.lean:113`). It is tight in the constant: `totalW5 1 = 12` (`PvsNP/CapstoneW5.lean:125`) and `steps_poly_w5 : totalW5 k ≤ 12 * k^2` for `1 ≤ k` (`PvsNP/CapstoneW5.lean:193`). The ledger near the ceiling is recorded in two pieces, not as an upper bound. The measured handoff to lap `31` is `totalW5Edge = 417` (`PvsNP/CapstoneW5.lean:69`), decomposing as `totalW5 30 + 13 = 404 + 13` (`totalW5 30 = 404`, `PvsNP/CapstoneW5.lean:135`); the closed-form lap sum `totalW5 31` gives `424`, and the two differ by `7 = 424 - 417` (`naive_ne_actual`, `PvsNP/StepLedgerGap.lean:215`; `gap_is_seven`, `PvsNP/StepLedgerGap.lean:218`). So `417` is what the machine actually spends on the handoff, and `424` is the naive sum that overcounts it by `7`: the endpoint lap has no closed form. All thirty normal laps are covered by `w5_normal_laps : ∀ k : Fin 30, LapCloseable 5 k.1` (`PvsNP/Round15Stuck.lean:218`), and the machine does reach the thirty-first lap (`w5_all_thirty_laps`, `PvsNP/Round15Stuck.lean:190`).

The step ledger at the endpoint is decomposed rather than merely measured. `ledger_424` states `prefixCost 5 31 = 417 + (trailOnesW 5 31 + 1) + 1` (`PvsNP/StepLedgerGap.lean:208`), `gap_decompose` splits the difference into named segments (`PvsNP/StepLedgerGap.lean:191`), and `gap_is_seven` records `424 - 417 = 7` (`PvsNP/StepLedgerGap.lean:218`). What is not available is a closed form for the rewind segment: `endpoint_rewind_premise_fails` mechanically refutes the hypothesis under which the rewind would have a uniform description at the endpoint, because the head is on a blank there (`PvsNP/StepLedgerGap.lean:128`). What is general is only the corrected split, an equality rather than a bound: `corrected_general` states `prefixCost w (2^w - 1) = (prefixCost w (2^w - 2) + (w + 8)) + (w + 2)` (`PvsNP/StepLedgerGap.lean:258`).

The tape-side precondition is `BandOK`, a conjunction of a width lower bound and a non-blank rewind corridor (`PvsNP/BandPrecondition.lean:63`). It holds for the main configuration (`band_ok_main`, `PvsNP/BandPrecondition.lean:73`) and fails for the five-cell toy, where the lap breaks (`band_precondition_needed`, `PvsNP/BandPrecondition.lean:79`; `band_not_ok_breaks`, `PvsNP/BandSuffices.lean:172`). Minimal width is eleven (`min_band_width`, `PvsNP/BandPrecondition.lean:144`), and the rewind is exactly eleven steps by structural induction rather than by evaluation (`scan_steps_eq_11`, `PvsNP/RewindInductive.lean:185`). Sufficiency for arbitrary band length is proved with the band precondition plus an end-of-lap checkpoint (`suffices_any_c`, `PvsNP/BandAnyC.lean:282`), and the naive version without the checkpoint is refuted (`suffices_any_c_false`, `PvsNP/BandAnyC.lean:328`). More sharply, band readout alone cannot determine the phase: two configurations with the same band contents but phase codes `127` and `2003` are distinguished by nothing on the band (`band_only_impossible`, `PvsNP/BandAnyC.lean:359`; `num_127_ne_2003`, `PvsNP/BandAnyC.lean:382`). A single lap takes 34 steps (`run34_C0`, `PvsNP/BandAnyWidth.lean:517`), and arbitrary band lengths `w ≥ 11` support one lap and then `k` laps (`halts_any_w`, `PvsNP/BandAnyWidth.lean:596`; `lap_chain_any_w`, `PvsNP/BandAnyWidth.lean:609`).

The read-set route is where the line becomes parametric. `ReadsWithin` is a hypothesis, not a theorem: it asserts that every read in a lap stays within offset ten (`PvsNP/ReadSetBound.lean:84`), and §7 records that this is false in general (it holds only for `w ≤ 10`). From it follow the band precondition (`band_ok_follows`, `PvsNP/ReadSetBound.lean:123`) and arbitrary width (`arbitrary_width_full`, `PvsNP/ReadSetBound.lean:160`, under its hypothesis `18 ≤ w`). For the concrete machine the bound is established by evaluation, `read_max_cLap : listMax (lapReads cLap) = 10` (`PvsNP/ReadSetBound.lean:179`), and the toy configuration gives the counterexample value eleven (`read_max_sLap`, `PvsNP/ReadSetBound.lean:185`).

Two widths agree in number but not in term. The four-bit capstone lives on `realTM24 : TM Q24 Alph`, with `Q24` a hardwired sum type (`PvsNP/SavitchBlockReset.lean:56`); the five-bit capstone and the parametric theorem live on `realTM18b : TM Q18 Alph`, where `Q18 = Fin 160` (`PvsNP/SavitchCombined.lean:55`). The state spaces differ in cardinality, `421 ≠ 160`, and the canonical map `Q24 → Q18` is not injective (`collapse_not_injective`, `PvsNP/Q24VsQ18.lean:148`), because the write-back and reset phases have no counterpart in `Q18`. What does hold is a one-step simulation of the base segment: the inclusion `Q18 → Q24` commutes with the transition for every state except `127`, the lap seam, where `Q24` inserts its write-back phase (`lift_commutes`, `PvsNP/Q24VsQ18.lean:78`; `lift_diverges`, `PvsNP/Q24VsQ18.lean:86`). The parametric `one_lap_w` (`PvsNP/ParamBlockMachine.lean:93`) is therefore a theorem about `realTM18b`: it matches the five-bit line exactly (`one_lap_w5`, `:108`) and the four-bit bound only numerically, through `14 = 2^4 - 2` (`:193`). The two ceilings differ by one bit, `30 - 14 = 16` (`:182`, `:185`), and both lines traverse the same state-code sequence `116, 110, 114, 44, 32, 84` with a one-step index shift (`PvsNP/MainTableW5.lean:152`).

## 5. The DAG line

The space-time DAG compiler turns a local update rule into a layered circuit. For the selector-constrained `BitTM`, the nine-gate cell block is fixed: `cellDagGen_size` records nine gates and `cellDagGen_value` proves that the block evaluates to the rule's output (`PvsNP/CellDagFamily.lean:97`, `:122`). The limitation is a theorem: any two `BitTM`s have the same transition function (`nine_gates_only_one_rule`, `PvsNP/GateCountBound.lean:39`). Four-input rules are out of reach at nine gates (`four_input_needs_more`, `PvsNP/GateCountBound.lean:74`), with `65536 - 256 = 65280` uncovered functions (`uncovered_count`, `PvsNP/GateCountBound.lean:111`).

For an arbitrary four-input Boolean rule the block grows to 106 gates: `sizeBound_four : sizeBound 4 = 106` (`PvsNP/GeneralLocalRule.lean:110`), and the construction is correct for every rule and every input (`anyRuleDag_ok`, `PvsNP/GeneralLocalRule.lean:162`). The full grid has `106 * t * (2t + 1)` gates (`fullDagGen_size`, `PvsNP/SpaceTimeDagGen.lean:224`), is well formed (`fullDagGen_wellformed`, `PvsNP/SpaceTimeDagGen.lean:292`), and satisfies the polynomial bound `≤ 318 * t^2` (`dag_poly_size`, `PvsNP/DagEndToEnd.lean:52`), with explicit slack `318t^2 - 106t(2t+1) = 106t(t-1)` (`poly_size_slack`, `PvsNP/DagEndToEnd.lean:62`). At `t = 1` the count is `318`, which is neither `27` nor `106` (`threeOneEight_ne_twentyseven`, `PvsNP/SpaceTimeDagGen.lean:337`; `threeOneEight_ne_oneTwoSix`, `PvsNP/DagEndToEnd.lean:156`).

Semantics is checked cell by cell, but only for the local-rule model, and the machine-to-DAG bridge is coarser. For an arbitrary four-input rule, `dag_eval_agrees` states that for every rule, every time `t`, every layer `1 ≤ l ≤ t` and every cell `i < 2t+1`, evaluating the whole DAG and reading gate 105 of cell `i` at layer `l` gives the model value of that cell (`PvsNP/DagEndToEnd.lean:84`). The end-to-end theorem packages well-formedness, the size bound and the semantic agreement in one statement (`dag_end_to_end`, `PvsNP/DagEndToEnd.lean:103`).

The machine-to-DAG bridge for the Savitch machine (`savitchAsDag`, `PvsNP/SavitchDag.lean`) is finer than a block read but coarser than a cell grid. One step of the machine has now been localised to a three-input rule: `step_local` decomposes a step into `(nextState, position + dirOff, written symbol)` and proves every other cell keeps its read (`PvsNP/SavitchCellStep.lean:297`), and `cellDag_agrees` matches one DAG gate to the read of a cell one step later (`PvsNP/SavitchCellStep.lean:400`). Two limits remain. First, tape length is not invariant: on a concrete configuration one step grows the tape from `1` to `2` cells (`tape_len_not_invariant`, `PvsNP/SavitchCellStep.lean:489`; `tape_grows`, `:476`; `tape_before`, `:483`), so no fixed cell grid spans a whole run. Second, the published bridge `lap_dag_correct` (`PvsNP/SavitchDag.lean:423`) is aligned at the granularity of the state code `127` and the block readout `some (k+1)`, not cell by cell (`PvsNP/SavitchDag.lean:18`); its size constant is `212` gates per layer (`212 != 106`; `(savitchAsDag 4).gates.length = 848 != 424`).

Two caveats are recorded in the development. First, the cell semantics used by this line is the four-input rule semantics, and the paper does not claim that the 106-gate block refines the nine-gate block of the `BitTM` line: the two are different constructions with different signatures. Second, the polynomial bounds on the nine-gate line (`size_poly`, `PvsNP/PolySizeTheorem.lean:51`; `desc_poly`, `PvsNP/PolySizeTheorem.lean:106`; `eval_poly`, `PvsNP/PolySizeTheorem.lean:155`) are stated for that line and are not transferred to the 106-gate construction.

## 6. The three barriers

The barriers are reported in three tiers: unconditional, conditional, and open. The tiering is not rhetorical; it corresponds to whether the conclusion depends on an unproved existence claim.

**Tier 1, unconditional.** What is formalized here is the *separation half* of the relativization picture, not the meta-theorem. `barrier_relativization : ∃ B, OracleP B ≠ OracleNP B` (`PvsNP/BarrierSummary.lean:45`) is proved by the diagonalization behind `bgs_separation` (`PvsNP/Verifier.lean:75`). The library does **not** formalize the statement "no relativizing proof can settle `P` versus `NP`": `bgs_separation` is an existence separation in one world, and the docstring says so (`PvsNP/BarrierSummary.lean:40`). The "barrier package" `RelativizationBarrier` is a record whose three fields are a conditional collapse, non-membership of the upspace oracle in the image of the bit-encoding, and unboundedness of the native query family - none of them is a relativization statement (`PvsNP/RelativizationPackage.lean:37`; `relativizationBarrier`, `:49`). What the package can state at the proposition level is that the collapse family is not relativizing, which is equivalent to the separation half (`collapseFamily_not_relativizing`, `PvsNP/RelativizationAudit.lean:78`; `collapseFamily_not_relativizing_iff`, `PvsNP/RelativizationAudit.lean:69`), and it is this equivalence, not a meta-theorem, that forces the third barrier to be about algebrization (`barrier_collapse_not_relativizing`, `PvsNP/BarrierSummary.lean:127`).

The diagonalization lemma carries an explicit depth hypothesis on the machines being diagonalized (`exists_oracle_diag`, `PvsNP/QueryDiag.lean:237`); the unconditional theorem is the instance where that hypothesis is discharged. Its scope statement is `main_scope : ¬ ∃ D, BoundedPresentation D` (`PvsNP/RelativizationPackage.lean:59`), supported by `bounded_not_free` (`PvsNP/OraclePresentation.lean:44`) and `upspace_not_in_image` (`PvsNP/AlgImageUpspace.lean:166`).

The natural-proof material is also unconditional in the narrow sense that its hypotheses are theorem hypotheses, not open existence claims. `barrier_natural` states that for a property family with a large layer, a small-DAG test bound, an indistinguishability condition and a non-emptiness condition, the density of the layer is at least `2^(-c·m)` and its complement is at most half that (`PvsNP/BarrierSummary.lean:68`). `barrier_natural_codensity` states the complement bound in the form `ε · 2^(2^m)` (`PvsNP/BarrierSummary.lean:81`). Non-vacuity is proved, not asserted: `barrier_natural_not_vacuous` exhibits a property family satisfying the hypothesis set (`PvsNP/BarrierSummary.lean:92`; `not_vacuous`, `PvsNP/NaturalFix.lean:95`), and the largeness hypothesis is genuinely consumed in the density estimate (`headline_dedevacuated`, `PvsNP/NaturalFix.lean:60`; `headline_codensity`, `PvsNP/NaturalFix.lean:82`). What is not formalized is the Razborov-Rudich meta-theorem in the form "no natural proof exists"; the repository proves a quantitative statement about a specified family, and `no_natural_proof_for_Fast` is a statement about one concrete property (`PvsNP/NaturalProofsPackage.lean:64`), with `not_large_general` supplying the negative half for that family (`PvsNP/NaturalDensityA31.lean:116`).

**Tier 2, conditional.** Algebrization is conditional on the existence of an algebraic collapse world. `barrier_algebrization` concludes `¬ Algebrizing sepStatement` from the hypothesis that some oracle is both an algebraic-collapse witness and collapsing (`PvsNP/BarrierSummary.lean:114`); its dual concludes the non-existence of any such world from algebrizability of the separation statement (`barrier_algebrization_dual`, `PvsNP/BarrierSummary.lean:121`). The underlying implications are `algebrization_barrier_of_alg_collapse_world` (`PvsNP/AlgBarrierConditional.lean:160`) and `no_alg_collapse_of_algebrizing` (`PvsNP/AlgBarrierConditional.lean:182`). The witness predicate is `AlgCollapseWitness` (`PvsNP/AlgBarrierConditional.lean:71`). Both theorems are implications; neither antecedent is proved.

**Tier 3, open.** The antecedent is registered as a proposition, not postulated: `alg_collapse_world_exists : Prop` (`PvsNP/AlgBarrierConditional.lean:251`), together with its unrestricted shape `unrestricted_collapse_barrier` (`PvsNP/AlgBarrierConditional.lean:257`). The repository neither assumes it, nor states it as a theorem, nor adds it as an axiom. A bridge in the easy direction is recorded for orientation (`alg_collapse_world_exists_implies_unrestricted`, `PvsNP/AlgBarrierConditional.lean:262`). Work on the shape of the image has produced constraints rather than a proof: every algebraic witness answers `false` on the empty string (`algCollapseWitness_nil_false`, `PvsNP/AlgCollapseWorld.lean:97`) and is supported on a single query length (`algCollapseWitness_single_length`, `PvsNP/AlgCollapseWorld.lean:103`), so an oracle that answers `true` on the empty string, or on two different lengths, is excluded (`not_algCollapseWitness_of_nil_true`, `PvsNP/AlgCollapseWorld.lean:110`; `not_algCollapseWitness_of_true_two_lengths`, `PvsNP/AlgCollapseWorld.lean:120`). The empty oracle is a witness (`emptyOracle_is_witness`, `PvsNP/AlgCollapseWorld.lean:187`). Under a neutrality hypothesis the gap is exactly `P = NP` (`neutral_collapse_iff_P_eq_NP`, `PvsNP/AlgCollapseWorld.lean:205`; `gap_weighs_exactly_P_eq_NP`, `PvsNP/AlgCollapseWorld.lean:333`), which locates the difficulty rather than removing it.

## 7. Limitations and open problems

1. **`ReadsWithin` is an assumption, and its general form is false.** The structure `ReadsWithin` (`PvsNP/ReadSetBound.lean:84`) postulates that a lap reads no cell beyond offset ten, with three fields (`bound`, `blank0`, `corridor`). It is not derivable from the machine definition. For the concrete `w = 4` machine the offset is ten by evaluation (`PvsNP/ReadSetBound.lean:179`) and the toy gives eleven (`PvsNP/ReadSetBound.lean:185`); more sharply, the parameterised read offset `offW` satisfies `offW 11 1023 = 11 > 10`, so offset ten already fails at `w = 11` (`counter_value`, `PvsNP/ReadsWithinTheorem.lean:162`; `counter_not_within`, `PvsNP/ReadsWithinTheorem.lean:183`). What is proved is the restricted statement: for every legal `(w,k)` with `w ≤ 10` the offset is `≤ 10` (exhaustive `decide`, tight at `w = 10`, `within_ten_of_w_le_ten`, `PvsNP/ReadsWithinTheorem.lean:197`), and in general `offW w k ≤ 2w + 13` (`offW_le_two_mul_add_thirteen`, `PvsNP/ReadsWithinTheorem.lean:141`), so a band of `2w + 14` cells turns the hypothesis into a theorem for all `w` (`assumption_replaced_by_wider_band`, `PvsNP/ReadsWithinTheorem.lean:148`). A machine-level structural proof for the fixed offset ten, at every `w`, does not exist.

2. **The endpoint rewind has no closed form.** The seven-step gap at the five-bit endpoint is decomposed (`PvsNP/StepLedgerGap.lean:191`, `:208`, `:218`), but the rewind premise fails there (`PvsNP/StepLedgerGap.lean:128`), so the segment is enumerated rather than computed. `corrected_general` gives an equality for the split, not a closed form for the endpoint segment (`PvsNP/StepLedgerGap.lean:258`).

3. **`alg_collapse_world_exists` is open, and its structural counterexamples are partial.** The image constraints of §6 do not decide the existence question. The reduction to `P = NP` holds only under the neutrality hypothesis `ImageOracleNeutral` (`PvsNP/AlgCollapseWorld.lean:202`), which is itself unproved and splits into two older open obligations: an oracle-simulation inclusion and a pairing-decoder construction.

4. **`Q24` and `Q18` are not unified.** The four-bit capstone is proved on a hardwired machine with 24-state type `Q24` (`PvsNP/SavitchBlockReset.lean:56`); the five-bit capstone and the parametric theorem are proved on `realTM18b` with `Q18 = Fin 160` (`PvsNP/SavitchCombined.lean:55`). The cardinalities differ, `421 ≠ 160`, and the one-step agreement between the two machines stops at the lap seam (`PvsNP/Q24VsQ18.lean:78`, `:86`, `:148`). The numerical bounds agree through the formula `2^w - 2` (`PvsNP/ParamBlockMachine.lean:193`, `:196`), but the terms do not. This is a statement about two developments, not about one machine with a width parameter.

5. **The space budget is not uniform in the input length.** The naive bound `HSpace` is false as stated: for an input of length 1000 the budget `374` is smaller than the initial configuration's 1000 cells (`gapHSpaceReal_false_len1000`, `PvsNP/SavitchSpaceBudgetMono.lean:109`). Input-indexed variants are used instead.

6. **Counting is at the level of the outline table.** The count of unconditional results is 96, with 50 entries carrying explicit hypotheses, 2 definitions and 1 registered open problem, over 149 rows. The outline's earlier header said 53 unconditional and 14 conditional; a row-level recount changed the numbers, and the discrepancy is reported. Three later commits add theorems not yet folded in, so 96 is a floor.

7. **Scope of the barrier statements.** The natural-proof results are not the Razborov-Rudich meta-theorem, and the algebrization results are not unconditional. No statement in this paper says that `P ≠ NP` or that a barrier has been removed.

## 8. Reproducibility

The repository builds with Lake. From the repository root:

```
export PATH="$HOME/.elan/bin:$PATH"
lake build
```

The toolchain is pinned in `lean-toolchain` to `leanprover/lean4:v4.35.0`. Individual files can be checked with `lake env lean PvsNP/File.lean`; each cited file ends with `#print axioms` commands, so the axiom set is printed on every check. The command

```
grep -n "#print axioms" PvsNP/BarrierSummary.lean PvsNP/AlgCollapseWorld.lean
```

lists the audit points, and the expected output is `[propext, Classical.choice, Quot.sound]` for each declaration; a `sorryAx` or a user-declared axiom would be a failure. For this draft we re-ran four representative files at the audited tree - `PvsNP/CollapseExactD0Final.lean` (the inclusion), `PvsNP/BarrierSummary.lean` (the barrier summary), `PvsNP/ParamBlockMachine.lean` (the parametric machine) and `PvsNP/DagEndToEnd.lean` (the DAG end-to-end theorem) - and all four exited zero with axiom sets contained in `{propext, Classical.choice, Quot.sound}`. The full `lake build` is reported as exiting zero in the per-card logs at this commit; it was not re-run here.

Name existence can be checked directly, for example with `grep -n "theorem bgs_collapse " PvsNP/Collapse.lean`.

## Appendix A. Number table

Each entry is the theorem or definition that fixes the number in the development.

| Number | Source | Meaning |
|---|---|---|
| 305 | `steps_bound_14`, `PvsNP/SavitchK14.lean:144` | `total24 14 ≤ 305 * 14^2` |
| 12 | `steps_poly_w5`, `PvsNP/CapstoneW5.lean:193`; `totalW5_one`, `PvsNP/CapstoneW5.lean:125` | `totalW5 k ≤ 12 * k^2`, with `totalW5 1 = 12` |
| 106 | `sizeBound_four`, `PvsNP/GeneralLocalRule.lean:110` | gates per cell for an arbitrary four-input rule |
| 318 | `fullDagGen_size`, `PvsNP/SpaceTimeDagGen.lean:224`; `threeOneEight_ne_twentyseven`, `PvsNP/SpaceTimeDagGen.lean:337` | `106 * 1 * (2*1+1) = 318` at `t = 1` |
| 15 | `cap_four`, `PvsNP/BlockCeiling.lean:444` | `2^4 - 1`, the four-bit all-ones block |
| 31 | `cap_five`, `PvsNP/BlockCeiling.lean:445` | `2^5 - 1`, the five-bit all-ones block |
| 11 | `scan_steps_eq_11`, `PvsNP/RewindInductive.lean:185`; `min_band_width`, `PvsNP/BandPrecondition.lean:144` | rewind length and minimal non-blank band width |
| 34 | `run34_C0`, `PvsNP/BandAnyWidth.lean:517` | steps per lap of the four-bit machine |
| 424 | `ledger_424`, `PvsNP/StepLedgerGap.lean:208` | closed-form (naive) lap sum `prefixCost 5 31`, split as `417 + (trailOnesW 5 31 + 1) + 1`; overcounts the handoff by `7` |
| 417 | `totalW5Edge`, `PvsNP/CapstoneW5.lean:69` | measured handoff to lap `31`, equal to `prefixCost 5 30 + 13 = 404 + 13` (not an upper bound) |
| 7 | `gap_is_seven`, `PvsNP/StepLedgerGap.lean:218` | `424 - 417` |
| 14 | `capstone_k_le_14`, `PvsNP/SavitchK14.lean:130` | four-bit lap bound `k ≤ 14` |
| 30 | `capstone_w5`, `PvsNP/CapstoneW5.lean:113` | five-bit lap bound `k ≤ 30` |
| `11 ≠ 10` | `counter_value`, `PvsNP/ReadsWithinTheorem.lean:162`; `counter_not_within`, `PvsNP/ReadsWithinTheorem.lean:183` | the offset-ten read bound fails at `w = 11` (`offW 11 1023 = 11 > 10`); it holds for every legal `(w,k)` with `w ≤ 10` (`within_ten_of_w_le_ten`, `PvsNP/ReadsWithinTheorem.lean:197`) |
| `2 ≠ 1` | `tape_len_not_invariant`, `PvsNP/SavitchCellStep.lean:489`; `tape_grows`, `PvsNP/SavitchCellStep.lean:476`; `tape_before`, `PvsNP/SavitchCellStep.lean:483` | tape length is not invariant: one step grows the concrete configuration from `1` to `2` cells (the file header still reads `3 ≠ 2`; the machine-checked value is `2 ≠ 1`) |

Supplementary numbers used in the text: `713` (`steps_14_exact`, `PvsNP/SavitchK14.lean:148`), `404` (`totalW5_thirty`, `PvsNP/CapstoneW5.lean:135`), `127` and `2003` (`band_only_impossible`, `PvsNP/BandAnyC.lean:359`; `num_127_ne_2003`, `PvsNP/BandAnyC.lean:382`), and `16` (`gap_w4`, `PvsNP/ParamBlockMachine.lean:182`).

## References

- T. Baker, J. Gill and R. Solovay, "Relativizations of the P =? NP question", 1975.
- S. Cook, "The complexity of theorem-proving procedures", 1971.
- A. Razborov and S. Rudich, "Natural proofs", 1997.
- W. Savitch, "Relationships between nondeterministic and deterministic tape complexities", 1970.
- S. Aaronson and A. Wigderson, "Algebrization: a new barrier in complexity theory", 2009.

## Changelog (P6)

Revision in response to `AUDIT_paper_v1.md`. Fatal items: `6 → 0`. Each line is "old claim → new claim (section)".

1. Header claimed citations were grep-checked at `3a66e0a`, but `Q24VsQ18.lean` / `SavitchDag.lean` did not exist there → baseline moved to `77aaf4d` with that fact stated (header).
2. `d ≥ 3` was attributed to `printsExactQueryAt_const1`, the `d = 0` printer → split by exponent: `d = 0,2` by `ExactGapSmallD`, `d = 1` by `ExactGapD1`, `d ≥ 3` independently and unconditionally by `printsExactQueryAt_big` / `ExactGapBigD_uncond`, composed by `pspace_subset_OracleP_of_smallD` (§3.1).
3. Q18's fourteen laps `w4_normal_laps` were cited as evidence for the Q24 capstone → re-labelled: `LapCloseable` / `w4_normal_laps` live on `realTM18b`, the Q24 counterpart is `RealLap` / `realLap_14`; same number `14`, different machine (§4).
4. "usable lap counts are `k ≤ 2^w - 2`", contradicting the previous sentence → largest reachable counter value `2^w - 2`, last normally closing lap `k = 2^w - 3`, and both `2^w - 2` and `2^w - 1` excluded by theorem (§4).
5. `417` was called a "refined upper bound" with the actual run "seven steps longer" → `417` is the measured handoff (`404 + 13`), `424` is the naive closed-form sum that overcounts by `7`; the endpoint lap has no closed form (§4, §7.2, Appendix A).
6. "The relativization barrier is the separation of some oracle world" → the paper now says it formalizes the BGS *separation half* and the non-relativization of the collapse family, and does **not** formalize the meta-statement; the three `RelativizationBarrier` fields contain no relativization statement (abstract, §6).

Also adjusted for consistency: abstract "separates the two classes" → "in the unrelativized sense"; abstract "row-by-row semantic agreement" → per-cell for the local-rule model with the machine-to-DAG bridge at state-code / block-readout granularity (§5). Stale statements refreshed: §7.1 records that offset ten fails at `w = 11` (`11 ≠ 10`) and holds only for `w ≤ 10`, with the general bound `offW ≤ 2w + 13` (L15ak); §5 records A46's single-step localisation (`step_local`, `cellDag_agrees`) together with non-invariance of tape length (`2 ≠ 1`). No claim is made that all Savitch control edges are closed: per `OPEN_GAPS.md` three edge groups remain open.
