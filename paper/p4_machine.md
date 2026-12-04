# Constructive Boundaries of a Fixed-State Universal Simulator

## Abstract

We describe a machine-checked development in Lean 4 that isolates what can and cannot be built toward a universal Turing machine with a fixed number of states. The one fully sellable theorem is negative: the library's original configuration encoding is not injective, and consequently no decoder for that format exists. The rest of the development is engineering support: a repaired length-prefixed encoding with a round-trip proof, a conditional specification of a 42-state step simulator, a correct block comparator and rewind machine, table lookup lemmas, and a low-budget time hierarchy that avoids the missing simulator entirely.

## 1. Introduction

A universal Turing machine is easy to state and hard to build. The statement is that there is one finite machine that reads a description of another machine together with an input and simulates it. The difficulty is not the existence proof in informal mathematics; it is the physical construction: a fixed transition table, a tape layout, a scanning discipline, and a step budget that can be computed from the input.

This paper is about the formal boundary of that construction in a Lean 4 development [dM21]. The library contains a large amount of machine engineering: comparators, rewind machines, table lookups, list lemmas, and a low-budget hierarchy theorem. It also contains one sharp negative result that is worth stating on its own. The original configuration encoding in `UniversalTM.lean` is not injective, and therefore no decoder for that encoding exists. This is not a limitation of a particular machine or a particular proof strategy. It is a property of the format: two physically different configurations receive the same bit string.

The negative result is useful because it explains why the rest of the development changes the format. After the counterexample, the library introduces a length-prefixed encoding, proves a round-trip theorem for it, and proves injectivity. The step simulator is then specified as a proposition about a machine with exactly 42 states. That proposition is not proved. The development is honest about the difference between a specification and a construction: the 42-state machine is a named obligation, not a theorem.

The paper's title uses the phrase constructive boundary. By that we mean the line between what is built and what is only specified. On one side of the line are the comparator, the rewind machine, the lookup lemmas, the repaired encoding, and the low-budget hierarchy. On the other side is the fixed-state simulator and the general time hierarchy that would need it. The negative encoding theorem sits exactly on the line: it tells us that a naive construction cannot work, and it forces the format change that makes the rest of the engineering meaningful.

## 2. What is machine-checked

The relevant files are `UniversalTM.lean`, `StepSimulator.lean`, `DeltaScan.lean`, `LookupCorrect.lean`, and `TimeHierarchyLowBudget.lean`. The development uses Lean 4 [dM21] and Mathlib [Mathlib20] for basic list and arithmetic infrastructure. No file uses `sorry` or `admit`, and no file declares a new axiom. The axiom footprint of the quoted theorems is `propext`, `Classical.choice`, and `Quot.sound`.

The machine model is a single-tape Turing machine with a finite state type and a finite alphabet. Configurations are records with a state, a left tape, a head symbol, and a right tape. A run is the iterated step function. The library writes machines as explicit transition tables and proves statements about their runs by induction on the step count.

The encoding layer has two formats. The first is `UnivTM.encodeCfg`, which writes the state and the tape symbols in a compact order. The second is the repaired format built from `itNats`, which prefixes each list with its length in unary and then writes each element in unary. The repaired format is used by `parseCfg_cfgBits` and `cfgBits_injective`.

The step simulator layer has a specification, `StepSimulatorExists`, which asserts the existence of a machine with exactly 42 states that reads a machine code followed by configuration bits and halts with the next configuration bits on its tape within a quadratic step bound. The layer also proves that the state count is a closed numeral and that the statement is independent of the simulated machine's state and alphabet counts.

The hierarchy layer defines a small language `Llast`, a seven-state three-symbol machine `lastTM` that decides it in exactly `|x| + 1` steps, and a strict inclusion theorem for time bounds below the input length.

## 3. Results

### 3.1 The encoding has no decoder

This is the central theorem of the paper.

- `StepSimulator.lean:univtm_encodeCfg_not_injective`: there exist two configurations `cfgA` and `cfgB` of a one-state two-symbol machine such that `cfgA ≠ cfgB` and `UnivTM.encodeCfg cfgA = UnivTM.encodeCfg cfgB`.
- `StepSimulator.lean:univtm_encodeCfg_no_decoder`: there is no function `d` from bit strings to optional configurations such that `d (UnivTM.encodeCfg c) = some c` for every configuration `c`.

The counterexample is explicit. `cfgA` has a one-cell left tape, the head on symbol `0`, and an empty right tape. `cfgB` has an empty left tape, the head on symbol `1`, and a one-cell right tape containing `0`. The two configurations are different, and `StepSimulator.lean:cfgA_ne_cfgB` proves that by evaluation. The encoding maps both to the same bit string. The no-decoder theorem then follows by a two-line argument: a decoder would have to return `cfgA` on the shared string and also `cfgB` on the same string, and the two results are different.

The lesson is one sentence: this format has no decoder, so no machine, however clever, can read a configuration off the tape in that format. The failure is not about the number of states or the step budget. It is about information loss in the encoding. This is why the library does not attempt to build the simulator on top of `encodeCfg`. It repairs the format first.

### 3.2 The repaired encoding

The repaired format is a length-prefixed list encoding.

- `StepSimulator.lean:parseCfg_cfgBits`: parsing the configuration bits of any configuration returns that configuration and an empty remainder.
- `StepSimulator.lean:cfgBits_injective`: the configuration bit encoding is injective.

The repair is structural: the encoding writes the length of each list before its elements, so the parser knows how many symbols to read. The round-trip theorem is proved by induction on the list, and injectivity follows from the round trip. This is the format that the step simulator specification uses.

The same file also proves the machine-code round trip for the earlier format, `UniversalTM.lean:decodeTM_encodeTM`, and injectivity for fixed state and alphabet counts, `UniversalTM.lean:encodeTM_injective`. The quantifier structure matters: injectivity is stated for a fixed `k` and `m`, because the decoder takes `k` and `m` as parameters. The code itself does not carry those counts. The repaired configuration format carries its lengths, so it does not have this issue.

### 3.3 The 42-state specification

The step simulator is specified, not constructed.

- `StepSimulator.lean:Kstep_eq`: `Kstep = 42`, by reflexivity.
- `StepSimulator.lean:Kstep_fixed`: `Kstep = 42` and for every `k` and `m`, `Kstep = 42`.
- `StepSimulator.lean:StepSimulatorExists`: there exists a machine `S` with state type `Fin 42` and alphabet `Fin 2` that, for every machine `M` and configuration `c`, halts in an accepting state within `4 * (|encodeTM M| + |cfgBits c| + 1)^2` steps with `cfgBits (M.step c)` on its tape.
- `StepSimulator.lean:stepSim_correct`: assuming `StepSimulatorExists`, one fixed machine works for all `k`, `m`, `M`, and `c`.
- `StepSimulator.lean:stepSim_states_independent`: assuming `StepSimulatorExists`, the witness machine has exactly 42 states, independent of the simulated machine.

The word assuming is doing real work in the last two theorems. `StepSimulatorExists` is a `Prop`, and the library does not prove it. The value of the specification is that it fixes the target precisely: 42 states, alphabet size two, a quadratic step bound, and the exact output format. A future construction can be checked against this statement without renegotiating the interface.

The state count 42 is a closed numeral, not a function of `k` or `m`. This is the difference between a uniform simulator and a family of simulators. The library proves that the specification, if met, gives uniformity. It does not prove that the specification is met.

There is also a lower bound that any candidate must respect. `UniversalTM.lean:steps_lower_bound` says that a machine with alphabet size `mU` that runs for `t` steps can only have a code block of length at most `mU * (|x| + 1 + t)` on its tape. `UniversalTM.lean:universalSimulation_necessary` applies this to the universal simulation specification and derives a necessary inequality on the length of the configuration encoding. This is a real constraint on any construction, but it is not a construction.

### 3.4 The comparator and the rewind machine

Two machines in `DeltaScan.lean` are fully built and proved correct.

- `DeltaScan.lean:cmpTM_correct`: for two bit strings of equal length, the comparator returns true if and only if their numeric values are equal.
- `DeltaScan.lean:backTM_run`: from a configuration whose head is at position `|cs| + 1`, the rewind machine reaches position zero in exactly `|cs| + 3` steps.
- `DeltaScan.lean:backTM_le`: when the starting position is at most `2w`, the rewind takes at most `2w + 2` steps.

The comparator is interleaved: it compares the two blocks symbol by symbol rather than converting each block to a number. The correctness theorem reduces the comparison to equality of `bitsToNat`, using the fact that the strings have equal length. The rewind machine is a left-moving scan with a blank sentinel. Its run theorem is exact, not merely asymptotic, which is what the step accounting in the larger simulator needs.

These are engineering lemmas, and they are presented as such. They do not prove a lower bound. They provide the primitives that a step simulator would use once the encoding and the state count are fixed.

### 3.5 Table lookup

`LookupCorrect.lean` collects the list and table facts that the machine proofs reuse.

- `LookupCorrect.lean:getD_append_left` and `LookupCorrect.lean:getD_append_right` describe how a default lookup behaves when an index falls in the left or right part of an appended list.
- `LookupCorrect.lean:getD_eq_getElem` and `LookupCorrect.lean:getD_nat_eq_getElem` connect the default lookup function to the indexed accessor.
- `LookupCorrect.lean:eval_of_truthTable` states that evaluating a circuit against a truth table agrees with the table entry at the input.
- `LookupCorrect.lean:layerVals_getD_lt` gives the index bound for layered circuit evaluation.

These lemmas are not glamorous. They are the kind of statement that becomes load-bearing when a machine has to fetch a transition table entry by a computed index. The file's contribution is to make the lookup discipline explicit and reusable.

### 3.6 A low-budget time hierarchy without a universal machine

`TimeHierarchyLowBudget.lean` proves a strict hierarchy theorem for a restricted range of time bounds.

- `TimeHierarchyLowBudget.lean:Llast_not_mem_of_le`: for every function `f` with `f n ≤ n - 1` for all `n`, the language `Llast` is not in `DTIME f`.
- `TimeHierarchyLowBudget.lean:dtime_lowBudget_ssubset`: for every such `f`, `DTIME f` is a strict subset of `DTIME (fun n => f n + n + 2)`.
- `TimeHierarchyLowBudget.lean:dtime_zero_ssubset_linear` and `TimeHierarchyLowBudget.lean:dtime_half_ssubset` give concrete non-empty instances.

The proof does not use diagonalization over all machines. It uses a window lemma: two inputs of the same length that agree on the first `n - 1` bits are indistinguishable to a machine that runs for at most `n - 1` steps, so the machine must give the same answer on both. The language `Llast` is designed so that two such inputs differ in membership. The lower bound follows.

This is a genuine strict hierarchy, but it is deliberately limited. The threshold `f n ≤ n - 1` is essential: with `n` steps a machine can read the last bit, and the window argument no longer applies. The general Hartmanis-Stearns form would need a finite-state universal machine to diagonalize over all machines running within the bound. The library does not have that machine, and the file says so in its header. The low-budget theorem is what can be proved without it.

## 4. What this does not show

This paper does not construct a universal Turing machine. `StepSimulatorExists` is a specification, and the library proves consequences of the specification rather than the specification itself. The 42-state claim is conditional on that proposition.

It does not prove the general time hierarchy theorem. The low-budget hierarchy avoids the universal machine by restricting the time bound to below the input length. The unrestricted theorem remains open in the library.

It does not prove a lower bound on simulation. `steps_lower_bound` is a tape-growth constraint that any simulator must satisfy, but it is not an impossibility theorem for universal simulation.

The encoding theorem is negative, and it should be read that way. It says that one particular format cannot be decoded. It does not say that no format can be decoded; the repaired format in the same file is a counterexample to that stronger claim.

## 5. Related work

The formalization is in Lean 4 [dM21] with Mathlib [Mathlib20]. The machine model and the encoding arguments are standard Turing machine material; the contribution here is the machine-checked boundary between a specification and a construction, together with the explicit no-decoder counterexample.

## 6. Reproduction

From the repository root:

```
lake env lean PvsNP/UniversalTM.lean
lake env lean PvsNP/StepSimulator.lean
lake env lean PvsNP/DeltaScan.lean
lake env lean PvsNP/LookupCorrect.lean
lake env lean PvsNP/TimeHierarchyLowBudget.lean
```

The no-decoder theorem is `PvsNP.StepSim.univtm_encodeCfg_no_decoder`. The 42-state specification is `PvsNP.StepSim.StepSimulatorExists`. The hierarchy theorem is `PvsNP.dtime_lowBudget_ssubset`. Each file ends with `#print axioms`, and the expected footprint is `propext`, `Classical.choice`, and `Quot.sound`.

## 7. Limitations

The first limitation is the missing machine. The 42-state simulator is the largest open obligation in this part of the library. The specification is precise, but precision is not construction.

The second limitation is the restricted hierarchy. The low-budget theorem is a real theorem, but it does not cover the polynomial range. The threshold is not a convenience; it is what makes the window argument work.

The third limitation is the encoding story. The no-decoder theorem is about the original format, and the repaired format is proved correct, but the repair changes the interface. Any downstream proof that was written against the original format must be rewritten. The library does the rewrite for the configuration format, and the machine-code format keeps its parameterized decoder.

The fourth limitation is scale. The engineering files contain many small lemmas about list indexing and run composition. They are necessary for the machine proofs, but they are not conceptual contributions. The paper presents them as support, not as results.

Within those limits, the development gives a clear answer to a narrow question: what happens when a fixed-state simulator is specified before it is built? The answer is that the specification can be made exact, the supporting machines can be built and verified, and the encoding can be repaired, while the simulator itself remains a named obligation.

## References

[dM21] de Moura, Leonardo; Ullrich, Sebastian. The Lean 4 theorem prover and programming language. Lecture Notes in Computer Science (CADE-28), 625-635, 2021. DOI: 10.1007/978-3-030-79876-5_37

[Mathlib20] The mathlib Community. The Lean mathematical library. Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), 367-381, 2020. DOI: 10.1145/3372885.3373824
