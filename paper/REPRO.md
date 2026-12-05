# REPRO: six steps to check the artifact

This repository contains the Lean 4 artifact for papers p6, p7, p8 and p9. Everything runs from the repository root.

## Step 1. Install the pinned toolchain

```bash
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install "$(cat lean-toolchain)"
```

`lean-toolchain` pins `leanprover/lean4:v4.35.0`. Mathlib is pinned in `lake-manifest.json` at rev `56a005855ea17e0b0958f73ec801ae140b0a1679`.

## Step 2. Fetch the Mathlib build cache

```bash
lake exe cache get
```

This avoids rebuilding Mathlib from source.

## Step 3. Build the modules used by p6, p7 and p8

```bash
lake build PvsNP.Target PvsNP.ParityDnf PvsNP.CnfParity PvsNP.DnfSharp3 \
  PvsNP.Duality PvsNP.DecisionTree PvsNP.DegreeVsSize PvsNP.Gf3Parity \
  PvsNP.AndDegree PvsNP.CoverTradeoff
lake build PvsNP.Parity3Construct PvsNP.Depth3Normalize PvsNP.Cnf3Parity \
  PvsNP.TermCapacity PvsNP.Depth3LowerGeneral PvsNP.MajorityParity \
  PvsNP.MajorityParityExample
lake build PvsNP.NaturalProofsMechanism PvsNP.AdvantageBarrier \
  PvsNP.AdvantageBarrierCircuit PvsNP.AdvantageBarrierEscapes \
  PvsNP.PRFStrength PvsNP.PRFSparse
```

Every target should finish with exit code 0.

## Step 4. Recheck every source file

```bash
for f in ParityDnf Target CnfParity DnfSharp3 Duality DecisionTree DegreeVsSize \
  Gf3Parity AndDegree CoverTradeoff Parity3Construct Depth3Normalize Cnf3Parity \
  TermCapacity Depth3LowerGeneral MajorityParity MajorityParityExample \
  NaturalProofsMechanism AdvantageBarrier AdvantageBarrierCircuit \
  AdvantageBarrierEscapes PRFStrength PRFSparse; do
  echo "== $f"; lake env lean "PvsNP/$f.lean" || exit 1
done
```

Each invocation must exit 0. Informational `#eval` output is expected in a few files.

## Step 5. Check the axiom footprint

```bash
cat > /tmp/pnp_axioms.lean <<'EOF'
import PvsNP.CnfParity
import PvsNP.MajorityParity
import PvsNP.PRFSparse
#print axioms PvsNP.CnfParity.no_small_depth2_full
#print axioms PvsNP.MajorityParity.depth3_lower_sharp
#print axioms PvsNP.MajorityParity.card_le
#print axioms PvsNP.Advantage.sparse_nonvacuous
EOF
lake env lean /tmp/pnp_axioms.lean
```

Expected: four lines, each ending in `[propext, Classical.choice, Quot.sound]`. There must be no `sorryAx` and no user-declared axiom.

## Step 6. Recheck the p9 modules

p9 (`paper/p9_two_rungs.md`) reuses the depth-three stack and adds two bridge files. After Step 1, run:

```bash
for f in Boundary Depth3LowerCNF Depth3AllGates NatWidth2Bridge CoverageWitness; do
  echo "== $f"; lake env lean "PvsNP/$f.lean" || exit 1
done
```

`CoverageWitness` prints five `#eval` lines, exactly the p9 Section 7 witnesses and the covered member:

```text
(false, 2, 32)   -- canonical n=4 PARITY DNF: fails widthOK, depth 2, size 32
(false, 3, 32)   -- conjoined with a trivially true gate: depth 3, still fails
(true, 3, 96)    -- n=4 Covered member: widthOK true, depth 3, size 96
(2, 96)          -- the main theorem fires on it: 2^1 = 2 <= 96
(2, 4)           -- parity3Gen term counts at n=4 and n=6 (root fan-in)
```

Axiom footprint of the three headline facts:

```bash
cat > /tmp/pnp_p9_ax.lean <<'EOF'
import PvsNP.CoverageWitness
#print axioms PvsNP.CoverageWitness.coverage_nonempty
#print axioms PvsNP.CoverageWitness.theorem_fires
#print axioms PvsNP.CoverageWitness.parity3Gen_covered
EOF
lake env lean /tmp/pnp_p9_ax.lean
```

Expected: three lines, each `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, no user-declared axiom.

Scope note: `parity3Gen` lies in `Covered` (the `widthOK (normA c)` class) but not in `CoveredNat` (natural width two plus alternation), whose root fan-in is the number of odd-weight subsets of the block index set (> 2 once n >= 6).

## Exclusion notice

Do not run a bare `lake build`. The library glob includes `PvsNP/ReadsWithinTheorem.lean`, which needs about 9.9 GB of memory for a single file and will fail on an ordinary machine. The recorded full build is 4654 of 4655 targets, with this file as the only failure. The p6–p8 claims are in the 23 files checked in Step 4; the p9 headline theorems additionally live in the five Step 6 modules (`Boundary`, `Depth3LowerCNF`, `Depth3AllGates`, `NatWidth2Bridge`, `CoverageWitness`). None of these 28 files imports `PvsNP.ReadsWithinTheorem`.
