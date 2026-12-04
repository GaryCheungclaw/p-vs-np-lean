# REPRO: five steps to check the artifact

This repository contains the Lean 4 artifact for papers p6, p7 and p8. Everything runs from the repository root.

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

## Step 3. Build the modules used by the three papers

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

## Exclusion notice

Do not run a bare `lake build`. The library glob includes `PvsNP/ReadsWithinTheorem.lean`, which needs about 9.9 GB of memory for a single file and will fail on an ordinary machine. The recorded full build is 4654 of 4655 targets, with this file as the only failure. All paper claims are in the 23 files checked in Step 4, none of which imports `PvsNP.ReadsWithinTheorem`.
