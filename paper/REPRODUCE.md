# REPRODUCE — CAP3(7) = 24 numerical artifact

One command re-checks the whole numerical claim on an ordinary laptop:

```bash
./reproduce.sh
```

`reproduce.sh` (repository root) runs three independent computations and compares
every number against the committed artifact. It **never** calls `lake` or `lean`,
and it **never** writes inside the repository: all generated JSON/Markdown goes to
`/tmp/pnp_repro/` (override with `PNP_REPRO_ROOT`).

Exit code 0 means all three checks passed.

---

## 0. Environment

| Item | Requirement |
|---|---|
| Python | 3.10+ (3.12 tested). **numpy** and **scipy** are required — scipy's `scipy.optimize.milp` (HiGHS) is the independent ILP ground truth in step 1 |
| Memory | ~250 MB peak RSS (step 3 is the peak) |
| Disk | a few MB under `/tmp/pnp_repro/` |
| Lean | **not needed** for steps 1–3. Step 4 only prints how to run it |

The script defaults to `python3`. If your `python3` has no numpy/scipy, point it at
an environment that does:

```bash
PNP_PYTHON=/path/to/venv/bin/python ./reproduce.sh
# or: pip install numpy scipy
```

The versions used for the recorded run in `paper/n7_certificate.json`
(`environment` field) were Python 3.12.0, numpy 2.5.4; scipy 1.18.1 was used here.

Optional knobs:

| Variable | Meaning |
|---|---|
| `PNP_PYTHON` | interpreter to use (default `python3`) |
| `PNP_REPRO_ROOT` | output root (default `/tmp/pnp_repro`; must be under `/tmp`) |
| `PNP_REPRO_QUICK=1` | step 1 without the n = 7 anchor (~10 s instead of ~3 min) |

---

## 1. The three commands (what `reproduce.sh` runs)

### Step 1 — regression of the enumeration engine

```bash
python3 tools/n7_regression.py            # add --quick to skip the n = 7 anchor
```

Runs the *same* engine as `tools/n7_audit.py` with smaller parameters, on cases
whose answers are known independently:

| n | expected `cap3(n)` | json field |
|---|---|---|
| 4 | **6** | `cases[].engine_L` |
| 5 | **8** | `cases[].engine_L` |
| 6 | **16** | `cases[].engine_L` |

plus the anchor `L_3(Q_6) = 24`: `|A| = 25` must be infeasible and `|A| = 24`
must be feasible. Writes `/tmp/pnp_repro/raw/n7_regression.json`.

Expected output (last lines):

```text
  cap3(4) expected  6  engine  6  agree=True
  cap3(5) expected  8  engine  8  agree=True
  cap3(6) expected 16  engine 16  agree=True
  anchor L_3(Q_6)=24: 25-infeasible=True 24-feasible=True
  verdict: engine agrees with all known cap3 values
```

**Time:** ~3 min full run on an M-series laptop (the anchor alone is ~160 s and
runs the 175 M-pair enumeration); ~10 s with `--quick`. Measured here: 181 s.

### Step 2 — certificate replay and sha256 comparison

```bash
PNP_REPRO_DIR=/tmp/pnp_repro/raw python3 tools/n7_certificate.py
```

Recomputes the entire certificate (120 size vectors → 16 kept cases → full
enumeration → positive control → lower-bound witness) and hashes the six key
intermediate objects. `reproduce.sh` then compares them against the digests
committed in `paper/n7_certificate.json`. A single differing digest is a hard
failure (`exit 1`).

Expected: six `MATCH` lines —

```text
size_vectors_all_120   MATCH  1251594b26267ffe14d7eb646069e420277c1a98292b3db92ec1bf921ec94e7b
kept_16_vectors        MATCH  5072c416d8d83f3aacfe6b1c7b17720375057a5d9a011cd8143e67143dc0672f
elimination_groups     MATCH  9c9770affb3cd10d6779f00de3422b4bbd6a3ce6eae24d4b6176dff6ca3bd00e
case_table             MATCH  61b9e91b043c836042c80c2078774e69545a474ed904c09445414aed66081908
totals                 MATCH  2e2d0574cb4026e2abb3d63f37a7d244af14cbad2723f4cf45859f4577c20062
witness_models         MATCH  f1ea5ce290811e5ce67ac9177f7b1cdfa5a00d26e97b5d803c6e76efcec38845
```

(totals: `pairs=175,744,896 filter-passing=22,945,632 exact=644,160 hits=0`)

**Time:** ~2.5 min (the recorded run measured 160.3 s; a fresh run here took
139 s; allow 80–480 s on other hardware).

### Step 3 — full solver-free enumeration

```bash
PNP_REPRO_DIR=/tmp/pnp_repro/raw python3 tools/n7_audit.py
```

Complete enumeration over all 175,744,896 slice pairs for `|A| = 25` in
`Q_6 = Q_4 × Q_2`, with no solver and no sampling: every discarded object
violates a stated necessary condition.

Expected `SUMMARY` block:

```text
TOTALS: pairs=175744896  filter-passing=22945632  exact pair-checks=644160  feasible 25-sets=0
  ⇒ L_3(Q_6) ≤ 24  (COMPLETE)
  cap3(7) ≥ 24 by explicit witness      : True
  ⇒ cap3(7) = 24
```

`reproduce.sh` checks `pairs = 175744896`, `exact = 644160`, `hits = 0` in
`/tmp/pnp_repro/raw/n7_result.json`.

**Time:** ~2.5–5 min (16 cases; three cases take ~35–40 s each). Measured here:
143 s.

### Step 4 — Lean (printed, not run)

`reproduce.sh` prints two options; nothing Lean is executed on this machine:

```bash
# A. locally (pinned toolchain leanprover/lean4:v4.35.0)
lake exe cache get
lake build PvsNP.Width3Capacity PvsNP.Width3Capacity5 \
  PvsNP.Width3Capacity6Witness PvsNP.Width3Capacity7Witness \
  PvsNP.Width3Capacity7Extremal PvsNP.Width3Capacity7Tables

# B. GitHub Actions (no local Lean)
gh workflow run lean.yml --repo GaryCheungclaw/p-vs-np-lean \
  -f 'target=PvsNP.Width3Capacity PvsNP.Width3Capacity5 PvsNP.Width3Capacity6Witness PvsNP.Width3Capacity7Witness'
gh run list --workflow=lean.yml --repo GaryCheungclaw/p-vs-np-lean --limit 3
```

The `lean-build` workflow also runs automatically on any push touching `PvsNP/**`.
Do **not** run a bare `lake build` on a small machine:
`PvsNP/ReadsWithinTheorem.lean` needs ~9.9 GB of RAM; none of the width-3 modules
above import it.

---

## 2. Total wall time

| Step | Typical | Range |
|---|---|---|
| 1 regression (full) | ~181–193 s | 120–300 s |
| 2 certificate | ~139 s | 80–480 s |
| 3 audit | ~141–143 s | 120–420 s |
| **total** | **~7 min 45 s** | 5–18 min |

Two consecutive full runs on the reference machine (M-series, 10 cores):
181 / 139 / 143 s and 193 / 139 / 141 s; both printed `ALL NUMERICAL CHECKS
PASSED`, and both left every tracked file byte-identical.

`reproduce.sh` prints the measured time of each step and writes the table to
`/tmp/pnp_repro/summary.txt`.

---

## 3. Idempotency and safety

* Every output goes to `$PNP_REPRO_ROOT` (default `/tmp/pnp_repro/`), which is
  recreated on each run (`raw/`, `logs/`).
* The script refuses to run if `PNP_REPRO_ROOT` is not under `/tmp`.
* The three tools gained an optional `PNP_REPRO_DIR` override (default behaviour
  unchanged: `n7_certificate.py` still writes `paper/` when the variable is unset).
  With the override set, `paper/n7_certificate.json` is only ever **read**, never
  written, so the committed artifact cannot be clobbered by a verification run.

---

## 4. Common failures

| Symptom | Cause | Fix |
|---|---|---|
| `numpy MISSING` / `scipy MISSING` in preflight | plain `python3` without the packages | `pip install numpy scipy`, or `PNP_PYTHON=/path/to/venv/bin/python` |
| `ModuleNotFoundError: No module named 'scipy'` mid step 1 | scipy is needed for the m = 5,6 ILP ground truth | install scipy |
| `FATAL: output root ... is not under /tmp` | `PNP_REPRO_ROOT` points into the repo | use the default, or another path under `/tmp` |
| Step 2 reports `MISMATCH` | the engine or a data table was edited after the certificate was recorded | do not "fix" the json; investigate the diff (`git log -- tools/`) |
| Step 3 reports `MISMATCH` on `exact` but `pairs` matches | a filter/arithmetic change in `run_case` | compare `tools/n7_audit.py` against the commit that recorded `paper/n7_certificate.json` |
| Step 1 anchor slow / memory pressure | other heavy jobs running | close them; peak RSS is only ~120–250 MB, CPU-bound |
| `Killed` during step 3 | extremely tight RAM (<400 MB free) | free memory; nothing here should need more than ~300 MB |

`stop_first` semantics: step 3's `run_case` uses `stop_first=False` (full count of
`exact` checks); a "hit" would print `!!! FEASIBLE 25-SET ...` and make the run
fail loudly rather than silently succeed.

---

## 5. Related documents

| File | Scope |
|---|---|
| `paper/REPRODUCE.md` (this file) | the three numerical checks, one command |
| `paper/REPRO.md` | Lean build/axiom checklist for p6–p9 |
| `scripts/reproduce.sh` | kernel replay pipeline (`leanexport` / `con-leche` / `con-ron` / `leanchecker`) for one module |
| `paper/n7_certificate.md` / `.json` | the certificate itself (human and machine formats) |
| `VERIFY_RUNS.md` | append-only log of `scripts/reproduce.sh` runs |
