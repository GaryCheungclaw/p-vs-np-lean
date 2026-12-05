#!/usr/bin/env bash
# =============================================================================
# reproduce.sh — one command to verify the CAP3(7) = 24 numerical artifact
#
#   ./reproduce.sh
#
# Runs three independent checks on this machine (no Lean, no lake):
#
#   1. tools/n7_regression.py — the same enumeration engine, on n = 4,5,6,
#      must return exactly 6, 8, 16 (plus the n = 7 anchor L_3(Q_6) = 24).
#   2. tools/n7_certificate.py — recomputes the whole certificate; its six
#      sha256 digests must equal the ones committed in paper/n7_certificate.json.
#   3. tools/n7_audit.py — full solver-free enumeration for |A| = 25 in Q_6;
#      must report pairs = 175744896, exact = 644160, hits = 0.
#
# Step 4 only *prints* how to do the Lean check (lake build / GitHub CI). This
# script never invokes lake or lean.
#
# Environment knobs (all optional):
#   PNP_PYTHON        python interpreter   (default: python3; needs numpy + scipy)
#   PNP_REPRO_ROOT    output root          (default: /tmp/pnp_repro)
#   PNP_REPRO_QUICK=1 step 1 without the n=7 anchor (~10 s instead of ~3 min)
#
# Idempotent: every generated file goes under $PNP_REPRO_ROOT. The script
# refuses to run if that directory is not under /tmp, so tracked files in the
# repository can never be overwritten. Exit code 0 = all three checks passed.
# =============================================================================
set -uo pipefail

REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$REPO" || { echo "FATAL: cannot cd to $REPO"; exit 2; }

PYTHON="${PNP_PYTHON:-python3}"
OUTROOT="${PNP_REPRO_ROOT:-/tmp/pnp_repro}"
QUICK="${PNP_REPRO_QUICK:-0}"

# ---------------------------------------------------------------- output area
TMPBASE="$(cd /tmp && pwd -P)"
mkdir -p "$OUTROOT" 2>/dev/null || { echo "FATAL: cannot create $OUTROOT"; exit 2; }
OUTABS="$(cd "$OUTROOT" && pwd -P)"
case "$OUTABS/" in
  "$TMPBASE"/*) : ;;
  *) echo "FATAL: output root $OUTABS is not under $TMPBASE — refusing to write there."; exit 2 ;;
esac
RAW="$OUTABS/raw"
LOGS="$OUTABS/logs"
rm -rf "$RAW" "$LOGS"
mkdir -p "$RAW" "$LOGS"
export PNP_REPRO_DIR="$RAW"     # every tool writes its JSON here

FAILED=0
declare -a STEP_NAME=() STEP_TIME=() STEP_STATE=()
SUMMARY="$OUTABS/summary.txt"

say()  { printf '%s\n' "$*"; }
rule() { printf '%s\n' "------------------------------------------------------------------------------"; }
head2() { printf '\n%s\n%s\n%s\n' "==============================================================================" "$*" "=============================================================================="; }

# ---------------------------------------------------------------- preflight
head2 "PREFLIGHT  interpreter and dependencies"
say "repository : $REPO"
say "interpreter: $PYTHON"
if ! command -v "$PYTHON" >/dev/null 2>&1; then
  say "FATAL: '$PYTHON' not found. Install python3, or set PNP_PYTHON=/path/to/python."
  exit 2
fi
say "python     : $("$PYTHON" -c 'import sys,platform; print(sys.version.split()[0], platform.machine())' 2>&1)"
if ! "$PYTHON" - <<'PY'
import sys
missing = []
for mod in ("numpy", "scipy"):
    try:
        m = __import__(mod)
        print(f"  {mod:<6} {getattr(m, '__version__', '?')}  ok")
    except Exception as exc:                       # noqa: BLE001
        missing.append(mod)
        print(f"  {mod:<6} MISSING ({exc.__class__.__name__})")
sys.exit(1 if missing else 0)
PY
then
  say ""
  say "FATAL: numpy and scipy are required (numpy for the engine, scipy.optimize.milp"
  say "       for the independent ILP ground truth in step 1)."
  say "  pip install numpy scipy"
  say "  # or point at an existing venv:  PNP_PYTHON=/path/to/venv/bin/python ./reproduce.sh"
  exit 2
fi
say "output root: $OUTABS  (tracked files are never written)"

# ---------------------------------------------------------------- helpers
record() { STEP_NAME+=("$1"); STEP_TIME+=("$2"); STEP_STATE+=("$3"); }

run_step_1() {
  head2 "STEP 1/4  regression of the enumeration engine (n = 4,5,6 -> 6,8,16)"
  say "runs    : $PYTHON tools/n7_regression.py ${1:-}"
  say "expects : cap3(4)=6, cap3(5)=8, cap3(6)=16, all agree=True"
  [ "${1:-}" = "" ] && say "          plus anchor: |A|=25 infeasible, |A|=24 feasible"
  say "time    : ~3 min full (anchor 160 s + controls), ~10 s with --quick"
  say "writes  : $RAW/n7_regression.json"
  rule
  local t0=$SECONDS
  "$PYTHON" tools/n7_regression.py "$@" 2>&1 | tee "$LOGS/step1_regression.log"
  local rc=${PIPESTATUS[0]} elapsed=$((SECONDS - t0))
  if [ "$rc" -ne 0 ]; then
    say "STEP 1 FAILED: tools/n7_regression.py exited $rc (see $LOGS/step1_regression.log)"
    record step1_regression "$elapsed" FAIL
    return 1
  fi
  "$PYTHON" - "$RAW/n7_regression.json" "$QUICK" <<'PY'
import json, sys
path, quick = sys.argv[1], sys.argv[2] == "1"
d = json.load(open(path))
want = {4: 6, 5: 8, 6: 16}
got = {c["n"]: c for c in d["cases"]}
bad = []
for n, cap in want.items():
    c = got.get(n)
    if c is None:
        bad.append(f"n={n}: missing from json")
    elif not (c["cap3_expected"] == cap and c["engine_L"] == cap and c["agree"]):
        bad.append(f"n={n}: expected {cap}, got engine_L={c['engine_L']} agree={c['agree']}")
if not bad:
    print("  CHECK n=4,5,6 ->", ", ".join(f"{n}:{got[n]['engine_L']}" for n in (4, 5, 6)), " OK")
else:
    for b in bad:
        print("  CHECK FAILED:", b)
if not quick:
    a = d.get("anchor")
    if a is None:
        bad.append("anchor missing")
        print("  CHECK FAILED: anchor missing from json")
    elif not (a["total25_infeasible"] and a["total24_feasible"]):
        bad.append("anchor")
        print(f"  CHECK FAILED: anchor |A|=25 infeasible={a['total25_infeasible']}, "
              f"|A|=24 feasible={a['total24_feasible']}")
    else:
        print(f"  CHECK anchor L_3(Q_6): 25-infeasible=True 24-feasible=True "
              f"(pairs={a['total25_pairs']:,}, exact={a['total25_exact']:,}) OK")
if d.get("verdict", {}).get("engine_ok") is not True:
    bad.append("verdict")
    print("  CHECK FAILED: json verdict.engine_ok is not true")
sys.exit(1 if bad else 0)
PY
  local check=$?
  if [ "$check" -ne 0 ]; then
    say "STEP 1 FAILED: engine values do not match 6 / 8 / 16"
    record step1_regression "$elapsed" FAIL
    return 1
  fi
  say "STEP 1 PASSED in ${elapsed}s"
  record step1_regression "$elapsed" PASS
  return 0
}

run_step_2() {
  head2 "STEP 2/4  certificate replay and sha256 comparison"
  say "runs    : $PYTHON tools/n7_certificate.py   (PNP_REPRO_DIR=$RAW)"
  say "expects : totals pairs=175,744,896 exact=644,160 hits=0, and six sha256"
  say "          digests identical to paper/n7_certificate.json"
  say "time    : ~2.5 min (recorded range 80-480 s)"
  say "writes  : $RAW/n7_certificate.json  $RAW/n7_certificate.md"
  rule
  local t0=$SECONDS
  "$PYTHON" tools/n7_certificate.py 2>&1 | tee "$LOGS/step2_certificate.log"
  local rc=${PIPESTATUS[0]} elapsed=$((SECONDS - t0))
  if [ "$rc" -ne 0 ]; then
    say "STEP 2 FAILED: tools/n7_certificate.py exited $rc (see $LOGS/step2_certificate.log)"
    record step2_certificate "$elapsed" FAIL
    return 1
  fi
  "$PYTHON" - "$RAW/n7_certificate.json" "paper/n7_certificate.json" <<'PY'
import json, sys
fresh = json.load(open(sys.argv[1]))
ref = json.load(open(sys.argv[2]))
fh, rh = fresh.get("hashes", {}), ref.get("hashes", {})
keys = list(rh.keys())
bad = []
for k in keys:
    ok = fh.get(k) == rh[k]
    print(f"  {k:<22} {'MATCH' if ok else 'MISMATCH'}  {fh.get(k)}")
    if not ok:
        bad.append(k)
extra = sorted(set(fh) - set(rh))
if extra:
    print("  note: extra hash keys in fresh run (not compared):", ", ".join(extra))
exp = {"pairs": 175744896, "exact": 644160, "hits": 0}
for k, v in exp.items():
    got = fresh["totals"].get(k)
    print(f"  totals.{k:<6} fresh={got} expected={v} {'OK' if got == v else 'MISMATCH'}")
    if got != v:
        bad.append("totals." + k)
if len(keys) != 6:
    print(f"  CHECK FAILED: expected 6 recorded hashes, paper has {len(keys)}")
    bad.append("count")
sys.exit(1 if bad else 0)
PY
  local check=$?
  if [ "$check" -ne 0 ]; then
    say "STEP 2 FAILED: certificate replay differs from the committed artifact"
    record step2_certificate "$elapsed" FAIL
    return 1
  fi
  say "STEP 2 PASSED in ${elapsed}s — all six sha256 digests identical"
  record step2_certificate "$elapsed" PASS
  return 0
}

run_step_3() {
  head2 "STEP 3/4  full solver-free enumeration (tools/n7_audit.py)"
  say "runs    : $PYTHON tools/n7_audit.py   (phases A, B, C2, C, D)"
  say "expects : TOTALS pairs=175744896 filter-passing=22945632 exact=644160"
  say "          feasible 25-sets=0, verdict cap3(7)=24, exit 0"
  say "time    : ~2.5-5 min (16 cases, dominated by three ~40 s cases; 141-143 s here)"
  say "writes  : $RAW/n7_result.json"
  rule
  local t0=$SECONDS
  "$PYTHON" tools/n7_audit.py 2>&1 | tee "$LOGS/step3_audit.log"
  local rc=${PIPESTATUS[0]} elapsed=$((SECONDS - t0))
  if [ "$rc" -ne 0 ]; then
    say "STEP 3 FAILED: tools/n7_audit.py exited $rc (see $LOGS/step3_audit.log)"
    record step3_audit "$elapsed" FAIL
    return 1
  fi
  "$PYTHON" - "$RAW/n7_result.json" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
c = d["claims"]["phaseC"]
exp = {"pairs": 175744896, "exact": 644160, "hits": 0}
bad = []
for k, v in exp.items():
    got = c.get(k)
    print(f"  phaseC.{k:<6} = {got}   expected {v}   {'OK' if got == v else 'MISMATCH'}")
    if got != v:
        bad.append(k)
v = d.get("verdict", {})
print(f"  verdict: L_3(Q_6)={v.get('L_3_Q6')} cap3_7={v.get('cap3_7')} "
      f"upper_bound_complete={v.get('upper_bound_complete')}")
if not (v.get("upper_bound_complete") is True and v.get("cap3_7") == 24):
    bad.append("verdict")
print("  CHECK", "FAILED" if bad else "OK")
sys.exit(1 if bad else 0)
PY
  local check=$?
  if [ "$check" -ne 0 ]; then
    say "STEP 3 FAILED: enumeration totals differ from 175744896 / 644160 / 0"
    record step3_audit "$elapsed" FAIL
    return 1
  fi
  say "STEP 3 PASSED in ${elapsed}s"
  record step3_audit "$elapsed" PASS
  return 0
}

step_4_lean() {
  head2 "STEP 4/4  Lean check — run this yourself, not here"
  say "This machine does not run Lean. Two options:"
  say ""
  say "A. Locally (needs the pinned toolchain, ~10 GB disk for Mathlib cache):"
  say "     export PATH=\"\$HOME/.elan/bin:\$PATH\""
  say "     elan toolchain install \"\$(cat lean-toolchain)\"     # leanprover/lean4:v4.35.0"
  say "     lake exe cache get"
  say "     lake build PvsNP.Width3Capacity PvsNP.Width3Capacity5 \\"
  say "       PvsNP.Width3Capacity6Witness PvsNP.Width3Capacity7Witness \\"
  say "       PvsNP.Width3Capacity7Extremal PvsNP.Width3Capacity7Tables"
  say "   Every target must finish with exit code 0."
  say ""
  say "B. GitHub Actions (no local Lean needed):"
  say "     gh workflow run lean.yml --repo GaryCheungclaw/p-vs-np-lean \\"
  say "       -f 'target=PvsNP.Width3Capacity PvsNP.Width3Capacity5 PvsNP.Width3Capacity6Witness PvsNP.Width3Capacity7Witness'"
  say "     gh run list --workflow=lean.yml --repo GaryCheungclaw/p-vs-np-lean --limit 3"
  say "   The same workflow also triggers automatically on any push touching PvsNP/**."
  say ""
  say "Do NOT run a bare 'lake build' on a small machine: PvsNP/ReadsWithinTheorem.lean"
  say "needs ~9.9 GB RAM. The width-3 modules above do not import it."
}

# ---------------------------------------------------------------- run
run_step_1 $( [ "$QUICK" = "1" ] && printf -- '--quick' )
rc1=$?
run_step_2
rc2=$?
run_step_3
rc3=$?
step_4_lean

# ---------------------------------------------------------------- summary
head2 "SUMMARY"
{
  printf 'reproduce.sh — %s\n' "$(date '+%Y-%m-%d %H:%M:%S %Z')"
  printf 'repo    : %s\n' "$REPO"
  printf 'python  : %s\n' "$("$PYTHON" -c 'import sys,platform; print(sys.version.split()[0], platform.machine())')"
  printf 'output  : %s\n' "$OUTABS"
  printf '\n%-20s %8s  %s\n' STEP TIME RESULT
  for i in "${!STEP_NAME[@]}"; do
    printf '%-20s %7ss  %s\n' "${STEP_NAME[$i]}" "${STEP_TIME[$i]}" "${STEP_STATE[$i]}"
  done
} | tee "$SUMMARY"
rule
say "logs    : $LOGS/"
say "machine-readable outputs: $RAW/*.json"
say ""
if [ "$rc1" -eq 0 ] && [ "$rc2" -eq 0 ] && [ "$rc3" -eq 0 ]; then
  say "ALL NUMERICAL CHECKS PASSED (steps 1-3). Lean verification: see step 4."
  exit 0
fi
say "SOME CHECKS FAILED — see $LOGS/ and $SUMMARY"
exit 1
