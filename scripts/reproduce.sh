#!/usr/bin/env bash
# reproduce.sh — one command, end to end.
#
#   scripts/reproduce.sh [MODULE]
#
#   1. toolchain version check against ./lean-toolchain (hard stop on mismatch)
#   2. lake build MODULE
#   3. lake env leanexport MODULE -> ndjson (temporary dir, removed on exit)
#   4. con-leche / con-ron / lean4lean / leanchecker, serialized behind
#      /tmp/pnpverify/heavy.lock.d, waiting while free memory < 45%
#   5. one table: module | kernel | RC | declarations | wall | peak RSS
#      printed to stdout and appended to VERIFY_RUNS.md with a timestamp
#   6. a failed step is recorded as FAIL and the pipeline continues
#
# Environment knobs:
#   LEAN_BIN_DIR     toolchain bin dir (default: ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin)
#   LEAN4LEAN_BIN    lean4lean binary (default: whatever is on PATH, else toolchain bin)
#   NDJSON_DIR       where the export lives (default: fresh mktemp -d, deleted on exit)
#   KEEP_NDJSON=1    keep the export dir
#   REUSE_NDJSON=1   reuse $NDJSON_DIR/<module>.ndjson if it exists
#   STEP_TIMEOUT     seconds per step (default 1200 = 20 min)
#   MIN_FREE_PCT     memory guard threshold (default 45)
#   LOCK_DIR         lock dir (default /tmp/pnpverify/heavy.lock.d)
#   SKIP=build,export,leche,ron,l4l,leanchecker   comma list of steps to skip
#   VERIFY_RUNS      table file to append to (default <repo>/VERIFY_RUNS.md)
#
# No nanoda. Nothing is killed that we did not start. No .lean file is touched.

set -uo pipefail

MOD="${1:-PvsNP.CollapseExactD0Final}"
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO" || { echo "FATAL: cannot cd to $REPO"; exit 2; }

LEAN_BIN_DIR="${LEAN_BIN_DIR:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin}"
export PATH="$LEAN_BIN_DIR:$PATH"

STEP_TIMEOUT="${STEP_TIMEOUT:-1200}"
MIN_FREE_PCT="${MIN_FREE_PCT:-45}"
LOCK_DIR="${LOCK_DIR:-/tmp/pnpverify/heavy.lock.d}"
VERIFY_RUNS="${VERIFY_RUNS:-$REPO/VERIFY_RUNS.md}"
SKIP=",${SKIP:-},"
TMPBASE="${NDJSON_DIR:-}"
OWNDIR=0

log()  { printf '[%s] %s\n' "$(date +%H:%M:%S)" "$*"; }
fail() { log "FAIL: $*"; }

skipped() { case "$SKIP" in *",$1,"*) return 0;; *) return 1;; esac; }

# ---------------------------------------------------------------- toolchain
EXPECTED_LINE="$(tr -d '[:space:]' < lean-toolchain)"
EXPECTED_VER="${EXPECTED_LINE##*:}"
EXPECTED_VER="${EXPECTED_VER#v}"   # lean-toolchain says v4.35.0, lean --version says 4.35.0
ACTUAL_VER_STR="$(lean --version 2>&1 | head -1)"
ACTUAL_HASH="$(lean --githash 2>&1 | head -1)"

log "lean-toolchain says: $EXPECTED_LINE"
log "$ACTUAL_VER_STR"
log "githash: $ACTUAL_HASH"

if [ -z "$ACTUAL_VER_STR" ] || ! printf '%s' "$ACTUAL_VER_STR" | grep -q "version ${EXPECTED_VER}[,)]"; then
  echo
  echo "TOOLCHAIN MISMATCH — refusing to run."
  echo "  lean-toolchain : $EXPECTED_LINE  (version $EXPECTED_VER)"
  echo "  lean --version : $ACTUAL_VER_STR"
  echo "  lean binary    : $(command -v lean)"
  echo "  expected bin   : $LEAN_BIN_DIR/lean"
  [ -x "$LEAN_BIN_DIR/lean" ] || echo "  (that binary does not exist)"
  exit 3
fi

# ------------------------------------------------------------------- output
if [ -z "$TMPBASE" ]; then
  TMPBASE="$(mktemp -d /tmp/pnp-repro.XXXXXX)"
  OWNDIR=1
fi
OUT="$TMPBASE"
mkdir -p "$OUT"
SLUG="${MOD//./_}"

cleanup() {
  rm -rf "$OUT" 2>/dev/null
  # never rmdir a lock we do not hold — another lane may own it
  [ "${LOCK_HELD:-0}" = 1 ] && rmdir "$LOCK_DIR" 2>/dev/null
  return 0
}
if [ "$OWNDIR" = 1 ] && [ "${KEEP_NDJSON:-0}" != "1" ]; then
  trap cleanup EXIT INT TERM
fi

# --------------------------------------------------------------------- lock
LOCK_HELD=0
acquire_lock() {
  [ "$LOCK_HELD" = 1 ] && return 0
  mkdir -p "$(dirname "$LOCK_DIR")"
  local waited=0
  while ! mkdir "$LOCK_DIR" 2>/dev/null; do
    # stale lock: older than 30 min and no checker process alive
    if [ -d "$LOCK_DIR" ]; then
      local age=$(( $(date +%s) - $(stat -f %m "$LOCK_DIR" 2>/dev/null || echo 0) ))
      local busy
      busy=$(pgrep -f 'con-leche|con-ron|nanoda_bin|lean4lean|leanchecker' 2>/dev/null | grep -v -e "^$$\$" -e "^$PPID\$" | head -1)
      if [ "$age" -gt 1800 ] && [ -z "$busy" ]; then
        log "stale lock (${age}s old, no checker running) — removing"
        rm -rf "$LOCK_DIR"
        continue
      fi
    fi
    [ $((waited % 60)) -eq 0 ] && log "waiting for $LOCK_DIR (${waited}s)"
    sleep 5; waited=$((waited+5))
  done
  LOCK_HELD=1
}
release_lock() {
  [ "$LOCK_HELD" = 1 ] || return 0
  rmdir "$LOCK_DIR" 2>/dev/null
  LOCK_HELD=0
}

free_pct() { memory_pressure 2>/dev/null | awk '/free percentage/ {gsub("%","",$NF); print $NF}' | tail -1; }

guard_mem() {
  local f; f=$(free_pct)
  while [ -n "$f" ] && [ "$f" -lt "$MIN_FREE_PCT" ]; do
    log "free memory ${f}% < ${MIN_FREE_PCT}% — waiting 60s"
    sleep 60; f=$(free_pct)
  done
}

# -------------------------------------------------------------- measurement
tree_rss_mb() {
  local pids=("$1") out=0 i=0 p c r
  while [ $i -lt ${#pids[@]} ]; do
    p="${pids[$i]}"
    for c in $(pgrep -P "$p" 2>/dev/null); do pids+=("$c"); done
    i=$((i+1))
  done
  for p in "${pids[@]}"; do
    r=$(ps -o rss= -p "$p" 2>/dev/null | tr -d ' ')
    [ -n "$r" ] && out=$((out + r))
  done
  echo $((out / 1024))
}

LAST_RC=0; LAST_WALL=0; LAST_PEAK=0
RUN_STDOUT=""   # set to a path to send the command's stdout there instead of $OUT/<name>.out
# run_timed <name> <cmd...>   -> sets LAST_RC, LAST_WALL, LAST_PEAK
run_timed() {
  local name="$1"; shift
  local t0 t1 pid max=0 rss deadline killed=0
  log "run: $*"
  t0=$(date +%s)
  "$@" > "${RUN_STDOUT:-$OUT/$name.out}" 2> "$OUT/$name.err" &
  pid=$!
  deadline=$((t0 + STEP_TIMEOUT))
  while kill -0 "$pid" 2>/dev/null; do
    rss=$(tree_rss_mb "$pid")
    [ "${rss:-0}" -gt "$max" ] && max=$rss
    if [ "$(date +%s)" -ge "$deadline" ]; then
      log "timeout ${STEP_TIMEOUT}s — killing own pid $pid"
      kill "$pid" 2>/dev/null; killed=1; break
    fi
    sleep 1
  done
  wait "$pid" 2>/dev/null; LAST_RC=$?
  t1=$(date +%s)
  LAST_WALL=$((t1 - t0)); LAST_PEAK=$max
  if [ "$killed" = 1 ]; then LAST_RC=124; fi
  log "$name: rc=$LAST_RC wall=${LAST_WALL}s peak=${LAST_PEAK}MB"
}

fmt_row() { # kernel rc count wall peak  -> markdown row
  local k="$1" rc="$2" n="$3" w="$4" p="$5" verdict
  if [ "$rc" = 0 ]; then verdict="ok"; else verdict="FAIL"; fi
  printf '| %s | %s | %s (%s) | %s | %ss | %s MB |\n' "$MOD" "$k" "$rc" "$verdict" "$n" "$w" "$p"
}

ROWS=""
add_row() { ROWS="${ROWS}$(fmt_row "$@")"$'\n'; }

# ------------------------------------------------------------------- 1 build
if skipped build; then
  log "skip: build"
else
  run_timed build lake build "$MOD"
  if [ "$LAST_RC" != 0 ]; then fail "lake build $MOD (see $OUT/build.err)"; fi
  add_row "lake build" "$LAST_RC" "-" "$LAST_WALL" "$LAST_PEAK"
fi

# ------------------------------------------------------------------ 2 export
NDJSON="$OUT/$SLUG.ndjson"
if skipped export; then
  log "skip: export"
else
  acquire_lock; guard_mem
  if [ "${REUSE_NDJSON:-0}" = 1 ] && [ -s "$NDJSON" ]; then
    log "reusing $NDJSON ($(du -h "$NDJSON" | cut -f1))"
    LAST_RC=0; LAST_WALL=0; LAST_PEAK=0
  else
    RUN_STDOUT="$NDJSON"
    run_timed export lake env leanexport "$MOD"
    RUN_STDOUT=""
  fi
  release_lock
  if [ -s "$NDJSON" ]; then
    N=$(wc -l < "$NDJSON" | tr -d ' ')
    SZ=$(du -h "$NDJSON" | cut -f1)
    log "ndjson: $N lines, $SZ"
  else
    N=0; SZ="0B"; fail "leanexport produced no output (see $OUT/export.err)"; LAST_RC=9
  fi
  if [ "$LAST_RC" != 0 ]; then fail "leanexport $MOD"; fi
  add_row "leanexport" "$LAST_RC" "$N lines ($SZ)" "$LAST_WALL" "$LAST_PEAK"
fi

# ------------------------------------------------------- 3 con-leche / con-ron
count_leche() { grep -oE 'accepted [0-9,]+ declarations' "$1" 2>/dev/null | tail -1 | grep -oE '[0-9,]+' | tr -d ',' ; }

if skipped leche; then log "skip: con-leche"; else
  acquire_lock; guard_mem
  run_timed conleche con-leche --verified --jobs=2 "$NDJSON"
  release_lock
  CNT=$(count_leche "$OUT/conleche.err"); [ -z "${CNT:-}" ] && CNT=$(count_leche "$OUT/conleche.out")
  [ "$LAST_RC" != 0 ] && fail "con-leche rc=$LAST_RC"
  add_row "con-leche --verified --jobs=2" "$LAST_RC" "${CNT:--}" "$LAST_WALL" "$LAST_PEAK"
fi

if skipped ron; then log "skip: con-ron"; else
  acquire_lock; guard_mem
  # no flags: --no-pins / --pins are test switches and fall outside the theorem
  run_timed conron con-ron --jobs=2 "$NDJSON"
  release_lock
  CNT=$(count_leche "$OUT/conron.err"); [ -z "${CNT:-}" ] && CNT=$(count_leche "$OUT/conron.out")
  [ "$LAST_RC" != 0 ] && fail "con-ron rc=$LAST_RC"
  add_row "con-ron --jobs=2" "$LAST_RC" "${CNT:--}" "$LAST_WALL" "$LAST_PEAK"
fi

# ---------------------------------------------------------------- 4 lean4lean
if skipped l4l; then log "skip: lean4lean"; else
  # 优先用按本工具链重编的 lean4lean（toolchain 自带的是 nightly 构建，olean 头不兼容）
  L4L_DEFAULT=/tmp/lean4lean_build/.lake/build/bin/lean4lean
  if [ -z "${LEAN4LEAN_BIN:-}" ] && [ -x "$L4L_DEFAULT" ]; then
    L4L="$L4L_DEFAULT"
  else
    L4L="${LEAN4LEAN_BIN:-$(command -v lean4lean 2>/dev/null || echo "$LEAN_BIN_DIR/lean4lean")}"
  fi
  if [ ! -x "$L4L" ]; then
    fail "lean4lean binary not found (set LEAN4LEAN_BIN)"
    add_row "lean4lean" "127" "-" 0 0
  else
    acquire_lock; guard_mem
    run_timed l4l lake env "$L4L" "$MOD"
    release_lock
    CNT=$(grep -oE 'checked [0-9,]+ declarations' "$OUT/l4l.err" "$OUT/l4l.out" 2>/dev/null | tail -1 | grep -oE '[0-9,]+')
    if [ "$LAST_RC" != 0 ] && grep -q 'incompatible header' "$OUT/l4l.err" "$OUT/l4l.out" 2>/dev/null; then
      fail "lean4lean binary was built against a different Lean githash (incompatible olean header) — rebuild it for this toolchain"
    elif [ "$LAST_RC" != 0 ]; then
      fail "lean4lean rc=$LAST_RC (olean-level replay, own declarations only)"
    fi
    add_row "lean4lean (olean replay)" "$LAST_RC" "${CNT:--}" "$LAST_WALL" "$LAST_PEAK"
  fi
fi

# -------------------------------------------------------------- 5 leanchecker
if skipped leanchecker; then log "skip: leanchecker"; else
  acquire_lock; guard_mem
  run_timed leanchecker lake env leanchecker "$MOD"
  release_lock
  [ "$LAST_RC" != 0 ] && fail "leanchecker rc=$LAST_RC"
  add_row "leanchecker (olean replay)" "$LAST_RC" "-" "$LAST_WALL" "$LAST_PEAK"
fi

# ------------------------------------------------------------------- 6 table
TS="$(date '+%Y-%m-%d %H:%M:%S %Z')"
HEADER="| 模块 | 内核 | RC | 条数 | 耗时 | 峰值内存 |
|---|---|---|---|---|---|"

{
  echo "## $TS — $MOD"
  echo
  echo "$HEADER"
  printf '%s' "$ROWS"
  echo
  echo "峰值内存 = 进程树 RSS 之和，共享的 mmap 页（mathlib olean）会在多个进程里重复计入，故数值高于单进程 footprint。"
} | tee "$OUT/table.md"

if [ -f "$VERIFY_RUNS" ]; then
  { echo; cat "$OUT/table.md"; } >> "$VERIFY_RUNS"
else
  { echo "# VERIFY_RUNS — append-only log of scripts/reproduce.sh"; echo; cat "$OUT/table.md"; } > "$VERIFY_RUNS"
fi
log "appended to $VERIFY_RUNS"

NF=$(printf '%s' "$ROWS" | grep -c 'FAIL' || true)
if [ "${NF:-0}" -gt 0 ]; then
  log "RESULT: $NF step(s) FAILED — table kept, see $VERIFY_RUNS"
  exit 1
fi
log "RESULT: all steps rc=0"
exit 0
