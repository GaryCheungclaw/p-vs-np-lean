#!/bin/zsh
# 外部内核验证流水线（P vs NP in Lean 仓库）
# 用法: ./scripts/verify_external.sh [模块名] [输出目录]
# 默认: PvsNP.CollapseExactD0Final -> /tmp/pnpverify
set -u
MOD="${1:-PvsNP.CollapseExactD0Final}"
OUT="${2:-/tmp/pnpverify}"
LEANBIN="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin"
REPO="$(cd "$(dirname "$0")/.." && pwd)"
mkdir -p "$OUT"
LOCK="$OUT/heavy.lock.d"

export PATH="$LEANBIN:$PATH"

log() { print -r -- "[$(date +%H:%M:%S)] $*" }

acquire() {
  while ! mkdir "$LOCK" 2>/dev/null; do sleep 20; done
  trap 'rmdir "$LOCK" 2>/dev/null' EXIT INT TERM
}
release() { rmdir "$LOCK" 2>/dev/null }

mem_free() { memory_pressure | awk '/free percentage/ {gsub("%","",$NF); print $NF}'; }

guard() {
  local f
  f=$(mem_free)
  while [ "${f:-0}" -lt 45 ]; do
    log "内存空闲 ${f}% < 45%，等 60s"
    sleep 60; f=$(mem_free)
  done
}

cd "$REPO" || exit 1
NDJSON="$OUT/${MOD//./_}.ndjson"

# 1) 导出
acquire; guard
log "导出 $MOD -> $NDJSON"
if [ ! -s "$NDJSON" ] || [ "${FORCE_EXPORT:-0}" = "1" ]; then
  /usr/bin/time -l lake env leanexport "$MOD" > "$NDJSON" 2> "$OUT/export.time"
  log "导出完成: $(du -h "$NDJSON" | cut -f1)，$(wc -l < "$NDJSON") 行"
else
  log "复用已有导出: $(du -h "$NDJSON" | cut -f1)"
fi
release

# 2) nanoda
acquire; guard
cat > "$OUT/nanoda_cfg.json" <<EOF
{"export_file_path":"$NDJSON","permitted_axioms":["propext","Quot.sound","Classical.choice"],"unpermitted_axiom_hard_error":false,"nat_extension":true,"string_extension":true}
EOF
log "nanoda 检查中"
/usr/bin/time -l nanoda_bin "$OUT/nanoda_cfg.json" > "$OUT/nanoda.out" 2> "$OUT/nanoda.err"
NANODA_EXIT=$?
log "nanoda exit=$NANODA_EXIT"
release

# 3) con-leche
acquire; guard
log "con-leche 检查中"
/usr/bin/time -l con-leche --jobs=2 "$NDJSON" > "$OUT/conleche.out" 2> "$OUT/conleche.err"
CL_EXIT=$?
log "con-leche exit=$CL_EXIT"
release

# 4) con-ron
acquire; guard
log "con-ron 检查中"
/usr/bin/time -l con-ron --no-pins --jobs=2 "$NDJSON" > "$OUT/conron.out" 2> "$OUT/conron.err"
CR_EXIT=$?
log "con-ron exit=$CR_EXIT"
release

print -r -- "模块 $MOD"
print -r -- "nanoda exit=$NANODA_EXIT  con-leche exit=$CL_EXIT  con-ron exit=$CR_EXIT"
print -r -- "0 = 通过；非 0 见 $OUT/*.err"
