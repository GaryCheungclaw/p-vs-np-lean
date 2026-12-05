#!/usr/bin/env bash
# Build paper/out/manuscript.pdf from paper/manuscript.md.
#
# The manuscript text is never modified: the script copies it to a temp file
# and only touches two typographic details there:
#   1. the column-width hint of the one table that holds 64-character SHA-256
#      digests (dash counts of the pipe-table delimiter row only, no cell text);
#   2. nothing else.
# Long monospace tokens are made breakable by tools/pdf_wrap.lua so they cannot
# run past the right margin, and ⁰ is mapped to a real superscript.
set -euo pipefail
cd "$(dirname "$0")"

PANDOC=${PANDOC:-$HOME/.local/bin/pandoc}
TECTONIC=${TECTONIC:-$HOME/.local/bin/tectonic}
mkdir -p out

BUILD=$(mktemp -t manuscript_build.XXXXXX.md)
trap 'rm -f "$BUILD"' EXIT

python3 - "$PWD/manuscript.md" "$BUILD" <<'PY'
import sys
src, dst = sys.argv[1], sys.argv[2]
lines = open(src, encoding="utf-8").read().split("\n")
out = []
i = 0
while i < len(lines):
    line = lines[i]
    out.append(line)
    # widen the digest column of the certificate table: dashes only
    if line.startswith("| object | SHA-256"):
        out.append("|----------|------------------------------------------------------------|")
        i += 1  # skip the original delimiter row
    i += 1
open(dst, "w", encoding="utf-8").write("\n".join(out))
PY

"$PANDOC" "$BUILD" \
  -o out/manuscript.pdf \
  --pdf-engine="$TECTONIC" \
  --metadata-file=metadata.yaml \
  --lua-filter=tools/pdf_wrap.lua \
  -H tools/pdf_header.tex \
  -V geometry:margin=2.5cm \
  -V fontsize=11pt \
  -V monofont=Menlo \
  --columns=45 \
  --toc

echo "wrote out/manuscript.pdf"
