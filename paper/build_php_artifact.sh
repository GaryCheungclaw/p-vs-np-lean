#!/usr/bin/env bash
# Build paper/out/php_artifact_1206.pdf from paper/PHP_ARTIFACT_1206.md.
# Same chain as build_pdf.sh: pandoc (Markdown -> LaTeX) -> tectonic (LaTeX -> PDF).
# PingFang SC is used for both Latin and CJK so ≤ ≥ π μ ① ② render without gaps;
# pdf_header_php.tex adds \newunicodechar mappings for ⇒ and ↔ (LM/PingFang lack them in text mode).
set -euo pipefail
cd "$(dirname "$0")"

PANDOC=${PANDOC:-$HOME/.local/bin/pandoc}
TECTONIC=${TECTONIC:-$HOME/.local/bin/tectonic}
mkdir -p out

"$PANDOC" PHP_ARTIFACT_1206.md \
  -o out/php_artifact_1206.pdf \
  --pdf-engine="$TECTONIC" \
  --lua-filter=tools/pdf_wrap.lua \
  -H tools/pdf_header_php.tex \
  -V geometry:margin=2.5cm \
  -V fontsize=11pt \
  -V monofont=Menlo \
  -V mainfont="PingFang SC" \
  -V CJKmainfont="PingFang SC" \
  --columns=45

echo "wrote out/php_artifact_1206.pdf"
