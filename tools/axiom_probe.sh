#!/bin/bash
# tools/axiom_probe.sh — 远程跑 PvsNP/AxiomProbe.lean，每条定理压成一行（含公理表）
set -u
lake build PvsNP.AxiomProbe || { echo "BUILD FAILED"; exit 1; }
lake env lean PvsNP/AxiomProbe.lean > /tmp/axiom_out.txt 2>&1
echo "=== raw lines: $(wc -l < /tmp/axiom_out.txt) ==="
python3 - <<'PY'
import re
txt = open('/tmp/axiom_out.txt').read()
blocks = re.split(r"\n(?='PvsNP\.)", txt)
ok = bad = 0
for b in blocks:
    b = ' '.join(b.split())
    m = re.match(r"'([^']+)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)", b)
    if not m:
        if 'error' in b.lower():
            print('RAW:', b[:300])
        continue
    name = m.group(1)
    axl = [a.strip() for a in (m.group(3) or '').split(',') if a.strip()]
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    extra = [a for a in axl if a not in allowed]
    mark = 'DIRTY' if extra else 'clean'
    if extra: bad += 1
    else: ok += 1
    print(f"{mark}\t{name}\t[{', '.join(axl)}]")
print(f"=== clean={ok} dirty={bad} total={ok+bad} ===")
PY
grep -nE "^error" /tmp/axiom_out.txt | head -5
