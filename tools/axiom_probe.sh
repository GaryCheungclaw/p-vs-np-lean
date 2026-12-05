#!/bin/bash
# tools/axiom_probe.sh — 远程跑 PvsNP/AxiomProbe.lean，压成每条一行
set -u
lake build PvsNP.AxiomProbe || { echo "BUILD FAILED"; exit 1; }
lake env lean PvsNP/AxiomProbe.lean > /tmp/axiom_out.txt 2>&1
echo "=== raw lines: $(wc -l < /tmp/axiom_out.txt) ==="
python3 - <<'PY'
import re
txt = open('/tmp/axiom_out.txt').read()
# 拼回被换行拆开的输出
blocks = re.split(r"\n(?='PvsNP\.)", txt)
ok = bad = 0
for b in blocks:
    b = ' '.join(b.split())
    m = re.match(r"'([^']+)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)", b)
    if not m:
        if 'error' in b.lower() or 'sorry' in b:
            print('RAW:', b[:300])
        continue
    name, rest = m.group(1), b[m.end(2) if m.group(2) else m.end(1):]
    ax = m.group(3) if m.group(3) else ''
    axl = [a.strip() for a in ax.split(',') if a.strip()]
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    extra = [a for a in axl if a not in allowed]
    if extra:
        bad += 1
        print(f"BAD {name} [{', '.join(axl)}]")
    else:
        ok += 1
        print(f"OK  {name}")
print(f"=== clean={ok} dirty={bad} ===")
PY
grep -nE "^(error|warning)" /tmp/axiom_out.txt | head -5
