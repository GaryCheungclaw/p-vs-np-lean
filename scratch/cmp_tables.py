#!/usr/bin/env python3
"""逐项对比 Lean 表 (f4tab / U4tab) 与 Python 表 (I / C)。"""
import re
import os

D = os.path.dirname(os.path.abspath(__file__))


def load(fn):
    out = {}
    for line in open(os.path.join(D, fn)):
        m = re.match(r"^(f4tab|U4tab|I|C) (\d+)(?: (\d+))? = (-?\d+)$", line.strip())
        if m:
            out[(m.group(1), int(m.group(2)), int(m.group(3) or -1))] = int(m.group(4))
    return out


L = load("lean_tables.txt")
P = load("py_tables.txt")
print("loaded lean entries:", len(L), " py entries:", len(P))

print("\n== f4tab p (unordered) vs I p (ordered): expect 2*f4tab == I ==")
ok_f = 0
for p in range(17):
    f = L[("f4tab", p, -1)]
    i = P[("I", p, -1)]
    same = (2 * f == i)
    ok_f += same
    print("p=%2d  f4tab=%3d  2*f4tab=%3d  I=%3d  %s"
          % (p, f, 2 * f, i, "OK" if same else "*** DIFF ***"))

print("\n== U4tab p q vs C p q ==")
ok_u = 0
tot_u = 0
bad = []
for p in range(17):
    for q in range(17):
        u = L[("U4tab", p, q)]
        c = P[("C", p, q)]
        tot_u += 1
        if u == c:
            ok_u += 1
        else:
            bad.append((p, q, u, c))

print("U4tab vs C: match %d / %d, mismatch %d" % (ok_u, tot_u, len(bad)))
print("f4tab vs I (2*f4tab==I): match %d / 17, mismatch %d" % (ok_f, 17 - ok_f))
for b in bad[:40]:
    print("  MISMATCH p=%d q=%d lean=%d py=%d" % b)

asym = [(p, q) for p in range(17) for q in range(17)
        if L[("U4tab", p, q)] != L[("U4tab", q, p)]]
print("\nU4tab asymmetric pairs:", len(asym), asym[:10])
asym_c = [(p, q) for p in range(17) for q in range(17)
          if P[("C", p, q)] != P[("C", q, p)]]
print("C asymmetric pairs:", len(asym_c), asym_c[:10])

# 对称化后的对比（若 C 有非对称，检查 min/max 口径）
if asym_c:
    bad2 = [(p, q) for p in range(17) for q in range(17)
            if L[("U4tab", p, q)] != max(P[("C", p, q)], P[("C", q, p)])]
    print("U4tab vs max(C[p][q],C[q][p]): mismatch", len(bad2), bad2[:10])
