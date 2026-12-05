#!/usr/bin/env python3
"""
depth4_feas.py — 判定「是否存在 term ⊆ ODD 且 |term| ≥ need」，clause 数 k 给定。
与 depth4_maxterm_ilp.py 同一编码，但目标是可行性（加一行 Σ v_p ≥ need），
没有优化目标——HiGHS 只需找可行点/证明不可行。

infeasible ⟹ 该 k 下不存在这么大（或更大）的 term，是**精确结论**。
"""
import sys, os, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix, csr_matrix
sys.path.insert(0, os.path.dirname(__file__))
from depth4_recon import atom_table, clause_table, parity_mask

def feas(n, k, need, tl=300, verbose=True):
    N, odd = parity_mask(n)
    atoms = sorted(atom_table(n, 2)); na = len(atoms)
    even_pts = [p for p in range(N) if not ((odd >> p) & 1)]
    odd_pts = [p for p in range(N) if (odd >> p) & 1]
    nX = k * na; nU = k * len(even_pts); nV = len(odd_pts); nv = nX + nU + nV
    yi = lambda j, a: j * na + a
    ui = lambda j, ei: nX + j * len(even_pts) + ei
    vi = lambda pi: nX + nU + pi
    rows = []
    for j in range(k):
        rows.append(({yi(j, a): 1.0 for a in range(na)}, 2.0, 2.0))
    for j in range(k - 1):
        d = {}
        for a in range(na):
            d[yi(j, a)] = float(a); d[yi(j + 1, a)] = -float(a)
        rows.append((d, -np.inf, -1.0))
    contains = {p: [a for a in range(na) if (atoms[a] >> p) & 1] for p in range(N)}
    for ei, e in enumerate(even_pts):
        for j in range(k):
            d = {yi(j, a): 1.0 for a in contains[e]}
            d[ui(j, ei)] = 2.0
            rows.append((d, -np.inf, 2.0))
    for ei in range(len(even_pts)):
        rows.append(({ui(j, ei): 1.0 for j in range(k)}, 1.0, np.inf))
    for pi, p in enumerate(odd_pts):
        for j in range(k):
            d = {yi(j, a): 1.0 for a in contains[p]}
            d[vi(pi)] = -1.0
            rows.append((d, 0.0, np.inf))
    # 目标：Σ v ≥ need
    rows.append(({vi(pi): 1.0 for pi in range(nV)}, float(need), np.inf))
    nr = len(rows)
    A = lil_matrix((nr, nv)); lo = np.empty(nr); hi = np.empty(nr)
    for i, (d, l, h) in enumerate(rows):
        for col, val in d.items():
            A[i, col] = val
        lo[i] = l; hi[i] = h
    A = csr_matrix(A)
    lb = np.zeros(nv); ub = np.ones(nv); ub[:nX] = 2.0
    t0 = time.time()
    res = milp(c=np.zeros(nv), constraints=LinearConstraint(A, lo, hi),
               integrality=np.ones(nv), bounds=Bounds(lb, ub),
               options={"time_limit": float(tl), "mip_rel_gap": 0.0, "disp": False})
    dt = time.time() - t0
    status = res.status
    if status == 2:
        print(f"  n={n} k={k} need={need}: INFEASIBLE（精确，无此 term） ({dt:.0f}s)", flush=True)
        return "infeasible"
    if status == 0:
        x = np.round(res.x).astype(int)
        chosen = []
        for j in range(k):
            aa = [a for a in range(na) if x[yi(j, a)]]
            m = (1 << N) - 1
            for a in aa:
                m &= atoms[a]
            chosen.append(m)
        T = (1 << N) - 1
        for m in chosen:
            T &= m
        print(f"  n={n} k={k} need={need}: FEASIBLE |T|={bin(T).count('1')} "
              f"({'⊆ODD' if (T & ~odd)==0 else 'BUG not ⊆ODD'}) ({dt:.0f}s)", flush=True)
        print(f"      clauses = {chosen}", flush=True)
        return "feasible"
    print(f"  n={n} k={k} need={need}: status={status} {res.message} ({dt:.0f}s)", flush=True)
    return "unknown"

if __name__ == "__main__":
    n = int(sys.argv[1]); need = int(sys.argv[2]); K = int(sys.argv[3])
    tl = float(os.environ.get("TL", "240"))
    for k in range(1, K + 1):
        r = feas(n, k, need, tl=tl)
        if r == "feasible" or r == "unknown":
            pass
