#!/usr/bin/env python3
"""
depth4_maxterm_ilp.py — 精确 ILP（scipy/HiGHS）求
「深度 4、宽度 2 的单个 term ⊆ ODD 的最大点数」，clause 个数 k 给定。

编码（atom 视角，比 clause 视角小 20 倍）:
  clause = 两个 atom 的并（可重复）；ys[j,a] ∈ {0,1}, Σ_a ys[j,a] = 2.
  偶点 e:  u[j,e] = 1 ⟺ slot j 的 clause 排除 e ⟺ Σ_{a∋e} ys[j,a] = 0
           线性化: Σ_{a∋e} ys[j,a] + 2·u[j,e] ≤ 2  且  Σ_j u[j,e] ≥ 1
  奇点 p:  v[p] = 1 ⟹ 所有 slot 的 clause 都含 p
           线性化: v[p] ≤ Σ_{a∋p} ys[j,a]  (∀j)
  目标: max Σ v[p].

HiGHS 是精确 B&B；mip_rel_gap=0 ⟹ 报告值是给定 k 的真最优（除非打印 timeout）。
"""
import sys, os, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix, csr_matrix
sys.path.insert(0, os.path.dirname(__file__))
from depth4_recon import atom_table, clause_table, parity_mask

def solve(n, k, tl=300, verbose=True):
    N, odd = parity_mask(n)
    atoms = sorted(atom_table(n, 2))
    na = len(atoms)
    even_pts = [p for p in range(N) if not ((odd >> p) & 1)]
    odd_pts = [p for p in range(N) if (odd >> p) & 1]
    nX = k * na
    nU = k * len(even_pts)
    nV = len(odd_pts)
    nv = nX + nU + nV
    yi = lambda j, a: j * na + a
    ui = lambda j, ei: nX + j * len(even_pts) + ei
    vi = lambda pi: nX + nU + pi
    rows = []
    # Σ_a ys[j,a] = 2  (clause = 2 atoms，可重复)
    for j in range(k):
        rows.append(({yi(j, a): 1.0 for a in range(na)}, 2.0, 2.0))
    # 对称性: atom 索引和逐 slot 递增
    for j in range(k - 1):
        d = {}
        for a in range(na):
            d[yi(j, a)] = float(a)
            d[yi(j + 1, a)] = -float(a)
        rows.append((d, -np.inf, -1.0))
    contains = {p: [a for a in range(na) if (atoms[a] >> p) & 1] for p in range(N)}
    for ei, e in enumerate(even_pts):
        ca = contains[e]
        for j in range(k):
            d = {yi(j, a): 1.0 for a in ca}
            d[ui(j, ei)] = 2.0
            rows.append((d, -np.inf, 2.0))
    for ei in range(len(even_pts)):
        rows.append(({ui(j, ei): 1.0 for j in range(k)}, 1.0, np.inf))
    for pi, p in enumerate(odd_pts):
        ca = contains[p]
        for j in range(k):
            d = {yi(j, a): 1.0 for a in ca}
            d[vi(pi)] = -1.0
            rows.append((d, 0.0, np.inf))
    nr = len(rows)
    A = lil_matrix((nr, nv))
    lo = np.empty(nr); hi = np.empty(nr)
    for i, (d, l, h) in enumerate(rows):
        for col, val in d.items():
            A[i, col] = val
        lo[i] = l; hi[i] = h
    A = csr_matrix(A)
    c = np.zeros(nv); c[nX + nU:] = -1.0
    lb = np.zeros(nv); ub = np.ones(nv)
    ub[:nX] = 2.0  # ys[j,a] ∈ {0,1,2}：同一 atom 可用两次（= 单 atom clause）
    t0 = time.time()
    res = milp(c=c, constraints=LinearConstraint(A, lo, hi),
               integrality=np.ones(nv), bounds=Bounds(lb, ub),
               options={"time_limit": float(tl), "mip_rel_gap": 0.0, "disp": False})
    dt = time.time() - t0
    if res.x is None:
        if getattr(res, "status", None) == 2:
            if verbose: print(f"  n={n} k={k}: 不可行（0 个term）({dt:.1f}s)", flush=True)
            return 0, dt, None, True
        if verbose: print(f"  n={n} k={k}: 无解 {res.message} ({dt:.1f}s)", flush=True)
        return None, dt, None, False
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
    osz = bin(T).count("1")
    timedout = res.status == 1  # time limit
    if verbose:
        print(f"  n={n} k={k}: max |T| = {osz}  (status={res.status}{' TIMEOUT' if timedout else ''}, {dt:.1f}s)", flush=True)
    return osz, dt, chosen, (not timedout)

if __name__ == "__main__":
    n = int(sys.argv[1]); K = int(sys.argv[2])
    tl = float(os.environ.get("TL", "120"))
    out = {}
    for k in range(1, K + 1):
        r, dt, chosen, exact = solve(n, k, tl=tl)
        out[k] = (r, "exact" if exact else "timeout")
        if r is None:
            break
    print()
    print(f"n={n}: k -> max|term⊆ODD|: {out}")
    print(f"2^floor(n/2) = {2**(n//2)};  |ODD| = {bin(parity_mask(n)[1]).count('1')}")
