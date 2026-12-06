"""Exact ILP for cap3(n): maximum size of a subset A of the ODD-weight points of
Q_n that is 3-CNF definable in the Lean sense (Definable3N, PvsNP/EvenCovered.lean):

  Definable3N n A  <=>  forall x < 2^n, x notin A, exists T subset [n], |T| <= 3,
                        with  forall a in A:  a and x disagree somewhere in T

i.e. every point outside A lies in a codim<=3 subcube that is disjoint from A.

Covering reformulation used here (exact, no relaxation):
  variables  a_x in {0,1}  for every point x (a_x = 0 forced for even x)
             z_S in {0,1}  for every codim<=3 subcube S  (z_S = 1: S is A-free)
  constraints
    (consistency)  a_v + z_S <= 1        for every odd v and every subcube S with v in S
    (coverage)     a_x + sum_{S ni x} z_S >= 1   for every x in [2^n]
  objective  max sum_{odd v} a_v

Equivalence: z_S = 1 <=> no odd point of S is in A <=> S ∩ A = ∅ (A is all-odd).
Coverage of x says: either x in A, or some A-free subcube passes through x.  Exactly
Definable3N.  (Note: coverage is required for ALL x, including odd x outside A.)

Usage:  cap3_ilp.py n [n ...]   with --time-limit SECONDS
"""
import sys
import time
import itertools
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import coo_matrix


def wt(x):
    return bin(x).count("1")


def enumerate_subcubes(n):
    """All codim<=3 subcubes as tuples of member points.  Returns list of
    (T, pattern, members)."""
    out = []
    coords = range(n)
    for k in range(4):
        for T in itertools.combinations(coords, k):
            for pat in range(1 << k):
                members = []
                for x in range(1 << n):
                    ok = True
                    for j, i in enumerate(T):
                        if ((x >> i) & 1) != ((pat >> j) & 1):
                            ok = False
                            break
                    if ok:
                        members.append(x)
                out.append((T, pat, members))
    return out


def solve(n, time_limit=1800, gap=0.0, verbose=True):
    N = 1 << n
    cubes = enumerate_subcubes(n)
    nc = len(cubes)
    # variables: a_0..a_{N-1} (indices 0..N-1), z for cubes (N..N+nc-1)
    nvar = N + nc
    rows, cols, vals = [], [], []
    lb, ub = [], []
    r = 0

    a_idx = lambda x: x
    z_idx = lambda s: N + s

    # consistency: a_v + z_S <= 1 for odd v in S
    for s, (T, pat, members) in enumerate(cubes):
        for v in members:
            if wt(v) % 2 == 1:
                rows += [r, r]
                cols += [a_idx(v), z_idx(s)]
                vals += [1.0, 1.0]
                lb.append(-np.inf); ub.append(1.0)
                r += 1

    # coverage: a_x + sum_{S ni x} z_S >= 1  ->  -a_x - sum z_S <= -1
    cube_of_point = [[] for _ in range(N)]
    for s, (T, pat, members) in enumerate(cubes):
        for x in members:
            cube_of_point[x].append(s)
    for x in range(N):
        rows.append(r); cols.append(a_idx(x)); vals.append(-1.0)
        for s in cube_of_point[x]:
            rows.append(r); cols.append(z_idx(s)); vals.append(-1.0)
        lb.append(-np.inf); ub.append(-1.0)
        r += 1

    A = coo_matrix((vals, (rows, cols)), shape=(r, nvar)).tocsr()
    c = np.zeros(nvar)
    for x in range(N):
        if wt(x) % 2 == 1:
            c[a_idx(x)] = -1.0

    lo = np.zeros(nvar); hi = np.ones(nvar)
    for x in range(N):
        if wt(x) % 2 == 0:
            hi[a_idx(x)] = 0.0

    t0 = time.time()
    res = milp(c=c, constraints=LinearConstraint(A, lb, ub),
               integrality=np.ones(nvar), bounds=Bounds(lo, hi),
               options={"time_limit": time_limit, "mip_rel_gap": gap,
                        "presolve": True, "disp": verbose})
    el = time.time() - t0
    val = -res.fun if res.fun is not None else None
    return res, val, el, (N, nc, r, nvar)


def extract_A(res, n):
    N = 1 << n
    return sorted(x for x in range(N) if wt(x) % 2 == 1 and res.x[x] > 0.5)


def check_definable(A, n, want_witness=False):
    """Direct O(2^n * 93 * |A|) verification of Definable3N. Returns (ok, x_bad)."""
    Aset = set(A)
    cubes = enumerate_subcubes(n)
    cube_of_point = [[] for _ in range(1 << n)]
    for T, pat, members in cubes:
        mset = set(members)
        for x in members:
            cube_of_point[x].append(mset)
    for x in range(1 << n):
        if x in Aset:
            continue
        ok = any(all(v not in Aset for v in ms) for ms in cube_of_point[x])
        if not ok:
            return False, x
    return True, None


if __name__ == "__main__":
    args = [a for a in sys.argv[1:]]
    tl = 1800
    gaps = 0.0
    ns = []
    i = 0
    while i < len(args):
        if args[i] == "--time-limit":
            tl = float(args[i + 1]); i += 2
        elif args[i] == "--gap":
            gaps = float(args[i + 1]); i += 2
        else:
            ns.append(int(args[i])); i += 1
    for n in ns:
        res, val, el, dims = solve(n, time_limit=tl, gap=gaps)
        print(f"n={n}: status={res.status} ({res.message})  objective={val} "
              f"time={el:.1f}s  dims(vars,Ncubes,rows)={dims}", flush=True)
        if res.x is not None:
            A = extract_A(res, n)
            ok, bad = check_definable(A, n)
            print(f"   |A|={len(A)}  definable_verified={ok}" +
                  ("" if ok else f"  FAILS at x={bad}") +
                  f"  mip_gap={getattr(res,'mip_gap',None)}", flush=True)
            if ok:
                print("   A=", A, flush=True)
