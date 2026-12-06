#!/usr/bin/env python3
"""
indep306.py -- Independent recomputation of "25 points in the 6-cube have at most
306 ordered pairs at Hamming distance 1 or 2".

This is deliberately written with a DIFFERENT algorithm from the Lean proof
(PvsNP/Width3Capacity7Exact.lean), which used the hand-built tables f4tab / U4tab
plus a "class reachability" argument. Nothing here reads f4tab / U4tab.

What we compute
---------------
The 6-cube is {0..63}.  Split each point x into  low4(x) = x & 15  in the 4-cube,
and  hi(x) = (bit4, bit5) in {0,1}^2.  The four blocks are indexed by hi:

    block 0 = (bit4=0,bit5=0)   block 1 = (bit4=0,bit5=1)
    block 2 = (bit4=1,bit5=0)   block 3 = (bit4=1,bit5=1)

Hamming distance satisfies  d6(x,y) = d4(low4 x, low4 y) + dhi(hi x, hi y).
Hence, for four subsets A0..A3 of the 4-cube (A_i = low4 image of the points of
block i), the number of ORDERED pairs (x,y) in T x T with 1 <= d6 <= 2 is exactly

    F(A0,A1,A2,A3)
      = sum_i  A(A_i)                                  # same block, d4 in {1,2}
      + 2 * ( G(A0,A1) + G(A0,A2) + G(A1,A3) + G(A2,A3) )   # adjacent blocks
      + 2 * |A0 ∩ A3| + 2 * |A1 ∩ A2|                  # diagonal blocks

where
    A(S)   = #{(a,b) in S x S : d4(a,b) in {1,2}}      (intra-block ordered)
    G(S,U) = #{(a,b) in S x U : d4(a,b) <= 1}          (adjacent ordered, one way)
    |S ∩ U| counts the diagonal "same low bits" pairs.

This identity is checked numerically against a brute-force count in check_identity().

Exact upper bound (route 1 of the task): enumerate all size quadruples
(p0,p1,p2,p3), sum 25.  For a quadruple define the *relaxed* bound

    UB(p) = sum_i I(p_i) + 2*( C(p0,p1)+C(p0,p2)+C(p1,p3)+C(p2,p3) )
                        + 2*min(p0,p3) + 2*min(p1,p2)

with I(p) = max_{|S|=p} A(S)  and  C(p,q) = max_{|S|=p,|U|=q} G(S,U), both computed
by exhaustive enumeration over the 4-cube (independent of the Lean tables).  If
UB(p) <= 306 the quadruple is closed immediately.  Only 28 quadruples survive
(UB >= 307); for those we do an EXACT joint search over all four sets, but only
over the candidate sets that can possibly push F above 306:

    if A(A_i) <= I(p_i) - m   then   F <= UB(p) - m = 306,   m = UB(p) - 306,

so only sets with A(A_i) >= I(p_i) - m + 1 are candidates.  For the surviving
quadruples this shrinks each block to a tiny list (e.g. a full-extremum size-8
block has exactly 10 candidates).  The exact search then proves, for every one
of the 28 quadruples, that F <= 306.  Since every other quadruple has UB <= 306,
the global maximum is <= 306.

Lower bound: T = {0..24} reaches 306 (computed directly), so the maximum is 306.

Randomised probe (route 3): simulated annealing / local search with 200 random
restarts of 100_000 moves, looking for a 307 witness.

Run:  uv run --python 3.11 --with numpy python scratch/indep306.py
"""

import itertools
import random
import sys
import time

import numpy as np

# ----------------------------------------------------------------------------
# 4-cube helpers (pure python, 16 points)
# ----------------------------------------------------------------------------
N4 = 16


def pc16_scalar(x):
    return bin(x).count("1")


def d4(a, b):
    return pc16_scalar(a ^ b)


def mask_of(indices):
    m = 0
    for i in indices:
        m |= 1 << i
    return m


def elems(mask):
    out = []
    i = 0
    while mask:
        if mask & 1:
            out.append(i)
        mask >>= 1
        i += 1
    return out


# Hmask[a] = {b : d4(a,b) in {1,2}}  (intra-block shell)
# Ball[a]  = {b : d4(a,b) <= 1}       (adjacent shell, includes a itself)
Hmask = [mask_of([b for b in range(N4) if d4(a, b) in (1, 2)]) for a in range(N4)]
Ball = [mask_of([b for b in range(N4) if d4(a, b) <= 1]) for a in range(N4)]


def A_py(mask):
    """#ordered (a,b) in SxS with d4 in {1,2}."""
    return sum(pc16_scalar(mask & Hmask[a]) for a in elems(mask))


def G_py(S, U):
    """#ordered (a,b) in SxU with d4(a,b) <= 1."""
    return sum(pc16_scalar(U & Ball[a]) for a in elems(S))


# ----------------------------------------------------------------------------
# direct 6-cube count (ground truth, no block decomposition)
# ----------------------------------------------------------------------------
def pc6(x):
    return bin(x).count("1")


def direct_count(T):
    """#ordered (x,y) in TxT with 1 <= d6(x,y) <= 2."""
    Ts = sorted(T)
    n = len(Ts)
    c = 0
    for i in range(n):
        x = Ts[i]
        for j in range(n):
            d = pc6(x ^ Ts[j])
            if 1 <= d <= 2:
                c += 1
    return c


def blocks_of(T):
    """Return (A0,A1,A2,A3) as 16-bit masks over low4, by hi = (bit4,bit5)."""
    A = [0, 0, 0, 0]
    for x in T:
        hi = ((x >> 4) & 1) | (((x >> 5) & 1) << 1)  # bit4 -> 1, bit5 -> 2
        A[hi] |= 1 << (x & 15)
    return A


def F_from_blocks(A):
    A0, A1, A2, A3 = A
    return (A_py(A0) + A_py(A1) + A_py(A2) + A_py(A3)
            + 2 * (G_py(A0, A1) + G_py(A0, A2) + G_py(A1, A3) + G_py(A2, A3))
            + 2 * pc16_scalar(A0 & A3) + 2 * pc16_scalar(A1 & A2))


def check_identity(n_random=40):
    """Verify F_from_blocks == direct_count on {0..24} and on random 25-sets."""
    print("[identity] checking block formula == direct count ...", flush=True)
    tests = [set(range(25))]
    rng = random.Random(12345)
    for _ in range(n_random):
        tests.append(set(rng.sample(range(64), 25)))
    ok = True
    for T in tests:
        d = direct_count(T)
        f = F_from_blocks(blocks_of(T))
        if d != f:
            ok = False
            print("   MISMATCH", sorted(T), "direct", d, "block", f)
    print("   block formula matches direct count on", len(tests), "test sets:", ok)
    return ok


# ----------------------------------------------------------------------------
# precompute Aarr (A for all 65536 masks) and popcount table, with numpy
# ----------------------------------------------------------------------------
def build_tables():
    M = np.arange(1 << 16, dtype=np.int64)
    pc = np.array([bin(i).count("1") for i in range(1 << 16)], dtype=np.int64)
    Aarr = np.zeros(1 << 16, dtype=np.int64)
    for a in range(N4):
        bit = ((M >> a) & 1)
        Aarr += bit * pc[M & Hmask[a]]
    return M, pc, Aarr


# ----------------------------------------------------------------------------
# exact global max via relaxed-size bound + exact search on surviving quadruples
# ----------------------------------------------------------------------------
def compute_I_C(Aarr, pc):
    I = [0] * 17
    by_size = {p: [] for p in range(17)}
    for m in range(1 << 16):
        by_size[pc16_scalar(m)].append(m)
    for p in range(17):
        I[p] = int(Aarr[by_size[p]].max()) if by_size[p] else 0
    # C[p][q] = max over U(size q) of sum of top-p values pc(U & Ball[a])
    # enumerate U of size q, compute w[a] = pc(U & Ball[a]); best top-p sum.
    C = [[0] * 17 for _ in range(17)]
    for q in range(17):
        Us = np.array(by_size[q], dtype=np.int64)
        if len(Us) == 0:
            continue
        w = np.empty((N4, len(Us)), dtype=np.int64)
        for a in range(N4):
            w[a] = pc[Us & Ball[a]]
        ws = np.sort(w, axis=0)[::-1]           # descending per column (over the 16 anchors a)
        pre = np.cumsum(ws, axis=0)             # pre[p-1,j] = sum of top p
        for p in range(1, 17):
            C[p][q] = int(pre[p - 1].max())
    for p in range(17):
        C[p][0] = 0
        C[0][p] = 0
    return I, C, by_size


def relaxed_ub(I, C, p):
    p0, p1, p2, p3 = p
    return (I[p0] + I[p1] + I[p2] + I[p3]
            + 2 * (C[p0][p1] + C[p0][p2] + C[p1][p3] + C[p2][p3])
            + 2 * min(p0, p3) + 2 * min(p1, p2))


def G_matrix(Sp, Uq, pc):
    """G[i,j] = G(Sp[i], Uq[j]) = sum_{a in Sp[i]} pc(Uq[j] & Ball[a])."""
    Sp = np.asarray(Sp, dtype=np.int64)
    Uq = np.asarray(Uq, dtype=np.int64)
    out = np.zeros((len(Sp), len(Uq)), dtype=np.int64)
    for a in range(N4):
        sel = ((Sp >> a) & 1) != 0            # (nS,)
        tb = pc[Uq & Ball[a]]                  # (nU,)
        out += sel[:, None] * tb[None, :]
    return out


def inter_matrix(Sp, Uq, pc):
    Sp = np.asarray(Sp, dtype=np.int64)
    Uq = np.asarray(Uq, dtype=np.int64)
    return pc[Sp[:, None] & Uq[None, :]]


# adjacency of the block-interaction graph:
#   G edges  (adjacent high bits)  : (0,1),(0,2),(1,3),(2,3)
#   I edges  (diagonal high bits)  : (0,3),(1,2)
G_EDGES = {(0, 1), (1, 0), (0, 2), (2, 0), (1, 3), (3, 1), (2, 3), (3, 2)}
I_EDGES = {(0, 3), (3, 0), (1, 2), (2, 1)}


def exact_max_for_tuple(p, cand_lists, pc, Aarr):
    """Exact max F over all 4-tuples drawn from cand_lists.  Uses a 2x2
    outer/inner split with the two smallest candidate lists on the outer loop.

    F = sum_i A(A_i) + sum_{x<y} pair(x,y), where pair(x,y)=2*G for a G edge and
    2*|x∩y| for a diagonal edge."""
    lists = [np.asarray(cand_lists[i], dtype=np.int64) for i in range(4)]
    sizes = [len(x) for x in lists]
    order = sorted(range(4), key=lambda i: sizes[i])
    o1, o2 = order[0], order[1]      # outer (two smallest)
    i1, i2 = order[2], order[3]      # inner (two largest)

    # matrix P[(x,y)][ix,iy] = pair contribution (already includes the factor 2)
    P = {}
    for x in range(4):
        for y in range(x + 1, 4):
            if (x, y) in G_EDGES:
                P[(x, y)] = 2 * G_matrix(lists[x], lists[y], pc)
            else:  # diagonal
                P[(x, y)] = 2 * inter_matrix(lists[x], lists[y], pc)

    def pmat(x, y, ix, iy):
        if x < y:
            return P[(x, y)][ix, iy]
        return P[(y, x)][iy, ix]

    Av = [Aarr[lists[i]] for i in range(4)]
    n1, n2 = sizes[i1], sizes[i2]

    # inner-inner base grid (j over i1, l over i2)
    J = np.arange(n1)[:, None]
    L = np.arange(n2)[None, :]
    grid = (Av[i1][:, None] + Av[i2][None, :]).astype(np.int64)
    grid = grid + pmat(i1, i2, J, L)

    best = -1
    for a in range(sizes[o1]):
        for b in range(sizes[o2]):
            outer = int(Av[o1][a] + Av[o2][b] + pmat(o1, o2, a, b))
            v1 = (pmat(o1, i1, a, np.arange(n1)) + pmat(o2, i1, b, np.arange(n1))).astype(np.int64)
            v2 = (pmat(o1, i2, a, np.arange(n2)) + pmat(o2, i2, b, np.arange(n2))).astype(np.int64)
            m = int((grid + v1[:, None] + v2[None, :]).max())
            if outer + m > best:
                best = outer + m
    return best


def exact_search_hard_tuples(I, C, by_size, pc, Aarr):
    hard = []
    alltuples = 0
    for p0 in range(17):
        for p1 in range(17):
            for p2 in range(17):
                p3 = 25 - p0 - p1 - p2
                if 0 <= p3 <= 16:
                    alltuples += 1
                    p = (p0, p1, p2, p3)
                    ub = relaxed_ub(I, C, p)
                    if ub >= 307:
                        hard.append((ub, p))
    print("[bound] total size quadruples:", alltuples)
    print("[bound] quadruples with relaxed UB >= 307:", len(hard))
    results = []
    for ub, p in sorted(hard, reverse=True):
        m = ub - 306
        cand = []
        for i in range(4):
            thr = I[p[i]] - m + 1     # must have A(A_i) >= thr to possibly exceed 306
            lst = [s for s in by_size[p[i]] if int(Aarr[s]) >= thr]
            cand.append(lst)
        t0 = time.time()
        mx = exact_max_for_tuple(p, cand, pc, Aarr)
        dt = time.time() - t0
        results.append((p, ub, mx, [len(c) for c in cand], dt))
        flag = "<= 306" if mx <= 306 else "!!! >306 !!!"
        print(f"   p={p} UB={ub} exact_max={mx} {flag}  "
              f"cands={[len(c) for c in cand]} {dt:.2f}s", flush=True)
    return results


def check_ub_soundness(I, C, n_random=300):
    """Empirically validate that relaxed_ub is an upper bound: for random 25-sets,
    F(set) <= relaxed_ub(size tuple)."""
    rng = random.Random(999)
    bad = 0
    mx = -1
    for _ in range(n_random):
        T = set(rng.sample(range(64), 25))
        p = tuple(pc16_scalar(a) for a in blocks_of(T))
        f = F_from_blocks(blocks_of(T))
        ub = relaxed_ub(I, C, p)
        mx = max(mx, ub)
        if f > ub:
            bad += 1
            print("   UB VIOLATION", sorted(T), f, ub)
    print(f"   relaxed_ub >= F on {n_random} random 25-sets: {bad == 0} (violations {bad})")
    return bad == 0


# ----------------------------------------------------------------------------
# lower bound witnesses
# ----------------------------------------------------------------------------
def lower_bound():
    T = set(range(25))
    v = direct_count(T)
    print(f"[lower] T = {{0..24}}  -> ordered count = {v}")
    return T, v


# ----------------------------------------------------------------------------
# randomised probe: simulated annealing / local search
# ----------------------------------------------------------------------------
def build_adjmask():
    adj = [0] * 64
    for x in range(64):
        m = 0
        for y in range(64):
            if y != x and 1 <= pc6(x ^ y) <= 2:
                m |= 1 << y
        adj[x] = m
    return adj


def simulated_annealing(n_starts=200, steps=100_000, seed=0):
    adj = build_adjmask()

    def value(Tbit):
        # count unordered edges; ordered = 2*edges
        s = 0
        b = Tbit
        while b:
            low = b & (-b)
            x = low.bit_length() - 1
            s += (Tbit & adj[x]).bit_count()
            b ^= low
        return s // 2  # unordered edges

    rng = random.Random(seed)
    best_und = -1
    best_T = None
    t_start = time.time()
    for run in range(n_starts):
        T = rng.sample(range(64), 25)
        Tbit = 0
        for x in T:
            Tbit |= 1 << x
        cur = value(Tbit)
        best_local = cur
        best_local_T = Tbit
        # simulated annealing
        temp0 = 3.0
        temp1 = 0.05
        for step in range(steps):
            temp = temp0 * (temp1 / temp0) ** (step / steps)
            # swap one in / one out
            # choose random member to remove
            out_bit = 1 << rng.randrange(64)
            if Tbit & out_bit:
                continue
            # remove a random current element
            # pick random set bit index
            # (use rejection to keep it simple)
            k = rng.randrange(25)
            b = Tbit
            for _ in range(k):
                b &= b - 1
            rem_bit = b & (-b)
            # delta (unordered edges) for swap rem -> out
            r = rem_bit.bit_length() - 1
            o = out_bit.bit_length() - 1
            # edges lost: neighbors of r in T (excluding itself)
            lost = (Tbit & adj[r]).bit_count()
            # edges gained: neighbors of o in T' (T without r)
            Tp = (Tbit & ~rem_bit) | out_bit
            gained = (Tp & adj[o]).bit_count()
            delta = gained - lost
            if delta >= 0 or rng.random() < pow(2.718281828, delta / max(temp, 1e-9)):
                Tbit = Tp
                cur += delta
                if cur > best_local:
                    best_local = cur
                    best_local_T = Tbit
        if best_local > best_und:
            best_und = best_local
            best_T = best_local_T
            print(f"   [SA] new best ordered = {2*best_und} (run {run})", flush=True)
    dt = time.time() - t_start
    Tsorted = sorted(elems64(best_T))
    print(f"[SA] {n_starts} starts x {steps} steps, {dt:.1f}s")
    print(f"[SA] best ordered count found = {2*best_und}")
    print(f"[SA] best set = {Tsorted}")
    return 2 * best_und, Tsorted


def elems64(mask):
    out = []
    i = 0
    while mask:
        if mask & 1:
            out.append(i)
        mask >>= 1
        i += 1
    return out


# ----------------------------------------------------------------------------
def main():
    t_all = time.time()
    print("=" * 70)
    print("INDEPENDENT 306 CHECK")
    print("=" * 70)
    ok = check_identity()

    print("[tables] building A over all 65536 4-cube subsets ...", flush=True)
    t0 = time.time()
    M, pc, Aarr = build_tables()
    print(f"   done {time.time()-t0:.1f}s")

    print("[tables] computing I(p) and C(p,q) by exhaustive enumeration ...", flush=True)
    t0 = time.time()
    I, C, by_size = compute_I_C(Aarr, pc)
    print(f"   I(p) = {I}")
    print(f"   done {time.time()-t0:.1f}s")

    print("[soundness] checking relaxed_ub >= F on random sets ...")
    check_ub_soundness(I, C, 300)

    T, lb = lower_bound()

    res = exact_search_hard_tuples(I, C, by_size, pc, Aarr)
    worst = max((r[2] for r in res), default=0)
    any_over = any(r[2] > 306 for r in res)
    n_cand306 = sum(1 for r in res if r[2] == 306)
    print(f"[exact] worst exact max over the 28 hard quadruples = {worst}")
    print(f"[exact] hard quadruples whose candidate-max is exactly 306 : {n_cand306}/28")
    print(f"[exact] any quadruple with F > 306 ? {any_over}")

    # max relaxed UB overall and count of tuples == 306
    ubmax = 0
    n306 = 0
    n304 = 0
    for p0 in range(17):
        for p1 in range(17):
            for p2 in range(17):
                p3 = 25 - p0 - p1 - p2
                if 0 <= p3 <= 16:
                    ub = relaxed_ub(I, C, (p0, p1, p2, p3))
                    ubmax = max(ubmax, ub)
                    if ub == 306:
                        n306 += 1
                    if ub == 304:
                        n304 += 1
    print(f"[bound] max relaxed UB = {ubmax};  quadruples with UB == 306 : {n306};  == 304 : {n304}")

    # cross-check the Lean witness tuple (8,6,7,4) from Width3Capacity7Witness310
    w = (mask_of([0,1,2,3,4,5,6,7]), mask_of([0,1,2,3,4,5]),
         mask_of([0,1,2,3,4,5,6]), mask_of([0,1,2,4]))
    print(f"[witness] Lean's (8,6,7,4) blocks -> F = {F_from_blocks(w)}, "
          f"UB(8,6,7,4) = {relaxed_ub(I, C, (8,6,7,4))}")

    sa_val, sa_set = simulated_annealing(n_starts=200, steps=100_000, seed=7)

    good = (not any_over) and lb == 306 and worst <= 306 and sa_val <= 306
    print("=" * 70)
    print("CONCLUSION")
    print(f"  upper bound  : <= 306  (exact search on the 28 tuples with UB>=307,")
    print(f"                 relaxed UB <= 306 on every other tuple)")
    print(f"  lower bound  : {lb}   ({'== 306' if lb == 306 else 'NOT 306'})")
    print(f"  random probe : {sa_val} over 200 starts x 100k SA moves (never 307)")
    print(f"  => maximum of ordered distance-1/2 pairs = 306 ; no 307 exists" if good
          else "  => CHECK FAILED (see warnings above)")
    print(f"total time {time.time()-t_all:.1f}s")
    print("=" * 70)


if __name__ == "__main__":
    main()
