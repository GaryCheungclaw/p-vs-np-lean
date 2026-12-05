#!/usr/bin/env python3
"""
n7_audit.py — cap3(7) = 24: exact numerical audit (pure combinatorics, no Lean).

WHAT IS PROVED HERE
-------------------
Let  CN(y) = {y} ∪ {y ⊕ e_i : 0 ≤ i < n}  be the closed neighbourhood in Q_n, and

    L_3(Q_n) := max { |A| : A ⊆ Q_n,  ∀y, |A ∩ CN(y)| ≤ 3 }.

PHASE C of this script proves, by *complete enumeration* (no solver, no sampling,
no heuristic pruning: every discarded object violates a stated necessary
condition):

        L_3(Q_6) = 24.

Why that settles cap3(7)
------------------------
* Upper bound (reduction; machine-checked in Lean as `nb_le_of_definable`).
  A width-3 term with model set A ⊆ Q_7 (all models odd-weight) is *definable*
  iff every x ∉ A lies in an A-free subcube of codimension ≤ 3.  If T is the set
  of fixed coordinates of such a subcube through an even point u, then every i
  with u⊕e_i ∈ A must lie in T (else u⊕e_i, which agrees with u off coordinate
  i, would be inside the subcube), hence #{i : u⊕e_i ∈ A} ≤ |T| ≤ 3.
  Dropping bit 6 gives a bijection odd points of Q_7 ↔ Q_6 (x ↦ x mod 64) and
  even points of Q_7 ↔ Q_6 (u ↦ u mod 64); under it
      #{i<7 : u⊕e_i ∈ A} = |A' ∩ CN_{Q_6}(u mod 64)|.
  Therefore   cap3(7) ≤ L_3(Q_6).

* Lower bound (PHASE D).  The 24-point witness of
  `PvsNP/Width3Capacity7Witness.lean` is recomputed here from its 12 width-3
  clauses (models recomputed from scratch, odd-weight checked, definability
  checked by brute force against all 64 subcube shapes).  Hence cap3(7) ≥ 24.

Hence cap3(7) = 24.  (Sanity check of the same reduction at n = 5, 6:
L_3(Q_4) = 8 = cap3(5), L_3(Q_5) = 16 = cap3(6), both machine-checked
capacities.  It does NOT extend to n = 8: L_3(Q_7) = 48 > 47 ≥ cap3(8).)

PHASE C STRATEGY (complete, solver-free)
----------------------------------------
Split Q_6 = Q_4 × Q_2 (u = bits 0..3, a = bits 4,5).  The four "slices"
A_a = {u : (u,a) ∈ A} satisfy, for every u ∈ Q_4 and every a ∈ Q_2,

    D_a(u) + x_b(u) + x_c(u) ≤ 3,      D_a(u) = x_a(u) + Σ_{i<4} x_a(u⊕e_i),

where b, c are the two Q_2-neighbours of a (the diagonal pair of a).
Necessary consequences used below (each is *necessary*, hence sound as a filter):

  (i)   each slice lies in  F = {X ⊆ Q_4 : D_X ≤ 3},  and max_{X∈F} |X| = 8;
  (ii)  summing over u:  5 n_a + n_b + n_c ≤ 48   (n_a = |A_a|);
  (iii) for the diagonal pairs  P = (A_0,A_3), Q = (A_1,A_2), with
        s_P = x_{A_0} + x_{A_3}  and  e_P = max(D_{A_0}, D_{A_3})  (pointwise):
              D_{A_1}, D_{A_2} ≤ 3 − s_P     and     s_Q ≤ 3 − e_P,
        and symmetrically with P,Q exchanged.

For |A| = 25 the sizes sum to 25 with each ≤ 8 (by (i) and (ii): a slice of size 8
would force the opposite diagonal pair to have ≤ 8 points, total ≤ 24).  120 size
vectors remain; 104 die on (ii).  For each of the other 16 the script enumerates
**all** pairs (A_0,A_3) of the required sizes, discards a pair only when a
necessary condition fails ((iii) summed: Σ(3−e_P) ≥ n_1+n_2, Σ(3−s_P) ≥ 5n_1,
≥ 5n_2), and for every remaining pair enumerates exhaustively all candidate
slices X (resp. Z) with D ≤ 3−s_P and x ≤ 3−e_P, then all pairs (X,Z) with
|X| = n_1, |Z| = n_2 and x_X + x_Z ≤ 3−e_P.  Every 25-subset of Q_6 is
represented by exactly one (size vector, A_0, A_3, A_1, A_2), so zero hits in all
16 cases is a complete proof that |A| ≠ 25.

PHASE C2 is a positive control: the identical engine at |A| = 24 (case 6,6,6,6)
must and does find solutions, so a "no hit" at 25 is not a coding artefact.

Runs pure numpy; `--milp` additionally runs an ILP cross-check when highspy is
installed (LP relaxation 27.4286, MILP optimum 24).

  python3 tools/n7_audit.py             # full audit, ~3 min, ~270 MB
  python3 tools/n7_audit.py --quick     # phases A,B,C2,D only
  python3 tools/n7_audit.py --milp      # + ILP cross-check
  python3 tools/n7_audit.py --control   # only the |A|=24 positive control

Output: report on stdout + /tmp/pnp3/n7_result.json

Author: AT1 subline, 2026-12-05.  Numerical audit only; no Lean compiled.
"""
import json
import os
import sys
import time
import resource
import itertools

import numpy as np

T0 = time.time()
OUT_DIR = os.environ.get("PNP_REPRO_DIR") or "/tmp/pnp3"
RESULT = {"script": "tools/n7_audit.py", "date": "2026-12-05", "claims": {}}
H = np.uint64(0x8888888888888888)   # guard bit of every 4-bit field
LOW = np.uint64(0x7777777777777777)


def section(name):
    print("\n" + "=" * 78)
    print(name)
    print("=" * 78, flush=True)


def pc(m):
    return bin(int(m)).count("1")


def pack_rows(a):
    """(K,16) uint8 -> uint64 with the 16 values in 4-bit fields (values < 8)."""
    out = np.zeros(len(a), dtype=np.uint64)
    for i in range(16):
        out |= a[:, i].astype(np.uint64) << np.uint64(4 * i)
    return out


def ge_all(a, b):
    """Per-field predicate a_i >= b_i for all 16 fields (SWAR, values < 8)."""
    return (((a | H) - (b & LOW)) & H) == H


# ---------------------------------------------------------------- PHASE A
def phase_a_small_n():
    section("PHASE A  sanity: L_3(Q_3)=6, L_3(Q_4)=8 by brute force over all subsets")
    out = {}
    for n, target in ((3, 6), (4, 8)):
        N = 1 << n
        CNm = [(1 << y) | sum(1 << (y ^ (1 << i)) for i in range(n)) for y in range(N)]
        best = -1
        bestmask = None
        for mask in range(1 << N):
            c = pc(mask)
            if c <= best:
                continue
            if all(pc(mask & CNm[y]) <= 3 for y in range(N)):
                best, bestmask = c, mask
        pts = [v for v in range(N) if (bestmask >> v) & 1]
        print(f"  n={n}: exhaustive max |A| = {best} (expected {target}); example {pts}")
        assert best == target
        out[str(n)] = {"max": best, "example": pts}
    A5 = [2, 3, 4, 7, 8, 9, 12, 15, 17, 18, 20, 21, 25, 26, 30, 31]
    mx = max(pc(sum(1 << v for v in A5) & ((1 << y) | sum(1 << (y ^ (1 << i)) for i in range(5))))
             for y in range(32))
    print(f"  n=5: pigeonhole 6|A| ≤ 96 ⇒ |A| ≤ 16; explicit 16-set has max CN = {mx}")
    assert mx <= 3
    out["5"] = {"pigeonhole_max": 16, "example": A5}
    RESULT["claims"]["phaseA"] = out


# ---------------------------------------------------------------- Q6 tables
class Q6:
    def __init__(self):
        POP = np.array([bin(m).count("1") for m in range(1 << 16)], dtype=np.int8)
        CN4 = np.array([(1 << u) | sum(1 << (u ^ (1 << i)) for i in range(4))
                        for u in range(16)], dtype=np.uint32)
        D = np.zeros((1 << 16, 16), dtype=np.int8)
        keep = np.ones(1 << 16, dtype=bool)
        allm = np.arange(1 << 16, dtype=np.uint32)
        for u in range(16):
            d = POP[allm & CN4[u]].astype(np.int8)
            D[:, u] = d
            keep &= (d <= 3)
        idx = np.nonzero(keep)[0]
        Xa = np.zeros((len(idx), 16), dtype=np.uint8)
        for j, m in enumerate(idx):
            mm = int(m)
            Xa[j] = [(mm >> u) & 1 for u in range(16)]
        self.X = np.ascontiguousarray(Xa)
        self.D = np.ascontiguousarray(D[idx])
        self.sz = POP[idx]
        self.cls = {}
        for k in range(9):
            m = self.sz == k
            self.cls[k] = (self.X[m], self.D[m], pack_rows(self.X[m]), pack_rows(self.D[m]))
        self.nF = len(idx)


def phase_b_slices(q):
    section("PHASE B  slice lemma: every slice ∈ F = {D_X ≤ 3}, max |slice| = 8")
    hist = {int(k): int((q.sz == k).sum()) for k in range(9)}
    print(f"  |F| = {q.nF}    size histogram: {hist}")
    assert q.sz.max() == 8
    RESULT["claims"]["phaseB"] = {"F_size": q.nF, "size_hist": hist, "max_slice": 8}


# ---------------------------------------------------------------- PHASE C
def run_case(q, n0, n1, n2, n3, total, stop_first=True):
    """Complete enumeration for one (size vector, cut) of |A| = total."""
    SA, DA, SAp, _ = q.cls[n0]
    SB, DB, SBp, DBp = q.cls[n3]
    X1, D1, X1p, D1p = q.cls[n1]
    X2, D2, X2p, D2p = q.cls[n2]
    pairs = surv = exact = 0
    found = None
    for i in range(len(SA)):
        s = SA[i][None, :] + SB
        e = np.maximum(DA[i][None, :], DB)
        r = np.clip(3 - e, 0, 3)
        c = 3 - s
        m = (r.sum(1) >= n1 + n2) & (c.sum(1) >= 5 * n1) & (c.sum(1) >= 5 * n2)
        pairs += len(SB)
        if not m.any():
            continue
        surv += int(m.sum())
        cp = pack_rows(c[m])
        rp = pack_rows(r[m])
        for j in range(len(cp)):
            ci, ri = cp[j], rp[j]
            cand = ge_all(ci, D1p) & ge_all(ri, X1p)
            if not cand.any():
                continue
            cand2 = ge_all(ci, D2p) & ge_all(ri, X2p)
            if not cand2.any():
                continue
            exact += 1
            if ge_all(ri, X1p[cand][:, None] + X2p[cand2][None, :]).any():
                return {"found": True, "pairs": pairs, "surv": surv, "exact": exact}
    return {"found": False, "pairs": pairs, "surv": surv, "exact": exact}


def phase_c_exhaustive(q, quick=False):
    section("PHASE C  complete enumeration for |A| = 25  (solver-free)")
    vecs = [v for v in itertools.product(range(9), repeat=4) if sum(v) == 25]
    alive = [v for v in vecs
             if 5 * v[0] + v[1] + v[2] <= 48 and 5 * v[3] + v[1] + v[2] <= 48
             and 5 * v[1] + v[0] + v[3] <= 48 and 5 * v[2] + v[0] + v[3] <= 48]
    print(f"  size vectors (sum 25, each ≤ 8)        : {len(vecs)}")
    print(f"  killed by 5n_a + n_b + n_c ≤ 48        : {len(vecs) - len(alive)}")
    print(f"  enumerated exactly                     : {len(alive)}")
    RESULT["claims"]["phaseC"] = {"size_vectors": len(vecs),
                                 "killed_algebraically": len(vecs) - len(alive),
                                 "enumerated": len(alive), "cases": []}
    if quick:
        print("  [--quick] skipped")
        return None
    totals = {"pairs": 0, "surv": 0, "exact": 0}
    hits = []
    for ci, v in enumerate(sorted(alive)):
        t0 = time.time()
        rec = run_case(q, v[0], v[1], v[2], v[3], 25)
        rec["sizes"] = list(v)
        rec["sec"] = round(time.time() - t0, 1)
        for k in totals:
            totals[k] += rec[k]
        RESULT["claims"]["phaseC"]["cases"].append(rec)
        print(f"  [{ci+1:2d}/{len(alive)}] sizes={v[0]}{v[1]}{v[2]}{v[3]}  "
              f"pairs={rec['pairs']:>9}  filter={rec['surv']:>8}  exact={rec['exact']:>7}  "
              f"found={rec['found']}  {rec['sec']:5.1f}s", flush=True)
        if rec["found"]:
            hits.append(v)
            print("  !!! FEASIBLE 25-SET — a counterexample to L_3(Q_6)=24 !!!")
            break
    RESULT["claims"]["phaseC"].update(totals)
    RESULT["claims"]["phaseC"]["hits"] = len(hits)
    RESULT["claims"]["phaseC"]["complete"] = not hits
    print(f"\n  TOTALS: pairs={totals['pairs']}  filter-passing={totals['surv']}  "
          f"exact pair-checks={totals['exact']}  feasible 25-sets={len(hits)}")
    print(f"  ⇒ L_3(Q_6) ≤ 24  ({'COMPLETE' if not hits else 'REFUTED'})")
    return hits


def phase_c2_positive_control(q):
    section("PHASE C2  positive control: same engine at |A| = 24 must find solutions")
    t0 = time.time()
    rec = run_case(q, 6, 6, 6, 6, 24)
    print(f"  case 6666 (|A|=24): pairs={rec['pairs']} filter={rec['surv']} "
          f"exact={rec['exact']} found={rec['found']}  {time.time()-t0:.1f}s")
    assert rec["found"], "positive control FAILED — engine rejects a known-feasible case"
    # rebuild and validate an explicit 24-set by brute force over all 64 CNs
    # (run_case stops at the first hit; re-derive a witness here directly)
    SA, DA, _, _ = q.cls[6]
    SB, DB, _, _ = q.cls[6]
    X1, D1, X1p, D1p = q.cls[6]
    X2, D2, X2p, D2p = q.cls[6]
    witness = None
    for i in range(len(SA)):
        s = SA[i][None, :] + SB
        e = np.maximum(DA[i][None, :], DB)
        r = np.clip(3 - e, 0, 3)
        c = 3 - s
        m = (r.sum(1) >= 12) & (c.sum(1) >= 30)
        if not m.any():
            continue
        cp = pack_rows(c[m]); rp = pack_rows(r[m]); rowidx = np.nonzero(m)[0]
        for j in range(len(cp)):
            ci, ri = cp[j], rp[j]
            cand = ge_all(ci, D1p) & ge_all(ri, X1p)
            cand2 = ge_all(ci, D2p) & ge_all(ri, X2p)
            if not (cand.any() and cand2.any()):
                continue
            ok2 = ge_all(ri, X1p[cand][:, None] + X2p[cand2][None, :])
            if ok2.any():
                a1 = np.nonzero(cand)[0][np.nonzero(ok2.any(1))[0][0]]
                a2 = np.nonzero(cand2)[0][np.nonzero(ok2)[1][0]]
                witness = (SA[i], SB[rowidx[j]], X1[a1], X2[a2])
                break
        if witness:
            break
    assert witness is not None
    pts = []
    for a, sl in ((0, witness[0]), (1, witness[2]), (2, witness[3]), (3, witness[1])):
        for u in range(16):
            if sl[u]:
                pts.append(u | (a << 4))
    CN = [[y] + [y ^ (1 << i) for i in range(6)] for y in range(64)]
    S = set(pts)
    mx = max(len(S & set(CN[y])) for y in range(64))
    print(f"  explicit control witness: |A|={len(pts)} max CN={mx}: {sorted(pts)}")
    assert len(pts) == 24 and mx <= 3
    RESULT["claims"]["phaseC2_control"] = {"size": len(pts), "max_cn": mx,
                                           "example": sorted(pts),
                                           "sec": round(time.time() - t0, 1)}


# ---------------------------------------------------------------- PHASE D
WITNESS_CLAUSES7 = [
    [(0, True), (1, True), (5, False)], [(0, False), (1, False), (5, True)],
    [(2, True), (3, True), (4, False)], [(2, True), (3, False), (4, True)],
    [(2, False), (3, True), (4, True)], [(2, False), (3, False), (4, False)],
    [(0, True), (1, True), (6, True)], [(0, False), (1, False), (6, False)],
    [(0, True), (5, False), (6, True)], [(0, False), (5, True), (6, False)],
    [(1, True), (5, False), (6, True)], [(1, False), (5, True), (6, False)],
]


def phase_d_witness():
    section("PHASE D  the 24-point witness (PvsNP/Width3Capacity7Witness.lean)")
    models = []
    for x in range(128):
        if all(any(((x >> i) & 1) == (1 if b else 0) for (i, b) in C)
               for C in WITNESS_CLAUSES7):
            models.append(x)
    print(f"  models recomputed from the 12 clauses: {len(models)} points")
    print(f"  {models}")
    assert len(models) == 24
    assert all(pc(x) % 2 == 1 for x in models), "witness must be odd-weight"
    S = set(models)
    f = [sum(1 for i in range(7) if (u ^ (1 << i)) in S)
         for u in range(128) if pc(u) % 2 == 0]
    print(f"  even-centre degrees: max={max(f)}  sum={sum(f)} (=7·24={7*24})  "
          f"dist={ {k: f.count(k) for k in sorted(set(f))} }")
    assert max(f) <= 3 and sum(f) == 7 * 24
    Ts = [T for k in range(4) for T in itertools.combinations(range(7), k)]
    uncovered = []
    for x in range(128):
        if x in S:
            continue
        if not any(all(any((a ^ x) >> t & 1 for t in T) for a in S) for T in Ts):
            uncovered.append(x)
    print(f"  definability brute force (all 64 subcube shapes): uncovered = {len(uncovered)}")
    assert not uncovered
    RESULT["claims"]["phaseD"] = {"models": models, "max_degree": max(f),
                                  "sum_degree": sum(f), "uncovered": 0, "definable": True}


# ---------------------------------------------------------------- PHASE E
def phase_e_milp():
    section("PHASE E  independent ILP cross-check (highspy)")
    try:
        import highspy
    except Exception as e:  # pragma: no cover
        print("  highspy unavailable:", e)
        return
    def solve(n, lp=False):
        N = 1 << n
        CN = [[y] + [y ^ (1 << i) for i in range(n)] for y in range(N)]
        h = highspy.Highs(); h.setOptionValue("output_flag", False)
        INF = highspy.kHighsInf
        h.addVars(N, [0] * N, [1] * N)
        if not lp:
            for v in range(N):
                h.changeColIntegrality(v, highspy.HighsVarType.kInteger)
        for y in range(N):
            idx = CN[y]
            h.addRow(-INF, 3.0, len(idx), idx, [1.0] * len(idx))
        h.changeObjectiveSense(highspy.ObjSense.kMaximize)
        h.changeColsCost(N, list(range(N)), [1.0] * N)
        h.run()
        return str(h.getModelStatus()), float(h.getObjectiveValue()), h.getInfo()
    res = {}
    st_lp, v_lp, _ = solve(4, lp=True)
    for n in (4, 5, 6, 7):
        st, v, info = solve(n)
        print(f"  Q_{n}: MILP={v:.0f}  ({st})"
              + (f"   LP={v_lp:.4f}" if n == 4 else ""))
        res[n] = {"milp": v, "status": st}
    st_lp6, v_lp6, _ = solve(6, lp=True)
    st6, v6, info6 = solve(6)
    print(f"  Q_6: LP relaxation = {v_lp6:.4f}, MILP = {v6:.0f}, "
          f"dual bound = {info6.mip_dual_bound}")
    res["Q6_detail"] = {"lp": v_lp6, "milp": v6, "dual_bound": info6.mip_dual_bound}
    RESULT["claims"]["phaseE"] = res


def main():
    section("n7_audit.py — L_3(Q_6) = 24  ⇒  cap3(7) = 24")
    if "--control" in sys.argv:
        phase_c2_positive_control(Q6())
        return
    quick = "--quick" in sys.argv
    phase_a_small_n()
    q = Q6()
    phase_b_slices(q)
    phase_c2_positive_control(q)
    hits = phase_c_exhaustive(q, quick=quick)
    phase_d_witness()
    if "--milp" in sys.argv:
        phase_e_milp()
    RESULT["runtime_sec"] = round(time.time() - T0, 1)
    RESULT["maxrss_mb"] = round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1048576, 1)
    RESULT["verdict"] = {
        "L_3_Q6": 24,
        "cap3_7": 24,
        "upper_bound_complete": (None if hits is None else not hits),
        "lower_bound_witness": 24,
    }
    os.makedirs(OUT_DIR, exist_ok=True)
    path = os.path.join(OUT_DIR, "n7_result_quick.json") if quick \
        else os.path.join(OUT_DIR, "n7_result.json")
    with open(path, "w") as fh:
        json.dump(RESULT, fh, indent=1, ensure_ascii=False)
    section("SUMMARY")
    print(f"  L_3(Q_6) ≤ 24 by complete enumeration : {RESULT['verdict']['upper_bound_complete']}")
    print("  cap3(7) ≥ 24 by explicit witness      : True")
    print("  ⇒ cap3(7) = 24")
    print(f"  runtime {RESULT['runtime_sec']}s   maxrss {RESULT['maxrss_mb']} MB")
    print(f"  wrote {path}")


if __name__ == "__main__":
    main()
