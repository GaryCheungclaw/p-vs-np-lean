#!/usr/bin/env python3
"""
n7_regression.py — regression test of the slice-enumeration engine in tools/n7_audit.py
on cases whose answers are known independently.

WHY
---
tools/n7_audit.py concludes L_3(Q_6) = 24 (=> cap3(7) = 24) by a complete enumeration
over 175,744,896 slice-pairs.  If the engine has a systematic bias, that conclusion is
worthless.  So we run *the same engine logic* with smaller parameters on cases whose
answers are independently known:

    cap3(4) = 6   <=>  L_3(Q_3) = 6     (PvsNP/Width3Capacity.lean : maxCapacity3_4_eq)
    cap3(5) = 8   <=>  L_3(Q_4) = 8     (PvsNP/Width3Capacity5.lean : maxCapacity3_5_eq)
    cap3(6) = 16  <=>  L_3(Q_5) = 16    (PvsNP/Width3Capacity6Witness.lean : maxCapacity3_6_eq)

plus the n = 7 anchor L_3(Q_6) = 24 (already reproduced by the main line) to show that
the parametric port is faithful to the shipped script.

ENGINE (identical logic, only the base dimension mb is a parameter)
-------------------------------------------------------------------
To decide whether some A ⊆ Q_{mb+2} with |A| = T exists, split

    Q_{mb+2} = Q_mb × Q_2 ,   A_a = { u : (u,a) ∈ A }  (4 slices, a ∈ Q_2),

then for every u ∈ Q_mb and every a ∈ Q_2 (b,c = the two Q_2-neighbours of a):

    D_a(u) + x_b(u) + x_c(u) ≤ 3 ,      D_a(u) = |A_a ∩ CN_{Q_mb}(u)|.

Consequences used as filters (all *necessary*, hence no false negatives):
  (i)   every slice lies in F = {X ⊆ Q_mb : D_X ≤ 3};
  (ii)  (mb+1)·n_a + n_b + n_c ≤ 3·2^mb      (sum over u of the pointwise constraint);
  (iii) for the diagonal pair P = (A_0,A_3), s_P = x_{A_0}+x_{A_3}, e_P = max(D_{A_0},D_{A_3}):
        D_{A_1}, D_{A_2} ≤ 3 − s_P  and  x_{A_1}+x_{A_2} ≤ 3 − e_P, and symmetrically.

For every size vector surviving (ii) the driver enumerates *all* pairs (A_0,A_3) of those
sizes, drops a pair only when a summed necessary condition fails, and for survivors runs
the full pairwise check over all candidate slices — exactly the code path of run_case()
in tools/n7_audit.py.  Zero hits therefore means "no such A", not "not found".

INDEPENDENT GROUND TRUTH
------------------------
* brute force over all 2^{2^m} subsets for m ≤ 4 (exact, no filters at all);
* scipy.optimize.milp (HiGHS) ILP on the raw constraint system for m ≤ 6.

NEGATIVE CONTROL (non-vacuity of the predicate)
-----------------------------------------------
feasible() is asked about explicit sets: the known 16-point optimum on Q_5 must pass;
the same set plus one point must fail; Q_5 itself must fail; and a 4-point closed
neighbourhood must fail (it has a closed degree 4, while every *open* degree is ≤ 3 —
this is exactly the "closed vs open neighbourhood" bug class).

RUN
---
  /Users/qwer3/.openclaw/workspace-main/projects/quant/.venv/bin/python tools/n7_regression.py
  ... --quick     # skip the mb=4 (n=7) anchor, ~10 s
  ... --anchor    # only the mb=4 anchor

Writes /tmp/pnp3/n7_regression.json.  No Lean, no lake; numpy + scipy only.
Author: AV2 subline, 2026-12-05.
"""
import itertools
import json
import os
import resource
import sys
import time

import numpy as np

T0 = time.time()
OUT_DIR = os.environ.get("PNP_REPRO_DIR") or "/tmp/pnp3"
H = np.uint64(0x8888888888888888)
LOW = np.uint64(0x7777777777777777)
OUT = {"script": "tools/n7_regression.py", "date": "2026-12-05", "cases": []}


def section(name):
    print("\n" + "=" * 78)
    print(name)
    print("=" * 78, flush=True)


def maxrss_mb():
    return round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1048576.0, 1)


def pc(v):
    return bin(int(v)).count("1")


# --------------------------------------------------------------------- SWAR
def pack_rows(a):
    """(K,N) uint8 (values 0/1) -> uint64 with the N values in 4-bit fields."""
    out = np.zeros(len(a), dtype=np.uint64)
    for i in range(a.shape[1]):
        out |= a[:, i].astype(np.uint64) << np.uint64(4 * i)
    return out


def ge_all(a, b):
    """Per-field predicate a_i >= b_i for all fields (SWAR, all values < 8)."""
    return (((a | H) - (b & LOW)) & H) == H


# ------------------------------------------------------------------- families
class Family:
    """All X ⊆ Q_mb with D_X ≤ 3, grouped by |X| — the slice family F."""

    def __init__(self, mb):
        self.mb = mb
        self.N = 1 << mb                     # points of Q_mb
        P = 1 << self.N                      # subsets of Q_mb
        POP = np.array([bin(v).count("1") for v in range(P)], dtype=np.int8)
        CN = np.array([(1 << u) | sum(1 << (u ^ (1 << i)) for i in range(mb))
                       for u in range(self.N)], dtype=np.uint32)
        allm = np.arange(P, dtype=np.uint32)
        D = np.zeros((P, self.N), dtype=np.int8)
        keep = np.ones(P, dtype=bool)
        for u in range(self.N):
            d = POP[allm & CN[u]].astype(np.int8)
            D[:, u] = d
            keep &= (d <= 3)
        idx = np.nonzero(keep)[0]
        X = np.zeros((len(idx), self.N), dtype=np.uint8)
        for j, mm in enumerate(idx):
            X[j] = [(int(mm) >> u) & 1 for u in range(self.N)]
        self.X = np.ascontiguousarray(X)
        self.D = np.ascontiguousarray(D[idx])
        self.sz = POP[idx]
        self.maxsz = int(self.sz.max())
        self.cls = {}
        for k in range(self.maxsz + 1):
            m = self.sz == k
            self.cls[k] = (self.X[m], self.D[m], pack_rows(self.X[m]), pack_rows(self.D[m]))
        self.hist = {k: int((self.sz == k).sum()) for k in range(self.maxsz + 1)}
        self.upper = 4 * self.maxsz


# ------------------------------------------------------------------- one case
def _paircheck(ri, B1, B2, chunk=256):
    """Return (i,j) with x1_i + x2_j ≤ r pointwise, or None.  Chunked (mem-safe)."""
    m = len(B2)
    for s in range(0, len(B1), chunk):
        blk = B1[s:s + chunk]
        ok = ge_all(ri, blk[:, None] + B2[None, :])            # (chunk, m)
        if ok.any():
            i, j = np.nonzero(ok)
            return s + int(i[0]), int(j[0])
    return None


def run_case(fam, sizes, stop_first=True, chunk=256):
    """Complete enumeration for one (size vector) — verbatim logic of n7_audit.run_case."""
    n0, n1, n2, n3 = sizes
    mb, N = fam.mb, fam.N
    coef, Cap = mb + 1, 3 * N
    SA, DA, _, _ = fam.cls[n0]
    SB, DB, _, _ = fam.cls[n3]
    X1, D1, X1p, D1p = fam.cls[n1]
    X2, D2, X2p, D2p = fam.cls[n2]
    rec = {"sizes": list(sizes), "pairs": 0, "surv": 0, "exact": 0,
           "found": False, "witness": None}
    for i in range(len(SA)):
        s = SA[i][None, :] + SB
        e = np.maximum(DA[i][None, :], DB)
        r = np.clip(3 - e, 0, 3)
        c = 3 - s
        ok = (r.sum(1) >= n1 + n2) & (c.sum(1) >= coef * n1) & (c.sum(1) >= coef * n2)
        rec["pairs"] += len(SB)
        if not ok.any():
            continue
        rec["surv"] += int(ok.sum())
        cp, rp = pack_rows(c[ok]), pack_rows(r[ok])
        rows = np.nonzero(ok)[0]
        for j in range(len(cp)):
            ci, ri = cp[j], rp[j]
            cand = np.nonzero(ge_all(ci, D1p) & ge_all(ri, X1p))[0]
            if len(cand) == 0:
                continue
            cand2 = np.nonzero(ge_all(ci, D2p) & ge_all(ri, X2p))[0]
            if len(cand2) == 0:
                continue
            rec["exact"] += 1
            hit = _paircheck(ri, X1p[cand], X2p[cand2], chunk=chunk)
            if hit is not None:
                rec["found"] = True
                rec["witness"] = {"n0": n0, "n3": n3,
                                  "A0": SA[i], "A3": SB[rows[j]],
                                  "A1": X1[cand[hit[0]]], "A2": X2[cand2[hit[1]]]}
                if stop_first:
                    return rec
    return rec


def size_vectors(fam, total):
    """All 4-tuples of slice sizes ≤ maxsz summing to total."""
    return [v for v in itertools.product(range(fam.maxsz + 1), repeat=4)
            if sum(v) == total]


def algebraic_ok(fam, v):
    coef, Cap = fam.mb + 1, 3 * fam.N
    n0, n1, n2, n3 = v
    return (coef * n0 + n1 + n2 <= Cap and coef * n3 + n1 + n2 <= Cap
            and coef * n1 + n0 + n3 <= Cap and coef * n2 + n0 + n3 <= Cap)


def enumerate_total(fam, total, use_filter=True, stop_first=True):
    """Decide whether a feasible A ⊆ Q_{mb+2} with |A| = total exists."""
    t0 = time.time()
    vecs = size_vectors(fam, total)
    alive = [v for v in vecs if algebraic_ok(fam, v)] if use_filter else vecs
    rec = {"total": total, "use_filter": use_filter, "size_vectors": len(vecs),
           "enumerated": len(alive), "pairs": 0, "surv": 0, "exact": 0,
           "found": False, "witness_pts": None}
    for v in sorted(alive):
        r = run_case(fam, v, stop_first=stop_first)
        for k in ("pairs", "surv", "exact"):
            rec[k] += r[k]
        if r["found"]:
            rec["found"] = True
            rec["first_vector"] = list(v)
            rec["witness_pts"] = _witness_points(r["witness"], fam.N)
            if stop_first:
                break
    rec["sec"] = round(time.time() - t0, 2)
    return rec


def _witness_points(w, N):
    pts = []
    for a, key in ((0, "A0"), (1, "A1"), (2, "A2"), (3, "A3")):
        sl = w[key]
        for u in range(N):
            if sl[u]:
                pts.append(u | (a << (N.bit_length() - 1)))
    return sorted(pts)


# --------------------------------------------------------------- verification
def max_cn(points, m):
    """max_y |A ∩ CN(y)| in Q_m (closed neighbourhood)."""
    S = set(points)
    return max(len(S & ({y} | {y ^ (1 << i) for i in range(m)})) for y in range(1 << m))


def feasible(points, m):
    return max_cn(points, m) <= 3


def engine_L(fam, upper=None, use_filter=True):
    """Largest total the engine accepts, scanning down from 4·maxsz."""
    upper = fam.upper if upper is None else upper
    log = []
    for t in range(upper, 0, -1):
        rec = enumerate_total(fam, t, use_filter=use_filter)
        log.append({"total": t, "found": rec["found"], "sec": rec["sec"],
                    "enumerated": rec["enumerated"], "pairs": rec["pairs"]})
        if rec["found"]:
            return t, log, rec
    return 0, log, None


def brute_force_L(m):
    """Exact L_3(Q_m) by enumerating *all* subsets (m ≤ 4)."""
    N = 1 << m
    CN = [(1 << y) | sum(1 << (y ^ (1 << i)) for i in range(m)) for y in range(N)]
    best = -1
    for mask in range(1 << N):
        c = pc(mask)
        if c <= best:
            continue
        if all(pc(mask & CN[y]) <= 3 for y in range(N)):
            best = c
    return best


def milp_L(m, time_limit=300.0):
    """Independent exact L_3(Q_m) via HiGHS (scipy.optimize.milp)."""
    from scipy.optimize import milp, LinearConstraint, Bounds
    import scipy.sparse as sp
    N = 1 << m
    rows, cols = [], []
    for y in range(N):
        for j in (y, *[y ^ (1 << i) for i in range(m)]):
            rows.append(y)
            cols.append(j)
    A = sp.csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(N, N))
    res = milp(c=-np.ones(N), constraints=LinearConstraint(A, -np.inf, 3.0),
               integrality=np.ones(N), bounds=Bounds(0, 1),
               options={"time_limit": time_limit, "disp": False})
    return (None if res.x is None else round(-res.fun)), str(res.status), res.message


# ------------------------------------------------------------------ controls
def negative_controls():
    section("NEGATIVE CONTROL  feasibility predicate is not vacuously true")
    A5 = [2, 3, 4, 7, 8, 9, 12, 15, 17, 18, 20, 21, 25, 26, 30, 31]   # 16-pt optimum of Q5
    c = {}
    c["A16_ok"] = {"points": len(A5), "max_cn": max_cn(A5, 5), "feasible": feasible(A5, 5)}
    A17 = sorted(set(A5) | {0})
    c["A16_plus_point"] = {"points": len(A17), "max_cn": max_cn(A17, 5),
                           "feasible": feasible(A17, 5)}
    c["full_Q5"] = {"points": 32, "max_cn": max_cn(list(range(32)), 5),
                    "feasible": feasible(list(range(32)), 5)}
    # closed-vs-open trap: A = CN(0) in Q3 -> every *open* degree <= 3, closed degree 4
    trap = [0, 1, 2, 4]
    open_deg = max(sum(1 for i in range(3) if (y ^ (1 << i)) in set(trap)) for y in trap)
    c["closed_open_trap"] = {"points": trap, "max_open_deg": open_deg,
                             "max_closed_cn": max_cn(trap, 3), "feasible": feasible(trap, 3)}
    ok = (c["A16_ok"]["feasible"] is True
          and c["A16_plus_point"]["feasible"] is False
          and c["full_Q5"]["feasible"] is False
          and c["closed_open_trap"]["max_open_deg"] <= 3
          and c["closed_open_trap"]["feasible"] is False)
    for k, v in c.items():
        print(f"  {k:18s} {v}")
    print(f"  => predicate rejects all three infeasible sets, accepts the optimum: {ok}")
    OUT["negative_control"] = c
    OUT["negative_control"]["all_as_expected"] = ok
    assert ok, "negative control FAILED — predicate is vacuous"
    return c


def phase_d_witness_control():
    """The n=7 witness from n7_audit.phase_d must pass, and +1 point must fail."""
    CL = [
        [(0, True), (1, True), (5, False)], [(0, False), (1, False), (5, True)],
        [(2, True), (3, True), (4, False)], [(2, True), (3, False), (4, True)],
        [(2, False), (3, True), (4, True)], [(2, False), (3, False), (4, False)],
        [(0, True), (1, True), (6, True)], [(0, False), (1, False), (6, False)],
        [(0, True), (5, False), (6, True)], [(0, False), (5, True), (6, False)],
        [(1, True), (5, False), (6, True)], [(1, False), (5, True), (6, False)],
    ]
    models = [x for x in range(128)
              if all(any(((x >> i) & 1) == int(b) for (i, b) in C) for C in CL)]
    extra = min(set(range(128)) - set(models))
    rec = {"witness_size": len(models), "max_cn": max_cn(models, 7),
           "feasible": feasible(models, 7), "extra_point": extra,
           "with_extra_max_cn": max_cn(models + [extra], 7),
           "with_extra_feasible": feasible(models + [extra], 7)}
    print(f"  witness |A|={len(models)} max_cn={rec['max_cn']} feasible={rec['feasible']}")
    print(f"  +point {extra}: max_cn={rec['with_extra_max_cn']} "
          f"feasible={rec['with_extra_feasible']}")
    assert rec["feasible"] and not rec["with_extra_feasible"]
    OUT["witness_control"] = rec


# ---------------------------------------------------------------------- main
def main():
    quick = "--quick" in sys.argv
    anchor_only = "--anchor" in sys.argv

    if not anchor_only:
        negative_controls()
        phase_d_witness_control()

        section("GROUND TRUTH  brute force (m ≤ 4) and HiGHS MILP (m ≤ 6)")
        truth = {}
        for m in (3, 4, 5, 6):
            if m <= 4:
                bf = brute_force_L(m)
            else:
                bf = None
            v, st, msg = milp_L(m)
            print(f"  Q_{m}: brute-force={bf}  MILP={v} ({st} {msg})")
            truth[m] = {"brute": bf, "milp": v, "milp_status": st}
        OUT["ground_truth"] = truth

        section("REGRESSION  engine vs known cap3(n) = 6, 8, 16  (n = 4,5,6)")
        known = [(4, 6), (5, 8), (6, 16)]
        for n, cap in known:
            m = n - 1                        # L_3(Q_{n-1}) = cap3(n)
            fam = Family(m - 2)              # engine splits Q_m = Q_{m-2} × Q_2
            t_start = time.time()
            L, log, witness_rec = engine_L(fam)
            # n+1 infeasibility and n feasibility, both with and without the
            # algebraic size-vector filter, so the enumeration itself is on trial.
            inf_f = enumerate_total(fam, cap + 1, use_filter=True)
            inf_u = enumerate_total(fam, cap + 1, use_filter=False)
            feas_u = enumerate_total(fam, cap, use_filter=False)
            wmax = max_cn(witness_rec["witness_pts"], m) if witness_rec else None
            rec = {
                "n": n, "cap3_expected": cap, "L3Q": f"L_3(Q_{m})",
                "base_mb": m - 2, "family_size": len(fam.X), "slice_hist": fam.hist,
                "engine_L": L, "agree": L == cap,
                "cap_plus1_infeasible_filtered": not inf_f["found"],
                "cap_plus1_infeasible_unfiltered": not inf_u["found"],
                "cap_feasible_unfiltered": feas_u["found"],
                "witness_size": (len(witness_rec["witness_pts"]) if witness_rec else None),
                "witness_max_cn": wmax,
                "milp_L": truth[m]["milp"], "brute_L": truth[m]["brute"],
                "scan": log,
                "sec": round(time.time() - t_start, 2),
                "sec_infeasible_filtered": inf_f["sec"],
                "sec_infeasible_unfiltered": inf_u["sec"],
                "pairs_unfiltered": inf_u["pairs"],
                "exact_unfiltered": inf_u["exact"],
                "maxrss_mb": maxrss_mb(),
            }
            OUT["cases"].append(rec)
            print(f"  cap3({n}) = {cap}: engine L_3(Q_{m}) = {L} "
                  f"({'AGREE' if L == cap else 'MISMATCH'})")
            print(f"    base mb={m-2} |F|={len(fam.X)} hist={fam.hist}")
            print(f"    size vectors scanned: {sum(x['enumerated'] for x in log)} in "
                  f"{rec['sec']}s; witness |A|={rec['witness_size']} max_cn={wmax}")
            print(f"    total={cap+1}: filtered infeasible={not inf_f['found']} "
                  f"({inf_f['sec']}s, {inf_f['enumerated']} vecs, {inf_f['pairs']} pairs) | "
                  f"UNfiltered infeasible={not inf_u['found']} ({inf_u['sec']}s, "
                  f"{inf_u['enumerated']} vecs, {inf_u['pairs']} pairs, "
                  f"{inf_u['exact']} exact checks)")
            print(f"    total={cap}: UNfiltered feasible={feas_u['found']} "
                  f"({feas_u['sec']}s, {feas_u['exact']} exact checks)")

    if not quick:
        section("ANCHOR  L_3(Q_6) = 24 (same engine as tools/n7_audit.py, base mb=4)")
        fam = Family(4)
        t0 = time.time()
        r25 = enumerate_total(fam, 25, use_filter=True)
        sec25 = round(time.time() - t0, 1)
        r24 = enumerate_total(fam, 24, use_filter=True)
        rec = {"cap3_n": 7, "base_mb": 4, "family_size": len(fam.X), "slice_hist": fam.hist,
               "total25_infeasible": not r25["found"], "total25_pairs": r25["pairs"],
               "total25_exact": r25["exact"], "total25_sec": sec25,
               "total24_feasible": r24["found"], "total24_exact": r24["exact"],
               "total24_sec": r24["sec"],
               "witness_size": (len(r24["witness_pts"]) if r24["found"] else None),
               "witness_max_cn": (max_cn(r24["witness_pts"], 6) if r24["found"] else None),
               "maxrss_mb": maxrss_mb()}
        OUT["anchor"] = rec
        print(f"  |A|=25: infeasible={rec['total25_infeasible']} "
              f"pairs={r25['pairs']:,} exact={r25['exact']:,} {sec25}s")
        print(f"  |A|=24: feasible={rec['total24_feasible']} "
              f"witness |A|={rec['witness_size']} max_cn={rec['witness_max_cn']} "
              f"{r24['sec']}s")
        print(f"  maxrss {maxrss_mb()} MB")

    verdict = all(c["agree"] for c in OUT["cases"]) if OUT["cases"] else None
    if not quick and "anchor" in OUT:
        verdict = bool(verdict) and OUT["anchor"]["total25_infeasible"] \
            and OUT["anchor"]["total24_feasible"]
    OUT["verdict"] = {
        "engine_ok": verdict,
        "summary": ("engine agrees with all known cap3 values"
                    if verdict else "ENGINE BIASED — see cases"),
    }
    OUT["runtime_sec"] = round(time.time() - T0, 1)
    OUT["maxrss_mb"] = maxrss_mb()
    os.makedirs(OUT_DIR, exist_ok=True)
    path = os.path.join(OUT_DIR, "n7_regression.json")
    with open(path, "w") as fh:
        json.dump(OUT, fh, indent=1, ensure_ascii=False)
    section("SUMMARY")
    for c in OUT["cases"]:
        print(f"  cap3({c['n']}) expected {c['cap3_expected']:2d}  engine {c['engine_L']:2d}  "
              f"agree={c['agree']}  ({c['sec']}s)")
    if not quick and "anchor" in OUT:
        print(f"  anchor L_3(Q_6)=24: 25-infeasible={OUT['anchor']['total25_infeasible']} "
              f"24-feasible={OUT['anchor']['total24_feasible']} "
              f"({OUT['anchor']['total25_sec']}s)")
    print(f"  verdict: {OUT['verdict']['summary']}")
    print(f"  runtime {OUT['runtime_sec']}s  maxrss {OUT['maxrss_mb']} MB  -> {path}")


if __name__ == "__main__":
    main()
