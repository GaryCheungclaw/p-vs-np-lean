"""Evidence for paper/definition_align.md: exact P_3^2(n-1,1) values vs
the 3-CNF-definable class of the Lean repo (cap3).

Writes paper/definition_align_evidence.json
"""
import itertools
import json
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

OUT = "paper/definition_align_evidence.json"


def ball(n, z):
    return [z] + [z ^ (1 << i) for i in range(n)]


def solve(n):
    N = 1 << n
    A = np.zeros((N, N))
    for z in range(N):
        for v in ball(n, z):
            A[z, v] = 1.0
    res = milp(c=-np.ones(N), constraints=LinearConstraint(A, -np.inf, 3.0),
               integrality=np.ones(N), bounds=Bounds(0, 1),
               options={"time_limit": 1800, "mip_rel_gap": 0.0, "presolve": True})
    return res, A


def wt(x):
    return bin(x).count("1")


def lift(A, n):
    # odd lift into Q_{n+1}
    return [(a << 1) | (1 - (wt(a) % 2)) for a in A]


def definable_failures(A, n):
    N1 = n + 1
    As = lift(A, n)
    Aset = set(As)
    fails = []
    for x in range(1 << N1):
        if x in Aset:
            continue
        ok = False
        for k in range(4):
            for T in itertools.combinations(range(N1), k):
                mask = 0
                for i in T:
                    mask |= 1 << i
                if all((a & mask) != (x & mask) for a in As):
                    ok = True
                    break
            if ok:
                break
        if not ok:
            fails.append({"x": x, "weight": wt(x)})
    return fails


def nb(u, A, n):
    return sum(1 for i in range(n) if (u ^ (1 << i)) in A)


def main():
    data = {"model": "P_3^2(n,1) = max |C| subset Q_n, every closed radius-1 ball <= 3 points",
            "solver": "scipy.optimize.milp (HiGHS), mip_rel_gap=0", "rows": {}}
    for n in [1, 2, 3, 4, 5, 6, 7]:
        res, M = solve(n)
        opt = round(-res.fun) if res.fun is not None else None
        C = [i for i in range(len(res.x)) if res.x[i] > 0.5] if res.x is not None else []
        # exact integer verification of feasibility + optimality flag
        feas = all(sum(1 for v in ball(n, z) if v in C) <= 3 for z in range(1 << n))
        slack = min(3 - sum(1 for v in ball(n, z) if v in C) for z in range(1 << n))
        lpbound = 3 * (2 ** n) / (n + 1)
        entry = {"P3_value": opt, "status": int(res.status), "message": res.message,
                 "solution_size": len(C), "feasible_verified": feas,
                 "min_slack": slack,
                 "sphere_packing_LP_bound": lpbound,
                 "perfect_attains_LP": abs(opt - lpbound) < 1e-9 if opt else False}
        if n <= 7 and len(C) <= 64:
            fails = definable_failures(C, n)
            entry["lift_into_Q%d_definable" % (n + 1)] = (len(fails) == 0)
            entry["lift_failure_count"] = len(fails)
            entry["lift_failures_first"] = fails[:5]
        if n == 7:
            entry["solution"] = sorted(C)
            entry["ball_loads"] = {z: sum(1 for v in ball(n, z) if v in C) for z in range(1 << n)}
        data["rows"][f"n={n}"] = entry
        print(n, opt, entry["message"], "slack", slack, flush=True)
        if n == 7:
            print("  first failures:", entry["lift_failures_first"], flush=True)
    with open(OUT, "w") as f:
        json.dump(data, f, indent=1)
    print("wrote", OUT)


if __name__ == "__main__":
    main()
