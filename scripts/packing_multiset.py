"""Multiset version of P_3^2(n,1) (Krotov-Potapov define packings as MULTISETS):
max sum_v m_v with m_v in {0,1,2,3} and every closed radius-1 ball load <= 3.
"""
import json
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

OUT = "paper/definition_align_evidence.json"


def ball(n, z):
    return [z] + [z ^ (1 << i) for i in range(n)]


def solve_multiset(n):
    N = 1 << n
    A = np.zeros((N, N))
    for z in range(N):
        for v in ball(n, z):
            A[z, v] = 1.0
    res = milp(c=-np.ones(N), constraints=LinearConstraint(A, -np.inf, 3.0),
               integrality=np.ones(N), bounds=Bounds(0, 3),
               options={"time_limit": 900, "mip_rel_gap": 0.0})
    return res


def main():
    data = json.load(open(OUT))
    data["multiset_model"] = ("P_3^2(n,1) with C a MULTISET: m_v in {0,1,2,3}, "
                              "sum_{v in B_1(z)} m_v <= 3, maximize sum m_v")
    for n in range(1, 8):
        res = solve_multiset(n)
        val = round(-res.fun) if res.fun is not None else None
        ms = [int(round(x)) for x in res.x] if res.x is not None else []
        sup = max(ms) if ms else 0
        data["multiset_" + f"n={n}"] = {"value": val, "status": int(res.status),
                                        "message": res.message, "max_multiplicity": sup,
                                        "solution": {i: m for i, m in enumerate(ms) if m > 0}}
        print(f"n={n}: multiset optimum={val} status={res.status} maxmult={sup}", flush=True)
    json.dump(data, open(OUT, "w"), indent=1)


if __name__ == "__main__":
    main()
