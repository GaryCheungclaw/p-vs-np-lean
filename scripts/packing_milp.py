"""Exact MILP for Krotov-Potapov P_3^2(n,1): max |A| in Q_n with every
closed radius-1 ball containing at most 3 points of A.

Also: test whether the lift of a packing to the odd class of Q_{n+1} is
3-CNF definable (Definable3 of the Lean repo).
"""
import itertools
import sys
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds


def ball(n, z):
    s = {z}
    for i in range(n):
        s.add(z ^ (1 << i))
    return sorted(s)


def solve(n):
    N = 1 << n
    rows = []
    for z in range(N):
        row = np.zeros(N)
        row[ball(n, z)] = 1.0
        rows.append(row)
    A = np.array(rows)
    c = -np.ones(N)
    res = milp(c=c, constraints=LinearConstraint(A, -np.inf, 3.0),
               integrality=np.ones(N), bounds=Bounds(0, 1),
               options={"time_limit": 600, "mip_rel_gap": 0.0})
    return res


def weight(x):
    return bin(x).count("1")


def lift_definable(n):
    """n = dimension of the packing; lift to Q_{n+1} odd class."""
    pass


def test_definable(n, A):
    """A subset of Q_n. Lift to odd points of Q_{n+1}, test Definable3."""
    N1 = n + 1
    lift = []
    for a in A:
        # choose last bit so total weight odd
        b = 1 - (weight(a) % 2)
        lift.append((a << 1) | b)
    Aset = set(lift)
    # check all lift points odd
    assert all(weight(a) % 2 == 1 for a in lift)
    # Definable3: for every x not in A, exists T with |T|<=3 s.t. no a in A agrees on T
    for x in range(1 << N1):
        if x in Aset:
            continue
        ok = False
        for k in range(0, 4):
            for T in itertools.combinations(range(N1), k):
                mask = 0
                for i in T:
                    mask |= 1 << i
                if all((a & mask) != (x & mask) for a in lift):
                    ok = True
                    break
            if ok:
                break
        if not ok:
            return False, x
    return True, None


if __name__ == "__main__":
    for n in [int(x) for x in sys.argv[1:]] or [3, 4, 5]:
        res = milp.__module__ and solve(n)
        val = round(-res.fun) if res.fun is not None else None
        print(f"n={n}: status={res.status} {res.message}  optimum={val}", flush=True)
        if res.x is not None:
            A = [i for i in range(len(res.x)) if res.x[i] > 0.5]
            ok, bad = test_definable(n, A)
            print(f"   solution size {len(A)}; lift definable={ok}"
                  + (f" (fails at x={bad}, weight {weight(bad)})" if not ok else ""),
                  flush=True)
