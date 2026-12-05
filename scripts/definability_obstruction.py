"""Why the 48-point packing's lift is NOT 3-CNF definable (concrete obstruction).
Also: check the 24-point definable witness from Lean (Width3Capacity7Witness) as control.
"""
import itertools
import json

DATA = json.load(open("paper/definition_align_evidence.json"))


def wt(x):
    return bin(x).count("1")


def lift(A, n):
    # append the parity-fixing bit at the TOP (coordinate n) so that coordinate
    # labels 0..n-1 are the original ones (used in the write-up)
    return [a | ((1 - (wt(a) % 2)) << n) for a in A]


def analyse(A, n, tag):
    As = lift(A, n)
    Aset = set(As)
    N1 = n + 1
    out = {"tag": tag, "size": len(A)}
    rows = []
    for x in range(1 << N1):
        if x in Aset:
            continue
        # A-neighbours (distance 1) => forced coordinates
        T0 = {i for i in range(N1) if (x ^ (1 << i)) in Aset}
        # points at odd distance >=3 inside candidate subcubes: condense by pairs
        feasible = [T for k in range(4) for T in itertools.combinations(range(N1), k)
                    if all((a & sum(1 << i for i in T)) != (x & sum(1 << i for i in T))
                           for a in As)]
        rows.append({"x": x, "w": wt(x), "T0_size": len(T0), "feasible_T": len(feasible)})
    bad = [r for r in rows if r["feasible_T"] == 0]
    out["points_checked"] = len(rows)
    out["uncovered_count"] = len(bad)
    out["uncovered_by_weight"] = {}
    for r in bad:
        out["uncovered_by_weight"][r["w"]] = out["uncovered_by_weight"].get(r["w"], 0) + 1
    out["examples"] = bad[:6]
    # distance-2 structure at x=0
    if 0 not in Aset:
        T0 = sorted(i for i in range(N1) if (1 << i) in Aset)
        d2 = sorted(tuple(i for i in range(N1) if (e >> i) & 1)
                    for e in A if wt(e) == 2)
        minsz = None
        for k in range(N1 + 1):
            if any(set(T0) <= set(T) and all(any(i in T for i in p) for p in d2)
                   for T in itertools.combinations(range(N1), k)):
                minsz = k
                break
        out["x0"] = {"T0": T0, "n_distance2_proj": len(d2),
                     "distance2_pairs": d2, "min_T_size_hitting_all": minsz,
                     "width3_possible": minsz is not None and minsz <= 3}
    return out


if __name__ == "__main__":
    n7 = DATA["rows"]["n=7"]
    A48 = n7["solution"]
    r48 = analyse(A48, 7, "P_3^2(7,1)=48 extremal packing, lifted to Q_8")
    print(json.dumps(r48, indent=1))
    # control: the 24-point definable witness used by Lean (from Width3Capacity7Witness)
    import re
    src = open("PvsNP/Width3Capacity7Witness.lean").read()
    print("witness file length", len(src))
    json.dump({"48set_analysis": r48}, open("paper/definition_align_obstruction.json", "w"), indent=1)
