#!/usr/bin/env python3
"""
Independent re-computation of the width-3 capacity witnesses (n=5,6,7).
Written from scratch, from the *mathematical* definition only (no Lean import).

Encoding (same convention as the Lean witnesses, which is standard):
  point x in {0,...,2^n-1}; bit i of x = (x >> i) & 1
  literal (i, b)  is TRUE at x  iff  bit_i(x) == b
  clause = set of <=3 literals, SAT iff at least one literal true
  F = list of clauses;  models(F) = { x : every clause SAT at x }
  falsifying set of a clause = { x : all its literals FALSE }   (a codim <=3 subcube)

Definable3_n(A)  (the definition the capacity results actually use;
cf. PvsNP/Width3Capacity5.lean:102  `Definable3_5`:
      ∀ x < 2^n, x ∉ A → Covered A x,
  where Covered means: exists a <=3-coordinate subcube T containing x with T ∩ A = ∅):
      every x NOT in A is covered by some clause, and no a in A is covered.
  Equivalently: models(F) == A exactly.

We check both directions:
 (i)  forward: run the explicit clause lists, compute models(F), compare with claim
 (ii) reverse: compute covered set C, check C == complement(A), parity structure,
      overlap count; plus a brute-force subcube search that does not use the clauses
      at all (independent verification of Definable3 semantics).
"""
import itertools
import json
import sys


def bits(x, n):
    return [(x >> i) & 1 for i in range(n)]


def weight(x):
    return bin(x).count("1")


def lit_true(lit, x):
    i, b = lit
    return ((x >> i) & 1) == (1 if b else 0)


def clause_sat(clause, x):
    return any(lit_true(l, x) for l in clause)


def clause_falsified(clause, x):
    return all(not lit_true(l, x) for l in clause)


def models(clauses, n):
    return {x for x in range(2 ** n) if all(clause_sat(c, x) for c in clauses)}


def covered_set(clauses, n):
    C = set()
    for c in clauses:
        C |= {x for x in range(2 ** n) if clause_falsified(c, x)}
    return C


def falsifying_subcube_size(c):
    coords = {i for (i, _) in c}
    assert len(coords) == len(c), f"repeated coordinate in clause {c}"
    return None


# ---------------------------------------------------------------- clause lists
# transcribed by hand from the Lean source (provenance in comments)
T, F = True, False

CLAUSES5 = [  # PvsNP/Width3Capacity5.lean  WitnessClauses5 (13 clauses)
    [(0, F), (1, T), (2, T)],
    [(0, F), (1, T), (3, F)],
    [(0, F), (1, T), (4, T)],
    [(0, F), (2, F), (3, F)],
    [(0, F), (3, F), (4, F)],
    [(0, T), (1, F), (2, T)],
    [(0, T), (1, F), (3, T)],
    [(0, T), (1, F), (4, F)],
    [(0, T), (2, F), (4, F)],
    [(0, T), (3, F), (4, F)],
    [(1, F), (2, F), (4, F)],
    [(1, T), (2, F), (3, F)],
    [(2, T), (3, T), (4, T)],
]

CLAUSES6 = [  # PvsNP/Width3Capacity6Witness.lean  WitnessClauses6 (8 clauses)
    [(0, F), (1, T), (2, T)],
    [(0, T), (1, F), (2, T)],
    [(0, T), (1, T), (2, F)],
    [(0, F), (1, F), (2, F)],
    [(3, T), (4, T), (5, T)],
    [(3, T), (4, F), (5, F)],
    [(3, F), (4, T), (5, F)],
    [(3, F), (4, F), (5, T)],
]

CLAUSES7 = [  # PvsNP/Width3Capacity7Witness.lean  WitnessClauses7 (12 clauses)
    [(0, T), (1, T), (5, F)],
    [(0, F), (1, F), (5, T)],
    [(2, T), (3, T), (4, F)],
    [(2, T), (3, F), (4, T)],
    [(2, F), (3, T), (4, T)],
    [(2, F), (3, F), (4, F)],
    [(0, T), (1, T), (6, T)],
    [(0, F), (1, F), (6, F)],
    [(0, T), (5, F), (6, T)],
    [(0, F), (5, T), (6, F)],
    [(1, T), (5, F), (6, T)],
    [(1, F), (5, T), (6, F)],
]

CLAIM5 = {4, 7, 8, 11, 14, 16, 19, 21}
CLAIM6 = {8, 11, 13, 14, 16, 19, 21, 22, 32, 35, 37, 38, 56, 59, 61, 62}
CLAIM7 = {1, 2, 13, 14, 21, 22, 25, 26, 35, 47, 55, 59, 64, 76, 84, 88,
          97, 98, 109, 110, 117, 118, 121, 122}

CASES = [(5, CLAUSES5, CLAIM5), (6, CLAUSES6, CLAIM6), (7, CLAUSES7, CLAIM7)]


# ---------------------------------------------------- brute-force subcube check
def all_subcubes(n, codim_max=3):
    """All subcubes of codimension 1..codim_max, as frozensets of points."""
    out = []
    for k in range(1, codim_max + 1):
        for coords in itertools.combinations(range(n), k):
            for vals in itertools.product((0, 1), repeat=k):
                pts = frozenset(
                    x for x in range(2 ** n)
                    if all(((x >> i) & 1) == v for i, v in zip(coords, vals))
                )
                out.append((frozenset(coords), pts))
    return out


def definable_bruteforce(A, n, codim_max=3):
    """Independent test of Definable3_n(A): every point outside A sits in a
    <=codim_max subcube disjoint from A.  Returns (bool, witnesses)."""
    cubes = all_subcubes(n, codim_max)
    bad = []
    for x in range(2 ** n):
        if x in A:
            continue
        ok = False
        for _, pts in cubes:
            if x in pts and not (pts & A):
                ok = True
                break
        if not ok:
            bad.append(x)
    return (len(bad) == 0), bad


def pair_overlap(cubes):
    """number of unordered pairs of subcube point-sets that intersect"""
    c = 0
    for a, b in itertools.combinations(cubes, 2):
        if a & b:
            c += 1
    return c


def run():
    results = {}
    print("=" * 78)
    print("Independent witness check (pure Python, no Lean)")
    print("=" * 78)
    for n, clauses, claim in CASES:
        print(f"\n--- n = {n} ---")
        assert all(len(c) <= 3 for c in clauses), "clause width > 3"
        assert all(0 <= i < n for c in clauses for (i, _) in c), "coord out of range"

        M = models(clauses, n)
        C = covered_set(clauses, n)
        subcubes = [frozenset(x for x in range(2 ** n) if clause_falsified(c, x))
                    for c in clauses]
        sizes = [len(s) for s in subcubes]

        print(f"clauses        : {len(clauses)}   subcube sizes: {sorted(set(sizes))}")
        print(f"|models|       : {len(M)}   claim |A| = {len(claim)}")
        print(f"models == claim: {M == claim}")
        if M != claim:
            print(f"  missing : {sorted(claim - M)}")
            print(f"  extra   : {sorted(M - claim)}")
        print(f"all models odd : {all(weight(x) % 2 == 1 for x in M)}")
        print(f"weights        : {sorted({weight(x) for x in M})}")

        # completeness of coverage: every point outside A must be covered
        outside = set(range(2 ** n)) - claim
        uncovered = outside - C
        print(f"|C|            : {len(C)}   |complement(A)| = {len(outside)}")
        print(f"C == complement(A): {C == outside}")
        print(f"uncovered outside pts: {len(uncovered)}"
              + (f"  e.g. {sorted(uncovered)[:8]}" if uncovered else ""))
        print(f"C disjoint from A : {not (C & claim)}")
        evens = {x for x in range(2 ** n) if weight(x) % 2 == 0}
        odds = {x for x in range(2 ** n) if weight(x) % 2 == 1}
        print(f"evens covered  : {(C & evens) == evens}  ({len(C & evens)}/{len(evens)})")
        print(f"C odd part size: {len(C & odds)}   (A size {len(claim)})"
              f"   C_odd == odds - A: {(C & odds) == (odds - claim)}")
        print(f"clause pairs overlapping: {pair_overlap(subcubes)} / "
              f"{len(subcubes)*(len(subcubes)-1)//2}")

        # independent semantic check via subcube enumeration
        ok, bad = definable_bruteforce(claim, n)
        print(f"Definable3_{n} by brute-force subcubes: {ok}"
              + (f"  FAIL at {bad[:8]}" if not ok else ""))

        # sanity: same result when using models() instead of the claimed set
        ok2, _ = definable_bruteforce(M, n)
        print(f"Definable3_{n}(models(F)) by brute force: {ok2}")

        results[n] = dict(
            n=n, n_clauses=len(clauses), models=sorted(M),
            models_match_claim=(M == claim), n_models=len(M),
            all_odd=all(weight(x) % 2 == 1 for x in M),
            covered=len(C), complement_size=len(outside),
            covered_eq_complement=(C == outside),
            uncovered_outside=len(uncovered),
            C_disjoint_A=not (C & claim),
            evens_all_covered=((C & evens) == evens),
            C_even=len(C & evens), C_odd=len(C & odds),
            definable_bruteforce=ok,
            definable_models=ok2,
        )

    # ------------------- explicit reverse-check detail for n = 7, as requested
    n = 7
    C = covered_set(CLAUSES7, n)
    A = CLAIM7
    print("\n" + "=" * 78)
    print("n=7 reverse check (covered set C vs the 24 claimed points)")
    print("=" * 78)
    print(f"|C| = {len(C)};  |A| = {len(A)};  |C| + |A| = {len(C) + len(A)} "
          f"(should be 2^7 = 128)")
    print(f"C ∩ A = ∅           : {not (C & A)}")
    print(f"C ⊇ all 64 evens    : {all(x in C for x in range(128) if weight(x) % 2 == 0)}")
    print(f"C == all\\A          : {C == set(range(128)) - A}")
    print(f"parity split of C   : {sum(1 for x in C if weight(x) % 2 == 0)} even, "
          f"{sum(1 for x in C if weight(x) % 2 == 1)} odd")
    print("NOTE: C is NOT all-even: it contains exactly 64 even + 40 odd points;")
    print("      'all even' would leave 64 odd points in the model set, not 24.")

    with open("/tmp/pnp3/check_witnesses_result.json", "w") as f:
        json.dump({str(k): v for k, v in results.items()}, f, indent=2)
    print("\nJSON written to /tmp/pnp3/check_witnesses_result.json")

    allok = all(r["models_match_claim"] and r["all_odd"] and r["covered_eq_complement"]
                and r["C_disjoint_A"] and r["definable_bruteforce"] for r in results.values())
    print(f"\nOVERALL: {'PASS' if allok else 'FAIL'}")
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(run())
