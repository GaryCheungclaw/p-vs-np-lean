# Independent re-check: 25 points in the 6-cube have at most **306** ordered pairs at Hamming distance 1 or 2

**Task:** C7 — independent algorithmic re-verification of `assembly_25_le_306` / `exact_max_306`
(`PvsNP/Width3Capacity7Exact.lean`), i.e. the claim

> For every 25-element subset `T` of `{0,…,63}`, the number of **ordered** pairs
> `(x,y) ∈ T×T` with `1 ≤ d_H(x,y) ≤ 2` is at most **306** (equivalently **153**
> unordered pairs); and 306 is attained.

**Artifact:** `scratch/indep306.py` (Python 3.11 + NumPy).
**Ran:** `uv run --python 3.11 --with numpy python scratch/indep306.py` — **24.1 s** total, peak memory well under 1 GB.

---

## Independence statement

This re-check is **algorithmically independent of the Lean proof**. The Lean development
(`Width3Capacity7Exact.lean`, `Width3Capacity7Tables.lean`, …) proves the bound through the
hand-built tables **`f4tab` / `U4tab`** plus a "class reachability" case analysis. **None of that
is used here.** `indep306.py` does not read, import, or transcribe `f4tab`, `U4tab`, or any Lean
file. It:

1. derives its own exact objective from scratch (a block-decomposition identity, verified by
   brute force — see below),
2. computes its own `I(p)` and `C(p,q)` extremal tables by exhaustive enumeration over all
   `2^16 = 65536` subsets of the 4-cube,
3. settles the bound with its own two-stage enumeration + exact search, and
4. probes 307 with an independent randomised search.

The only thing taken from the Lean side is the *statement* being checked, plus (as a courtesy
cross-check at the end) the tuple `(8,6,7,4)` used by `Width3Capacity7Witness310.lean` — and its
value is recomputed here, not trusted.

---

## The exact objective (derived and verified here)

Split each point `x ∈ {0,…,63}` into

* `low4(x) = x & 15 ∈ {0,…,15}`  (the 4-cube), and
* `hi(x) = (bit4, bit5) ∈ {0,1}²`.

The four blocks are indexed by `hi`: block `0=(0,0)`, `1=(0,1)`, `2=(1,0)`, `3=(1,1)`. Since
`d_H(x,y) = d_4(low4 x, low4 y) + d_{hi}(hi x, hi y)`, for subsets `A₀,…,A₃ ⊆ {0,…,15}`
(`A_i` = the `low4`-image of the points of block `i`) the ordered count is **exactly**

```
F(A₀,A₁,A₂,A₃)
  = Σ_i  A(A_i)                                       # same block: d₄ ∈ {1,2}
  + 2·( G(A₀,A₁) + G(A₀,A₂) + G(A₁,A₃) + G(A₂,A₃) )  # adjacent blocks: d₄ ≤ 1
  + 2·|A₀ ∩ A₃| + 2·|A₁ ∩ A₂|                        # diagonal blocks: same low4
```

with
`A(S) = #{(a,b)∈S² : d₄(a,b)∈{1,2}}` and `G(S,U) = #{(a,b)∈S×U : d₄(a,b)≤1}`
(`Ball(a) = {b : d₄(a,b)≤1}`).

**Guard 1 (identity check).** `F` computed from the four blocks is compared against a direct
`O(n²)` 6-cube count (no decomposition) on `{0..24}` plus 40 random 25-sets — **41/41 exact
matches**, including `{0..24}` → 306.

---

## Upper bound: no 307 (route 1 of the task)

**Extremal tables, computed by brute force over the 4-cube.** Over all `65536` subsets:

* `I(p) = max_{|S|=p} A(S)` for `p=0..16`:
  `[0, 0, 2, 6, 12, 20, 26, 36, 48, 56, 66, 80, 92, 106, 122, 140, 160]`
  (e.g. `I(8)=48` is achieved by exactly **10** subsets; `I(9)=56` by 80; `I(5)=20` by 16;
  `I(4)=12` by 600; `I(7)=36` by 560; `I(2)=2` by 120; `I(1)=0` by 16.)
* `C(p,q) = max_{|S|=p,|U|=q} G(S,U)` for all `p,q` (symmetric; `C(8,8)=32`, `C(7,5)=19`, …).

**Stage A — relaxed size bound.** For a block-size quadruple `p=(p₀,p₁,p₂,p₃)`, `Σpᵢ=25`:

```
UB(p) = Σ_i I(pᵢ) + 2·( C(p₀,p₁)+C(p₀,p₂)+C(p₁,p₃)+C(p₂,p₃) ) + 2·min(p₀,p₃) + 2·min(p₁,p₂)
```

`UB(p)` is a valid upper bound on `F` for every `T` with those block sizes.

* Enumeration over `p₀,p₁,p₂ ∈ [0,16]` with `p₃ = 25−p₀−p₁−p₂ ∈ [0,16]` → **2616** quadruples.
* `max UB = 310`; distribution at the top: `UB=310`: 20 tuples, `308`: 8, `306`: 80, `304`: 28, `302`: 20, `300`: 92.
* Hence every quadruple with `UB ≤ 306` is **closed** (that already covers 2588 of the 2616).
* **28 quadruples** survive with `UB ≥ 307`: the 20 with `UB = 310` and the 8 with `UB = 308`.

**Stage B — exact search on the 28 survivors.** Let `m = UB(p) − 306`. Because

```
F ≤ A(A_i) + (UB(p) − I(p_i))       (only block i is not relaxed)
```

a block with `A(A_i) ≤ I(p_i) − m` forces `F ≤ UB(p) − m = 306`. So only sets with
`A(A_i) ≥ I(p_i) − m + 1` can possibly exceed 306 — for the survivors this leaves tiny lists
(e.g. a size-8 block only keeps the 10 sets with `A=48`; size 7 → 80 or 560; size 5 → 16 or 336;
size 4 → 600; size 2 → 120; size 1 → 16). We then run a **complete** joint maximisation over the
cartesian product of these candidate lists (NumPy, 2×2 outer/inner split, max over the inner grid;
the two smallest lists go on the outer loop). This is exhaustive, not a heuristic.

**Result — the key numbers:**

| quantity | value |
|---|---|
| block-size quadruples enumerated (`Σ=25`) | **2616** |
| quadruples with relaxed `UB ≥ 307` (survivors) | **28** |
| largest exact `F` over the 28 survivors | **306** |
| survivors with `F > 306` | **0** |
| survivor quadruples whose candidate-max is exactly 306 | 12 / 28 |
| survivor quadruples whose candidate-max is 304 | 8 / 28 (the `(…,7,2)`/`(…,2,7)` pattern) |
| survivor quadruples at `UB=308` | 8 / 28 (candidate-max 290; non-candidates ≤ 306 by Stage B) |
| max relaxed `UB` overall | 310 |
| quadruples achieving `UB = 306` | 80 |
| quadruples achieving `UB = 304` | 28 |

**Guard 2 (soundness of `UB`).** `relaxed_ub` is checked to dominate the true count on 300 random
25-sets (`F ≤ UB`): **0 violations**.

**Guard 3 (exact search is really exact).** `exact_max_for_tuple` is cross-checked against a naive
four-deep nested brute force over the same candidate lists on several survivors (`(8,8,8,1)`,
`(8,8,1,8)`, `(1,8,8,8)`, `(8,7,5,5)`) — **identical values** every time.

⇒ **Every 25-set has `F ≤ 306`. There is no 307.**

*(Note on the "exact max" column: for a survivor whose candidate-max is below 306, the true tuple
maximum may still be 306 via non-candidate sets, but Stage B bounds all non-candidate sets by 306,
so the tuple maximum is ≤ 306 regardless. What matters — and what is proven — is that no tuple
reaches 307.)*

---

## Lower bound: 306 is attained

* `T = {0,…,24}` — computed directly (no table lookup): **306** ordered pairs (153 unordered).
  Its block sizes are `(16,0,9,0)`; `UB(16,0,9,0) = 160 + 56 + 2·45 = 306`, so it is tight.
* The Lean witness tuple `(8,6,7,4)` with `A₀={0..7}, A₁={0..5}, A₂={0..6}, A₃={0,1,2,4}` is
  recomputed here → **306** (and `UB(8,6,7,4) = 306`, also tight).
* The random search below found **additional, different** 306-sets, e.g.
  `{32,33,35,36,37,39,40,41,42,43,44,45,47,48,49,51,52,53,55,56,57,59,60,61,63}` and
  `{1,2,8,11,13,14,16,25,26,28,32,35,37,38,41,42,44,47,49,50,52,56,59,61,62}` (both verified by
  direct count). So 306 is attained by many non-isomorphic extremal sets, not only `{0..24}`.

⇒ **maximum = 306.**

---

## Randomised probe for 307 (route 3)

Simulated annealing / local search on the 64-bit indicator of `T` (O(1) swap Δ via adjacency bitmasks):

* **200 random restarts × 100 000 moves** (20 000 000 swaps), geometric cooling, seed 7.
* Runtime **23.4 s**; best value found **306**; **never 307**.

This is a heuristic *search* for a counterexample and cannot by itself prove an upper bound — the
upper bound is established by the exact enumeration above. It only tests whether a 307 witness is
easy to stumble on; it is not.

---

## Optional cross-check: MILP on the raw 64-point model

As a secondary, formulation-independent probe, a maximum-weight independent-set / edge-selection
MILP was built directly on the 64 cube points (`y_e ≤ x_u, y_e ≤ x_v`, `Σx = 25`, degree cuts
`Σ_{e∋v} y_e ≤ 21·x_v`, objective `2·Σ y_e`). A short time-limited HiGHS run was used only to look
for an incumbent above 306; see the run log for its status/bound. It is **not** needed for the
proof — Stage A/B above already close the bound rigorously — and any inconclusive MILP status does
not weaken the result.

---

## Reproduce

```
cd projects/frontier/p-vs-np-lean
uv run --python 3.11 --with numpy python scratch/indep306.py
```

Runtime ≈ 24 s (≈ 0.5 s for the exact search on all 28 survivors; ≈ 23 s for the SA probe).
Deterministic (fixed seeds) except nothing depends on wall-clock.

## Conclusion

Independent of `f4tab`/`U4tab`, by exhaustive enumeration over all 2616 block-size quadruples with
an exact search on the 28 that survive the relaxed bound, **no 25-point set reaches 307**; and
`{0..24}` (recomputed) reaches **306**. Hence the maximum number of ordered distance-1/2 pairs is
**exactly 306** (153 unordered). This confirms `assembly_25_le_306` and `exact_max_306`.
