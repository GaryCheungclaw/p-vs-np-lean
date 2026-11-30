# NOTES L119 — `hNP` 合龙（`SliceFamilyV6.lean`）

文件：`PvsNP/SliceFamilyV6.lean`（新文件，未改任何已存在 `.lean`）
Gate：`lake env lean PvsNP/SliceFamilyV6.lean` → **EXIT=0**，零 sorry / 零 admit，
公理只有 `propext` / `Classical.choice` / `Quot.sound`。

---

## 1. 论文级陈述（English）

> **Theorem (slice-family correctness, v6 form).**
> Let `A : List Bool → Bool`, `Bof : Language → TM Qb (Option Bool)`,
> `l : List ℕ` nonempty, `c1 csp ksp : ℕ`, and let
> ```
> d := normE [0,c1] (l.flatMap CodeBits.unary) + PspE 0 c1 csp ksp + 1 .
> ```
> Assume:
> (i) for every `W ∈ OracleP A`, `Bof W` is a clean plain-machine decider for `W`
> (`hbrW`), is blank-normalised (`hblank`), has distinct `start`/`accept`/`reject`
> (`hsA`,`hsR`,`hne`), and halts cleanly within `b` on every input length (`hclean`);
> (ii) the counter station `CT := ctTMOf l hl` realises `1^m ↦ entryTape (Bof W) l m`
> (`hCT`, obtained automatically), is blank-normalised, and runs in space `csp·m+ksp`;
> (iii) `l.flatMap CodeBits.unary` is nonempty (`htab`);
> (iv) the chain/space data obligations `hb` (a numeric budget `b m + 2m + 7 ≤ C·m^E0`)
> and `hWit` (a `Witness` for the chain's ideal run at length `m = q.eval |x|`) hold;
> (v) **zero-budget machine obligation** `hzeroM`: for `q.eval |x| = 0` the composite
> machine accepts `x` in its space/time budget **iff** `RejB (Bof W) []`.
>
> Then with `sel := selW Bof l (HofPin 0 c1) CT d` the slice family is correct **on the
> polynomial subfamily `Qfam = {q | coeffsOf q = [0,c1]}`**:
> ```
> ∀ W ∈ OracleP A, ∀ q ∈ Qfam, ∀ x : List Bool,
>   x ∈ sliceOf W q  ↔  OAcceptsInSpace (sel W q).M A x ((sel W q).S |x|) ((sel W q).T |x|) .
> ```

`Qfam` is nonempty (`q = c1·X`, `c1 ≠ 0`: `coeffsOf_C_mul_X`, `qfam_nonempty`), so the
statement is not vacuously true in `q`.

**What this is *not*.** It is not `SliceFamilyCorrect A sel` (the `∀ q` version). The
restriction to `Qfam` is forced, not cosmetic:

* `hH : ∀ coeffs, Station (Hof coeffs) …` is **unobtainable** for a pinned front end:
  `HofPin c0 c1` is a *constant* machine `HTM c0 c1`, whose station spec mentions
  `polyEval (coeffsOf q)`. It satisfies the spec only when `coeffsOf q = [c0,c1]`.
  A general `q` needs a genuine Horner machine family indexed by coefficients
  (gap **A**, the "泛 q 前端机", L73).
* Even granting a general Horner family, the global-`d` `hspace` shape is
  **machine-checkably unsatisfiable** (`SliceFamilyNorm` §6: `q = X^(d+1)`, `|x| = 2`,
  gives `X^dT5 ≥ 2^(2d+2) > 2^d + d` for every `d`). So a single `d` for all `q` cannot
  work; per-`q` `D` is the alternative (needs `v3D`, not built). Taking `Qfam` with
  `normE` constant is the only route that closes `hspace` with a *constant* `d` today.

---

## 2. 前提三类（exact）

### (a) 数据前提 — satisfied by construction of `q`, `l`, `CT` (no interface content)

| # | premise | why it is "data" |
|---|---|---|
| 1 | `hl : l ≠ []` | `l` is the enumeration table; nonempty by construction |
| 2 | `htab : l.flatMap CodeBits.unary = a :: as` | `tabOf l` is nonempty iff `l ≠ []` (same fact as `hl`) |
| 3 | `hblank : ∀W, (Bof W).blank = none` | alphabet is `Option Bool`; every machine built in the repo has `blank = none` |
| 4 | `hne / hsA / hsR` | distinct states of any `Bof W` built from `chainTM`-style machines |
| 5 | `hcoeffs : coeffsOf q = [0,c1]` | **shape of `q`** (it *defines* `Qfam`), not a machine property |
| 6 | `hCTblank : CT.blank = none` | proved internally by `rfl` in §6 (not even a premise of the final theorem) |
| 7 | `hCTsp` | space budget of the counter station `ctTM`; a numeric fact about `l`, `csp`, `ksp` |

### (b) 接口前提 — must be written in the paper

| # | premise | content |
|---|---|---|
| 8 | `hbrW` | `RejB (Bof W) y ↔ y ∈ W` for all `y`, all `W ∈ OracleP A`. **Not derivable** from `ODecidesInTime` (L95: plain `run` vs oracle `orun`; `Fin 4 ↪ Option Bool` fails by cardinality). This is the interface between the oracle world and the plain 3-symbol chain. |
| 9 | `hclean` | `CleanHaltsPTB (Bof W) m (b m) 1` for all `m` — "the decider halts cleanly with a uniform budget `b`" |
| 10 | `hb` | numeric budget `b (q.eval|x|) + 2 q.eval|x| + 7 ≤ C · (q.eval|x|)^E0` |
| 11 | `hWit` | `Witness (Bof W) (b m) m` — the chain's ideal-run witness (a piece of **data**, `Type`-valued) |

### (c) 机器义务 — still not constructed

| # | obligation | status |
|---|---|---|
| 12 | `hzeroM` | **the single machine slot left**: at `q.eval|x| = 0` the composite machine accepts `x` iff `RejB (Bof W) []`. This is the *machine half* of the zero-budget case. L103/v5 only gave the **language half** for free (`SliceZeroSlot`, from `hbrW`); the machine half needs the `m = 0` run of `stripTM`/`loopTM`, which no existing theorem covers (`sliceFamilyCorrect_all_pigeon_zero` records the same residue as `hchain0`). |
| 13 | general Horner family | for `q ∉ Qfam`: `∃ H, Station H oneEntry (oneEntry ∘ polyEval (coeffsOf q))` (gap **A**, L73; ~1000–1600 lines) |
| 14 | `v3D` (per-`q` `d`) | needed if one wants to drop the `Qfam` restriction with per-`q` space budget; does not exist yet |

**Accounting:** 7 data premises, 4 interface premises, and 1 live machine slot (`hzeroM`)
for the `Qfam`-restricted theorem; items 13–14 are the additional obligations to recover
the full `∀q` statement.

---

## 3. 证明结构（machine-checked shape）

```
accepts_q            : (∃T, chain reaches accept) ↔ x ∈ sliceOf W q      -- per-q hH
correct_pos_v6       : 1 ≤ q.eval|x|  ⇒  sliceOf ↔ OAcceptsInSpace       -- hspaceT pointwise
correct_zero_v6      : q.eval|x| = 0  ⇒  sliceOf ↔ OAcceptsInSpace        -- SliceZeroSlot × hzeroM
hspace_v6_pin        : HofPin 0 c1, coeffsOf q = [0,c1]  ⇒  ∀t≤T, space ≤ |x|^d + d
sliceFamilyCorrectOn_v6 : SliceFamilyCorrectOn A Qfam (selW …)
```

* `d := dV6 c1 csp ksp tab` is a **constant** because `coeffsOf q = [0,c1]` makes
  `normE (coeffsOf q) tab` independent of `q` — this is exactly what makes `selW`'s
  global `d` usable (§1 remark above).
* `hn : 1 ≤ |x|` (needed by `hspace_normE_closed`) is **derived**, not assumed: since
  `q.eval 0 = polyEval [0,c1] 0 = 0`, `1 ≤ q.eval |x|` excludes `x = []`.
* The positive branch is a faithful per-`q` clone of
  `SliceFamilyPigeon.sliceFamilyCorrect_all_pigeon`'s `1 ≤ m` case; the zero branch
  replaces the pigeon file's `hnil + hchain0` (unsatisfiable at `W = ⊤`, L103) by the
  true `SliceZeroSlot × hzeroM` pair.

---

## 4. 诚实性检查（anti-overclaim）

* 结论谓词是 `SliceFamilyCorrectOn A Qfam sel`，**不是** `SliceFamilyCorrect A sel`。
  两者关系只单向：`correctOn_of_correct : SliceFamilyCorrect A sel → SliceFamilyCorrectOn A Qfam sel`。
  反向**未证**且**为假**（`Qfam` 是真子集）。
* `hzeroM` 是**前提**，不是定理；本文件不声称零预算机器半已造。
* `hbrW` 是**接口前提**，不声称由 `ODecidesInTime` 推出（L95 已机检不可推）。
* `hspace` 对钉死前端**已封**（`hspace_v6_pin`）——这一条是从槽变成定理，可以声称。
* 未触及 `SliceFamilyMv.lean` / `UniversalEngineFrame.lean` / `UniversalStep6Final.lean`。
