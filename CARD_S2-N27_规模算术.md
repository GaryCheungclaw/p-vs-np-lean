# CARD_S2-N27 —— 规模记账的算术尾巴（把多项式塞进 `2^(c·m)`）

日期：2026-12-01 10:44
前置：`PvsNP/DagModel.lean`（`d5bddc4`）、`PvsNP/NaturalSecureDag.lean`（`1562024`）

---

## 0. 为什么需要这张小卡

最后一步要把「判定器是多项式时间可算」变成 `hsizeD : ∀ m, HasDagCircuitOfSize (testFn C m) (2 ^ (c * m))`。
桥会给「规模 ≤ `m^k + k`」，而屏障要的是「规模 ≤ `2^(c·m)`」。
中间的算术要单独证干净，否则最后那一步会卡在一个 `Nat` 不等式上。

**只新建 `PvsNP/SizeArith.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/SizeArith.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 300 行。

## 2. 要交的定理（四条，全部是 `Nat` / `ℚ` 算术）

```lean
/-- `m ≤ 2^m`（`m ≥ 1`）。 -/
theorem le_two_pow (m : ℕ) (hm : 1 ≤ m) : m ≤ 2 ^ m

/-- **多项式塞进指数**：`m^k + k ≤ 2^((k+1)*m)`。 -/
theorem poly_le_two_pow (k m : ℕ) (hm : 1 ≤ m) : m ^ k + k ≤ 2 ^ ((k + 1) * m)

/-- 规模单调性（沿用即可，若 `DagModel` 没有就补）。 -/
theorem hasDagCircuitOfSize_mono {n : ℕ} {f : BoolFn n} {s s' : ℕ}
    (h : HasDagCircuitOfSize f s) (hs : s ≤ s') : HasDagCircuitOfSize f s'

/-- **收口**：多项式规模 ⇒ `2^(c·m)` 规模（`c = k+1`）。 -/
theorem poly_to_exp {n : ℕ} {f : BoolFn n} {k : ℕ}
    (h : HasDagCircuitOfSize f (n ^ k + k)) :
    HasDagCircuitOfSize f (2 ^ ((k + 1) * n))
```

`HasDagCircuitOfSize` / `BoolFn` 从 `PvsNP.DagModel` 取（注意 `Natural` 与 `DagModel` 各有一个同名 `BoolFn`，要限定命名空间）。

## 3. 明确不做

1. 不碰屏障、不碰层电路
2. 不改任何已存在文件

## 4. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 + 哪条写不出来和原因 + token
