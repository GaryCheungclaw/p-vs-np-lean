# CARD_S2-N20 —— 把修正后的口径铺到 DAG 版和单层版

日期：2026-12-01 10:22
前置：`PvsNP/NaturalBarrierSecure.lean`（`1fbe7ad`）、`PvsNP/DagModel.lean`（`d5bddc4`）、`PvsNP/DagBridge.lean`（`0542b55`）、`PvsNP/NaturalNoGo.lean`（`fecdc54`）

---

## 0. 背景（一句话）

旧的三条屏障（`natural_barrier` / `natural_barrier_test` / `natural_barrier_of_useful`）和
`NaturalNoGo.lean` 里的 `no_single_level_natural` **都带着同一个漏洞**：安全假设不限尺寸，
于是「判定器小」这条假设被架空，定理退化成 largeness 算术。

`NaturalBarrierSecure.lean` 已经修正了公式口径的三条。本卡把同样的修正铺到 **DAG 口径**和**单层口径**上。

**只新建 `PvsNP/NaturalSecureDag.lean`，不改任何已存在文件。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/NaturalSecureDag.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 450 行。

## 2. 要交的东西

### §1 DAG 口径的尺寸敏感安全

```lean
/-- DAG 口径：集合 `S` 的判定器有 `s` 规模的 DAG。 -/
def TestSmallDag {m : ℕ} (S : Set (BoolFn m)) (s : ℕ) : Prop :=
  HasDagCircuitOfSize (testFn S m) s

/-- DAG 口径的尺寸敏感安全假设。 -/
def SecureAgainstSmallDag (C : Property) (c n₀ : ℕ) : Prop :=
  ∀ m ≥ n₀, ∀ S : Set (BoolFn m), TestSmallDag S (2 ^ (c * m)) →
    ∀ h : BoolFn m, h ∉ C m → advPoint S h ≤ (1 / 2) * (1 / 2 ^ (c * m))

theorem natural_barrier_secure_dag (C : Property) {c n₀ : ℕ}
    (hL : ∀ n ≥ n₀, 2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n))
    (hsizeD : ∀ m, HasDagCircuitOfSize (testFn C m) (2 ^ (c * m)))
    (hsec : SecureAgainstSmallDag C c n₀)
    {m : ℕ} (hm : n₀ ≤ m) (h : BoolFn m) (havoid : h ∉ C m) : False
```

证明照 `natural_barrier_secure` 抄，第 ① 步换成 `hsizeD m`（**不许省**）。

### §2 单层自然性质（修正版结构体）

```lean
structure OneLevelNaturalDag (C : Property) (c m : ℕ) : Prop where
  large  : 2 ^ (2 ^ m) ≤ (Finset.univ.filter (· ∈ C m)).card * 2 ^ (c * m)
  small  : HasDagCircuitOfSize (testFn C m) (2 ^ (c * m))
  witness : ∃ h : BoolFn m, h ∉ C m

/-- 单层「尺寸敏感不可区分」。 -/
def IndistinguishableAtSmall (C : Property) (c m : ℕ) : Prop :=
  ∀ S : Set (BoolFn m), TestSmallDag S (2 ^ (c * m)) →
    ∀ h : BoolFn m, h ∉ C m → advPoint S h ≤ (1 / 2) * (1 / 2 ^ (c * m))

/-- **单层否证（修正版）**：四件不可能同时成立。 -/
theorem no_single_level_natural_dag (C : Property) (c m : ℕ)
    (hnat : OneLevelNaturalDag C c m) (hind : IndistinguishableAtSmall C c m) : False
```

### §3 明确写一句注释

文件头 5–8 行写清楚：`NaturalNoGo.lean` 的 `no_single_level_natural` 与 `DagBridge.lean` 的
`natural_barrier_dag` **都带「hsize 被架空」的漏洞**，本文件是它们的修正版；旧文件保留不动。

## 3. 明确不做

1. 不改 `NaturalNoGo.lean` / `DagBridge.lean` / `NaturalBarrier.lean`
2. 不做层电路、不碰 `CircuitOneHot` / `CfgRow*`
3. 不证 `P ⊆ P/poly`

## 4. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**每条主定理里「小电路」假设被消费的行号** + token
