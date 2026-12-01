# CARD_S2-N18 —— 公式 → DAG 嵌入 + 屏障的 DAG 口径

日期：2026-12-01 10:16
前置：`PvsNP/DagModel.lean`（`d5bddc4`，`size_compose = size₁ + size₂` 已机检）、`PvsNP/NaturalBarrier.lean`（`4c8250e`）

---

## 0. 只做两件小事

1. **把公式树嵌入 DAG**（规模不变、语义不变）—— N16 没做，标了「可选」，现在必须补
2. **把自然证明屏障换成 DAG 口径**（只换「小电路」这一个谓词，计数论证一个字不动）

只新建 `PvsNP/DagBridge.lean`，**不改任何已存在文件**。

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/DagBridge.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）：`NaturalProofs` / `NaturalDensity` / `NaturalTruthTable` / `NaturalBridge` / `NaturalBarrier` / `DagModel`。
   **禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 500 行。

## 2. §1 公式 → DAG

`PvsNP.NaturalProofs.Circuit` 的构造子：`var (i : Fin n)` / `const` / `not` / `and` / `or`。

```lean
/-- 公式树按中序展开成门表，**规模逐个门对应**（公式每个节点一个门）。 -/
def ofCircuit : {n : ℕ} → Circuit n → Dag

theorem size_ofCircuit : (ofCircuit c).size = c.size
theorem eval_ofCircuit (x : Fin n → Bool) :
    (ofCircuit c).evalFin x = some (c.eval x)
```

注意 `DagModel` 里 `Dag.eval : (ℕ → Bool) → Option Bool`，面向 `Fin n` 的接口是 `evalFin`；
而 `Dag.var i` 是 `and (var i) (var i)` 的单门形状 —— 嵌入时直接用 `Dag.var ↑i` 就行（规模 1，语义相等）。
`and`/`or` 用 `DagModel` 的 `Dag.and` / `Dag.or`（规模是加法），**不是** `compose`。

顺手交一条：

```lean
theorem hasCircuit_to_dag {n : ℕ} {f : BoolFn n} {s : ℕ} :
    HasCircuitOfSize f s → HasDagCircuitOfSize f s
```

（方向很重要：公式小 ⇒ DAG 小。反过来是真命题但不成立同一界，别去试。）

## 3. §2 屏障的 DAG 口径

`NaturalBarrier.lean` 里 `natural_barrier` 只在一处用到「小电路」：它给判定器一个规模上界，
然后与「像均匀」冲突。把那个谓词换成 `HasDagCircuitOfSize` 即可，**计数论证完全不动**。

```lean
/-- **DAG 口径的自然证明屏障**：同一层上 large + 小 DAG 判定器 + 有被排除的函数 + 与均匀不可区分，不可能。 -/
theorem natural_barrier_dag (C : Property) {c n₀ : ℕ}
    (hL : ∀ n ≥ n₀, 2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n))
    (hsizeD : ∀ m, HasDagCircuitOfSize (testFn C m) (2 ^ (c * m)))
    {m : ℕ} (hm : n₀ ≤ m) (h : BoolFn m) (havoid : h ∉ C m)
    (hsec : |PrU C m - PrPoint h (C m)| ≤ (1 / 2) * (1 / 2 ^ (c * m))) : False
```

单层版同理：

```lean
theorem no_single_level_natural_dag (C : Property) (c m : ℕ)
    (hlarge : 2 ^ (2 ^ m) ≤ (Finset.univ.filter (· ∈ C m)).card * 2 ^ (c * m))
    (hsizeD : HasDagCircuitOfSize (testFn C m) (2 ^ (c * m)))
    (hwit : ∃ h : BoolFn m, h ∉ C m)
    (hind : ∀ h : BoolFn m, h ∉ C m → advPoint (C m) h ≤ (1 / 2) * (1 / 2 ^ (c * m))) : False
```

实现上可以直接调用 `NaturalBarrier.no_single_level_natural` / `natural_barrier`（它们要公式规模），
用 `hasCircuit_to_dag` 的**反方向**做不到 —— 所以**不要**试图从 DAG 小推公式小。
正确做法：**照抄那两条的证明，只把 `HasCircuitOfSize` 换成 `HasDagCircuitOfSize`**（计数论证与电路种类无关）。

## 4. 明确不做

1. 不证 `P ⊆ P/poly`（下一张卡）
2. 不做层电路、不碰 `CircuitOneHot` / `CfgRow*`
3. 不改任何已存在文件

## 5. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 + 哪条没交 + token
