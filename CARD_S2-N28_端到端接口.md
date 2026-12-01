# CARD_S2-N28 —— 接口定死：`Constructive` + 桥 ⇒ `hsizeD` ⇒ 屏障

日期：2026-12-01 10:47
前置：`PvsNP/NaturalProofs.lean`（`Constructive` / `Large` / `P`）、`PvsNP/NaturalSecureDag.lean`（`1562024`）、`PvsNP/SizeArith.lean`（`9ec8768`）

---

## 0. 这张卡干什么

桥（P ⊆ P/poly）还没做完，但**接口可以先定死**：把「构造性 ⇒ 判定器有 `2^(c·m)` 规模 DAG」
写成一个**具名假设**，再把它接到屏障上，得到最终形状的定理。
桥做好之后，只要证那个具名假设，整条就闭合。

这比「等桥做完再拼」安全：接口一旦定死，后面所有工作都有明确目标。

**只新建 `PvsNP/NaturalFinal.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
   **具名假设必须是定理的参数（`→`），不是 `axiom`。**
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/NaturalFinal.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 400 行。

## 2. 先看清楚现有的东西（别猜）

- `NaturalProofs.Constructive`：`∃ L ∈ P, ∀ n f, truthTable f ∈ L ↔ f ∈ C n`
- `NaturalProofs.P` 的**实际定义**（`grep "^def P\|^abbrev P\|def P "`）—— 里面有没有显式的时间指数 `k`？
- `NaturalBarrier.testFn`：输入是 `Fin (2^m) → Bool`（真值表向量），输出 `decode v ∈ C m`
- `NaturalBarrierSecure.TestSmall` / `SecureAgainstSmall`
- `NaturalSecureDag.TestSmallDag` / `SecureAgainstSmallDag` / `natural_barrier_secure_dag`

## 3. 要交的三条

### §1 具名桥假设（**形状要精确**）

```lean
/-- **桥（待证）**：多项式时间可判定 ⇒ 有 `2^(c·m)` 规模的 DAG。
    这里写成谓词，`NaturalFinal` 的所有定理都以它为参数。 -/
def TestHasSmallDag (C : Property) (c : ℕ) : Prop :=
  ∀ m, HasDagCircuitOfSize (testFn C m) (2 ^ (c * m))
```

（如果 `P` 的定义里带显式指数 `k`，可以再加一条更贴切的：
`def PolyTimeBridge (C : Property) (k : ℕ) : Prop := ∀ m, HasDagCircuitOfSize (testFn C m) ((2 ^ m) ^ k + k)`，
并用 `SizeArith.poly_to_exp` 把它转成 `TestHasSmallDag C (k+1)`。**这条转换本身就是本卡的实质交付。**）

### §2 从 `Constructive` 走到桥的**门口**（能走多少走多少）

```lean
/-- 判定器从 `Constructive` 里取出来之后，`testFn C m` 就是它在长度 `2^m` 的输入上的行为。
    这里只把「同一台机器」这件事说清楚（不做桥本身）。 -/
theorem testFn_eq_decider ... : ...
```

做不到就跳过，**写一句话说明缺什么**（大概率缺 `decode` 与 `truthTable` 的互逆）。

### §3 最终形状（**本卡核心**）

```lean
/-- **自然证明屏障（端到端，DAG 口径）**：
    large + useful + 构造性（经桥）+ 尺寸敏感安全 ⇒ 矛盾。 -/
theorem no_natural_proof_dag (C : Property) {c n₀ : ℕ}
    (hL : ∀ n ≥ n₀, 2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n))
    (hbridge : TestHasSmallDag C c)
    (hsec : SecureAgainstSmallDag C c n₀)
    (hU : UsefulAgainstPPoly C) (F : BoolSeq) (hF : F ∈ PPoly) : False
```

（直接 `exact natural_barrier_secure_dag C hL hbridge hsec …`，加 `eventually_out` 取见证。）

再补一条**用 `Constructive` + `Large` + `Useful` 包装**的：

```lean
theorem no_natural_property_dag (C : Property) (hNat : NaturalAgainstPPoly C)
    {c n₀ : ℕ} (hcc : …从 `hNat.1` 抽出 `c`…) (hbridge : TestHasSmallDag C c)
    (hsec : SecureAgainstSmallDag C c n₀) (F : BoolSeq) (hF : F ∈ PPoly) : False
```

（`hNat : NaturalAgainstPPoly C` 拆开就是 `Constructive ∧ Large ∧ Useful`，`Large` 自带 `∃ c n₀`，
所以 `c` 直接从里面取，**不要自己另设参数**。）

## 4. 明确不做

1. 不证桥本身（那是下一张卡）
2. 不碰层电路 / `DagLayer2`
3. 不改任何已存在文件

## 5. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**`P` 的实际定义抄一遍**（我要看它的时间指数怎么写的）+
**§2 走到哪一步**（必须说）+ token
