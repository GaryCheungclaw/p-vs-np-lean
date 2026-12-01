# CARD_S2-N19 —— 修一个真漏洞：`hsize` 在旧屏障里根本没被用到

日期：2026-12-01 10:20
前置：`PvsNP/NaturalBarrier.lean`（`4c8250e`）、`PvsNP/DagBridge.lean`（`0542b55`）

---

## 0. 漏洞是什么（先读，这决定全卡怎么写）

`NaturalBarrier.natural_barrier` 的证明只用三样：largeness、`h ∉ C m`、`hsec`。
**`hsize`（判定器有小电路）一次都没用到**（子线 N18 汇报时点破了，我复查确认）。

于是那条定理的诚实内容其实只是：
`large ⇒ PrU ≥ 2^(-cm)`，`h ∉ C m ⇒ PrPoint = 0`，故 `advPoint = PrU ≥ 2^(-cm) > ½·2^(-cm)`，
与 `hsec` 矛盾 —— **纯 largeness 算术，跟「小电路」和 PRG 安全都没关系**。

Razborov–Rudich 不是这样。RR 的关键恰恰是：
**安全假设只对「规模 ≤ 2^(cm) 的电路」成立**，而「判定器小」这条正是让安全假设能用在判定器身上的许可证。
没有这个尺寸限制，安全假设和 largeness 直接对撞，什么也没证明。

本卡把这个修对。**只新建 `PvsNP/NaturalBarrierSecure.lean`。**

## 1. 硬规则

1. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
2. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/NaturalBarrierSecure.lean`。
   import 上游前按需编 olean（**只准 `-o`，一次一行**）。**禁止 `lake build` / `tools/gate.sh` / 全库。**
3. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
4. `git add` 只加新文件。预算 ≤ 500 行。

## 2. §1 把「安全」写成尺寸敏感的

```lean
/-- 集合 `S`（通过它的判定器 `testFn S m`）有 `s` 规模的电路。 -/
def TestSmall {m : ℕ} (S : Set (BoolFn m)) (s : ℕ) : Prop :=
  HasCircuitOfSize (testFn S m) s

/-- **尺寸敏感的安全假设**：任何规模 ≤ `2^(c·m)` 的测试，都分辨不出
    「均匀函数」与「`C m` 之外的那个具体函数 `h`」。 -/
def SecureAgainstSmall (C : Property) (c n₀ : ℕ) : Prop :=
  ∀ m ≥ n₀, ∀ S : Set (BoolFn m), TestSmall S (2 ^ (c * m)) →
    ∀ h : BoolFn m, h ∉ C m → advPoint S h ≤ (1 / 2) * (1 / 2 ^ (c * m))
```

## 3. §2 修正后的主定理（`hsize` **必须**出现且被用到）

```lean
theorem natural_barrier_secure (C : Property) {c n₀ : ℕ}
    (hL : ∀ n ≥ n₀, 2 ^ (2 ^ n) ≤ (Finset.univ.filter (· ∈ C n)).card * 2 ^ (c * n))
    (hsize : ∀ m, HasCircuitOfSize (testFn C m) (2 ^ (c * m)))
    (hsec : SecureAgainstSmall C c n₀)
    {m : ℕ} (hm : n₀ ≤ m) (h : BoolFn m) (havoid : h ∉ C m) : False
```

证明骨架（照这个走，别绕）：
1. `TestSmall (C m) (2^(c*m))` ← `hsize m`（**这一步就是 `hsize` 的用处，不许省**）
2. `hsec m hm (C m) ① h havoid : advPoint (C m) h ≤ ½·2^(-cm)`
3. largeness ⇒ `2^(-cm) ≤ PrU C m`（用 `prU_lower_of_large`）
4. `advPoint (C m) h = PrU C m`（用 `PrPoint_zero_of_not_mem` + `PrFunSet_eq_PrU` + `PrU_nonneg`）
5. `linarith`

## 4. §3 接 usefulness 的版本

```lean
theorem natural_barrier_secure_of_useful (C : Property) {c n₀ : ℕ}
    (hL …) (hsize …) (hsec : SecureAgainstSmall C c n₀)
    (hU : UsefulAgainstPPoly C) (F : BoolSeq) (hF : F ∈ PPoly) : False
```

用 `eventually_out`（`NaturalBarrier.lean` 里已有）。

## 5. §4 **把漏洞本身机检下来**（这条很重要）

```lean
/-- **诊断引理**：去掉尺寸限制后，「安全假设 + largeness + 有一个被排除的函数」
    直接矛盾 —— 与电路规模无关。这就是旧 `natural_barrier` 的诚实内容，
    也是为什么旧陈述**不承载** RR 的信息。 -/
theorem pure_largeness_barrier (C : Property) {c n₀ : ℕ} (hL …)
    {m : ℕ} (hm : n₀ ≤ m) (h : BoolFn m) (havoid : h ∉ C m) :
    ¬ (advPoint (C m) h ≤ (1 / 2) * (1 / 2 ^ (c * m)))
```

## 6. §5 文件头写清楚

在文件开头用注释写 5–8 行：**旧的 `natural_barrier` / `natural_barrier_test` / `natural_barrier_of_useful`
不承载 RR 的信息（`hsize` 未被使用），本文件是修正版；旧的保留不动，作为历史记录。**

## 7. 明确不做

1. 不改 `NaturalBarrier.lean`（旧的留着）
2. 不碰 DAG / 层电路
3. 不证任何新数学，只把陈述摆正

## 8. 汇报

行数 + commit + 定理名/行号 + `#print axioms` 全量 +
**`hsize` 在新证明里的具体位置（行号）** + token
