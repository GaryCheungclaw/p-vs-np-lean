# CARD_S2-N11 —— 把 N9 包成「单层否证」的论文级定理

日期：2026-12-01 09:42
前置：`PvsNP/NaturalBarrier.lean`（commit `4c8250e`，7 条定理已绿）

---

## 0. 硬规则

1. **只新建一个文件**：`PvsNP/NaturalNoGo.lean`。**不改 `NaturalBarrier.lean` 及任何已存在文件。**
2. 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
3. gate：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/NaturalNoGo.lean`。
   **禁止 `lake build`、禁止 `tools/gate.sh`、禁止全库**。
   ⚠️ `NaturalBarrier.lean` 没有 olean，import 它之前先编一次：
   `lake env lean -o .lake/build/lib/lean/PvsNP/NaturalBarrier.olean PvsNP/NaturalBarrier.lean`
   （**只准 `-o`，不准 `lake build`**）
4. 看到 `materializing` / `fetching` / `checkout` → 停手回报。**永不 git 操作 `.lake/packages/`。**
5. `git add` 只加新文件，绝不 `git add -A`。
6. 做不完就写说明，不许放宽陈述凑绿。预算 ≤ 450 行。

---

## 1. 已有的东西（先 grep 确认，别整文件读）

`PvsNP/NaturalBarrier.lean` 里：
- `PrFunSet` / `PrU` / `PrPoint` / `advPoint`
- `decode` / `testFn` / `testFn_eq_true`
- `card_testFn_true` / `PrU_eq_testFn_accept`（判定器接受集基数 = `card (C m)`）
- `natural_barrier`（集合口径） / `natural_barrier_test`（判定器口径）
- `eventually_out` / `natural_barrier_of_useful`

`PvsNP/NaturalProofs.lean` 里：`Property` / `Large` / `UsefulAgainstPPoly` / `PPoly` / `HasCircuitOfSize` / `BoolFn`

`PvsNP/NaturalDensity.lean` 里：`PrU` 的定义与基本界

## 2. 要交的定理（一个主定理 + 三个包装）

核心洞察：**N9 的屏障只需要一个层 `m`，不需要全序列。** 这是比 RR 渐近版更强的「单层」陈述，论文标题就用这个。

### §1 定义（一层给够）

```lean
/-- 单层自然性质：在 `m` 层上 large、有 `2^(c·m)` 规模的判定器、并且该层存在一个被它排除的函数。 -/
structure OneLevelNatural (C : Property) (c m : ℕ) : Prop where
  large  : 2 ^ (2 ^ m) ≤ (Finset.univ.filter (· ∈ C m)).card * 2 ^ (c * m)
  small  : HasCircuitOfSize (testFn C m) (2 ^ (c * m))
  witness : ∃ h : BoolFn m, h ∉ C m

/-- 「在这一层上与均匀不可区分」：某个具体函数上的点质量与均匀测度之差小于 `2^(-c·m)/2`。 -/
noncomputable def IndistinguishableAt (C : Property) (c m : ℕ) : Prop :=
  ∀ h : BoolFn m, h ∉ C m → advPoint (C m) h ≤ (1 / 2) * (1 / 2 ^ (c * m))
```

### §2 主定理

```lean
/-- **单层否证**：一个层上同时「large + 小判定器 + 有被排除的函数 + 与均匀不可区分」不可能。 -/
theorem no_single_level_natural
    (C : Property) (c m : ℕ)
    (hnat : OneLevelNatural C c m)
    (hind : IndistinguishableAt C c m) : False
```

（直接由 `natural_barrier` 得到，`witness` 取出来喂 `havoid`，`hind` 喂 `hsec`。这一步是纯组装，不许改 `NaturalBarrier`。）

### §3 包装成「有 PRG 就没有自然证明」的口径

```lean
/-- 若某个 `F : BoolSeq` 在 P/poly 里、在层 `m` 被 `C` 排除、且它在这一层与均匀不可区分，
    则 `C` 在这一层不可能同时 large + 小判定器。 -/
theorem natural_proof_refuted_by_generator
    (C : Property) (c m : ℕ) (F : ℕ → BoolFn m)   -- 具体形状按 `PPoly` 的实际签名调整，
                                                   -- 只要能和 `NaturalBarrier` 里的 `F ∈ PPoly` 对上
    ... : False

/-- 一句话版本：`Large + Small + Useful` 与「存在一个 P/poly 安全的函数」不相容（同一层）。 -/
theorem natural_versus_generator ... : False
```

另外补两条**可读的推论**（方便论文引用）：
```lean
theorem not_large_and_small_of_indistinguishable ... : ¬ (OneLevelNatural C c m)   -- 在 `IndistinguishableAt` 前提下
theorem large_implies_large_measure ...                                            -- 从 `large` 直接拿到 `1/2^(cm) ≤ PrU C m`
```

---

## 3. 明确不做

1. 不重证 `natural_barrier`，不改它的任何前提形状
2. 不定 `P` / `PPoly` 的新语义，不碰复杂性类
3. 不做「多层 / 渐近 / negligible」那套包装（有余力可以加，但**不许为它改主定理**）

---

## 4. 汇报格式

1. 行数 + commit hash
2. 主定理名 + 行号 + 完整 statement（贴这几行就行）
3. `#print axioms` 全量
4. 若 `PPoly` 签名和卡里假设不一致，写清楚你怎么对齐的（**不许偷偷改陈述**）
5. token 粗估
