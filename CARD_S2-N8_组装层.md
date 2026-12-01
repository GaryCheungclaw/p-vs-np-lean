# CARD_S2-N8 —— 组装层：单 seed 生成器 + 混合论证 ⇒ 自然证明屏障的心脏

日期：2026-12-01
主导：一号机（不写 Lean，只验收）
基线 commit：`cd72390`（N7 收口）

---

## 0. 硬规则（先读，违反即拒收）

1. **只新建一个文件**：`PvsNP/NaturalHeart.lean`。**绝不修改**任何已存在的 `.lean`。
2. 零 `sorry` / `admit` / `axiom` 新增。公理只许 `propext` / `Classical.choice` / `Quot.sound`。
3. gate 只跑单文件：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/NaturalHeart.lean`
   **禁止 `lake build`、禁止 `tools/gate.sh`、禁止跑全库**。
4. 看到 `materializing new dependency` / `fetching revision` / `checkout` 之类 → **立刻停手回报**，不许继续。
   **任何情况下不许对 `.lake/packages/` 做任何 git 操作。**
5. `git add` 只加 `PvsNP/NaturalHeart.lean` 一个文件，**绝不 `git add -A`**。每 3 到 4 条引理 commit 一次。
6. 不许写假定理、不许放宽陈述凑绿。做不动就写「未完成说明」并**明确说明卡在哪**，比留 sorry 好一百倍。
7. 汇报不贴大段代码，只给：定理名、行号、`#print axioms` 结果、障碍。

---

## 1. 这次要做什么（一句话）

把已有的六块地基拼成 RR 1997 的真正心脏：**large + useful 的性质 C，配合一个「单 seed 生成整串块」的生成器，必然被某个单块测试抓到优势**。这样才有资格叫自然证明屏障的组合心脏。

**为什么必须是「单 seed」（重点，别改）**：

`NaturalHybrid.PrGen` / `PrGenB` 用的是 `Fin (2^k) → Fin (2^t)` 的**独立 seed 元组**，每块一个 seed。这个版本无法用 usefulness：usefulness 给的门槛 `N(s)` 依赖 seed，种子有 `2^{kt}` 个，`sup_s N(s)` 会远超 `n`，`PrGen = 0` 是假命题（`NOTES_S2_NATURAL_SPEC.md` §2 已把这个坑机检记录过）。**禁止用 PrGenB 组装。**

正确的对象是：**一个函数 `F` 决定整串块**，于是 usefulness 只给**一个**门槛 `N(F)`。这正是 RR 里 `F(x, i) := G(x)_i` 的形状。

---

## 2. 已有资产（别重做，直接 import 用）

| 名称 | 位置 | 用途 |
|---|---|---|
| `BoolFn` / `Circuit` / `HasCircuitOfSize` / `PPoly` / `Property` | `NaturalProofs.lean` | 基础定义 |
| `Large C` | `NaturalProofs.lean:126` | `2^(2^n) ≤ card(C n) * 2^(c*n)` 最终成立 |
| `UsefulAgainstPPoly C` | `NaturalProofs.lean:129` | 逐 BoolSeq 最终不在 C |
| `PrU C n` | `NaturalDensity.lean` | `card(C n) / 2^(2^n)` |
| `prU_lower_of_large` | `NaturalDensity.lean` | `Large ⇒ 1/2^(c*n) ≤ PrU` |
| `blocksOf` / `concatFnSplit_blocksOf` / `blocksOf_concatFnSplit` | `NaturalBridge.lean` | 真值表 ↔ 块族 |
| `PrUnif_eq_PrU` | `NaturalBridge.lean:217` | `PrUnif T = PrU (unifLift T) (k+n)` |
| `unifLift` | `NaturalBridge.lean:207` | 把块集抬成 Property（只有 `k+n` 层非空） |
| `Blocks` / `PrUnif` / `PrUnifBlk` | `NaturalHybrid.lean` | 块族与单块测度 |
| `exists_abs_ge_abs_avg` / `card_filter_eq_sum` / `sum_div_rat` | `NaturalHybrid.lean` | 平均⇒存在、计数⇒求和 |
| `splitFin` / `sum_indep_first` / `splitFin_symm_*` | `NaturalHybridGeneral.lean` | Fin 拆分与“某坐标无关”求和 |
| `hybrid_exists_general_blocks` | `NaturalHybridGeneral.lean:533` | 独立 seed 版的混合（**只作参照，不作组装**） |

---

## 3. 交付清单（三段，按顺序做；每段可独立 gate）

### Stage 1：单 seed 生成器与它的混合论证（必做）

```lean
/-- 单 seed 生成整串块：一个 seed 决定 `2^k` 个块。这就是 `F` 的真值表。 -/
abbrev SingleGen (k t n : ℕ) := Fin (2 ^ t) → Blocks k n

/-- 整串全由单 seed 生成时 `T` 的比例（分母 `2^t`）。 -/
noncomputable def PrGenS {k t n : ℕ} (G : SingleGen k t n) (T : Set (Blocks k n)) : ℚ

/-- 前缀混合：坐标 `< j` 用 `(G x) i`，其余用均匀 `g i`；对 `(x, g)` 取比例。 -/
noncomputable def HybS {k t n : ℕ} (G : SingleGen k t n) (j : ℕ) (T : Set (Blocks k n)) : ℚ

theorem HybS_zero  : HybS G 0 T = PrUnif T
theorem HybS_last  : HybS G (2 ^ k) T = PrGenS G T

/-- 单步：差值 = 在 seed 与其余块上取平均的「第 j 块测试」差。 -/
theorem HybS_step (jc : Fin (2 ^ k)) :
  HybS G (jc.val + 1) T - HybS G jc.val T
  = (∑ p : Fin (2 ^ t) × Blocks k n, (…单块测试差…)) / (2 ^ t * Fintype.card (Blocks k n))

/-- 主结论：整串优势 δ ⇒ 存在一个**固定的**单块集合 S 与一个 seed 侧测度，优势 ≥ δ / 2^k。 -/
theorem hybrid_single_exists {k t n : ℕ} (hk : 0 < 2 ^ k)
    (G : SingleGen k t n) (T : Set (Blocks k n)) (δ : ℚ)
    (hδ : δ ≤ |PrUnif T - PrGenS G T|) :
    ∃ j : Fin (2 ^ k), ∃ S : Set (BoolFn n),
      δ / 2 ^ k ≤ |PrUnifBlk S - PrGenBlkS G j S|
```

其中 `PrGenBlkS G j S := #{x : Fin (2^t) | (G x) j ∈ S} / 2^t`（单块、seed 侧，自己定义）。

提示（不强制）：`sum_indep_first` 已经在「某坐标不影响求和」上做过一次，单 seed 版只是多一个 `x` 坐标；
先证「`x` 固定时第 j 块以外的坐标不影响，故可对 `Blocks` 求和拆开」这一步，主式就出来了。

### Stage 2：把 C 接进来，拿到非零优势（必做）

```lean
/-- `C` 在 `k+n` 层的块化版本。 -/
noncomputable def blockSet (C : Property) (k n : ℕ) : Set (Blocks k n) :=
  {g | blocksOf (k := k) (n := n) (concatFn g) ∈ C (k + n)}

theorem PrUnif_blockSet (C : Property) (k n : ℕ) :
    PrUnif (blockSet C k n) = PrU C (k + n)      -- 由 PrUnif_eq_PrU 直接得

/-- 生成器避开 C：每个 seed 拼出来的整串都不在 C 里。 -/
def AvoidsProperty (C : Property) (k n : ℕ) (G : SingleGen k t n) : Prop :=
  ∀ x, blocksOf (k := k) (n := n) (concatFn (G x)) ∉ C (k + n)

theorem PrGenS_zero_of_avoids (h : AvoidsProperty C k n G) : PrGenS G (blockSet C k n) = 0

/-- largeness + avoids ⇒ 优势下界。 -/
theorem heart_advantage (C : Property) (hc : Large C) ... (hAvoid : AvoidsProperty C k n G)
    (hm : k + n large enough) :
    (2 : ℚ) ^ (-(c * (k + n))) ≤ |PrUnif (blockSet C k n) - PrGenS G (blockSet C k n)|
```

（`2^(-(c*m))` 用 `1 / 2^(c*m)` 写；`prU_lower_of_large` 直接给。）

### Stage 3：usefulness ⇒ Avoids（有余力再做，卡住就写说明）

把一个「对每个 `n` 给一个 `G`」的族打包成**一个** `BoolSeq`：

```lean
/-- 由单 seed 生成器族造出的那一个函数族：在第 `k+n` 层取 `concatFn (G_n x)`。 -/
noncomputable def genFamily (x : …) (G : ∀ n, SingleGen k t n) : BoolSeq

theorem genFamily_mem_PPoly (hG : 每个 seed 的电路都够小) : genFamily … x ∈ PPoly

theorem avoids_of_useful (hU : UsefulAgainstPPoly C) (hG : …) :
    ∀ᶠ n, AvoidsProperty C k n (G n)
```

结论（Stage 3 的最终形状，能成就成，不能成就停在上面）：

```lean
theorem natural_heart (C : Property) (hc : Large C) (hU : UsefulAgainstPPoly C)
    (hG : …电路规模约束…) :
    ∃ k t n₀, ∀ n ≥ n₀, ∃ j S, (1 / 2 ^ (c * (k + n) + k)) ≤ |PrUnifBlk S - PrGenBlkS (G n) j S|
```

---

## 4. 明确不做

1. 不定义 PRG / OWF / negligible / 安全参数。**本文件里不许出现 PRG 这个词的定义**。
2. 不碰 `Constructive`（真值表长度 `2^m` 的判定器要多一层编码桥，属于下一站）。
3. 不用 `PrGen` / `PrGenB`（独立 seed 版），原因见 §1。
4. 不改 `NaturalProofs.lean`，不动 `RazborovRudichStatement`。
5. 不做「电路规模 ≥ 某界」的下界陈述，本卡只到「存在优势 ≥ 2^{-O(n)} 的单块测试」。

---

## 5. 验收与汇报格式

汇报必须逐条给：

1. 文件行数、commit hash（一行一个）
2. 每条交付定理名 + 行号
3. `#print axioms` 全量输出（应当只有三种）
4. Stage 3 若未完成：**具体卡在哪个引理、缺什么**（一句话，不要长篇）
5. token 消耗粗估

预算：文件 ≤ 900 行，token 目标 1.5M 以内。超了先停手回报，不要自己加码。
