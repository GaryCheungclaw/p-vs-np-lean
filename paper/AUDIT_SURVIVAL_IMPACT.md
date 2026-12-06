# 审计：假接口 `HakenSurvivalEstimate` 的下游影响（2026-12-06）

**三行结论**：空真定理 **0 条**（该接口从未进入任何定理语句）；修正版可替代 **1 类**
（按精确宽度 `w = clauseWidth c` 实例化的全部消费点）；接不上的是 `HakenMeasure` 的
`hB`（事件不同，机检 19 > 18），缺的是二项尾计数，不是这条接口。

机检文件：`PvsNP/HakenSurvivalImpact.lean`（260 行，单文件 gate 3.5 s，零 sorry、
零新增公理）。本报告所有「机检」字样都对应其中的定理名或 `#eval` 读数。

---

## 0. 事实基线

- 旧接口（`ResolutionWidth.lean:311`）：
  `∀ v w c, w ≤ v → (∀ l∈c, l.1<v) → clauseWidth c ≤ w → survCount v c ≤ 2^w·3^(v-w)`。
- 它是**假命题**：`v=3, w=2, c=[(0,true)]`（宽 1）时 `survCount = 18 > 12`。
  姊妹文件 `HakenSurvivalProof.lean` 已证伪；本文件用内核 `decide` 重证
  （`old_estimate_false_restated`），不继承其 `native_decide` 公理。
- 修正版（`HakenSurvivalProof.lean:283`，已无条件证明）：把假设方向翻成
  `w ≤ clauseWidth c`，结论不变。

## 1. 逐文件逐定理：用法与空真判定

| 定理 / 定义 | 文件:行 | 用法 | 是否空真 | 修正版能否替代 |
|---|---|---|---|---|
| `HakenSurvivalEstimate`（def） | `ResolutionWidth.lean:311` | 接口定义（Prop） | **本身假**（非空真：它没有假设者） | 整体由修正版取代，但仅 `w = cw` 实例 |
| `haken_survival_arithmetic` | `ResolutionWidth.lean:289` | 已证结论（算术骨架 `2^w3^(v−w) ≤ 3^v`） | 否 | 不需要（与修正版互补，后者用其单调性） |
| `haken_bad_event_bound` | `HakenMeasure.lean:292` | **假设** `hB : ∀ c∈clausesOf π, |wideSet W ρ c| ≤ B` | 否（`hB` 可满足；只是不由本接口提供） | **不能**（事件不同，§4） |
| `haken_bad_event_bound_three` | `HakenMeasure.lean:313` | 假设 `hB`，结论 `≤ noDrop + 3|π|B` | 否 | **不能** |
| `haken_good_restriction` | `HakenMeasure.lean:321` | 假设 `hB` + `hsmall` | 否（两者在该族上可满足） | **不能** |
| `HakenMain`（def） | `HakenMeasure.lean:371` | 目标（未证） | 不适用 | 不适用 |
| `narrow_distinct_steps_le` | `ResolutionSizeWidth.lean:217` | 已证结论（窄证明步数上界） | 否 | 不适用（不消费本接口） |
| `card_litclauses_le` | `ResolutionSizeWidth.lean:154` | 已证结论（带极性子句计数） | 否 | 不适用 |
| `BWSizeWidthTradeoff`（def） | `ResolutionSizeWidth.lean:246` | 目标（未证，明言「不当定理用」） | 不适用 | **不能**（缺的是「小证明 ⇒ 窄」，反方向） |
| `RestrictionLemma`（def） | `ResolutionWidth.lean:297` | 目标，已证伪（`not_RestrictionLemma`，`ResolutionRestrictionLemma.lean:257`） | 不适用 | 不适用（另案：W 口径版可用） |
| `RestrictionPreservesUnsat` | `ResolutionWidth.lean:301` | 已证（加强为可满足性等价） | 否 | 不适用 |
| `HakenLowerBound`（def） | `PHP.lean:430` | 目标（未证） | 不适用 | 不适用 |

判定方法：`grep -rn HakenSurvivalEstimate --include=*.lean .` 全库只命中 5 个文件，
除 `ResolutionWidth.lean:311` 的定义与 `HakenSurvivalProof.lean` 的证伪/修正外，
其余 6 处（`HakenMeasure:362`、`ResolutionSizeWidth:36,43,239`、
`ResolutionRestrictionLemma:5,372`）**全是注释**。没有任何定理语句含它。

## 2. 空真：0 条，附机检哨兵

- 机制机检：`anything_of_old_estimate (h : HakenSurvivalEstimate) (P : Prop) : P`
  —— 假设它即爆炸，任何这样的定理都会自动成立。仓库里没有定理走到这一步。
- 反例数字机检：`old_bound_fails_at_small_w : ¬ (survCount 3 [(0,true)] ≤ 2^2·3^1)`
  （即 `¬ 18 ≤ 12`）。
- **公理卫生**：`#print axioms hakenSurvivalEstimate_false` 显示它依赖
  `cex_count._native.native_decide.ax_1_1`（`native_decide` 编译器公理）。本文件
  重证后只剩 `propext / Classical.choice / Quot.sound` 三条标准公理。
- 旁注：`paper/HAKEN_STATUS_1206.md:58` 的「引用警告（HakenMeasure / ResolutionSizeWidth
  把它当假设的地方需重审空真）」可以结案——那两处是注释，不是假设。

## 3. 修正版能替代的：1 类（精确宽度实例化）

| 替代内容 | 机检名 | 说明 |
|---|---|---|
| 旧接口在 `w = clauseWidth c` 上的结论 | `corrected_at_exact_width` | 无条件成立，不再带假设 |
| 「旧假设 ⇒ 该实例」 | `old_imp_exact_width` | 证明旧接口的**合法片段**恰是修正版覆盖的片段 |
| 生存事件并集界 | `surv_union_bound` | 每条子句宽 ≥ W 时，`|⋃ survSet| ≤ 子句数 × 2^W·3^(v−W)`，附 `example` 接线 |

**不可替代**：`w < clauseWidth c` 的实例。`example : ¬ (2 ≤ clauseWidth [(0,true)])`
机检「修正版在 w=2 上对该句不可用」，而旧接口在该处恰要求 `18 ≤ 12`——命题本身假，
任何修正都救不了，只能丢弃该实例。

## 4. 接不上的：`HakenMeasure.wideSet`（事件错配，非证明缺失）

`wideSurvivesB W ρ c` 数的是「`restrictClause` 后仍剩 ≥ W 个变元」，`survCount` 数的
是「c 里没有任何文字被满足」。两者互不包含，均有 `decide` 反例：

- `wide_not_imp_surv`：一条文字被**满足**、另两条留空 ⇒ 宽、但不存活；
- `surv_not_imp_wide`：一条文字被**证伪** ⇒ 存活、但宽从 2 掉到 1；
- `two_restrictClause_differ`：同一个 ρ，`ResolutionWidth.restrictClause` 给 `none`，
  `ResolutionRestriction.restrictClause` 给 `[(1,true),(2,true)]`——引用时必须点名口径。

**决定性数值**（`wide_exceeds_corrected_bound`，内核 `decide`）：v=3、宽 3 全正子句、W=1 时
`|wideSet| = 19`，而修正版在 `w=1` 的上界只到 `2^1·3^2 = 18`（`survCount = 8`）。
`19 > 18` ⇒ 修正版**原理上不能**给 `hB` 提供上界。正确工具是按「被赋值变元数 j」分层
的二项尾：`|wideSet| = Σ_{j=0}^{cw−W} C(cw,j)·2^j·3^(v−cw)`（读数：W=1 → 1+6+12=19，
W=2 → 1+6=7，与 `#eval` 一致）。仓库里 `BinomialTail.sum_weight_resid_wide` 是加权版，
无权三值版尚未写成引理——这才是 `hB` 的缺口。

## 5. 复现

```
lake build PvsNP.HakenSurvivalProof        # 依赖（3.1 s）
lake env lean PvsNP/HakenSurvivalImpact.lean   # 单文件 gate（3.5 s，0 error）
#eval 读数：(18,12) / (8,8) / (19,7,8)
#print axioms old_estimate_false_restated      # 仅 propext/Classical.choice/Quot.sound
```

## 6. 对论文的处置建议

1. `HakenSurvivalEstimate` 只能作为「已证伪的接口」引用，不能当计数工具。
2. `HakenMeasure` §6 G1 的注释路线「用 `HakenSurvivalEstimate` 得 `(2/3)^W`」**两处错**：
   方向（`w ≤ cw` 而非 `≤ w`）与事件（存活 ≠ 仍宽）。改写为二项尾陈述。
3. 修正版可放心用于「宽子句存活率」类论证；本报告的 `surv_union_bound` 就是它的
   可用接口形态。
