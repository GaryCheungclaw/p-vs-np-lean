# IMPACT_badbound.md — 把「好限制」从 μ 严格降 改成 μ 恰降 1 的影响清单

_2026-12-06，主线第 1 步（subagent `BadBound-Redef`）。_

## 0. 结论（一句话）

**本次不就地重定义，而是旁置新接口**（`PvsNP/HakenBadBoundCore.lean`：`GoodB2`/`IsBadB2`/
`isBadB2`/`badSet2`/`BadBound2`），因此**现在全库零变红**。下面列的是「假如把
`HakenMeasure.isBadB`/`badSet`/`noDropB` 就地替换成新口径，哪些引理会红、为什么」。

实测基线：`lake build PvsNP.HakenBadBoundCore` 通过（≈54 s，单文件 gate < 90 s）；
`grep '^\s*(sorry|admit)\b'` 为空（header 里的「零 sorry」字样在反引号内，不触发 gate 正则）。

## 1. 影响清单（A 类：证明必然断裂）

| # | 文件 | 行 | 引理/位置 | 变红原因（换定义后） |
|---|------|----|-----------|----------------------|
| 1 | HakenMeasure.lean | 233 | `noDropB` 定义 | 定义本体：`!(decide (mu ρi < mu ρ₀))` → 要改成 `!(decide (mu ρi + 1 = mu ρ₀))` |
| 2 | HakenMeasure.lean | 239–240 | `isBadB := noDropB ‖ any wideSurvivesB` | 新坏还要包含 `¬noDoubleTrue`、`¬PhpEmbeds`，**不再是 `‖` 的二元析取**；所有 `Bool.or_eq_false_iff` 拆解失效 |
| 3 | HakenMeasure.lean | 295–312 | `haken_bad_event_bound` | 核心断裂：证明 `badSet ⊆ noDropSet ∪ wideUnion`。新坏集含「μ 降了 ≥2」的限制，它**既不在** `noDropSet`（μ 确实降了）**也不在**任何 `wideSet` ⇒ 子集关系为假，union bound 本身不成立 |
| 4 | HakenMeasure.lean | 316–320 | `haken_bad_event_bound_three` | 依赖 #3 |
| 5 | HakenMeasure.lean | 321–348 | `haken_good_restriction` | `unfold isBadB` + `Bool.or_eq_false_iff.mp` 拆 `noDropB ‖ any`；新 `isBadB2` 是 `decide (¬GoodB2)`，无析取可拆 |
| 6 | HakenIterate.lean | 169–170 | `BadBound` | 定义本体引用 `badSet`（若 `badSet` 变义则陈述漂移；若改名为 `badSet2` 则未定义） |
| 7 | HakenIterate.lean | 174–203 | `good_of_badBound` | 同 #5：`unfold isBadB`、`Bool.or_eq_false_iff`、`List.any_eq_false` 三处 |
| 8 | HakenIterate.lean | 205–211 | `stepExists_of_badBound` | 依赖 #7 |
| 9 | HakenIterate.lean | 214–228 | `not_badBound_of_widthLowerBound` | 依赖 #7 |
| 10 | HakenIterate.lean | 231–275 | `size_lower_of_iteration` | 245–253 行用「全族 μ 降 ⇒ `noDropSet` 为空」；新坏事件的「没恰降 1」含降 ≥2 者 ⇒ `noDropSet` 恒等式不再给出坏集上界 |
| 11 | HakenConditionalSize.lean | 122–147 | `isBadB_fullIdx` | `unfold isBadB`/`noDropB`，并用「μ=0」推 `noDropB=false`；新口径下 μ=0 是**坏**（0+1≠n+1），结论翻转 |
| 12 | HakenConditionalSize.lean | 149–153 | `fullIdx_not_mem_badSet` | 依赖 #11；新口径下 `fullIdx` **在**坏集里 |
| 13 | HakenConditionalSize.lean | 155–171 | `badBound_of_hvars` | 用 #11/#12 证 `BadBound`；新口径下该命题为假（全赋值即反例） |
| 14 | HakenConditionalSize.lean | 173–190 | `conditional_hypotheses_inconsistent` | **按其设计失效**：旧前提 `¬BadBound` 的空真证明在新口径下不可证——这正是本步要修的东西；但它作为已机检定理会红 |
| 15 | HakenConditionalSize.lean | 192–219 | `no_nonvacuous_witness` / `conditional_proof_is_vacuous` | 依赖 #14 |
| 16 | HakenNoDropCount.lean | 134–160 | `noDropB_toPartial_iff` | 计数化等式「μ 没降 ⇔ 没有坐标取 `some true`」；新口径是「取 `true` 的坐标数 ≠ 1」，与子类型 `≃` 的整条链塌 |
| 17 | HakenSpaceV3.lean | 156–163 | `{i // noDropB … = true} ≃ …` | 依赖 #16 |
| 18 | HakenSpaceV3.lean | 175–184 | `Nat.card {i // noDropB … = true}` | 依赖 #16 |
| 19 | HakenSpaceV4.lean | 128–140 | `noDropB_toPartialV_iff` | 同 #16（窗口版） |
| 20 | HakenSpaceV4.lean | 187–218 | `h1 : noDropB … ↔ …` | 依赖 #19；`Finset.filter` 计数集重写失效 |
| 21 | HakenWidthWFix.lean | 150–153 | `total_badSet_empty`（`by decide`） | **可计算性断裂**：新 `isBadB2` 含 `noDoubleTrue`/`PhpEmbeds` 两个命题条件，用经典可判定性包 `Bool` ⇒ `noncomputable`，`decide`/`#eval` 不再可用 |
| 22 | HakenWidthWFix.lean | 156–159 | `total_BadBound` | 依赖 #21 + `unfold BadBound` |
| 23 | HakenWidthWFix.lean | 208–219 | `noDropSet_card_zero_of_drop` | `simp [noDropB, hlt]` 直接展开旧定义 |
| 24 | HakenWidthWFix.lean | 238–256 | 主定理的 noDrop 变体 | 同 #10 的 union bound 断裂 |
| 25 | HakenWidthWFix.lean | 323 | `#eval badSet.card` | 同 #21 的可计算性 |

## 2. B 类：不会变红，但语义漂移（必须人工确认）

这些位置只把 `¬ BadBound` 当**假设名**用，就地换定义不会报错，但定理内容悄悄改变：

- HakenConditionalSize.lean:71（`php_resolution_size_lower_conditional` 的 `hnotbad`）
- HakenSpaceV3.lean:269、283；HakenSpaceV4.lean:496；HakenSpaceFix.lean:170、184；
  HakenStandardize.lean:389；HakenWideSetCount.lean:319–321；HakenNoDropCount.lean:239；
  HakenWidthWFix.lean:300–302
- HakenGoodRestrict.lean:7（仅注释提到 `noDropB`）

关键事实（已在本步新文件里机检，`not_badBound2_of_not_badBound`）：
**`¬BadBound` ⇒ `¬BadBound2`**。即旧的「坏集满员」假设在新口径下反而**蕴含**新坏集也满员，
所以旧主定理即便换名也仍是空真——主线第 2 步必须把**计数**改成「恰降 1」，不能只换谓词。

## 3. C 类：同名不同物（零影响）

- `HakenStructCount.badSet n k c W : Finset (Finset ℕ × Finset ℕ)`（109–218）——结构族计数，另一个概念
- `ACC0Algebraize.lean` 606–645 的 `ApproximatingPoly.badSet : Finset (Fin n → F)`
- `ACC0ModExact.lean:453`、`ACC0SATAlgebra.lean:178–196` 的 `A.badSet`

## 4. 全赋值判定（旧 vs 新）

| 判定 | 旧口径 | 新口径 |
|---|---|---|
| `isBadB … fullAssign`（n≥2） | **false**（μ 从 n+1 一次到 0，算「降了」） | — |
| `isBadB2 … fullAssign`（n≥2） | — | **true**（0+1 ≠ n+1，不满足「恰降 1」） |

机检位置：`HakenBadBoundCore.old_not_bad_fullAssign`（旧 false）与
`HakenBadBoundCore.isBadB2_fullAssign`（新 true，经 `¬GoodStep` 一致性）。
另有严格包含见证 `badSet_ssubset_witness`：`μ` 一次降 2 的限制在旧坏集外、在新坏集内。

## 5. 本步交付的接口（`PvsNP/HakenBadBoundCore.lean`，319 行）

- `GoodB2 n ρ₀ W π ρi`：`mu ρi + 1 = mu ρ₀ ∧ noDoubleTrue ρi ∧ PhpEmbeds ρi ∧ 全子句窄于 W`
- `IsBadB2` / `isBadB2 : … → Bool` / `badSet2` / `BadBound2`
- `isBadB2_eq_true_iff`、`isBadB2_true_iff_not_good`、`isBadB2_eq_false_of_goodB2`
- `badSet_subset_badSet2`（旧坏 ⊆ 新坏）、`badBound_of_badBound2`（新界 ⇒ 旧界）、
  `not_badBound2_of_not_badBound`（旧假设蕴含新假设失效）
- `exists_goodB2_of_badBound2` / `exists_exact_good_of_badBound2`（μ 恰降 1 + 结构四件套）/
  `exists_weak_good_of_badBound2`
- `goodB2_imp_goodStep`、`isBadB2_of_not_goodStep`、`isBadB2_fullAssign`、`old_not_bad_fullAssign`
- 非空真：`goodB2_goodRho`（一般形态）、`goodB2_witness`（`n=2, π=phpOneProof, W=3`，
  `#eval` 读数：μ 3→2、`widthsLtB 3 = true`）
