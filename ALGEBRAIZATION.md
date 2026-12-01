# 代数化（Algebrization）形式化：模块现状

> 更新：2026-12-01 14:00 ｜ 全部 `lake env lean` 零 error、零 `sorry`、零新公理
> 公理只用 `propext` / `Classical.choice` / `Quot.sound`（166 条定理全表见 `HEADLINES.md`）

## 一句话

把 Aaronson–Wigderson 代数化屏障所需的**地基模型**在 Lean 4 里搭起来了：
布尔函数 → 低次扩展 → 位编码代数 oracle → 代数化世界里的 `P`/`NP` → 代数化谓词。
**屏障本身没有证**（也不打算假装证了）。

## 已机检的定理（按依赖顺序）

| 文件 | 行 | 关键定理 | 说的是什么 |
|---|---|---|---|
| `AlgModel.lean` | 352 | `multilinear_unique` / `multilinear_exists` / `mulExt_eval` / `mulExt_unique` | 任意交换环上，立方体上的值有**唯一**多线性扩展 |
| `AlgModel.lean` | — | `uniqueness_fails_without_multilinear` | `ZMod 3` 上 `X` vs `X²`：去掉多线性就不唯一 |
| `AlgDegree.lean` | 136 | `totalDegree_mulExt_le` / `mulExt_coeff_int` | 总次数 ≤ 变量数；系数全是整数（无分母 ⇒ `ZMod p` 能算）|
| `AlgDegree.lean` | — | `not_unique_degree_two` | 放宽到「每变量 ≤ 2 次」，唯一性就没了 —— AW 必须用多线性的机器可检验理由 |
| `AlgExtFormula.lean` | 92 | `extPoly_eval_sum` / `sum_terms_count` | 插值公式本体：`∑_{y∈{0,1}^m} f(y)·∏(y_i?x_i:1−x_i)`，共 `2^m` 项 |
| `AlgOracleBit.lean` | 255 | `algOracleBit` / `decQuery_encQuery` / `algOracleBit_cube` | 位编码代数 oracle（一次问一位），因为 `OTM` 的回答硬绑 `Bool`（`.wr` 出现 777 处）|
| `AlgOracleBit.lean` | — | `encQuery_bit_cost` | 一次域元素查询 = `m·nbits + nbits` 次位查询，代价不能忽略 |
| `AlgOracleCompute.lean` | 89 | `cubeSum_eq_eval` / `algOracleBit_eq_cubeSum` | oracle 回答的那一位 = 枚举 `2^m` 个点加出来的数 |
| `AlgClasses.lean` | 149 | `AlgP` / `AlgNP` / `algOracle_congruent` | 两个扩展在「会问到的点」上一致 ⇒ 机器行为**逐字相同** |
| `AlgContainsP.lean` | 140 | `orun_irrelevant_of_no_ask` / `P_subset_AlgP` | 不问 oracle 的机器换什么 oracle 都一样 ⇒ `P ⊆ AlgP`（完整版）|
| `AlgStatement.lean` | 103 | `Relativizing` / `Algebrizing` / `relativizing_implies_algebrizing` | 代数化谓词（带 oracle 参数）；相对化 ⇒ 代数化 |
| `AlgQueryBound.lean` | 133 | `askCount_unfold_le` / `distinct_queries_le` | 整树 ask 节点 ≤ `2^t−1`；**单条路径不同查询串 ≤ t** |
| `OracleMono.lean` | 143 | `otm_congruent` | oracle 在会问的串上一致 ⇒ 整台机器配置逐字相等 |
| `AlgSharp.lean` | 178 | `ExtendsOnCube` / `AlgebrizingSharp` / `HasExtensionWitness` / `machineStatement_stable` | 锋利版代数化（要求 `A` 确是 `f` 的扩展）；机器命题天然满足「只看会问到的点」 |
| `AlgSharpCounter.lean` | 117 | `sharp_not_imply_weak` | **锋利版严格弱于软版**（反例 `botStatement`）|
| `AlgClean.lean` | 99 | `algOracle_congruent_clean` | 去掉审计判定为装饰的 `hm` / `hnb` |
| `AlgAW.lean` | 245 | `AlgebrizingOnAlgAsked` / `machineStatement_algebrizingOnAlgAsked` | 只在**两份代数 oracle 之间**搬运（AW 口径）；弱版被证是恒真式，故必须机器相对 |
| `AlgAskedVsSoft.lean` | 86 | `asked_strictly_weaker_than_algebrizing` | **强版严格弱于软版**（反例 `topEqStatement`），且 `Asked` 与 `Sharp` 互不蕴含 |

合计 **≈ 1,900 行**（含 12-01 当天的 9 个新文件）。

## 明确的缺口（不许在对外材料里含糊）

1. **`Algebrizing`（软版）不是 AW 的完整定义** —— 这条已经查清并部分修补，现在有四层：

   | 谓词 | 量化范围 | 反例证明它不蕴含别的？ |
   |---|---|---|
   | `Algebrizing`（软版） | 任意 `A` | —（最强）|
   | `AlgebrizingOnAlgAsked` | 只在两份代数 oracle 之间，且只在会问到的点上要求一致 | ✅ `topEqStatement` × 软版 |
   | `AlgebrizingSharp` | `A` 必须真是 `f` 的扩展 | ✅ `botStatement` × 软版 |

   已证：软版 ⇒ Sharp、软版 ⇒ Asked、Asked ⊬ 软版、Sharp ⊬ 软版、**Asked 与 Sharp 互不蕴含**。
   剩下没做到的：AW 原文里「搬运的对象是判定算法/证明技术」那层语义，没法直接用谓词表达。
2. **屏障本身没证**。要证需要两件今天没有的东西：
   ① 一台「代数 oracle 求值落在 PSPACE」的机器 —— 设计卡实测：**2,600–3,800 行**，
      按本仓库实测算 **≈ 2,000 万 token、3–4 天**，且拿不到新东西（`2^m` 仍指数）；
   ② 代数查询复杂度的下界 —— 全球无 Lean 版，估 5k–15k 行。
3. **`mulExt` 系数的一般情形**（`f : cube → R` 非 0/1 值）需要 Möbius 反演，未做；
   现在只交「0/1 值 + 经 ℤ 因子化」这一档（实际用途正好在这一档）。
4. **`P^A ⊆ NP^A` 是定义级平凡**（`OracleNP = OracleP ∪ …`），不是结构定理。

## 对外口径（铁律）

只能说：**「用 Lean 4 形式化验证了代数化屏障所需的地基模型（低次扩展、位编码 oracle、代数化谓词）」**。

不能说：证明了 P ≠ NP、证明了代数化屏障、证明了 AW 定理。

## 下一步的三条路（等 Gary 拍板）

1. **收口**：把这块写成可读的技术报告/预印本章节（零风险，1–2 小时）
2. **求和机**：2,000 万 token、3–4 天，换一台「`2^m` 项枚举」的机器，但复杂度叙事没进展
3. **换方向**：回到步骤三（屏障之外找缝）或别的项目
