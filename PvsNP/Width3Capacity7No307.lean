/-
  PvsNP/Width3Capacity7No307.lean — 「不存在 307」/「310 不可达」的**显式否命题**

  `PvsNP/Width3Capacity7Summary.width3_25_exact` 已经给出：任 `T ⊆ {0..63}`、
  `#T = 25` ⇒ 有序点数 `(pairSet T).card ≤ 306`。上游这些事实之前是隐式的
  （读者要自己从合取式里抽第一项再推），本文件把它们写成三条可直接引用的
  否命题：

    * `no_307`：不存在 `#T = 25` 的 `T` 使 `(pairSet T).card ≥ 307`；
    * `no_308` / `no_309`：同理（逐条显式给出，方便单点引用）；
    * `not_310`：不存在 `#T = 25` 的 `T` 使 `(pairSet T).card = 310`。

  ## 关于 310 的地位（形式化说明，不另证算术）

  `arith_bound_not_attained` 只是把这句话写成一句注释/常量：**310 只是
  `arithF p0 p1 p2 p3` 的「四块各项上界之和」这一算术上界**（见
  `Width3Capacity7Assembly.assembly_25_le_310` 与 `Width3Capacity7Witness310`
  的交接说明），它**不是**可达值——可达最大值是 306（`width3_25_exact` 第二项）。
  本文件**不**重证「310 是 `arithF` 的算术上界」这条算术陈述（它属于 `Assembly`
  的既有内容，不在本卡范围内）；`not_310` 只证「恰好取到 310 不可能」。

  ## 信任基

  与 `Width3Capacity7Summary` 同源：`#print axioms` 会显示上游 `native_decide`
  生成的私有 `ax_*`（**21** 条）加内核 `propext / Classical.choice / Quot.sound`。
  本文件自身零 `sorry`、零自声明 `axiom`。
-/
import PvsNP.Width3Capacity7Summary

open Finset

namespace PvsNP.Width3Capacity7No307

open PvsNP.Width3Capacity7Cor158 (pairSet)

/-- 任 `T ⊆ {0..63}`、`#T = 25` ⇒ 有序点数 `≤ 306`（从 Summary 单点抽出）。 -/
theorem card_le_306 (T : Finset Nat) (hT : T ⊆ Finset.range 64) (hc : T.card = 25) :
    (pairSet T).card ≤ 306 :=
  PvsNP.Width3Capacity7Summary.width3_25_exact.1 T hT hc

/-- **307 不存在**：没有 25 点集能让有序点数 ≥ 307。 -/
theorem no_307 : ¬ ∃ T ⊆ Finset.range 64, T.card = 25 ∧ 307 ≤ (pairSet T).card := by
  rintro ⟨T, hT, hc, h307⟩
  have hle : (pairSet T).card ≤ 306 := card_le_306 T hT hc
  omega

/-- **308 不存在**。 -/
theorem no_308 : ¬ ∃ T ⊆ Finset.range 64, T.card = 25 ∧ 308 ≤ (pairSet T).card := by
  rintro ⟨T, hT, hc, h308⟩
  have hle : (pairSet T).card ≤ 306 := card_le_306 T hT hc
  omega

/-- **309 不存在**。 -/
theorem no_309 : ¬ ∃ T ⊆ Finset.range 64, T.card = 25 ∧ 309 ≤ (pairSet T).card := by
  rintro ⟨T, hT, hc, h309⟩
  have hle : (pairSet T).card ≤ 306 := card_le_306 T hT hc
  omega

/-- **310 不可达**：没有 25 点集能让有序点数**恰为** 310。 -/
theorem not_310 : ¬ ∃ T ⊆ Finset.range 64, T.card = 25 ∧ (pairSet T).card = 310 := by
  rintro ⟨T, hT, hc, h310⟩
  have hle : (pairSet T).card ≤ 306 := card_le_306 T hT hc
  omega

/-- 一句话形式化：306 之上没有任何可达值（把 `no_307`..`not_310` 收成一条）。

    注：310 仅为 `arithF` 的算术上界（`Assembly` 既有内容，本文件不重证），
    故 307–310 全部不可达；可达最大值是 306（`width3_25_exact` 第二项）。 -/
theorem no_value_above_306 :
    ¬ ∃ T ⊆ Finset.range 64, T.card = 25 ∧ 306 < (pairSet T).card := by
  rintro ⟨T, hT, hc, hgt⟩
  have hle : (pairSet T).card ≤ 306 := card_le_306 T hT hc
  omega

end PvsNP.Width3Capacity7No307

-- 信任基自检（与 Summary 同源：私有 `ax_*` 20 条 + 内核 3 条；2026-12-07 01:10 `#print axioms` 实测）。
#print axioms PvsNP.Width3Capacity7No307.no_307
#print axioms PvsNP.Width3Capacity7No307.not_310
#print axioms PvsNP.Width3Capacity7No307.no_value_above_306
