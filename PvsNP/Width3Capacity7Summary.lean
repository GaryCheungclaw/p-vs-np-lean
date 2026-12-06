/-
  PvsNP/Width3Capacity7Summary.lean — 6-cube 25 点的单点入口定理

  把散在 `Width3Capacity7Exact` / `Width3Capacity7Cor158` 里的结论收成**一条**
  带名字的定理，供论文/工件单点引用：

    `width3_25_exact`：
      * 任 `T ⊆ {0..63}`、`#T = 25` ⇒ 距离 1/2 的**有序**点数 ≤ **306**；
      * 存在这样的 `T` 使有序点数**恰为 306**（可达，最大值即 306）；
      * 任 `T` ⇒ **无序**点数 ≤ **153**；
      * 任 `T` ⇒ 无序点数 < **158**（153 与 158 差 5）。

  全部是装配，不重证数学：上界 = `Width3Capacity7Exact.exact_max_306`，
  无序口径 = `Width3Capacity7Cor158.unordered_le_153` / `lt_158`。
  计数函数直接用 `Width3Capacity7Cor158.pairSet` / `unordSet`，未另立定义。

  ## 信任基（不要写成「无公理」）

  这条定理不是无公理证明。上游 `Width3Capacity7Exact` 的组装用了
  `native_decide` 生成的私有公理（形如 `_native.native_decide.ax_*`），
  本文件只是把它们组装到一条合取式上，故 `#print axioms` 会显示
  上游那批 `ax_*` 加 Lean 内核的 `propext / Classical.choice / Quot.sound`。
  实测（`#print axioms`）：私有 `ax_*` 共 **21** 条——
  `Width3Capacity7Asm` 8 条、`Width3Capacity7Exact` 9 条、
  `Width3Capacity7Tab` 3 条、`Width3Capacity7Witness310` 1 条；
  另有内核 `propext / Classical.choice / Quot.sound` 3 条。
  本文件自身零 `sorry`、零自声明 `axiom`。
-/
import PvsNP.Width3Capacity7Cor158

open Finset

namespace PvsNP.Width3Capacity7Summary

open PvsNP.Width3Capacity7Cor158 (pairSet unordSet)

/-- **6-cube、宽 3、容量 7 的 25 点精确结论**（单点入口）。

  `T ⊆ {0..63}`、`#T = 25` 时，Hamming 距离 1 或 2 的点对：
  有序计数 ≤ 306 且可达 306；无序计数 ≤ 153 且 < 158。 -/
theorem width3_25_exact :
    (∀ T ⊆ Finset.range 64, T.card = 25 → (pairSet T).card ≤ 306)
  ∧ (∃ T ⊆ Finset.range 64, T.card = 25 ∧ (pairSet T).card = 306)
  ∧ (∀ T ⊆ Finset.range 64, T.card = 25 → (unordSet T).card ≤ 153)
  ∧ (∀ T ⊆ Finset.range 64, T.card = 25 → (unordSet T).card < 158) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun T hT hc => PvsNP.Width3Capacity7Exact.exact_max_306.1 T hT hc
  · exact PvsNP.Width3Capacity7Exact.exact_max_306.2
  · exact fun T hT hc => PvsNP.Width3Capacity7Cor158.unordered_le_153 T hT hc
  · exact fun T hT hc => PvsNP.Width3Capacity7Cor158.lt_158 T hT hc

end PvsNP.Width3Capacity7Summary
