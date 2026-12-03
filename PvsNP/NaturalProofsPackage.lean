/-
  PvsNP/NaturalProofsPackage.lean

  **A34 · 第二道屏障（自然证明）收口包**
  只新建，不改任何已有文件；零 `sorry` / `admit` / 新 `axiom`。

  口径（逐字对外，不许扩写）：
  * 本文件**没有**证明「自然证明方法不可能」，也**没有**证明 `P ≠ NP`；
  * 本文件只说明：**我们这个属性** `Fast`（类型位场塞得进 324 比特）满足
    constructive、满足 useful，但在每个规模 `n ≥ 163` 上**不 large**；
  * 这不是关于「所有自然证明」的定理，只管我们这一条属性实例。

  三字段来源（一条都不重证）：
  * `constructive` ← `PvsNP.NaturalProofsA29.our_constructive`（清单 = 单条比较 `2n ≤ 324`）
  * `useful`       ← `PvsNP.NaturalProofsA29.our_useful`（阈值 `s = 325 = 324 + 1`）
  * `not_large`    ← `PvsNP.NaturalDensityA31.not_large_all`（任意 `n ≥ 163`）

  ⚠️ `Useful` 的阈值 `s` 是显式参数，卡面的 `Useful Fast` 在这里落成
  `Useful Fast 325`——直接引 `our_useful` 给的正是这个 `s`，不是弱化。
-/

import PvsNP.NaturalDensityA31

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.NaturalProofsPackage

open PvsNP
open PvsNP.NaturalProofsA29

/-! ## §1 收口包：三条件打成一个 record -/

/-- **自然证明屏障收口包（针对属性 `Fast`）**。三字段各指向一条已机检定理：

    1. `constructive`：存在与描述无关的判定清单，长 ≤ `1·(n+1)`；
    2. `useful`      ：规模 `≥ 325` 的所有描述都不满足；
    3. `not_large`   ：每个规模 `n ≥ 163` 上满足数占比都不到一半。

    ⚠️ 字段 3 说的是「**我们这个 `Fast`** 不够 large」，
    不是「不存在任何自然证明」——本包不涉及别的属性实例。 -/
structure NaturalProofsBarrier where
  /-- constructive：A29 的单条比较清单（`c = 1`）。 -/
  constructive : Constructive Fast
  /-- useful：A29 的阈值 `325`（`2·325 ≥ 650 > 324`）。 -/
  useful : Useful Fast 325
  /-- not large：A31 的任意规模版本，`n ≥ 163` 上满足数为 `0`。 -/
  not_large : ∀ n, 163 ≤ n → ¬ LargeAt Fast n

-- 结构体所有字段都是 Prop，整个 record 落在 Prop 里；保留 `def` 形状（卡里口径），仅关掉 defProp 提示。
set_option linter.defProp false in
/-- 收口包实例：三字段直接引用已有定理，不重证、不弱化。 -/
def naturalProofsBarrier : NaturalProofsBarrier where
  constructive := NaturalProofsA29.our_constructive
  useful := NaturalProofsA29.our_useful
  not_large := NaturalDensityA31.not_large_all

/-! ## §2 结论句 -/

/-- **结论句**：`Fast` 不可能同时 constructive + useful + large。

    这说的是「**我们的属性**不够 large」（由 `not_large` 在 `n = 163` 处直取），
    **不是**「不存在任何自然证明」——本库没有、也不声称有这样的定理。 -/
theorem no_natural_proof_for_Fast :
    ¬ (Constructive Fast ∧ Useful Fast 325 ∧ Large Fast) := by
  rintro ⟨_, _, hLarge⟩
  exact naturalProofsBarrier.not_large 163 le_rfl (hLarge 163)

/-! ## §3 与主口径的关系：两条满足、一条不满足 -/

/-- **屏障形状**：constructive 与 useful 都成立，large 不成立，一句写完。 -/
theorem barrier_shape :
    (Constructive Fast ∧ Useful Fast 325) ∧ ¬ Large Fast :=
  ⟨⟨naturalProofsBarrier.constructive, naturalProofsBarrier.useful⟩,
   NaturalDensityA31.not_large_general⟩

/-- 与 `no_natural_proof_for_Fast` 同义（把 `¬ Large` 换成 `Large → False` 的形状，方便引用）。 -/
theorem barrier_shape' : (Constructive Fast ∧ Useful Fast 325) ∧ Large Fast → False :=
  fun h => barrier_shape.2 h.2

/-! ## §4 数字 -/

-- 阈值 162、两倍 324；163 的两倍 326（越界一格）
#eval ((162 : ℕ), 324, 326)

/-- `162 ≠ 163`：用满预算的规模与首个越界规模不是同一个数。 -/
theorem t162_ne_t163 : (162 : ℕ) ≠ 163 := by decide

/-- `324 ≠ 326`：预算数不是 `163` 门的两倍。 -/
theorem t324_ne_t326 : (324 : ℕ) ≠ 326 := by decide

/-- `2·162 = 324` 刚好用满，`2·163 = 326` 已经超一格。 -/
theorem boundary_pair : 2 * 162 = 324 ∧ 2 * 163 = 326 := ⟨by decide, by decide⟩

/-! ## §5 公理自检（全部 ⊆ {propext, Classical.choice, Quot.sound}） -/

#print axioms naturalProofsBarrier
#print axioms no_natural_proof_for_Fast
#print axioms barrier_shape
#print axioms barrier_shape'
#print axioms t162_ne_t163
#print axioms boundary_pair

end PvsNP.NaturalProofsPackage
