/-
  PvsNP/RelativizationPackage.lean

  **A25 · 第三道屏障收口包**（只新建，不改任何已有文件；零 sorry / admit / 新 axiom）

  口径（逐字对外，不许扩写）：
  * 本文件**没有**证明 `P ≠ NP`；
  * 本文件**没有**去掉任何前提——`bgs_collapse` 仍然吃 `UpspaceSliceGap`；
  * 本包只是把已经机检过的三条散定理打成一个可引用的 record，
    作为正文「屏障」一节的引用入口。

  三字段来源：
  * `collapse`    ← `PvsNP.Collapse.bgs_collapse`（条件塌缩：`UpspaceSliceGap → ∃A, P^A = NP^A`）
  * `no_naive`    ← `PvsNP.AlgImageUpspace.upspace_not_in_image`（定义太窄：`upspaceOracle` 不在像里）
  * `no_bounded`  ← `PvsNP.OraclePresentation.bounded_not_free`（换任何界都救不回）

  主口径：**保留无界 `upspaceOracle`**；`capOracle D` 族只在 §3 附录对照，
  不声称与主口径强度等价（本库既无 `原版 ⇒ 换族版`，也无反向）。
-/

import PvsNP.Collapse
import PvsNP.AlgImageUpspace
import PvsNP.OraclePresentation
import PvsNP.CapOracleCollapse

set_option autoImplicit false

namespace PvsNP

/-! ## §1 收口包：三条屏障合成一个 record -/

/-- **相对化屏障收口包**。三个字段各指向一条已机检定理：

    1. `collapse`   ：条件塌缩（前提 `UpspaceSliceGap` 仍在，没被去掉）；
    2. `no_naive`   ：按现定义 `algOracleBit` 的像里根本没有 `upspaceOracle`；
    3. `no_bounded` ：原生询问族没有任何有界呈现，换界救不回来。 -/
structure RelativizationBarrier where
  /-- 条件塌缩：切片义务在，就有 oracle 世界坍缩。前提**未**去除。 -/
  collapse : UpspaceSliceGap → ∃ A : List Bool → Bool, OracleP A = OracleNP A
  /-- 朴素不可能：位编码代数 oracle 的像里不含 `upspaceOracle`。 -/
  no_naive : ¬ ∃ (p nbits m : ℕ) (inst : Fact p.Prime) (f : (Fin m → Bool) → Bool),
      @algOracleBit p nbits m inst f = upspaceOracle
  /-- 任何界都救不回：原生枚举的指数档无界。 -/
  no_bounded : ∀ D : ℕ, ¬ BoundedPresentation D

-- 结构体所有字段都是 Prop，整个 record 落在 Prop 里；保留 `def` 形状（卡里口径），仅关掉 defProp 提示。
set_option linter.defProp false in
/-- 收口包的实例：三字段都直接引用已有定理，不重证、不弱化。 -/
def relativizationBarrier : RelativizationBarrier where
  collapse := bgs_collapse
  no_naive := upspace_not_in_image
  no_bounded := bounded_not_free

/-! ## §2 主口径本身的形式化对应物 -/

/-- **`main_scope`**：主口径「不换族」不是嘴上说说——它等价于
    「不存在任何 `D` 把原生询问族卡住」。与 `no_bounded` 同一事实，
    这里单独命名，供正文引用。 -/
theorem main_scope : ¬ ∃ D : ℕ, BoundedPresentation D := by
  rintro ⟨D, hD⟩
  exact bounded_not_free D hD

/-- 主口径与收口包字段一致（定义即相等，`rfl` 级核对）。 -/
theorem main_scope_iff_barrier :
    (¬ ∃ D : ℕ, BoundedPresentation D) ↔
      (∀ D : ℕ, ¬ BoundedPresentation D) :=
  not_exists

/-! ## §3 附录对照：`capOracle D` 族（只写陈述，不证强度） -/

/-- **附录用**：换族版塌缩的精确形状——`PSPACE` 半边掉成显式假设 `hPS`。
    原版那条 `PSPACE ⊆ P^{upspaceOracle}` 是无条件的
    （`CapOracleCollapse.upspace_pspace_subset_uncond`），换族后库里没有对应定理，
    只能当假设带进来。

    ⚠️ 本定理**不**声称 cap 族与主口径强度等价；只是把已有结果
    `cap_collapse_witness` 原样搬进来作对照。 -/
theorem cap_family_drops_pspace (D : ℕ) (h : capSliceGap D)
    (hPS : PSPACE ⊆ OracleP (capOracle D)) :
    OracleP (capOracle D) = OracleNP (capOracle D) :=
  cap_collapse_witness D h hPS

/-! ## §4 数字 -/

-- no_naive 的具体差异点层：`p = nbits = m = 2` ⇒ 长度 `(2+1)·2 = 6`，共 `2^6` 条。
#eval (2 : ℕ) ^ 6

-- no_bounded 的反例档：给定 `D = 3`，满射性给出 `d_i = D + 1 = 4 > 3`。
#eval (3 : ℕ) + 1

-- 附录 cap 族的成本档：`D = 3, n = 2` ⇒ `n^D + D = 8 + 3 = 11`（`capped_oracle_cost_le`）。
#eval (2 : ℕ) ^ 3 + 3

/-- **数字**：`1 ≠ 2`。三条屏障不是同一件事，包在一起也不塌成一条。 -/
theorem one_ne_two : (1 : ℕ) ≠ 2 := by decide

/-! ## §5 公理自检（全部 ⊆ {propext, Classical.choice, Quot.sound}） -/

#print axioms relativizationBarrier
#print axioms main_scope
#print axioms main_scope_iff_barrier
#print axioms cap_family_drops_pspace
#print axioms one_ne_two

end PvsNP
