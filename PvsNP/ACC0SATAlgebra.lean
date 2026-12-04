/-
  PvsNP/ACC0SATAlgebra.lean  —  E16
  Williams 路线：把 E15 的代数化接到 ACC⁰ SAT 算法接口上（**条件式**，缺口全部显式）

  ## 本文件在链条上的位置

      E8  ACC0Syntax          ：门/电路的具体语法
      E15 ACC0Algebraize      ：polyOfGate / polyEval、degree_le_of_depth、
                                acc0_restriction_bound、ApproximatingPoly、
                                approximation_self_corrects
      E7  RouteWilliams3      ：ACCSATAlgorithm（sizeLimit / time / saving / correct）
      E12 ACC0Nondegenerate   ：Nondegenerate（门槛 1 ≤ · ≤ 2^n + 单调）
      E16 本文件              ：随机线 + 自校正的**零点判定器**；它的
                                *时间预算* 与 *小失败概率* 是真推出来的，
                                到 SAT 的那一步是**条件式**，而且条件
                                `hSat` 被机器检验的反例否定 —— 见 §7。

  ## 结论先说（不美化）

  **真推出来的**
  * `badDirections` 的比例界 `≤ 2^depth / |F|`（组合 `acc0_restriction_bound`）；
  * 自校正版失败概率 `≤ (2^depth+1)/|F| + (2^depth+1)·ε`
    （组合 `approximation_self_corrects`；`2^depth` 是真代进去的）；
  * 好硬币存在性（`err < 1` ⇒ 坏集不是全集），纯基数论证；
  * `PolyDecider` 的 `time_spec` 与 `Nondegenerate` 三字段（对具体实例逐条证明）；
  * `lineZeroTestDecider` 在 `F = ZMod 65537, D = 8` 上**存在**（可居住性，非退化切片）。

  **条件式的**
  * `PolyDecider ⇒ ACCSATAlgorithm` 需要 `hSat`：
    「多项式非零 ⇔ 电路可满足」。`hSat` 在本模型下是**假的**：
      - `x ∧ ¬x`：`X(1-X) ≠ 0` 但电路不可满足（§7.1）；
      - `MOD_2` 空参数门：占位多项式是 `0`，门求值是 `true`（§7.4）；
      - 因此 `hSat` 对具体实例 `F = ZMod 65537, D = 8` 也是假的。

  **没做的**
  * 插值过程没构造（只证了「任何次数 ≤ d 的插值多项式都对」，与 E15 §8 一致）；
  * 没有成本模型：`time` 是声明的上界，`run` 与 `time` 之间没有执行语义；
  * `2^depth` 没有折进 `poly(n)` 的账本（`depth` 是常数的前提没形式化）。

  ## 纪律
  只 import `PvsNP.ACC0Algebraize` / `PvsNP.ACC0Nondegenerate`；
  零 `sorry` / `admit` / 新增 `axiom`。单文件编译：
  `lake env lean PvsNP/ACC0SATAlgebra.lean`。
-/

import PvsNP.ACC0Algebraize
import PvsNP.ACC0Nondegenerate

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP
namespace ACC0SATAlgebra

open PvsNP.ACC0Syntax
open PvsNP.ACC0Algebraize
open PvsNP.SelfCorrection
open PvsNP.RouteWilliams3
open PvsNP.ACC0Nondegenerate

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-! ## §1 随机线零点判定器（具体定义，不是接口假设）

  目标问题：给定电路 `C`（`n` 个输入），判定它的输出多项式 `polyEval C`
  是否**恒等于零多项式**。

  算法（Williams 的第一步，最朴素形态）：
  * 取直线 `t ↦ 0 + t·z`（起点固定为原点，方向 `z` 均匀随机）；
  * 计算一元限制 `linePoly (polyEval C) 0 z`；
  * 限制 `≠ 0` ⇒ 输出「非零」；限制 `= 0` ⇒ 输出「可能是零」。

  这是**单边错误**：说「非零」永远正确；说「零」可能错，
  错的比例由 Schwartz–Zippel（E15 的 `acc0_restriction_bound`）控制。 -/

/-- 坏方向集：整条直线限制恒为零的 `z`。 -/
noncomputable def badDirections (n : Nat) (C : Circuit) : Finset (Fin n → F) :=
  Finset.univ.filter (fun z => linePoly (polyEval F n C) (0 : Fin n → F) z = 0)

/-- 判定器的一步：`true` = 「多项式非零」。 -/
noncomputable def lineZeroTest (n : Nat) (C : Circuit) (z : Fin n → F) : Bool :=
  decide (linePoly (polyEval F n C) (0 : Fin n → F) z ≠ 0)

/-- 零多项式的直线限制恒为零。 -/
theorem linePoly_zero {n : Nat} (y z : Fin n → F) :
    linePoly (0 : MvPolynomial (Fin n) F) y z = 0 := by
  simp [linePoly]

/-- **可靠性（单边）**：输出「非零」⇒ 多项式真的非零。 -/
theorem lineZeroTest_sound {n : Nat} {C : Circuit} {z : Fin n → F}
    (h : lineZeroTest F n C z = true) : polyEval F n C ≠ 0 := by
  intro hP
  have hz : linePoly (polyEval F n C) (0 : Fin n → F) z ≠ 0 := of_decide_eq_true h
  exact hz (by rw [hP]; exact linePoly_zero (F := F) 0 z)

/-- **坏方向的基数界**：`#bad ≤ 2^depth · |F|^(n-1)`。

直接由 E15 的 `restriction_generic_card` 得到（`totalDegree ≤ 2^depth`）。 -/
theorem badDirections_card_le (n : Nat) (C : Circuit)
    (hWF : C.WellFormed) (hmod : C.ModTrivial) (hne : polyEval F n C ≠ 0) :
    (badDirections F n C).card ≤ 2 ^ C.depth * (Fintype.card F) ^ (n - 1) := by
  have h := RestrictionGeneric.restriction_generic_card (F := F) (n := n)
    (polyEval F n C) hne (0 : Fin n → F)
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (degree_le_of_depth F n C hWF hmod))

/-- **坏方向的概率界（第一个主交付）**：`Pr_z[限制恒为零] ≤ 2^depth / |F|`。 -/
theorem badDirections_ratio_le (n : Nat) (C : Circuit)
    (hWF : C.WellFormed) (hmod : C.ModTrivial) (hne : polyEval F n C ≠ 0) :
    ((badDirections F n C).card : ℚ≥0) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0)
      ≤ ((2 ^ C.depth : ℕ) : ℚ≥0) / (Fintype.card F : ℚ≥0) :=
  acc0_restriction_bound (F := F) n C hWF hmod hne (0 : Fin n → F)

/-- 深度上界 `C.depth ≤ D` 把 `2^depth` 换成统一的 `2^D`
    （接口只需要一个与电路无关的误差参数）。 -/
theorem badDirections_ratio_le_of_depth (n : Nat) (C : Circuit)
    (hWF : C.WellFormed) (hmod : C.ModTrivial) (hne : polyEval F n C ≠ 0)
    (D : Nat) (hdepth : C.depth ≤ D) :
    ((badDirections F n C).card : ℚ≥0) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0)
      ≤ ((2 ^ D : ℕ) : ℚ≥0) / (Fintype.card F : ℚ≥0) := by
  refine le_trans (badDirections_ratio_le F n C hWF hmod hne) ?_
  exact div_le_div_right_nn (by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hdepth)

/-- 概率版的等价形式：`#bad / |F|^n < 1` 当 `2^depth < |F|`。
    这条是 §4「好硬币存在」在具体实例上的入口。 -/
theorem badDirections_ratio_lt_one (n : Nat) (C : Circuit)
    (hWF : C.WellFormed) (hmod : C.ModTrivial) (hne : polyEval F n C ≠ 0)
    (D : Nat) (hdepth : C.depth ≤ D) (hD : (2 : ℕ) ^ D < Fintype.card F) :
    ((badDirections F n C).card : ℚ≥0) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0) < 1 := by
  refine lt_of_le_of_lt (badDirections_ratio_le_of_depth F n C hWF hmod hne D hdepth) ?_
  have hq : (0 : ℚ≥0) < (Fintype.card F : ℚ≥0) := by exact_mod_cast Fintype.card_pos
  rw [div_lt_one hq]
  exact_mod_cast hD

/-! ## §2 好硬币存在性（把随机算法确定性化的唯一非平凡步骤）

  若坏集的比例 `≤ err < 1`，则坏集不是全集，于是存在一个好方向。
  这是纯基数论证，也是 `PolyDecider → ACCSATAlgorithm` 里
  唯一需要「概率 < 1」的地方。 -/

/-- 比例 `< 1` ⇒ 坏集不是全集 ⇒ 存在好元素。 -/
theorem exists_not_mem_of_ratio_lt_one {α : Type*} [Fintype α] [Nonempty α]
    (bad : Finset α) (err : ℚ≥0)
    (hratio : (bad.card : ℚ≥0) / (Fintype.card α : ℚ≥0) ≤ err) (herr : err < 1) :
    ∃ a : α, a ∉ bad := by
  by_contra h
  push_neg at h
  have hbad : bad = Finset.univ := Finset.eq_univ_of_forall h
  have hq : (0 : ℚ≥0) < (Fintype.card α : ℚ≥0) := by
    exact_mod_cast Fintype.card_pos
  have hone : (bad.card : ℚ≥0) / (Fintype.card α : ℚ≥0) = 1 := by
    rw [hbad]
    simp only [Finset.card_univ]
    exact div_self (ne_of_gt hq)
  rw [hone] at hratio
  exact absurd hratio (not_le.mpr herr)

/-! ## §3 自校正版的失败概率（`+ε` 项，来自 E15 的近似接口）

  `restriction_generic` 的版本只处理**精确**多项式（`ModTrivial` 电路）。
  真实的 Williams 路线必须处理 `MOD_m`：那里没有低次精确多项式，
  只有低次**近似**多项式（坏集 `B`，密度 `ε = #B/|F|^n`）。
  E15 的 `approximation_self_corrects` 给出

      `Pr[错] ≤ (deg+1)/|F| + (deg+1)·ε`。

  本节把 `deg` 换成深度界 `2^D`（`deg ≤ 2^D` 时右边只会变大）。 -/

/-- **自校正失败概率（深度版）**：若近似多项式次数 `≤ 2^D`，则

      `#badTuples / (#bigTs · |F|^n) ≤ (2^D+1)/|F| + (2^D+1)·ε`.

  这是 `approximation_self_corrects` 的直接消费者；`2^D` 是真代进去的
  （右边对 `deg` 单调）。 -/
theorem selfCorrection_error_le_two_pow (n : Nat) {target : (Fin n → F) → F}
    (A : ApproximatingPoly n F target) (y : Fin n → F) (D : Nat)
    (hdeg : A.deg ≤ 2 ^ D) (hcard : 2 ^ D + 1 ≤ Fintype.card F)
    (hε : (0 : ℚ≥0) ≤ (A.badSet.card : ℚ≥0) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0)) :
    ((RestrictionGeneric.badTuples A.badSet y A.deg).card : ℚ≥0)
        / (((RestrictionGeneric.bigTs (F := F) A.deg).card : ℚ≥0)
            * (((Fintype.card F) ^ n : ℕ) : ℚ≥0))
      ≤ ((2 ^ D + 1 : ℕ) : ℚ≥0) / (Fintype.card F : ℚ≥0)
          + ((2 ^ D + 1 : ℕ) : ℚ≥0)
            * ((A.badSet.card : ℚ≥0) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0)) := by
  have hd : A.deg + 1 ≤ 2 ^ D + 1 := Nat.succ_le_succ hdeg
  have hmain := approximation_self_corrects (F := F) n A y (Nat.le_trans hd hcard)
  refine le_trans hmain ?_
  have hle : ((A.deg + 1 : ℕ) : ℚ≥0) ≤ ((2 ^ D + 1 : ℕ) : ℚ≥0) := by
    exact_mod_cast hd
  have h1 : ((A.deg + 1 : ℕ) : ℚ≥0) / (Fintype.card F : ℚ≥0)
      ≤ ((2 ^ D + 1 : ℕ) : ℚ≥0) / (Fintype.card F : ℚ≥0) :=
    div_le_div_right_nn hle
  have h2 : ((A.deg + 1 : ℕ) : ℚ≥0)
        * ((A.badSet.card : ℚ≥0) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0))
      ≤ ((2 ^ D + 1 : ℕ) : ℚ≥0)
        * ((A.badSet.card : ℚ≥0) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0)) := by
    gcongr
  exact add_le_add h1 h2

/-- 精确情形（坏集为空）的推论：`ε = 0`，失败概率只剩 `(2^D+1)/|F|`。

    注意 `+1`：§1 给的是 `2^depth/|F|`，这里给 `(2^D+1)/|F|`。
    这是「精确 restriction」与「近似自校正」两条接口之间**真实存在的常数差**，
    不是笔误。 -/
theorem selfCorrection_error_le_two_pow_exact (n : Nat)
    (P : MvPolynomial (Fin n) F) (D : Nat) (hdeg : P.totalDegree ≤ 2 ^ D)
    (hcard : 2 ^ D + 1 ≤ Fintype.card F) (y : Fin n → F) :
    ((RestrictionGeneric.badTuples (∅ : Finset (Fin n → F)) y (2 ^ D)).card : ℚ≥0)
        / (((RestrictionGeneric.bigTs (F := F) (2 ^ D)).card : ℚ≥0)
            * (((Fintype.card F) ^ n : ℕ) : ℚ≥0))
      ≤ ((2 ^ D + 1 : ℕ) : ℚ≥0) / (Fintype.card F : ℚ≥0) := by
  have h := selfCorrection_error_le_two_pow (F := F) n
    (ApproximatingPoly.ofExact (F := F) (n := n) P (2 ^ D) hdeg) y D
    (le_refl _) hcard (by simp)
  simpa [ApproximatingPoly.ofExact] using h

/-! ## §4 `PolyDecider`：随机线判定器的接口

  设计原则（这也是「哪些字段是假设」的答案）：

  * `run` / `accept` / `bad` / `sound` / `complete_off_bad` 是**算法内容**；
  * `bad_ratio` 是**误差界**——对本文件的具体实例由 §1 证出；
  * `err_lt_one` 是「非平凡性」——没有它就无法把随机算法变成确定算法；
  * `time` / `saving` / `time_spec` 是**声明的成本上界**（Lean 无成本模型，
    与 E7 的 `ACCSATAlgorithm.time_spec` 同构）；
  * `sizeLimit` 三字段是 E12 `Nondegenerate` 的三条，直接搬过来，
    这样 `Nondegenerate` 是**投影**而不是新假设。

  `accept` 是「答案 YES」的抽象谓词：
  * 零点判定器取 `accept = fun n C => polyEval F n C ≠ 0`；
  * 要接到 SAT 就取 `accept = Satisfiable`——但那需要 `hSat`（§7 反例否定）。 -/

structure PolyDecider (F : Type*) [Field F] [Fintype F] [DecidableEq F] where
  /-- 只对深度 ≤ 它的电路保证误差界。 -/
  depthBound : Nat
  /-- 声明的运行时间上界。 -/
  time : Nat → Nat
  /-- 多项式节省指数（`time ≤ 2^n/(n+2)^saving`）。 -/
  saving : Nat
  saving_pos : 1 ≤ saving
  time_spec : ∀ n : Nat, time n ≤ 2 ^ n / (n + 2) ^ saving
  /-- 一次运行：输入电路 + 随机方向（硬币）。 -/
  run : (n : Nat) → Circuit → (Fin n → F) → Bool
  /-- 「答案 YES」的语义谓词。 -/
  accept : (n : Nat) → Circuit → Prop
  /-- 单边可靠性：输出 YES ⇒ `accept` 真。 -/
  sound : ∀ (n : Nat) (C : Circuit) (z : Fin n → F), run n C z = true → accept n C
  /-- 坏硬币集。 -/
  bad : (n : Nat) → Circuit → Finset (Fin n → F)
  /-- 小失败概率参数。 -/
  err : Nat → ℚ≥0
  /-- 误差界（只在 `accept` 为真时需要；`accept` 假时算法恒输出 NO）。 -/
  bad_ratio : ∀ (n : Nat) (C : Circuit), C.WellFormed → C.ModTrivial →
    C.depth ≤ depthBound → accept n C →
    ((bad n C).card : ℚ≥0) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0) ≤ err n
  /-- 非平凡性：失败概率严格小于 1（否则好硬币可能不存在）。 -/
  err_lt_one : ∀ n : Nat, err n < 1
  /-- 好硬币上完全正确（两个方向）。 -/
  complete_off_bad : ∀ (n : Nat) (C : Circuit) (z : Fin n → F),
    z ∉ bad n C → (run n C z = true ↔ accept n C)
  /-- 规模门槛（E12 `Nondegenerate` 的三条）。 -/
  sizeLimit : Nat → Nat
  sizeLimit_lower : ∀ n : Nat, 1 ≤ sizeLimit n
  sizeLimit_mono : ∀ a b : Nat, a ≤ b → sizeLimit a ≤ sizeLimit b
  sizeLimit_upper : ∀ n : Nat, sizeLimit n ≤ 2 ^ n

namespace PolyDecider

variable {F}

/-- 好硬币：若存在好方向就取一个，否则取 `0`（此时 `accept` 必假，
    见 `goodCoin_spec`）。 -/
noncomputable def goodCoin (D : PolyDecider F) (n : Nat) (C : Circuit) : Fin n → F :=
  if h : ∃ z : Fin n → F, z ∉ D.bad n C then Classical.choose h else 0

/-- `accept` 为真时，`goodCoin` 确实落在坏集外。
    证明用 §2 的好硬币存在性：`bad_ratio` + `err_lt_one`。 -/
theorem goodCoin_spec (D : PolyDecider F) (n : Nat) (C : Circuit)
    (hWF : C.WellFormed) (hmod : C.ModTrivial) (hdepth : C.depth ≤ D.depthBound)
    (hacc : D.accept n C) : D.goodCoin n C ∉ D.bad n C := by
  classical
  have hcarduniv : Fintype.card (Fin n → F) = (Fintype.card F) ^ n := by simp
  have hratio : ((D.bad n C).card : ℚ≥0) / (((Fintype.card F) ^ n : ℕ) : ℚ≥0)
      ≤ D.err n := D.bad_ratio n C hWF hmod hdepth hacc
  have hratio' : ((D.bad n C).card : ℚ≥0) / (Fintype.card (Fin n → F) : ℚ≥0)
      ≤ D.err n := by rwa [hcarduniv]
  have hex : ∃ z : Fin n → F, z ∉ D.bad n C :=
    exists_not_mem_of_ratio_lt_one (D.bad n C) (D.err n) hratio' (D.err_lt_one n)
  rw [goodCoin, dif_pos hex]
  exact Classical.choose_spec hex

end PolyDecider

/-! ## §5 具体实例：`lineZeroTest` 构成的 `PolyDecider`

  `accept n C := polyEval F n C ≠ 0`，`err n := 2^D/|F|`，
  `sizeLimit n := 2^n`。

  唯一的外部条件是 `2^D < |F|`（否则误差界可能 ≥ 1，
  好硬币存在性就没了——这是实数条件，不是装饰）。 -/

/-- **`PolyDecider` 不是空接口**：`2^D < |F|` 时，随机线零点判定器
    满足全部字段，其中 `bad_ratio` 由 E15 的 `acc0_restriction_bound` 证出。 -/
noncomputable def lineZeroTestDecider (D : Nat) (hD : (2 : ℕ) ^ D < Fintype.card F) :
    PolyDecider F where
  depthBound := D
  time := fun n => 2 ^ n / (n + 2)
  saving := 1
  saving_pos := Nat.le_refl 1
  time_spec := fun n => by simp
  run := fun n C z => lineZeroTest F n C z
  accept := fun n C => polyEval F n C ≠ 0
  sound := fun n C z h => lineZeroTest_sound F h
  bad := fun n C => badDirections F n C
  err := fun _ => ((2 ^ D : ℕ) : ℚ≥0) / (Fintype.card F : ℚ≥0)
  bad_ratio := fun n C hWF hmod hdepth hacc =>
    badDirections_ratio_le_of_depth F n C hWF hmod hacc D hdepth
  err_lt_one := fun _ => by
    have hq : (0 : ℚ≥0) < (Fintype.card F : ℚ≥0) := by exact_mod_cast Fintype.card_pos
    rw [div_lt_one hq]
    exact_mod_cast hD
  complete_off_bad := fun n C z hz => by
    have hline : linePoly (polyEval F n C) (0 : Fin n → F) z ≠ 0 := by
      intro h0
      exact hz (by simp [badDirections, h0])
    constructor
    · intro h hP
      have h1 : linePoly (polyEval F n C) (0 : Fin n → F) z ≠ 0 := of_decide_eq_true h
      exact h1 (by rw [hP]; exact linePoly_zero (F := F) 0 z)
    · intro _
      simp [lineZeroTest, hline]
  sizeLimit := fun n => 2 ^ n
  sizeLimit_lower := fun n => Nat.one_le_two_pow
  sizeLimit_mono := fun a b h => Nat.pow_le_pow_right (by norm_num) h
  sizeLimit_upper := fun n => Nat.le_refl _

section ZModBig
local instance : Fact (Nat.Prime 65537) := ⟨by norm_num⟩

/-- **可居住性的具体见证**：`F = ZMod 65537, D = 8`（`2^8 = 256 < 65537`，误差 `256/65537 ≈ 0.0039`）。
    深度界 8 不是退化切片：类里包含深度 ≤ 8、规模 ≤ `2^n` 的 `ModTrivial` 电路。 -/
example : Nonempty (PolyDecider (ZMod 65537)) :=
  ⟨lineZeroTestDecider (ZMod 65537) 8 (by norm_num [ZMod.card])⟩

end ZModBig

/-! ## §6 时间账本：`2^D` 真的进了预算

  `lineZeroTestDecider` 声明的 `time` 就是 Williams 的预算 `2^n/(n+2)`，
  `time_spec` 因此是 `le_refl`。但「算法真的装得下」需要把
  **操作数**和预算比一次。本节给出显式的操作数公式与一条支配引理；
  数值实例在 §6 末尾（`n = 8, D = 0`）。 -/

/-- 一次随机线判定的**声明**操作数：读入 `n` 维点 + 逐单项式求值
    （次数 ≤ `2^D` 的多项式最多 `2^D+1` 个系数）+ 一次判零。 -/
def lineTestOps (n D : Nat) : Nat := (n + 1) * (2 ^ D + 1)

/-- **支配引理**：`ops · (n+2) ≤ 2^n` ⇒ `ops ≤ 2^n/(n+2)`。
    这把「操作数装进预算」化归成一条纯 `Nat` 不等式；
    后者对大 `n` 成立（见下面的数值例），但本文件**没有**证明它对所有 `n` 成立。 -/
theorem lineTestOps_le_budget (n D : Nat)
    (h : lineTestOps n D * (n + 2) ≤ 2 ^ n) :
    lineTestOps n D ≤ 2 ^ n / (n + 2) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  exact h

/-- 具体数值：`n = 8, D = 0` 时 `18 ≤ 25`，预算真的装得下。 -/
example : lineTestOps 8 0 ≤ 2 ^ 8 / (8 + 2) := by decide

/-! ## §7 接 ACCSATAlgorithm（条件式）与防退化

  §7.1 定义带门槛的 ACC⁰ 电路类（只含 `ModTrivial` 片段、规模 ≤ 门槛）；
  §7.2 `PolyDecider → ACCSATAlgorithm`，`correct` 依赖 `hSat`；
  §7.3 `Nondegenerate` 是投影（三字段直接来自 `PolyDecider`）；
  §7.4 `hSat` 是**假**的：两个机器检验的反例。 -/

/-- 带门槛的 ACC⁰ 电路类：只含语法合法、`ModTrivial`、深度 ≤ `D`、
    规模 ≤ `SL n` 的电路。`SL` 一般取 `fun n => 2^n`（`sizeLimit` 的上界）。 -/
def ACC0CircuitClass (D : Nat) (SL : Nat → Nat) : RouteWilliams3.CircuitClass where
  Circuit := fun n =>
    { C : Circuit // C.WellFormed ∧ C.ModTrivial ∧ C.depth ≤ D ∧ C.size ≤ SL n }
  size := fun _ C => C.val.size
  eval := fun _ C x => C.val.eval x
  truthTable := fun n C =>
    (List.finRange (2 ^ n)).map (fun i => C.val.eval (RouteWilliams3.bitsOfLen i n))
  truthTable_length := by
    intro n C
    simp

/-- **条件式主定理**：`PolyDecider` + `hSat` ⇒ `ACCSATAlgorithm`。

  * `time` / `saving` / `time_spec`：直接来自 `PolyDecider`（§4 字段）；
  * `sizeLimit`：来自 `PolyDecider`（§4 字段）；
  * `decide`：取 `goodCoin`（§2 保证存在）；
  * `correct`：**只用** `sound`、`complete_off_bad`、`goodCoin_spec` 和 `hSat`。

  `hSat` 不是技术性假设：§7.4 证明它在**任意域**上不成立；
  对具体实例 `F = ZMod 65537, D = 8` 有 `hSat_fails_zmod65537`。 -/
noncomputable def PolyDecider.toACCSAT (D : PolyDecider F)
    (hSat : ∀ (n : Nat) (C : Circuit), C.WellFormed → C.ModTrivial →
      C.depth ≤ D.depthBound →
      (D.accept n C ↔ ∃ x : List Bool, x.length = n ∧ C.eval x = true)) :
    RouteWilliams3.ACCSATAlgorithm (ACC0CircuitClass D.depthBound D.sizeLimit) where
  sizeLimit := D.sizeLimit
  time := D.time
  saving := D.saving
  saving_pos := D.saving_pos
  decide := fun n C => D.run n C.val (D.goodCoin n C.val)
  correct := by
    intro n C _
    have hWF : C.val.WellFormed := C.property.1
    have hmod : C.val.ModTrivial := C.property.2.1
    have hdepth : C.val.depth ≤ D.depthBound := C.property.2.2.1
    have hacciff := hSat n C.val hWF hmod hdepth
    change (D.run n C.val (D.goodCoin n C.val) = true ↔
      ∃ x : List Bool, x.length = n ∧ C.val.eval x = true)
    by_cases hacc : D.accept n C.val
    · have hgood : D.goodCoin n C.val ∉ D.bad n C.val :=
        D.goodCoin_spec n C.val hWF hmod hdepth hacc
      exact (D.complete_off_bad n C.val (D.goodCoin n C.val) hgood).trans hacciff
    · have hfalse : D.run n C.val (D.goodCoin n C.val) = false := by
        cases h : D.run n C.val (D.goodCoin n C.val) with
        | false => rfl
        | true => exact absurd (D.sound n C.val _ h) hacc
      rw [hfalse]
      constructor
      · intro h; exact absurd h (by simp)
      · intro hsat; exact absurd (hacciff.mpr hsat) hacc
  time_spec := D.time_spec

/-- **`Nondegenerate` 是投影**：三字段直接来自 `PolyDecider` 的 `sizeLimit` 三字段。
    对具体实例，这三条是对 `2^n` 逐条证明的（§5），不是新假设。 -/
theorem PolyDecider.nondegenerate_toACCSAT (D : PolyDecider F)
    (hSat : ∀ (n : Nat) (C : Circuit), C.WellFormed → C.ModTrivial →
      C.depth ≤ D.depthBound →
      (D.accept n C ↔ ∃ x : List Bool, x.length = n ∧ C.eval x = true)) :
    Nondegenerate (PolyDecider.toACCSAT F D hSat) where
  lower := D.sizeLimit_lower
  mono := D.sizeLimit_mono
  upper := D.sizeLimit_upper

/-- **接回 E7**：`PolyDecider` 产出的 `ACCSATAlgorithm` 直接填
    `williams_acc0` 的 `hAlg` 字段。这条定理的作用是**接口自检**：
    如果类型对不上，这里就编译不过。`hSat` 与 E7 的其余六条假设原样保留。 -/
theorem williams_acc0_of_polyDecider
    (D : PolyDecider F)
    (hSat : ∀ (n : Nat) (C : Circuit), C.WellFormed → C.ModTrivial →
      C.depth ≤ D.depthBound →
      (D.accept n C ↔ ∃ x : List Bool, x.length = n ∧ C.eval x = true))
    (NT : (Nat → Nat) → BinLang → Prop)
    (W : Nat → List Bool → List Bool → Prop)
    (c : Nat) (Sew Sr : Nat → Nat)
    (hW : RouteWilliams3.WitnessSystem NT W)
    (hEW : RouteWilliams3.EasyWitnessCircuits (ACC0CircuitClass D.depthBound D.sizeLimit)
      NT W (fun n => n ^ c) Sew)
    (hRed : RouteWilliams3.SuccinctRefutation (ACC0CircuitClass D.depthBound D.sizeLimit)
      W (fun n => n ^ c) Sew Sr)
    (hSize : ∀ n : Nat, Sr n ≤ D.sizeLimit (n ^ c))
    (hFits : ∀ n : Nat, n + Sew n ≤ D.time (n ^ c))
    (hGuess : RouteWilliams3.GuessAndSolve NT (ACC0CircuitClass D.depthBound D.sizeLimit)
      (fun n => n ^ c))
    (hNTmono : RouteWilliams3.NTMonotone NT)
    (hTier : RouteWilliams3.NEXPTierGap NT) :
    ¬ RouteWilliams3.NEXPSubsetC NT (ACC0CircuitClass D.depthBound D.sizeLimit) :=
  RouteWilliams3.williams_acc0 (ACC0CircuitClass D.depthBound D.sizeLimit) NT W c Sew Sr
    hW hEW hRed (PolyDecider.toACCSAT F D hSat) hSize hFits hGuess hNTmono hTier

/-- 桥的算术后果：门槛非零、且被 `2^n` 压住（可直接引用，不必展开结构）。 -/
theorem PolyDecider.sizeLimit_spec (D : PolyDecider F) :
    (∀ n : Nat, 1 ≤ D.sizeLimit n) ∧
    (∀ n : Nat, D.sizeLimit n ≤ 2 ^ n) ∧
    (∀ n : Nat, 0 < D.sizeLimit n) :=
  ⟨D.sizeLimit_lower, D.sizeLimit_upper,
    fun n => Nat.lt_of_lt_of_le (by decide : 0 < 1) (D.sizeLimit_lower n)⟩

/-! ### §7.4 防退化：`hSat` 是假的（两个机器检验的反例）

  `hSat` 声称「多项式非零 ⇔ 电路可满足」。两个方向都不成立。 -/

/-- `x₀ ∧ ¬x₀` 电路：3 个节点，深度 3。 -/
def andNotCircuit : Circuit where
  nodes := [⟨Gate.inp 0, 0⟩, ⟨Gate.not 0, 1⟩, ⟨Gate.and 0 1, 2⟩]
  fanin := 2
  depth := 3

theorem andNotCircuit_wf : andNotCircuit.WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    simp only [andNotCircuit, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> simp [Gate.arity, andNotCircuit]
  · intro n hn
    simp only [andNotCircuit, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> simp [andNotCircuit]
  · intro j n hj i hi
    have hjlt : j < 3 := by
      by_contra h
      have hle : 3 ≤ j := Nat.le_of_not_lt h
      have hnone : andNotCircuit.nodes[j]? = none := by
        rw [List.getElem?_eq_none]
        simpa [andNotCircuit] using hle
      rw [hnone] at hj
      simp at hj
    interval_cases j
    · simp only [andNotCircuit, List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      simp [Gate.refs] at hi
    · simp only [andNotCircuit, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hj
      subst hj
      simp only [Gate.refs, List.mem_singleton] at hi
      subst hi
      simp [andNotCircuit]
    · simp only [andNotCircuit, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hj
      subst hj
      simp only [Gate.refs, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hi
      rcases hi with rfl | rfl <;> simp [andNotCircuit]

theorem andNotCircuit_modTrivial : andNotCircuit.ModTrivial := by
  intro nd hnd
  simp only [andNotCircuit, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hnd
  rcases hnd with rfl | rfl | rfl <;> simp [Gate.ModTrivial]

/-- **`X(1-X) ≠ 0`（任意域、任意变量集）**：支持集论证。
    `X` 的支持是 `{single s 1}`，`X²` 的支持是 `{single s 2}`，两者不同，
    所以 `X - X² ≠ 0`。这条引理是反例 1 的核心：它**不依赖域的大小**
    （在 `ZMod 2` 上 `X(1-X)` 作为多项式同样非零，只是作为函数恒零）。 -/
theorem X_mul_one_sub_X_ne_zero {σ : Type*} [DecidableEq σ] {F : Type*} [Field F]
    (s : σ) :
    (MvPolynomial.X s * (1 - MvPolynomial.X s) : MvPolynomial σ F) ≠ 0 := by
  have hsupp1 : (MvPolynomial.X s : MvPolynomial σ F).support
      = {Finsupp.single s 1} := MvPolynomial.support_X
  have hsupp2 : ((MvPolynomial.X s : MvPolynomial σ F) ^ 2).support
      = {Finsupp.single s 2} := MvPolynomial.support_X_pow _ 2
  intro h
  have heq : (MvPolynomial.X s : MvPolynomial σ F) = MvPolynomial.X s ^ 2 := by
    have hz : (MvPolynomial.X s : MvPolynomial σ F) - MvPolynomial.X s ^ 2 = 0 := by
      rw [← h]; ring
    exact sub_eq_zero.mp hz
  have hsup := congrArg MvPolynomial.support heq
  rw [hsupp1, hsupp2] at hsup
  have hmem : (Finsupp.single s 1) ∈ ({Finsupp.single s 2} : Finset (σ →₀ ℕ)) := by
    rw [← hsup]; simp
  have heq12 : Finsupp.single s (1 : ℕ) = Finsupp.single s 2 := by
    simpa using hmem
  have h12 : (1 : ℕ) = 2 := by
    have h' : (Finsupp.single s (1 : ℕ) : σ →₀ ℕ) s
        = (Finsupp.single s 2 : σ →₀ ℕ) s := by rw [heq12]
    simpa using h'
  omega

/-- **反例 1（`accept → SAT` 方向失败，任意域）**：
    `x₀ ∧ ¬x₀` 的输出多项式 `X₀(1-X₀)` 非零，但电路不可满足。
    这条对**任意域**成立（包括 `ZMod 2`），所以不是「ℚ 太大」造成的假象。 -/
theorem andNot_poly_ne_zero {F : Type*} [Field F] :
    polyEval F 2 andNotCircuit ≠ 0 := by
  have hp : polyEval F 2 andNotCircuit
      = MvPolynomial.X (0 : Fin 2) * (1 - MvPolynomial.X (0 : Fin 2)) := by
    simp [polyEval, polyVals, polyStep, polyOfGate, andNotCircuit]
  rw [hp]
  exact X_mul_one_sub_X_ne_zero 0

theorem andNot_unsat :
    ¬ ∃ x : List Bool, x.length = 2 ∧ andNotCircuit.eval x = true := by
  rintro ⟨x, hx, h⟩
  simp [andNotCircuit, Circuit.eval, Circuit.vals, Circuit.step, Gate.eval] at h

/-- **反例 1 的汇合形态**：`hSat` 的第一个方向在任意域上被否定。 -/
theorem andNot_zeroTest_gap {F : Type*} [Field F] :
    ∃ C : Circuit, C.WellFormed ∧ C.ModTrivial ∧
      polyEval F 2 C ≠ 0 ∧ ¬ ∃ x : List Bool, x.length = 2 ∧ C.eval x = true :=
  ⟨andNotCircuit, andNotCircuit_wf, andNotCircuit_modTrivial,
    andNot_poly_ne_zero, andNot_unsat⟩

/-- `MOD_2` 空参数门：单个节点，深度 1，没有任何输入引用。 -/
def modTwoEmptyCircuit : Circuit where
  nodes := [⟨Gate.mod 2 [], 0⟩]
  fanin := 0
  depth := 1

theorem modTwoEmpty_wf : modTwoEmptyCircuit.WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    simp only [modTwoEmptyCircuit, List.mem_singleton] at hn
    subst hn
    simp [Gate.arity]
  · intro n hn
    simp only [modTwoEmptyCircuit, List.mem_singleton] at hn
    subst hn
    simp [modTwoEmptyCircuit]
  · intro j n hj i hi
    have hjlt : j < 1 := by
      by_contra h
      have hle : 1 ≤ j := Nat.le_of_not_lt h
      have hnone : modTwoEmptyCircuit.nodes[j]? = none := by
        rw [List.getElem?_eq_none]
        simpa [modTwoEmptyCircuit] using hle
      rw [hnone] at hj
      simp at hj
    interval_cases j
    simp only [modTwoEmptyCircuit, List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    simp [Gate.refs] at hi

/-- 占位符：`MOD_2` 的多项式被 `polyOfGate` 写成 `0`。 -/
theorem modTwoEmpty_poly_zero : polyEval F 0 modTwoEmptyCircuit = 0 := by
  simp [polyEval, polyVals, polyStep, polyOfGate, modTwoEmptyCircuit]

/-- 但它的门求值恒为 `true`（`0 % 2 = 0`）。 -/
theorem modTwoEmpty_eval_true (x : List Bool) : modTwoEmptyCircuit.eval x = true := by
  simp [modTwoEmptyCircuit, Circuit.eval, Circuit.vals, Circuit.step, Gate.eval]

/-- **反例 2（`SAT → accept` 方向失败 + `ModTrivial` 的实质必要性）**：

    `MOD_2` 空参数门：*恒真*（可满足，事实上每个输入都为真），
    但占位多项式恒为 `0`。所以
      * `polyEval ≠ 0 ⇍ 可满足`；
      * `ModTrivial` 限制不是装饰：去掉它，`eval_polyEval` 就失效。

    注意这个电路**不在** §7.1 的类里（`¬ ModTrivial`），这正是缺口的位置：
    类内 + 类外两个反例合起来说明 `hSat` 不是「再补一个引理」能修的。 -/
theorem modTwoEmpty_counterexample :
    modTwoEmptyCircuit.WellFormed ∧ ¬ modTwoEmptyCircuit.ModTrivial ∧
      polyEval F 0 modTwoEmptyCircuit = 0 ∧
      (∀ x : List Bool, modTwoEmptyCircuit.eval x = true) := by
  refine ⟨modTwoEmpty_wf, ?_, modTwoEmpty_poly_zero F, modTwoEmpty_eval_true⟩
  intro h
  have h0 : (Gate.mod 2 []).ModTrivial := h ⟨Gate.mod 2 [], 0⟩ (by simp [modTwoEmptyCircuit])
  simp [Gate.ModTrivial] at h0

/-- 反例 2 的「逐点不一致」形态：多项式求值 `0`，布尔真值 `bit true = 1`。 -/
theorem modTwoEmpty_eval_mismatch :
    MvPolynomial.eval (fun i : Fin 0 => nomatch i) (polyEval F 0 modTwoEmptyCircuit)
      ≠ bit (F := F) (modTwoEmptyCircuit.eval []) := by
  rw [modTwoEmpty_poly_zero, modTwoEmpty_eval_true]
  simp [bit]

section ZModBig2
local instance : Fact (Nat.Prime 65537) := ⟨by norm_num⟩

/-- **`hSat` 在同一个具体实例上失败**（`F = ZMod 65537`、深度界 8）。
    所以 `PolyDecider.toACCSAT` 不能对 `lineZeroTestDecider` 实例化：
    缺的不是「再调一个参数」，而是 SAT 与多项式非零之间的真实间隙。 -/
theorem hSat_fails_zmod65537 :
    ¬ (∀ (n : Nat) (C : Circuit), C.WellFormed → C.ModTrivial → C.depth ≤ 8 →
      (polyEval (ZMod 65537) n C ≠ 0 ↔
        ∃ x : List Bool, x.length = n ∧ C.eval x = true)) := by
  intro h
  have hd : andNotCircuit.depth ≤ 8 := by simp [andNotCircuit]
  have hiff := h 2 andNotCircuit andNotCircuit_wf andNotCircuit_modTrivial hd
  exact andNot_unsat (hiff.mp (andNot_poly_ne_zero (F := ZMod 65537)))

end ZModBig2

/-! ## §8 诚实缺口清单（与代码一一对应）

  1. **`hSat` 是条件，而且被否定**（§7.4）。`toACCSAT` 因此
     **不能**对 `lineZeroTestDecider` 实例化。这不是形式化技巧的问题：
     「多项式非零」与「存在布尔点使之为真」之间的差距，正是
     Williams 必须用**近似多项式 + 自校正**绕开的地方；本文件只把
     这个差距钉死成两条定理，没有跨过去。
  2. **`accept = Satisfiable` 的 `PolyDecider` 没有构造**。要么需要
     一个「从多项式恢复 SAT」的算法（本模型下不存在，见 1），
     要么把类换成「SAT ↔ 非零」的受限类（本文件没做）。
  3. **`time` 与 `run` 之间没有执行语义**（§6 只给了操作数公式和一条
     支配引理；`∀ n, ops ≤ 2^n/(n+2)` 没有证，只给了 `n=8, D=0` 的数值例）。
  4. **插值没构造**：`complete_off_bad` 用的是「好硬币上的语义正确性」，
     不是「跑一个插值算法」。把插值写成可计算函数需要
     `Polynomial.lagrange` + 求值成本记账，本文件没做。
  5. **`2^depth` 的常数性没进时间账**：`D` 是参数，没有形式化
     「常数深度 ⇒ `D = O(1)`」；`2^D` 在 `lineTestOps` 里是显式的，
     但没有证明它对所有 `n` 都 ≤ `2^n/(n+2)`（见 3）。
  6. **没有碰 `williams_acc0` 的签名**（任务禁止改既有文件）。
     `toACCSAT` 产出的 `ACCSATAlgorithm` 可以直接喂给 E7 的
     `williams_acc0` 的 `hAlg` 字段，但 `hSize`/`hFits` 仍未证。 -/

/-! ## §9 公理自检 -/

#print axioms lineZeroTest_sound
#print axioms badDirections_card_le
#print axioms badDirections_ratio_le
#print axioms badDirections_ratio_le_of_depth
#print axioms exists_not_mem_of_ratio_lt_one
#print axioms selfCorrection_error_le_two_pow
#print axioms selfCorrection_error_le_two_pow_exact
#print axioms PolyDecider.goodCoin_spec
#print axioms PolyDecider.toACCSAT
#print axioms PolyDecider.nondegenerate_toACCSAT
#print axioms PolyDecider.sizeLimit_spec
#print axioms williams_acc0_of_polyDecider
#print axioms lineTestOps_le_budget
#print axioms X_mul_one_sub_X_ne_zero
#print axioms andNot_poly_ne_zero
#print axioms andNot_unsat
#print axioms andNot_zeroTest_gap
#print axioms modTwoEmpty_poly_zero
#print axioms modTwoEmpty_counterexample
#print axioms modTwoEmpty_eval_mismatch
#print axioms hSat_fails_zmod65537

end ACC0SATAlgebra
end PvsNP
