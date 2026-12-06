/-
  PvsNP/NaturalBarrierToy.lean — 自然证明屏障的**有限玩具实例**（自足，只 import Mathlib）

  ## 模型（全部具体、可计算）

  * 论域 `U := Fin 4 → Bool`：16 张 2 元布尔真值表（下标 0..3 = 输入 00,01,10,11）。
  * 「性质」= 谓词 `P : U → Prop`；`card P := Nat.card {t // P t}`；`density P := card P / 16`。
  * `Large P ε`：`ε * 16 ≤ card P`（密度 ≥ ε 的精确整数版）。
  * 族 `G := {fAnd, fOr}`（AND 表、OR 表，`G.card = 2`）。
  * `Useful P G`：`∀ f ∈ G, ¬ P f` —— `P` 把整个族 `G` 挡在外面（区分/否证 `G` 的口径）。
  * `Constructive P`：`P` 等于七个**显式枚举**的「小」性质之一
    （全真、全假、首坐标=真、首坐标=假、常函数、非常函数、仿射）。
    这就是任务书要求的「有限枚举可判定」——玩具版的可计算性替身。

  ## 机检结论（如实写在这里）

  1. **存在 Useful 但非 Large 的性质**：`pXor := {fXor}` 单点集，
     `card pXor = 1`，在 `G` 外（对 `G` 有用），但 `1 < (1/4)*16 = 4`，故非 Large。
     定理：`exists_useful_not_large`。
  2. **裸的 `Large ∧ Constructive ⇒ ¬ Useful` 在玩具模型里【不成立】**。
     显式反例 `pAt0`（首坐标 = 真）：`card pAt0 = 8`，`(1/2)*16 = 8`，取等 ⇒ Large；
     `pAt0` 属于枚举类 ⇒ Constructive；`fAnd 0 = false`、`fOr 0 = false` ⇒ Useful。
     即 `Large pAt0 (1/2) ∧ Constructive pAt0 ∧ Useful pAt0 G` 三条同时真。
     定理：`barrier_fails_toy`。**结论：玩具模型（无任何困难性/伪随机假设）不体现屏障。**
  3. 加上真正的屏障内容——对构造性性质「族 `G` 不可区分」的**伪随机假设**
     `PseudoRandom G δ`（对一切 Constructive 性质，`|density − fracOn| ≤ δ`）——
     屏障在玩具里成为定理：`barrier_toy : PseudoRandom G δ → δ < ε → Constructive P →
     Large P ε → Useful P G → False`。本模型的 `G` 经七条性质逐一机检满足 `PseudoRandom G (1/2)`
     （`pseudoRandom_G`），于是在 ε = 3/4 处屏障成立（`barrier_G`）。
  4. **锐利性**：屏障是严格不等式现象。ε = δ = 1/2 时结论假（同一个 `pAt0` 反例，
     优势恰为 1/2 = δ，取等不矛盾）；ε = 3/4 > 1/2 时成立。
     定理：`barrier_sharp` 与 `barrier_G`。

  零 sorry / 零新 axiom / 不用 native_decide；所有数字由内核 `decide` 计算。
-/
import Mathlib

set_option linter.style.haveILetI false

namespace PvsNP.NaturalBarrierToy

/-! ## §1 论域：16 张真值表，以及族 G = {AND, OR} -/

/-- 2 元布尔函数的真值表（下标 0..3 对应输入 00,01,10,11）。 -/
abbrev U := Fin 4 → Bool

/-- AND 的真值表 `[0,0,0,1]`。 -/
def fAnd : U := ![false, false, false, true]

/-- OR 的真值表 `[0,1,1,1]`。 -/
def fOr : U := ![false, true, true, true]

/-- XOR 的真值表 `[0,1,1,0]`。 -/
def fXor : U := ![false, true, true, false]

/-- 全真函数。 -/
def fAll : U := ![true, true, true, true]

/-- 全假函数。 -/
def fNone : U := ![false, false, false, false]

/-- 玩具模型里的「困难族」：AND 与 OR。二者都在输入 00 处取假。 -/
def G : Finset U := {fAnd, fOr}

/-- 族里恰有两个不同的函数。 -/
theorem G_card : G.card = 2 := by decide

/-- AND 与 OR 确实不同（防退化：若二者相等，`Useful` 的计数论证会塌）。 -/
theorem G_nodup : fAnd ≠ fOr := by decide

/-- `G` 的两个成员在输入 00 处都取假 —— 后面 `pAt0` 有用性的事实来源。 -/
theorem G_zeros :
    fAnd 0 = false ∧ fOr 0 = false := by decide

/-! ## §2 三个谓词：Useful / Large / Constructive -/

/-- 性质 `P` 在 16 张真值表里的**基数**。 -/
noncomputable def card (P : U → Prop) : ℕ := Nat.card {t : U // P t}

/-- 密度（有理数，分母固定 16）。 -/
noncomputable def density (P : U → Prop) : ℚ := (card P : ℚ) / 16

/-- **大性**：`P` 至少占 δ 比例（精确整数不等式，避免浮点）。 -/
def Large (P : U → Prop) (ε : ℚ) : Prop := ε * 16 ≤ (card P : ℚ)

/-- **有用性**：`P` 把族 `G` 整体排除在外（`P` 是否证 `G` 的区分器）。 -/
abbrev Useful (P : U → Prop) (G : Finset U) : Prop := ∀ f ∈ G, ¬ P f

/-- `G` 中满足 `P` 的比例（`G.card` 作分母；本文件只用非空 `G`）。 -/
noncomputable def fracOn (P : U → Prop) (G : Finset U) : ℚ :=
  (Nat.card {f : U // f ∈ G ∧ P f} : ℚ) / (G.card : ℚ)

/-- 展开引理，方便后续只做 `Nat.card` 层面的重写。 -/
theorem fracOn_def (P : U → Prop) (G : Finset U) :
    fracOn P G = (Nat.card {f : U // f ∈ G ∧ P f} : ℚ) / (G.card : ℚ) := rfl

/-! 七个「小」性质（`abbrev` 保证类型类实例可见，`decide` 能直接算）。 -/

/-- 全真性质。 -/
abbrev pAll : U → Prop := fun _ => True

/-- 全假性质。 -/
abbrev pNone : U → Prop := fun _ => False

/-- 首坐标（输入 00 处）取真。 -/
abbrev pAt0 : U → Prop := fun t => t 0 = true

/-- 首坐标取假。 -/
abbrev pNotAt0 : U → Prop := fun t => t 0 = false

/-- 常函数。 -/
abbrev pConst : U → Prop := fun t => ∀ i, t i = t 0

/-- 非常函数（常函数的补）。 -/
abbrev pNonConst : U → Prop := fun t => ¬ pConst t

/-- 仿射（GF(2) 线性 + 常数）：`t0⊕t1 = t2⊕t3`。 -/
abbrev pAffine : U → Prop := fun t => (t 0 != t 1) == (t 2 != t 3)

/-- **构造性（有限枚举版）**：`P` 是上面七个显式枚举的性质之一。
    这是「多项式时间可判定」的玩具替身——本模型里唯一的有效类。 -/
def Constructive (P : U → Prop) : Prop :=
  P = pAll ∨ P = pNone ∨ P = pAt0 ∨ P = pNotAt0 ∨
  P = pConst ∨ P = pNonConst ∨ P = pAffine

/-! ## §3 计数引擎（与具体性质无关的抽象引理） -/

/-- 性质与其补的基数之和 = 16（划分完备）。 -/
theorem card_compl (P : U → Prop) : card P + card (fun t => ¬ P t) = 16 := by
  classical
  rw [card, card]
  have e : {t : U // P t} ⊕ {t : U // ¬ P t} ≃ U := Equiv.sumCompl P
  calc Nat.card {t : U // P t} + Nat.card {t : U // ¬ P t}
      = Nat.card ({t : U // P t} ⊕ {t : U // ¬ P t}) := (Nat.card_sum ..).symm
    _ = Nat.card U := Nat.card_congr e
    _ = 16 := by rw [Nat.card_eq_fintype_card]; decide

/-- 大性直接给出密度下界。 -/
theorem large_density {P : U → Prop} {ε : ℚ} (h : Large P ε) : ε ≤ density P := by
  unfold Large density at *
  linarith

/-- **有用 ⇒ 在族上比例为 0**：`P` 排除整个 `G`，故 `G` 内满足 `P` 的元素为空。 -/
theorem useful_fracOn_zero {P : U → Prop} {G : Finset U}
    (hG : 0 < G.card) (h : Useful P G) : fracOn P G = 0 := by
  have hempty : IsEmpty {f : U // f ∈ G ∧ P f} := by
    refine ⟨fun x => ?_⟩
    exact h x.1 x.2.1 x.2.2
  have h0 : Nat.card {f : U // f ∈ G ∧ P f} = 0 :=
    Nat.card_eq_zero.mpr (Or.inl hempty)
  rw [fracOn_def, h0]
  have hG' : (G.card : ℚ) ≠ 0 := by exact_mod_cast hG.ne'
  simp


/-! ## §4 七个构造性性质的精确计数（全部由内核 `decide` 计算） -/

/-- 全真性质占满 16。 -/
theorem card_all : card pAll = 16 := by
  rw [card, Nat.card_eq_fintype_card]; decide

/-- 全假性质基数为 0。 -/
theorem card_none : card pNone = 0 := by
  rw [card, Nat.card_eq_fintype_card]; decide

/-- 首坐标取真：8 张表。 -/
theorem card_at0 : card pAt0 = 8 := by
  rw [card, Nat.card_eq_fintype_card]; decide

/-- 首坐标取假：8 张表。 -/
theorem card_notAt0 : card pNotAt0 = 8 := by
  rw [card, Nat.card_eq_fintype_card]; decide

/-- 常函数：2 张。 -/
theorem card_const : card pConst = 2 := by
  rw [card, Nat.card_eq_fintype_card]; decide

/-- 非常函数：14 张。 -/
theorem card_nonConst : card pNonConst = 14 := by
  rw [card, Nat.card_eq_fintype_card]; decide

/-- 仿射函数：8 张（4 个线性 × 2 个常数项）。 -/
theorem card_affine : card pAffine = 8 := by
  rw [card, Nat.card_eq_fintype_card]; decide

/-- 单点性质 `{fXor}`：基数恰为 1。 -/
abbrev pXor : U → Prop := fun t => t = fXor

theorem card_pXor : card pXor = 1 := by
  rw [card, Nat.card_eq_fintype_card]; decide

/-- 各种密度的精确值。 -/
@[simp] theorem density_all : density pAll = 1 := by
  unfold density; rw [card_all]; norm_num
@[simp] theorem density_none : density pNone = 0 := by
  unfold density; rw [card_none]; norm_num
@[simp] theorem density_at0 : density pAt0 = 1 / 2 := by
  unfold density; rw [card_at0]; norm_num
@[simp] theorem density_notAt0 : density pNotAt0 = 1 / 2 := by
  unfold density; rw [card_notAt0]; norm_num
@[simp] theorem density_const : density pConst = 1 / 8 := by
  unfold density; rw [card_const]; norm_num
@[simp] theorem density_nonConst : density pNonConst = 7 / 8 := by
  unfold density; rw [card_nonConst]; norm_num
@[simp] theorem density_affine : density pAffine = 1 / 2 := by
  unfold density; rw [card_affine]; norm_num

/-! `G` 上的比例：AND/OR 都满足全真、非常、首坐标取假；都不满足首坐标取真、
    常函数、仿射。全部由 `decide` 枚举 `G` 的两元素验证。 -/

@[simp] theorem frac_all : fracOn pAll G = 1 := by
  rw [fracOn_def]
  have h1 : Nat.card {f : U // f ∈ G ∧ pAll f} = 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [h1, G_card]; norm_num

@[simp] theorem frac_none : fracOn pNone G = 0 := by
  rw [fracOn_def]
  have h1 : Nat.card {f : U // f ∈ G ∧ pNone f} = 0 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [h1, G_card]; norm_num

@[simp] theorem frac_at0 : fracOn pAt0 G = 0 := by
  rw [fracOn_def]
  have h1 : Nat.card {f : U // f ∈ G ∧ pAt0 f} = 0 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [h1, G_card]; norm_num

@[simp] theorem frac_notAt0 : fracOn pNotAt0 G = 1 := by
  rw [fracOn_def]
  have h1 : Nat.card {f : U // f ∈ G ∧ pNotAt0 f} = 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [h1, G_card]; norm_num

@[simp] theorem frac_const : fracOn pConst G = 0 := by
  rw [fracOn_def]
  have h1 : Nat.card {f : U // f ∈ G ∧ pConst f} = 0 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [h1, G_card]; norm_num

@[simp] theorem frac_nonConst : fracOn pNonConst G = 1 := by
  rw [fracOn_def]
  have h1 : Nat.card {f : U // f ∈ G ∧ pNonConst f} = 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [h1, G_card]; norm_num

@[simp] theorem frac_affine : fracOn pAffine G = 0 := by
  rw [fracOn_def]
  have h1 : Nat.card {f : U // f ∈ G ∧ pAffine f} = 0 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [h1, G_card]; norm_num


/-! ## §5 定理一：存在 **Useful 但非 Large** 的性质

    `pXor = {fXor}`：单点性质。它把 `G`（AND/OR）整个排除 ⇒ Useful；
    但 `card = 1 < (1/4)*16 = 4` ⇒ 非 Large。注意这是**非空真**：`card pXor = 1 ≠ 0`，
    且 `fXor ≠ fAnd`、`fXor ≠ fOr`（否则 Useful 会退化）。 -/

theorem pXor_useful : Useful pXor G := by decide

theorem pXor_not_large : ¬ Large pXor (1/4) := by
  unfold Large
  rw [card_pXor]
  norm_num

/-- **存在 Useful 但非 Large 的性质**（任务书第 2 条前半）。 -/
theorem exists_useful_not_large :
    ∃ P : U → Prop, Useful P G ∧ ¬ Large P (1/4) :=
  ⟨pXor, pXor_useful, pXor_not_large⟩

/-- 该见证确实非空：`pXor` 的基数是 1，不是空集。 -/
theorem pXor_card_ne_zero : card pXor ≠ 0 := by
  rw [card_pXor]; decide

/-! ## §6 定理二：裸的 `Large ∧ Constructive ⇒ ¬ Useful` **在玩具里不成立**

    显式反例 `pAt0`（首坐标取真）：
    * `card pAt0 = 8`，而 `(1/2)*16 = 8`，**取等** ⇒ `Large pAt0 (1/2)`；
    * `pAt0` 是七个枚举性质之一 ⇒ `Constructive pAt0`；
    * `fAnd 0 = false`、`fOr 0 = false` ⇒ `Useful pAt0 G`（`G` 全在 `pAt0` 外）。
    三条同时成立。**结论：没有困难性假设的玩具模型不体现屏障。** -/

theorem pAt0_large : Large pAt0 (1/2) := by
  unfold Large
  rw [card_at0]
  norm_num

theorem pAt0_constructive : Constructive pAt0 := by
  unfold Constructive
  simp

theorem pAt0_useful : Useful pAt0 G := by decide

/-- 三条谓词同时成立的显式反例 —— 即「玩具模型不体现屏障」的证据。 -/
theorem barrier_fails_toy :
    Large pAt0 (1/2) ∧ Constructive pAt0 ∧ Useful pAt0 G :=
  ⟨pAt0_large, pAt0_constructive, pAt0_useful⟩

/-- 直接否定「裸屏障」命题本身（ε = 1/2 版本）。 -/
theorem bare_barrier_false :
    ¬ (∀ P : U → Prop, Large P (1/2) → Constructive P → ¬ Useful P G) := by
  intro h
  exact h pAt0 pAt0_large pAt0_constructive pAt0_useful

/-! ## §7 伪随机假设 + 条件屏障（RR 机制的玩具版）

    `PseudoRandom G δ`：族 `G` 对**一切构造性性质**都「看起来像均匀分布」——
    密度差 ≤ δ。这正是 RR 里 PRF 假设的玩具对应物。 -/

/-- **伪随机性（玩具版）**：所有 Constructive 性质在 `G` 内外的密度差 ≤ δ。 -/
def PseudoRandom (G : Finset U) (δ : ℚ) : Prop :=
  ∀ P : U → Prop, Constructive P → |density P - fracOn P G| ≤ δ

/-- **条件屏障（RR 机制）**：伪随机 + 大性（ε > δ）+ 构造性 + 有用 ⇒ 矛盾。
    证明只用三件事：
    1. Useful ⇒ `G` 上比例为 0（`useful_fracOn_zero`）；
    2. 伪随机 ⇒ `density ≤ δ`；
    3. 大性 ⇒ `ε ≤ density`；与 `δ < ε` 矛盾。 -/
theorem barrier_toy {P : U → Prop} {G : Finset U} {ε δ : ℚ}
    (hG : 0 < G.card)
    (hPR : PseudoRandom G δ)
    (hε : δ < ε)
    (hL : Large P ε) (hC : Constructive P) (hU : Useful P G) : False := by
  have hfrac : fracOn P G = 0 := useful_fracOn_zero hG hU
  have hPR' : |density P - fracOn P G| ≤ δ := hPR P hC
  rw [hfrac, sub_zero] at hPR'
  have hdens_le : density P ≤ δ := (abs_le.mp hPR').2
  have hlarge : ε ≤ density P := large_density hL
  linarith

/-- **`G` 在玩具里确实（1/2）-伪随机**：对七个性质逐一机检，
    最大密度差恰为 1/2（`pAt0`、`pNotAt0`、`pAffine` 都取到），其余更小。 -/
theorem pseudoRandom_G : PseudoRandom G (1/2) := by
  intro P hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp <;> norm_num

/-- 由条件屏障 + 已机检的伪随机性，得到 ε = 3/4 处的无条件屏障。 -/
theorem barrier_G {P : U → Prop}
    (hC : Constructive P) (hL : Large P (3/4)) : ¬ Useful P G := by
  intro hU
  exact barrier_toy (G := G) (P := P) (ε := 3/4) (δ := 1/2)
    (by decide) pseudoRandom_G (by norm_num) hL hC hU

/-- **锐利性**：屏障是严格不等式现象。在 ε = δ = 1/2 处（取等），
    即使伪随机性成立，结论也假 —— 同一个 `pAt0` 即反例：
    `density = 1/2`、`fracOn = 0`，优势恰为 `1/2 = δ`，不构成矛盾。 -/
theorem barrier_sharp :
    ¬ (∀ P : U → Prop, PseudoRandom G (1/2) → Large P (1/2) →
        Constructive P → ¬ Useful P G) := by
  intro h
  exact h pAt0 pseudoRandom_G pAt0_large pAt0_constructive pAt0_useful

/-! ## §8 非空真检查：屏障的三个前提各自都有真实实例

    * Large 实例：`pAll`（1）、`pNonConst`（7/8 ≥ 3/4）；
    * Useful 实例：`pAt0`、`pNotAt0`、`pNone`；
    * 并且在 ε = 3/4 处结论 `¬ Useful` 也确有实例：`pNonConst` 大且构造性、但不有用
      （`G` 的两元素都在 `pNonConst` 内）—— 屏障不是「前提永假」的空真包装。 -/

/-- `pNonConst` 是 3/4-大的构造性性质。 -/
theorem nonConst_large_threeQuarters : Large pNonConst (3/4) := by
  unfold Large
  rw [card_nonConst]
  norm_num

/-- `pNonConst` 不属于「有用」：`G` 全在它里面。 -/
theorem nonConst_not_useful : ¬ Useful pNonConst G := by
  intro h
  have h1 : fAnd ∈ G := by simp [G]
  exact h fAnd h1 (by decide)

/-- 结论侧的非空真见证：存在大、构造性但无用的性质。 -/
theorem large_constructive_not_useful :
    Large pNonConst (3/4) ∧ Constructive pNonConst ∧ ¬ Useful pNonConst G :=
  ⟨nonConst_large_threeQuarters, by unfold Constructive; simp, nonConst_not_useful⟩

end PvsNP.NaturalBarrierToy
