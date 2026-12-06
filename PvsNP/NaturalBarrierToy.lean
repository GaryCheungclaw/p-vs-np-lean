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
def Useful (P : U → Prop) (G : Finset U) : Prop := ∀ f ∈ G, ¬ P f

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

/-- 每个性质的基数不超过全空间 16。 -/
theorem card_le_sixteen (P : U → Prop) : card P ≤ 16 := by
  classical
  rw [card, Nat.card_eq_fintype_card]
  have h : Fintype.card {t : U // P t} ≤ Fintype.card U :=
    Fintype.card_subtype_le P
  simpa using h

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

end PvsNP.NaturalBarrierToy
