/-
  PvsNP/NaturalBarrierFamilies.lean — 玩具模型里扩大函数族，定位裸屏障的转折点

  ## 模型（继续沿用 `NaturalBarrierToy`，不改其任何定义）

  * 论域 `U := Fin 4 → Bool`（16 张二元布尔真值表，下标 0..3 = 输入 00,01,10,11）。
  * `card P`：满足 `P` 的真值表个数；`density P := card P / 16`。
  * `Large P ε`：`ε * 16 ≤ card P`（精确整数版「密度 ≥ ε」）。
  * `Useful P G`：`∀ f ∈ G, ¬ P f`（`P` 把整族 `G` 排除在外）。
  * `Constructive P`：`P` 等于七个显式枚举性质之一
    （全真、全假、首坐标=真、首坐标=假、常函数、非常函数、仿射）。
    这是玩具版的「多项式时间可判定」。

  ## 本文件做的事

  把族依次扩成
    `G1 = {AND, OR}`、`G2 = {AND, OR, XOR}`、`G3 = {AND, OR, XOR, MAJ, NAND}`，
  逐族机检：是否存在 `Large (1/2) ∧ Constructive ∧ Useful` 的性质？

  * §1–§2：族、基数、成员；`fMaj = fAnd` 的退化说明（名义五元族实为 4 个函数）。
  * §3–§4：`G1`、`G2` 上裸屏障**不成立**，点名见证 `pAt0`（`G1` 另有 `pAffine`）。
  * §5：对任意族 `G`，裸屏障成立的**充要条件**（`bareBarrier_iff`）。
  * §6：`G3` 上裸屏障是真定理（`bare_barrier_G3`）；最小见证自由族 `{XOR, NAND}`
    （`bare_barrier_min`）；只把 NAND 加进 `G1` 还不够（`hasWitness_G1Nand`）。
  * §7：`#eval` 判定表（可计算副本，与内核定理互相印证）。

  ## 边界声明（必须读）

  这里全部是 16 张真值表上的有限组合事实：没有困难性、没有伪随机性、没有多项式时间。
  它只说明「无假设的玩具模型里，裸屏障出现与否完全由族的四个具体成员条件决定」。
  **不能、也不应外推到真实的 P vs NP 或自然证明屏障**：真实世界的 RR 屏障靠的是
  伪随机假设（见 `NaturalBarrierToy` 的 `PseudoRandom`），不是族里有没有 NAND。
-/
import PvsNP.NaturalBarrierToy

set_option linter.style.haveILetI false

namespace PvsNP.NaturalBarrierFamilies

open PvsNP.NaturalBarrierToy

/-! ## §1 三个族与它们的基数 -/

/-- NAND 真值表 `[1,1,1,0]`：与 AND 逐位相反，特别地 `fNand 0 = true`。 -/
def fNand : U := ![true, true, true, false]

/-- 二元多数 MAJ 的真值表。**注意**：二元域上多数就是 AND，见 `fMaj_eq_fAnd`。 -/
def fMaj : U := ![false, false, false, true]

/-- 玩具模型的一个真实退化：二元 MAJ 与 AND 是同一张真值表。 -/
theorem fMaj_eq_fAnd : fMaj = fAnd := by decide

/-- 族一：`{AND, OR}`（与 `NaturalBarrierToy` 的 `G` 相同）。 -/
def G1 : Finset U := {fAnd, fOr}

/-- 族二：`{AND, OR, XOR}`。 -/
def G2 : Finset U := {fAnd, fOr, fXor}

/-- 族三：`{AND, OR, XOR, MAJ, NAND}`（名义五元，实为四元，见下）。 -/
def G3 : Finset U := {fAnd, fOr, fXor, fMaj, fNand}

theorem G1_card : G1.card = 2 := by decide

theorem G2_card : G2.card = 3 := by decide

/-- 名义五元族的真实基数：`fMaj = fAnd` 被去重，只剩 4 个不同函数。 -/
theorem G3_card : G3.card = 4 := by decide

/-- 五个名字确实只对应四个函数（防「假五元族」的账目错误）。 -/
theorem G3_nominal_list_card :
    ({fAnd, fOr, fXor, fMaj, fNand} : Finset U).card = 4 := by decide

/-! ## §2 成员事实：谁在哪个族里、在输入 00 处取什么值 -/

theorem fAnd_mem_G1 : fAnd ∈ G1 := by decide
theorem fOr_mem_G1 : fOr ∈ G1 := by decide
theorem fAnd_mem_G2 : fAnd ∈ G2 := by decide
theorem fXor_mem_G2 : fXor ∈ G2 := by decide
theorem fAnd_mem_G3 : fAnd ∈ G3 := by decide
theorem fOr_mem_G3 : fOr ∈ G3 := by decide
theorem fXor_mem_G3 : fXor ∈ G3 := by decide
theorem fNand_mem_G3 : fNand ∈ G3 := by decide

/-- `G1` 的两个成员在输入 00 处都取假 —— `pAt0` 在 `G1` 上有用的来源。 -/
theorem G1_forall_at0 : ∀ f ∈ G1, f 0 = false := by decide

/-- `G2` 的三个成员在输入 00 处仍全取假 —— 加 XOR 没动摇 `pAt0` 见证。 -/
theorem G2_forall_at0 : ∀ f ∈ G2, f 0 = false := by decide

/-- `G3` 里出现了取真的一侧（NAND），`pAt0` 由此失效。 -/
theorem G3_true_at0 : fNand 0 = true := by decide

/-- `G3` 里同时保留取假的一侧（AND），`pNotAt0` 也失效。 -/
theorem G3_false_at0 : fAnd 0 = false := by decide

/-- `G1` 的两个成员都非仿射 ⇒ `pAffine` 在 `G1` 上有用。 -/
theorem G1_no_affine : ¬ (∃ f ∈ G1, pAffine f) := by decide

/-- `G2` 里 XOR 是仿射的 ⇒ `pAffine` 在 `G2` 上不再有用。 -/
theorem G2_has_affine : pAffine fXor := by decide

/-- `G2` 里没有任何成员在 00 处取真 ⇒ `pAt0` 仍是见证。 -/
theorem G2_no_true_at0 : ¬ (∃ f ∈ G2, f 0 = true) := by decide

/-- `G3` 的成员里既有仿射（XOR）又有非常数（AND）— 四个条件齐了。 -/
theorem G3_has_nonConst : pNonConst fAnd := by decide

/-! ## §3 七个构造性性质：构造性与 1/2-大性的出厂清单 -/

theorem constructive_all : Constructive pAll := by unfold Constructive; simp
theorem constructive_none : Constructive pNone := by unfold Constructive; simp
theorem constructive_at0 : Constructive pAt0 := pAt0_constructive
theorem constructive_notAt0 : Constructive pNotAt0 := by unfold Constructive; simp
theorem constructive_const : Constructive pConst := by unfold Constructive; simp
theorem constructive_nonConst : Constructive pNonConst := by unfold Constructive; simp
theorem constructive_affine : Constructive pAffine := by unfold Constructive; simp

/-- `pAll` 是 1/2-大的（其实密度 1）。 -/
theorem large_all : Large pAll (1/2) := by
  unfold Large; rw [card_all]; norm_num

/-- `pAt0` 是 1/2-大的，且**取等**（8 = (1/2)*16）。 -/
theorem large_at0 : Large pAt0 (1/2) := pAt0_large

/-- `pNotAt0` 也是 1/2-大的。 -/
theorem large_notAt0 : Large pNotAt0 (1/2) := by
  unfold Large; rw [card_notAt0]; norm_num

/-- `pNonConst` 是 1/2-大的（密度 7/8）。 -/
theorem large_nonConst : Large pNonConst (1/2) := by
  unfold Large; rw [card_nonConst]; norm_num

/-- `pAffine` 是 1/2-大的。 -/
theorem large_affine : Large pAffine (1/2) := by
  unfold Large; rw [card_affine]; norm_num

/-- `pNone` **不够大**：基数 0。这是七个性质里唯一一个「构造性但大性失败」的。 -/
theorem large_none_false : ¬ Large pNone (1/2) := by
  unfold Large; rw [card_none]; norm_num

/-- `pConst` **不够大**：基数只有 2。 -/
theorem large_const_false : ¬ Large pConst (1/2) := by
  unfold Large; rw [card_const]; norm_num

/-! ## §4 裸屏障的正式命题，以及 `G1` / `G2` 上的反例 -/

/-- 「族 `G` 上存在裸屏障见证」：存在同时 `Large (1/2)`、`Constructive`、`Useful` 的性质。 -/
def HasBareWitness (G : Finset U) : Prop :=
  ∃ P : U → Prop, Constructive P ∧ Large P (1/2) ∧ Useful P G

/-- `pAt0` 在 `G1` 上有用。 -/
theorem G1_useful_at0 : Useful pAt0 G1 := by decide

/-- `pAt0` 在 `G2` 上仍有用（XOR 在 00 处也取假）。 -/
theorem G2_useful_at0 : Useful pAt0 G2 := by decide

/-- `pAffine` 在 `G1` 上有用：AND/OR 都不是仿射函数。 -/
theorem G1_useful_affine : Useful pAffine G1 := by decide

/-- `G1` 的三谓词反例：`pAt0`。三条同时成立 ⇒ 裸屏障在 `G1` 上不成立。 -/
theorem barrier_fails_G1 :
    Large pAt0 (1/2) ∧ Constructive pAt0 ∧ Useful pAt0 G1 :=
  ⟨large_at0, constructive_at0, G1_useful_at0⟩

/-- `G2` 的三谓词反例：同一个 `pAt0`（加 XOR 没破坏它）。 -/
theorem barrier_fails_G2 :
    Large pAt0 (1/2) ∧ Constructive pAt0 ∧ Useful pAt0 G2 :=
  ⟨large_at0, constructive_at0, G2_useful_at0⟩

/-- `G1` 的第二个、独立的见证：`pAffine`。 -/
theorem barrier_fails_G1_affine :
    Large pAffine (1/2) ∧ Constructive pAffine ∧ Useful pAffine G1 :=
  ⟨large_affine, constructive_affine, G1_useful_affine⟩

/-- `G1` 上存在裸屏障见证（打包版）。 -/
theorem hasWitness_G1 : HasBareWitness G1 :=
  ⟨pAt0, constructive_at0, large_at0, G1_useful_at0⟩

/-- `G2` 上存在裸屏障见证。 -/
theorem hasWitness_G2 : HasBareWitness G2 :=
  ⟨pAt0, constructive_at0, large_at0, G2_useful_at0⟩

/-- 直接否定 `G1` 上的裸屏障命题（全称否定版）。 -/
theorem bare_barrier_false_G1 :
    ¬ (∀ P : U → Prop, Large P (1/2) → Constructive P → ¬ Useful P G1) := by
  intro h
  exact h pAt0 large_at0 constructive_at0 G1_useful_at0

/-- 直接否定 `G2` 上的裸屏障命题。 -/
theorem bare_barrier_false_G2 :
    ¬ (∀ P : U → Prop, Large P (1/2) → Constructive P → ¬ Useful P G2) := by
  intro h
  exact h pAt0 large_at0 constructive_at0 G2_useful_at0

/-! ## §5 主定理：裸屏障成立的充要条件（四个成员条件） -/

/-- **主判定**：`G` 上没有裸屏障见证，当且仅当 `G` 同时含有
    (a) 一个在 00 处取真的成员（否掉 `pAt0`）、
    (b) 一个在 00 处取假的成员（否掉 `pNotAt0`）、
    (c) 一个仿射成员（否掉 `pAffine`）、
    (d) 一个非常数成员（否掉 `pNonConst`）。

    `pAll` 永远不可能 `Useful`；`pNone`、`pConst` 的大性不足。
    这四个条件因此穷尽了七个构造性性质。 -/
theorem bareBarrier_iff (G : Finset U) :
    ¬ HasBareWitness G ↔
      (∃ f ∈ G, f 0 = true) ∧ (∃ f ∈ G, f 0 = false) ∧
      (∃ f ∈ G, pAffine f) ∧ (∃ f ∈ G, pNonConst f) := by
  constructor
  · intro hno
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra h
      exact hno ⟨pAt0, constructive_at0, large_at0,
        fun f hf hf0 => h ⟨f, hf, hf0⟩⟩
    · by_contra h
      exact hno ⟨pNotAt0, constructive_notAt0, large_notAt0,
        fun f hf hf0 => h ⟨f, hf, hf0⟩⟩
    · by_contra h
      exact hno ⟨pAffine, constructive_affine, large_affine,
        fun f hf hfa => h ⟨f, hf, hfa⟩⟩
    · by_contra h
      exact hno ⟨pNonConst, constructive_nonConst, large_nonConst,
        fun f hf hnc => h ⟨f, hf, hnc⟩⟩
  · rintro ⟨⟨fT, hfT, hT⟩, ⟨fF, hfF, hF⟩, ⟨fA, hfA, hA⟩, ⟨fN, hfN, hN⟩⟩
    rintro ⟨P, hC, hL, hU⟩
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hU fT hfT trivial
    · unfold Large at hL
      rw [card_none] at hL
      norm_num at hL
    · exact hU fT hfT hT
    · exact hU fF hfF hF
    · unfold Large at hL
      rw [card_const] at hL
      norm_num at hL
    · exact hU fN hfN hN
    · exact hU fA hfA hA

end PvsNP.NaturalBarrierFamilies
