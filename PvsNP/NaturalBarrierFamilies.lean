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

  ## 判定表（全部由内核 `decide` / `#eval` 支撑）

  | 族 | 实际基数 | 裸屏障？ | 见证 / 定理 |
  |---|---|---|---|
  | `G1 = {AND, OR}` | 2 | **不成立** | `pAt0`（另有 `pAffine`） |
  | `G2 = {AND, OR, XOR}` | 3 | **不成立** | `pAt0` |
  | `G3 = {AND, OR, XOR, MAJ, NAND}` | 4 | **成立** | `bare_barrier_G3` |

  注：在 `U = Fin 4 → Bool` 上二元多数 `MAJ` 就是 `AND`（`fMaj = fAnd`），
  所以名义五元族实际只有 4 个不同函数（`G3_card`）。这是模型的真实退化，不是笔误。

  ## 结论：裸屏障在玩具里需要「多大」的族

  精确答案（`bareBarrier_iff`）：族 `G` 上裸屏障在 ε = 1/2 处成立
  ⇔ `G` 同时含有 (a) 一个 `f 0 = true` 的成员、(b) 一个 `f 0 = false` 的成员、
  (c) 一个仿射成员、(d) 一个非常数成员。
  这四个条件分别恰好否掉 `pAt0` / `pNotAt0` / `pAffine` / `pNonConst` 这四个
  1/2-大的构造性性质；四条件保证族非空，此时 `pAll` 不可能 `Useful`，
  而 `pNone`/`pConst` 大性不足。
  由此「多大」有精确答案：单成员族永远不够（`singleton_hasWitness`），
  最小二元即可，例如 `{XOR, NAND}`（`bare_barrier_min`）。
  转折点不是「族变大」本身，而是补齐四类成员：`G1`、`G2` 缺 `f 0 = true` 的成员；
  只加 NAND 仍被 `pAffine` 击穿（`hasWitness_G1Nand`），再加上 XOR 才收口。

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

/-! ## §2 成员事实：谁在哪个族里、在输入 00 处取什么值 -/

theorem fAnd_mem_G1 : fAnd ∈ G1 := by decide
theorem fOr_mem_G1 : fOr ∈ G1 := by decide
theorem fAnd_mem_G2 : fAnd ∈ G2 := by decide
theorem fXor_mem_G2 : fXor ∈ G2 := by decide
theorem fAnd_mem_G3 : fAnd ∈ G3 := by decide
theorem fOr_mem_G3 : fOr ∈ G3 := by decide
theorem fXor_mem_G3 : fXor ∈ G3 := by decide
theorem fNand_mem_G3 : fNand ∈ G3 := by decide

/-- `G3` 里出现了取真的一侧（NAND），`pAt0` 由此失效。 -/
theorem G3_true_at0 : fNand 0 = true := by decide

/-- `G3` 里同时保留取假的一侧（AND），`pNotAt0` 也失效。 -/
theorem G3_false_at0 : fAnd 0 = false := by decide

/-- `G2` 里 XOR 是仿射的 ⇒ `pAffine` 在 `G2` 上不再有用。 -/
theorem G2_has_affine : pAffine fXor := by decide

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

/-! ## §5 主定理：裸屏障成立的充要条件（四个成员条件） -/

/-- **主判定**：`G` 上没有裸屏障见证，当且仅当 `G` 同时含有
    (a) 一个在 00 处取真的成员（否掉 `pAt0`）、
    (b) 一个在 00 处取假的成员（否掉 `pNotAt0`）、
    (c) 一个仿射成员（否掉 `pAffine`）、
    (d) 一个非常数成员（否掉 `pNonConst`）。

    `pAll` 在族非空时不可能 `Useful`；`pNone`、`pConst` 的大性不足。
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

/-! ## §6 `G3`：四个成员条件齐全 ⇒ 裸屏障为真 -/

/-- `G3` 满足主判定的四个成员条件：
    XOR 提供「仿射 + 在 00 处取假」，NAND 提供「在 00 处取真」，AND 提供非常数。 -/
theorem G3_four_conditions :
    (∃ f ∈ G3, f 0 = true) ∧ (∃ f ∈ G3, f 0 = false) ∧
    (∃ f ∈ G3, pAffine f) ∧ (∃ f ∈ G3, pNonConst f) :=
  ⟨⟨fNand, fNand_mem_G3, G3_true_at0⟩,
   ⟨fAnd, fAnd_mem_G3, G3_false_at0⟩,
   ⟨fXor, fXor_mem_G3, G2_has_affine⟩,
   ⟨fAnd, fAnd_mem_G3, G3_has_nonConst⟩⟩

/-- **`G3` 上的裸屏障（本文件的主定理）**：
    不存在 `Large (1/2) ∧ Constructive ∧ Useful` 的性质。 -/
theorem bare_barrier_G3 : ¬ HasBareWitness G3 :=
  (bareBarrier_iff G3).mpr G3_four_conditions

/-- 全称版：`G3` 上任何构造性且 1/2-大的性质都不 `Useful`。 -/
theorem bare_barrier_G3' :
    ∀ P : U → Prop, Constructive P → Large P (1/2) → ¬ Useful P G3 := by
  intro P hC hL hU
  exact bare_barrier_G3 ⟨P, hC, hL, hU⟩

/-- 三条主线的合取：`G1`、`G2` 不成立，`G3` 成立 —— 转折点在 `G2 → G3`。 -/
theorem turning_point :
    HasBareWitness G1 ∧ HasBareWitness G2 ∧ ¬ HasBareWitness G3 :=
  ⟨hasWitness_G1, hasWitness_G2, bare_barrier_G3⟩

/-! ### §6b 转折点的精确位置：不是「变大」，而是补齐四类成员 -/

/-- 只把 NAND 加进 `G1`（族 `{AND, OR, NAND}`）还不够：`pAffine` 仍是见证。 -/
def G1Nand : Finset U := {fAnd, fOr, fNand}

theorem hasWitness_G1Nand : HasBareWitness G1Nand :=
  ⟨pAffine, constructive_affine, large_affine, by decide⟩

/-- 最小见证自由族：`{XOR, NAND}` 已经四个条件齐全（二元）。 -/
def Gmin : Finset U := {fXor, fNand}

theorem Gmin_card : Gmin.card = 2 := by decide

/-- **最小见证自由族**：`{XOR, NAND}` 上裸屏障成立。 -/
theorem bare_barrier_min : ¬ HasBareWitness Gmin :=
  (bareBarrier_iff Gmin).mpr
    ⟨⟨fNand, by decide, G3_true_at0⟩,
     ⟨fXor, by decide, by decide⟩,
     ⟨fXor, by decide, G2_has_affine⟩,
     ⟨fXor, by decide, by decide⟩⟩

/-- **单元族永远不够**：任何单元素族上都有裸屏障见证（要么 `pAt0`，要么 `pNotAt0`）。 -/
theorem singleton_hasWitness (f : U) : HasBareWitness ({f} : Finset U) := by
  by_cases h : f 0 = true
  · refine ⟨pNotAt0, constructive_notAt0, large_notAt0, ?_⟩
    intro g hg
    rw [Finset.mem_singleton] at hg
    subst hg
    simp [pNotAt0, h]
  · refine ⟨pAt0, constructive_at0, large_at0, ?_⟩
    intro g hg
    rw [Finset.mem_singleton] at hg
    subst hg
    simpa [pAt0] using h

/-! ### §6c 非空真：屏障两边都有真实实例 -/

/-- 前提侧不空：`G3` 上确有构造性且 1/2-大的性质（`pNonConst`，密度 7/8）。 -/
theorem hyp_nonvacuous :
    ∃ P : U → Prop, Constructive P ∧ Large P (1/2) :=
  ⟨pNonConst, constructive_nonConst, large_nonConst⟩

/-- 结论侧不空：`pNone` 在 `G3` 上有用（只是不够大），故 `¬Useful` 不是空话。 -/
theorem G3_useful_none : Useful pNone G3 := by decide

/-- 且 `pNonConst` 在 `G3` 上确实不 Useful —— 屏障结论有真内容。 -/
theorem G3_nonConst_not_useful : ¬ Useful pNonConst G3 := by
  intro h
  exact h fAnd fAnd_mem_G3 G3_has_nonConst

/-! ## §7 可计算副本：`#eval` 判定表（与内核定理互相印证） -/

/-- 第 `n` 个真值表（`n` 的 4 个二进制位）。 -/
def bitsOf (n : Nat) : U := fun i => n.testBit i.val

/-- 16 张真值表的显式列表（`#eval` 专用）。 -/
def allU : List U := (List.range 16).map bitsOf

/-- 七个性质的 `Bool` 版本（供 `#eval` 枚举）。 -/
def bAll : U → Bool := fun _ => true
def bNone : U → Bool := fun _ => false
def bAt0 : U → Bool := fun t => t 0
def bNotAt0 : U → Bool := fun t => !(t 0)
def bConst : U → Bool := fun t =>
  (t 1 == t 0) && (t 2 == t 0) && (t 3 == t 0)
def bNonConst : U → Bool := fun t => !(bConst t)
def bAffine : U → Bool := fun t => (t 0 != t 1) == (t 2 != t 3)

def countB (p : U → Bool) : Nat := (allU.filter p).length

def largeB (p : U → Bool) : Bool := decide (8 ≤ countB p)

def usefulB (l : List U) (p : U → Bool) : Bool := l.all (fun f => !(p f))

def witnessB (l : List U) : Bool :=
  [bAll, bNone, bAt0, bNotAt0, bConst, bNonConst, bAffine].any
    (fun p => largeB p && usefulB l p)

def fam1 : List U := [fAnd, fOr]
def fam2 : List U := [fAnd, fOr, fXor]
def fam3 : List U := [fAnd, fOr, fXor, fMaj, fNand]

-- 七个构造性性质的基数（与玩具文件的 card_* 逐个对齐）
#eval countB bAll
#eval countB bNone
#eval countB bAt0
#eval countB bNotAt0
#eval countB bConst
#eval countB bNonConst
#eval countB bAffine

-- 判定表：true = 存在见证（裸屏障不成立），false = 裸屏障成立
#eval witnessB fam1
#eval witnessB fam2
#eval witnessB fam3

/-- 可计算副本与内核判定一致：前两个族有见证，第三个没有。 -/
theorem eval_table_agrees :
    witnessB fam1 = true ∧ witnessB fam2 = true ∧ witnessB fam3 = false := by
  decide

end PvsNP.NaturalBarrierFamilies
