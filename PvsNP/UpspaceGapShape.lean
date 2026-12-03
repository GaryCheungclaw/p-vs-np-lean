/-
  PvsNP/UpspaceGapShape.lean  （CARD A5 · `UpspaceSliceGap` 等不等价于 Savitch 的相对化？）

  ## §0 陈述抄录（原文，`PvsNP/Collapse.lean:109-111`）

      def UpspaceSliceGap : Prop :=
        ∀ (j : ℕ) (q : ℕ[X]), ∃ s : SpaceDecider,
          ∀ x, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ sliceLang j q

  展开成人话：对**每一台**被枚举的验证器 `enumDecider j`、**每一个**证书长度多项式 `q`，
  都存在一台**固定指数多项式空间**的无 oracle 图灵机 `s`，逐字判定切片语言

      sliceLang j q = {x | ∃ y, |y| = q.eval |x| ∧
                           enumDecider j 在 P^PSPACE 预算内接受证书 y}

  也就是 `NP^{PSPACE} ⊆ PSPACE` 的**机器形态**（每个切片一台显式空间判定器）。
  它正是 A4 查明的 `bgs_collapse` 前提：

      theorem bgs_collapse (hSlice : UpspaceSliceGap) : ∃ A, OracleP A = OracleNP A

  经典数学上，「`NP^{PSPACE} = PSPACE = P^{PSPACE}`」是 **Savitch 定理相对化到
  PSPACE oracle** 的结论。本卡在**本库定义**下回答等价性问题，结论：

  * `UpspaceSliceGap → SavitchRel`：**推得动**（一层，A4 的 `sliceGap_imp_slice_subset`）；
  * `SavitchRel → UpspaceSliceGap`：**推不动**，精确缺口是两块（见 §2）：
    `SliceMemInNP`（枚举片本身落在 `NP^{PSPACE}`）与 `OraclePSpaceWitness`
    （`P^{PSPACE}` 机器形 ⊆ 显式空间判定器形）。两块都不在本库；
  * 两边到同一个坍缩，故第三道屏障的**条件链条**可以换成 `SavitchRel` 作前提（§3）。
    **本卡只证条件链条**：不假装证了 `SavitchRel`，也不说第三道屏障已无条件。

  零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ {propext, Classical.choice, Quot.sound}。
-/
import PvsNP.AlgCollapseUncond
import PvsNP.BarrierSummary
import PvsNP.SavitchSpecSpace

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

open Polynomial SavitchStackTM SavitchGapBridge2 SavitchSpecSpace

/-! ## §1 `SavitchRel`：卡上的「∀ A」形态在本库是**假**的，必须收窄到一处 -/

/-- 卡上给的朴素形态：**所有** oracle 处 `NP^A ⊆ P^A`。 -/
def SavitchRelAll : Prop := ∀ A : List Bool → Bool, OracleNP A ⊆ OracleP A

/-- 朴素形态在本库**不成立**：`barrier_relativization` 给 `∃B, P^B ≠ NP^B`；
    而 `NP^B ⊆ P^B` 经 `collapse_iff_slice_subset` 就给出 `P^B = NP^B`，矛盾。 -/
theorem not_savitchRelAll : ¬ SavitchRelAll := by
  intro h
  obtain ⟨B, hB⟩ := barrier_relativization
  have hsub : OracleNPSlice B ⊆ OracleP B := fun L hL => h B (Or.inr hL)
  exact hB ((collapse_iff_slice_subset B).mpr hsub)

/-- 诚实形态（唯一还开放的那个世界）：**在 PSPACE oracle 这一处**，
    NP 切片被 P 吞掉，即 `NP^{PSPACE} ⊆ P^{PSPACE}`。
    这正是 Savitch 定理相对化到 `upspaceOracle` 的结论，也是 A4 缺口的集合形。 -/
def SavitchRel : Prop := OracleNPSlice upspaceOracle ⊆ OracleP upspaceOracle

/-- `SavitchRel` 与「`upspaceOracle` 处塌缩」是同一句话（缩写 + `collapse_iff_slice_subset`）。 -/
theorem savitchRel_iff_upspace_collapse :
    SavitchRel ↔ OracleP upspaceOracle = OracleNP upspaceOracle :=
  (collapse_iff_slice_subset upspaceOracle).symm

/-! ## §2 哪边推得动：`UpspaceSliceGap → SavitchRel` 行，反过来缺两块 -/

/-- **验收 1（推得动）**：`UpspaceSliceGap → SavitchRel`。A4 的
    `sliceGap_imp_slice_subset` 就是这个类型（机器形态 ⇒ 集合形态）。 -/
theorem savitchRel_of_upspaceSliceGap (h : UpspaceSliceGap) : SavitchRel :=
  sliceGap_imp_slice_subset h

/-- 反推缺的第一块：**枚举验证器的每个切片本身**落在 `NP^{PSPACE}` 里。
    `enumDecider j` 是**任意**枚举（`PvsNP/Enumeration.lean:60`），没有停机承诺；
    `ODecidesInTime` 却要求 `halted`，所以「`relativeLang j ∈ OracleP upspaceOracle`」
    对任意 `j` 不是本库的定理。 -/
def SliceMemInNP : Prop := ∀ (j : ℕ) (q : ℕ[X]), sliceLang j q ∈ OracleNPSlice upspaceOracle

/-- 反推缺的第二块：`P^{PSPACE}` 的机器形 ⊆ 显式空间判定器形（`P^PSPACE ⊆ PSPACE`）。
    本库只有**反方向** `PSPACE_subset_OracleP_tqbf : PSPACE ⊆ OracleP upspaceOracle`。 -/
def OraclePSpaceWitness : Prop :=
  ∀ L : Language, L ∈ OracleP upspaceOracle →
    ∃ s : SpaceDecider, ∀ x, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ L

/-- 切片进 P 的纯集合形（A4 的直接推论起了个名字）。 -/
def SliceMemPSPACE : Prop := ∀ (j : ℕ) (q : ℕ[X]), sliceLang j q ∈ OracleP upspaceOracle

/-- `UpspaceSliceGap` 直接给切片进 P（A4 的 `sliceLang_mem_OracleP_upspace`）。 -/
theorem sliceMemPSPACE_of_upspaceSliceGap (h : UpspaceSliceGap) : SliceMemPSPACE :=
  sliceLang_mem_OracleP_upspace h

/-- `SavitchRel` + 枚举片落在 NP 里 ⇒ 切片进 P。 -/
theorem sliceMemPSPACE_of_savitchRel (h : SavitchRel) (hsl : SliceMemInNP) : SliceMemPSPACE :=
  fun j q => h (hsl j q)

/-- **验收 2（精确的「差在哪」）**：`SavitchRel` 加上那两块缺失，才给出 `UpspaceSliceGap`。
    反方向（§上）不靠这两块——这就是两条陈述的真实距离。 -/
theorem upspaceSliceGap_of_savitchRel_plus
    (h : SavitchRel) (hsl : SliceMemInNP) (hw : OraclePSpaceWitness) : UpspaceSliceGap := by
  intro j q
  exact hw _ (sliceMemPSPACE_of_savitchRel h hsl j q)

/-! ## §3 两条桥与第三道屏障的条件链条 -/

/-- 桥 ①（A4 原桥）：`UpspaceSliceGap` 下 `upspaceOracle` 自坍缩。 -/
theorem upspace_collapse_of_sliceGap_bridge (h : UpspaceSliceGap) :
    OracleP upspaceOracle = OracleNP upspaceOracle :=
  upspace_collapse_of_sliceGap h

/-- 桥 ②（Savitch 侧）：`SavitchRel` **一步**给同一个坍缩（不经 `UpspaceSliceGap`）。 -/
theorem upspace_collapse_of_savitch_rel (h : SavitchRel) :
    OracleP upspaceOracle = OracleNP upspaceOracle :=
  (collapse_iff_slice_subset upspaceOracle).mpr h

/-- 两条桥在 `UpspaceSliceGap` 前提上落到同一终点。 -/
theorem collapse_via_savitch_and_via_gap (h : UpspaceSliceGap) :
    OracleP upspaceOracle = OracleNP upspaceOracle :=
  upspace_collapse_of_savitch_rel (savitchRel_of_upspaceSliceGap h)

/-- `SavitchRel` ⇒ `∃A, P^A = NP^A`（见证 `A = upspaceOracle`）。 -/
theorem world_exists_of_savitch_rel (h : SavitchRel) :
    ∃ A : List Bool → Bool, OracleP A = OracleNP A :=
  ⟨upspaceOracle, upspace_collapse_of_savitch_rel h⟩

/-- **条件链条（第三道屏障）**：`SavitchRel` + 见证落在代数像里
    ⇒ `P ≠ NP` 不可代数化证明。**只搭骨架**：`SavitchRel` 与
    `AlgCollapseWitness upspaceOracle` 在本库都**不**无条件成立
    （后者正是 A4/BarrierSummary 记的「见证钉死在 `upspaceOracle`，未必在像里」）。 -/
theorem barrier_algebrization_of_savitch_rel
    (h : SavitchRel) (himg : AlgCollapseWitness upspaceOracle) :
    ¬ Algebrizing sepStatement :=
  barrier_algebrization ⟨upspaceOracle, himg, upspace_collapse_of_savitch_rel h⟩

/-- 经 A4 的扩定义出口：同一条条件链条也能给出 `∃e, Collapse e`。 -/
theorem collapse_ext_of_savitch_rel_plus
    (h : SavitchRel) (hsl : SliceMemInNP) (hw : OraclePSpaceWitness) :
    ∃ e : AlgOracleExt, Collapse e :=
  collapse_ext_uncond_of_sliceGap (upspaceSliceGap_of_savitchRel_plus h hsl hw)

/-! ## §4 数字 -/

#eval Fintype.card (Fin 8 → Bool)   -- 256：长度 8 的词的个数
#eval Fintype.card (Fin 3 → Bool)   -- 8
#eval W 500                         -- 10
#eval specSpace 500 9               -- 300
#eval spaceBudget 500               -- 310

theorem words8 : Fintype.card (Fin 8 → Bool) = 256 := by
  rw [Fintype.card_fun]; norm_num

theorem words3 : Fintype.card (Fin 3 → Bool) = 8 := by
  rw [Fintype.card_fun]; norm_num

/-- **`≠`（NP 侧有限实例）**：长度 8 有 `256` 个词、长度 3 有 `8` 个，`256 ≠ 8`。
    在 `trivialOracle` 上 raw slice 是全体（`rawSlice_trivial_eq_univ`，A4 机检），
    所以包含在每个长度都真，但两长度的实例数不同——包含不是逐长度相等。 -/
theorem words_counts_ne : Fintype.card (Fin 8 → Bool) ≠ Fintype.card (Fin 3 → Bool) := by
  rw [words8, words3]; decide

theorem W_500 : W 500 = 10 := by decide
theorem specSpace_500 : specSpace 500 9 = 300 := by decide
theorem spaceBudget_500 : spaceBudget 500 = 310 := by decide

/-- **`≠`（Savitch 空间账）**：`n = 500`、深度 `10` 时规格表 `300` 位，
    满深预算 `310` 位，`300 ≠ 310`——相对化 Savitch 那台机器的空间账是具体的。 -/
theorem spec_budget_ne_500 : specSpace 500 9 ≠ spaceBudget 500 := by
  rw [specSpace_500, spaceBudget_500]; decide

/-! ## §5 公理自检 -/

#print axioms not_savitchRelAll
#print axioms savitchRel_iff_upspace_collapse
#print axioms savitchRel_of_upspaceSliceGap
#print axioms sliceMemPSPACE_of_upspaceSliceGap
#print axioms sliceMemPSPACE_of_savitchRel
#print axioms upspaceSliceGap_of_savitchRel_plus
#print axioms upspace_collapse_of_sliceGap_bridge
#print axioms upspace_collapse_of_savitch_rel
#print axioms collapse_via_savitch_and_via_gap
#print axioms world_exists_of_savitch_rel
#print axioms barrier_algebrization_of_savitch_rel
#print axioms collapse_ext_of_savitch_rel_plus
#print axioms words8
#print axioms words_counts_ne
#print axioms spec_budget_ne_500

end PvsNP
