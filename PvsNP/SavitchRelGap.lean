/-
  PvsNP/SavitchRelGap.lean  （CARD A6 · 补 A5 反推缺的两块）

  ## 口径（先看这里，对外必须原样转述）
  A5 查明 `UpspaceSliceGap → SavitchRel` 一层就通；反推缺**两块**：
  ① `SliceMemInNP`、② `OraclePSpaceWitness`。本卡**只做归约，不当已证**：

  * ① 归约到 `VerifierInP`（每个 `enumDecider j` 的验证语言 `relativeLang j`
    落在 `P^{PSPACE}`），再归约到更窄的 `EnumHaltBounded`（枚举验证器有停机承诺）。
    本卡**证的只是蕴含**：`EnumHaltBounded → VerifierInP → SliceMemInNP`。
    反方向**不给**（切片是 ∃-投影，从 `sliceLang j q` 抽不回验证器），
    且两块前提本身**仍未证**——`enumDecider` 是任意满射枚举（`Enumeration.lean`），
    无停机承诺。
  * ② 归约到 `OraclePInPSPACE`（`P^{PSPACE} ⊆ PSPACE`，正是卡上要的正向）。
    本库只证了**反方向** `PSPACE ⊆ OracleP upspaceOracle`
    （`PSPACE_subset_OracleP_tqbf`）。所以 ② 的缺口一行写清：缺
    「`P^A` 的机器形 ⊆ 显式空间判定器形」这一条（即时间→空间 + 解释器）。

  ## 第三道屏障口径
  **仍是条件式。** 即使把两块的归约都当前提用，`UpspaceSliceGap` 还需要
  `SavitchRel`（A5 的开放核心）。所以现阶段的形是
  `SavitchRel + VerifierInP + OraclePInPSPACE ⇒ UpspaceSliceGap ⇒ ∃A, P^A = NP^A`，
  对外**不许**说第三道（代数化）屏障已无条件。

  零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ {propext, Classical.choice, Quot.sound}。
-/
import PvsNP.UpspaceGapShape
import PvsNP.AlgCollapseUncond
import PvsNP.SavitchSpecSpace

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

open Polynomial

/-! ## §1 块①：`SliceMemInNP` 归约到「验证器在 `P^{PSPACE}`」再归约到「停机承诺」

`sliceLang j q` 的语法形状**恰好**就是 `OracleNPSlice` 的元素，只要验证器
`relativeLang j` 本身是 `P^{PSPACE}` 里的一台判定器。缺的正是这一点：
`enumDecider j` 是任意 OTM，`ODecidesInTime` 要求 `halted`，而满射枚举
不带停机承诺。 -/

/-- 更干净的假设：每个枚举验证器的**验证语言**本身落在 `P^{PSPACE}`。 -/
def VerifierInP : Prop := ∀ j : ℕ, relativeLang j ∈ OracleP upspaceOracle

/-- 最窄的假设：每台枚举验证器在自己的预算 `p.eval |y|` 上**确实停机**。 -/
def EnumHaltBounded : Prop :=
  ∀ (j : ℕ) (y : List Bool),
    (enumDecider j).M.toTM.halted
      ((enumDecider j).M.orun upspaceOracle ((enumDecider j).p.eval y.length)
        ((enumDecider j).M.oinit y)).cfg

/-- 有停机承诺 ⇒ 该枚举机自己就是 `relativeLang j` 的 `P^{PSPACE}` 判定器。 -/
theorem relativeLang_mem_OracleP_of_halted (j : ℕ)
    (hh : ∀ y : List Bool,
      (enumDecider j).M.toTM.halted
        ((enumDecider j).M.orun upspaceOracle ((enumDecider j).p.eval y.length)
          ((enumDecider j).M.oinit y)).cfg) :
    relativeLang j ∈ OracleP upspaceOracle := by
  refine ⟨(enumDecider j).k, (enumDecider j).m, (enumDecider j).M, (enumDecider j).p, ?_⟩
  intro x
  exact ⟨hh x, (mem_relativeLang_iff j x).symm⟩

/-- 停机承诺 ⇒ `VerifierInP`。 -/
theorem verifierInP_of_enumHalt (h : EnumHaltBounded) : VerifierInP :=
  fun j => relativeLang_mem_OracleP_of_halted j (h j)

/-- **验收 1（块①）**：`VerifierInP → SliceMemInNP`，纯集合形，逐字用
    `mem_sliceLang_iff_exists_relative` 对齐 `OracleNPSlice` 的定义。 -/
theorem sliceMemInNP_of_verifierInP (h : VerifierInP) : SliceMemInNP := by
  intro j q
  exact ⟨relativeLang j, h j, q, fun x => mem_sliceLang_iff_exists_relative j q x⟩

/-- 停机承诺 ⇒ `SliceMemInNP`（链起来，供拼装用）。 -/
theorem sliceMemInNP_of_enumHalt (h : EnumHaltBounded) : SliceMemInNP :=
  sliceMemInNP_of_verifierInP (verifierInP_of_enumHalt h)

/-- **精确展开（块①的「它到底等于什么」）**：`SliceMemInNP` 逐字就是
    「每个切片都有某个 `P^{PSPACE}` 验证器（证书长度多项式可与之不同）」。
    注意内层 `∃ q'` **独立于**外层 `q`（`OracleNPSlice` 的定义如此），
    所以它不能直接反过来推出 `VerifierInP`。 -/
theorem sliceMemInNP_iff_slice_verifier :
    SliceMemInNP ↔ ∀ (j : ℕ) (q : ℕ[X]),
      ∃ W ∈ OracleP upspaceOracle, ∃ q' : ℕ[X],
        ∀ x, x ∈ sliceLang j q ↔
          ∃ y : List Bool, y.length = q'.eval x.length ∧ y ∈ W := by
  simp only [SliceMemInNP, OracleNPSlice, Set.mem_ofPred_eq]

/-! ## §2 块②：`OraclePSpaceWitness` 归约到 `P^{PSPACE} ⊆ PSPACE`

本库的正向只有反方向 `PSPACE ⊆ OracleP upspaceOracle`。要的那条
`P^{PSPACE} ⊆ PSPACE`（时间机 ⊆ 显式空间机）本库没有，本卡把它作为
具名假设 `OraclePInPSPACE` 收进来，并证明它**恰好够**。 -/

/-- 缺口②的具名陈述：`P^{PSPACE} ⊆ PSPACE`。 -/
def OraclePInPSPACE : Prop := OracleP upspaceOracle ⊆ PSPACE

/-- **验收 2（块②）**：`OraclePInPSPACE → OraclePSpaceWitness`，只差 `↔` 翻转。 -/
theorem oraclePSpaceWitness_of_oraclePInPSPACE (h : OraclePInPSPACE) :
    OraclePSpaceWitness := by
  intro L hL
  obtain ⟨s, hs⟩ := h hL
  exact ⟨s, fun x => (hs x).symm⟩

/-- 反向那条（库里**已证**）与这条假设合起来，`upspaceOracle` 处两类相等。 -/
theorem pspace_eq_oracleP_of_oraclePInPSPACE (h : OraclePInPSPACE) :
    PSPACE = OracleP upspaceOracle :=
  Set.Subset.antisymm PSPACE_subset_OracleP_tqbf h

/-- 所以块②的缺口就一行：库里 `PSPACE ⊆ P^{PSPACE}`（已证），缺的是反向。 -/
theorem oraclePInPSPACE_iff_pspace_eq :
    OraclePInPSPACE ↔ PSPACE = OracleP upspaceOracle := by
  constructor
  · exact pspace_eq_oracleP_of_oraclePInPSPACE
  · intro h L hL; rw [h]; exact hL

/-! ## §3 拼装：两块都只是**前提**，仍要 `SavitchRel` -/

/-- 原始形态（A5 已给，转述以便对照）。 -/
theorem upspaceSliceGap_of_blocks
    (h : SavitchRel) (h1 : SliceMemInNP) (h2 : OraclePSpaceWitness) :
    UpspaceSliceGap :=
  upspaceSliceGap_of_savitchRel_plus h h1 h2

/-- **本卡交付的收紧形态**：假设换成两个更干净的具名块。 -/
theorem upspaceSliceGap_of_reduced_blocks
    (h : SavitchRel) (hv : VerifierInP) (hp : OraclePInPSPACE) :
    UpspaceSliceGap :=
  upspaceSliceGap_of_savitchRel_plus h (sliceMemInNP_of_verifierInP hv)
    (oraclePSpaceWitness_of_oraclePInPSPACE hp)

/-- 同上，落到坍缩（见证 `upspaceOracle`）。 -/
theorem upspace_collapse_of_reduced_blocks
    (h : SavitchRel) (hv : VerifierInP) (hp : OraclePInPSPACE) :
    OracleP upspaceOracle = OracleNP upspaceOracle :=
  upspace_collapse_of_sliceGap (upspaceSliceGap_of_reduced_blocks h hv hp)

/-- 口径机械化：`SavitchRel` **单独**只给坍缩，不还 `UpspaceSliceGap`
    （`UpspaceSliceGap` 的机器形比集合形强）——所以三块缺一不可当已证。 -/
theorem savitchRel_alone_gives_collapse (h : SavitchRel) :
    OracleP upspaceOracle = OracleNP upspaceOracle :=
  upspace_collapse_of_savitch_rel h

/-! ## §4 数字 -/

#eval (4 : ℕ) ^ 2 + 2                 -- 18：`d = 2`、`|x| = 4` 的空间预算
#eval (2 : ℕ) ^ 15 + 15               -- 32783：`d = 15`、`|x| = 2` 的空间预算
#eval (1 : ℕ) ^ 15 + 15               -- 16：`d = 15`、`|x| = 1` 的空间预算

theorem spaceBudget_d2_at4 : (4 : ℕ) ^ 2 + 2 = 18 := by decide

theorem spaceBudget_d15_at2 : (2 : ℕ) ^ 15 + 15 = 32783 := by decide

theorem spaceBudget_d15_at1 : (1 : ℕ) ^ 15 + 15 = 16 := by decide

/-- 块①的证书长度多项式实例：`q = X^2 + 1` 在 `|x| = 4` 时长为 `17`。 -/
theorem certLen_4 : ((X ^ 2 + 1 : ℕ[X]).eval 4) = 17 := by norm_num

/-- 同一 `q` 在 `|x| = 3` 时长为 `10`（`≠ 17`，见下条）。 -/
theorem certLen_3 : ((X ^ 2 + 1 : ℕ[X]).eval 3) = 10 := by norm_num

/-- **`≠`（跨两块）**：`|x| = 4`、`d = 2` 的**空间**预算 `18` 与同一输入的
    块①**证书长度** `17` 不相等——两个预算不是同一个数，不能互相顶替。 -/
theorem spaceBudget_ne_certLen :
    ((4 : ℕ) ^ 2 + 2) ≠ ((X ^ 2 + 1 : ℕ[X]).eval 4) := by
  rw [spaceBudget_d2_at4, certLen_4]; decide

/-- **`≠`（同块②换输入长度）**：`d = 15` 在 `|x| = 2` 是 `32783`，在 `|x| = 1` 是 `16`。 -/
theorem spaceBudget_d15_differ :
    ((2 : ℕ) ^ 15 + 15) ≠ ((1 : ℕ) ^ 15 + 15) := by
  rw [spaceBudget_d15_at2, spaceBudget_d15_at1]; decide

/-- **`≠`（块①多项式本身）**：`q.eval 4 = 17 ≠ 10 = q.eval 3`。 -/
theorem certLen_differ :
    ((X ^ 2 + 1 : ℕ[X]).eval 4) ≠ ((X ^ 2 + 1 : ℕ[X]).eval 3) := by
  rw [certLen_4, certLen_3]; decide

/-! ## §5 公理自检 -/

#print axioms relativeLang_mem_OracleP_of_halted
#print axioms verifierInP_of_enumHalt
#print axioms sliceMemInNP_of_verifierInP
#print axioms sliceMemInNP_of_enumHalt
#print axioms sliceMemInNP_iff_slice_verifier
#print axioms oraclePSpaceWitness_of_oraclePInPSPACE
#print axioms pspace_eq_oracleP_of_oraclePInPSPACE
#print axioms oraclePInPSPACE_iff_pspace_eq
#print axioms upspaceSliceGap_of_blocks
#print axioms upspaceSliceGap_of_reduced_blocks
#print axioms upspace_collapse_of_reduced_blocks
#print axioms savitchRel_alone_gives_collapse
#print axioms spaceBudget_ne_certLen
#print axioms spaceBudget_d15_differ
#print axioms certLen_differ

end PvsNP
