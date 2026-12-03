/-
  PvsNP/AlgCollapseUncond.lean  （CARD A4 · 去缺口探针）

  ## 结论先说（口径，必须原样转述）
  **无条件版没成。** 本文件走 **(B)**：如实收窄。
  * 只影响**扩定义版**（A3 的 `AlgOracleExt` / `Collapse`）；
    `BarrierSummary` / `AlgStatement` 的旧口径**一字不动**（本文件连 import 都不带它）。
  * 对外仍**不能**说「第三道（代数化）屏障已无条件」。`∃e, Collapse e` 在本库里
    依旧不是无条件定理；它被归约到一条纯世界存在式，而那条仍开着。

  ## `bgs_collapse` 的精确陈述（原文抄录，`PvsNP/Collapse.lean:122`）
      theorem bgs_collapse (hSlice : UpspaceSliceGap) : ∃ A, OracleP A = OracleNP A
  证明体内部是 `refine ⟨collapseA, ?_⟩`，而 `collapseA : List Bool → Bool := upspaceOracle`
  （`collapseA_eq_upspace : collapseA = upspaceOracle`）。
  ⇒ 它**不是**「无条件存在一个塌缩世界」；它是**给定 `UpspaceSliceGap` 才**给出存在性，
  且见证被钉死为 `upspaceOracle`（TQBF/upspace 那一个）。

  ## 缺口到底在哪（本卡查明的点）
  A3 已把「见证 → 存在性」这步做完了（`AlgOracleExt.ofOracle`，忠实嵌入，
  `ofOracle_toOracle` 逐字相等）。所以缺口**不在**打包，而在见证自身：
  `UpspaceSliceGap` 就是 `sliceLang j q ∈ OracleP upspaceOracle` 的显式供给，
  即 `NP^{PSPACE} ⊆ PSPACE` 那一步的具体机器。去掉它，本库没有任何无条件
  `∃A, P^A = NP^A`（常值 oracle 只会退化成 `P = NP`，不可用）。
  本文件把这件事**机械地**钉成：世界存在 ⟺ 某 oracle 的切片包含，
  并把 `upspaceOracle` 自身的塌缩（比 A3 的打包版强）从同一个前提取出。

  零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ {propext, Classical.choice, Quot.sound}。
-/
import PvsNP.AlgOracleExt
import PvsNP.Collapse

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 `bgs_collapse` 的机器可读陈述（与文件头抄录一致） -/

#check @PvsNP.bgs_collapse
#check @PvsNP.collapseA_eq_upspace

/-! ## §2 走 (B)：把 `∃A, P^A = NP^A` 收窄成纯切片包含

`OracleNP A = OracleP A ∪ OracleNPSlice A`（定义即如此），故「世界存在」恰好等价于
「存在一个 oracle，其 NP 切片被 `P^A` 吞掉」。这一步**无条件**成立。 -/

/-- **无条件归约（本卡主定理之一）**：`∃A, P^A = NP^A` ⟺ `∃A, OracleNPSlice A ⊆ OracleP A`。
    右边就是缺口最赤裸的形态：没有 `UpspaceSliceGap` 的任何包装。 -/
theorem world_exists_iff_slice_subset :
    (∃ A : List Bool → Bool, OracleP A = OracleNP A) ↔
      ∃ A : List Bool → Bool, OracleNPSlice A ⊆ OracleP A := by
  constructor
  · rintro ⟨A, hA⟩
    exact ⟨A, (collapse_iff_slice_subset A).1 hA⟩
  · rintro ⟨A, hA⟩
    exact ⟨A, (collapse_iff_slice_subset A).2 hA⟩

/-- **去缺口后的终点（无条件）**：扩定义版的 `∃e, Collapse e` 与切片包含存在性等价。
    接 A3 的 `collapse_ext_iff`（它把 `∃e` 压成 `∃A`），再压成切片。 -/
theorem collapse_ext_iff_slice_subset_exists :
    (∃ e : AlgOracleExt, Collapse e) ↔
      ∃ A : List Bool → Bool, OracleNPSlice A ⊆ OracleP A :=
  collapse_ext_iff.trans world_exists_iff_slice_subset

/-- 对**具体**见证 `upspaceOracle`：塌缩 ⟺ 它自己的切片包含（纯定义展开）。 -/
theorem upspace_collapse_iff :
    OracleP upspaceOracle = OracleNP upspaceOracle ↔
      OracleNPSlice upspaceOracle ⊆ OracleP upspaceOracle :=
  collapse_iff_slice_subset upspaceOracle

/-! ## §3 更强的条件版：`upspaceOracle` 自身塌缩（见证被钉死，比 A3 打包版强）

A3 的 `alg_collapse_world_exists_ext` 只给「某个 `e` 坍缩」。这里把 `bgs_collapse`
证明体里的固定见证 `collapseA = upspaceOracle` 直接摊开：**这个** oracle 本身塌缩。 -/

/-- **`upspaceOracle` 在 `UpspaceSliceGap` 下自坍缩**（`bgs_collapse` 的内层形态，
    见证不再是匿名的 `∃A`）。 -/
theorem upspace_collapse_of_sliceGap (hSlice : UpspaceSliceGap) :
    OracleP upspaceOracle = OracleNP upspaceOracle := by
  classical
  apply Set.eq_of_subset_of_subset
  · intro L hL; exact Or.inl hL
  · intro L hL
    rcases hL with hP | hS
    · exact hP
    · obtain ⟨W, hW, q, hq⟩ := hS
      obtain ⟨j, hdec⟩ := OracleP.exists_enum hW
      have hL' : L = sliceLang j q := by
        ext x
        constructor
        · intro hx
          obtain ⟨y, hy, hyW⟩ := (hq x).1 hx
          have hacc := (hdec y).2.2 hyW
          simp only [sliceLang, Set.mem_ofPred_eq, QueryKind.eval]
          exact decide_eq_true ⟨y, hy, hacc⟩
        · intro hev
          simp only [sliceLang, Set.mem_ofPred_eq, QueryKind.eval] at hev
          obtain ⟨y, hy, hacc⟩ := of_decide_eq_true hev
          have hyW : y ∈ W := (hdec y).2.1 hacc
          exact (hq x).2 ⟨y, hy, hyW⟩
      rw [hL']
      exact sliceLang_mem_OracleP_upspace hSlice j q

/-- 由上直接得到存在性，见证就是 `upspaceOracle` 装进新像（与 A3 结论一致但更具体）。 -/
theorem collapse_ext_uncond_of_sliceGap (hSlice : UpspaceSliceGap) :
    ∃ e : AlgOracleExt, Collapse e :=
  ⟨AlgOracleExt.ofOracle upspaceOracle, by
    rw [Collapse, AlgOracleExt.ofOracle_toOracle]
    exact upspace_collapse_of_sliceGap hSlice⟩

/-- 缺口链条的机制化总结：`UpspaceSliceGap →` 具体见证的切片包含 `→` 坍缩。 -/
theorem sliceGap_imp_slice_subset (hSlice : UpspaceSliceGap) :
    OracleNPSlice upspaceOracle ⊆ OracleP upspaceOracle :=
  upspace_collapse_iff.1 (upspace_collapse_of_sliceGap hSlice)

/-! ## §4 数字与 `≠`：同一分层 oracle 在两层上的真值个数 -/

#eval layerTrueCount demoExt 6   -- 64
#eval layerTrueCount demoExt 5   -- 0

/-- 第 `6` 层全真：`2^6 = 64` 条。 -/
theorem demo_true_layer6 : layerTrueCount demoExt 6 = 64 := by decide

/-- **`≠`（数字）**：同一 oracle 第 6 层 64 条真值、第 5 层 0 条，`64 ≠ 0`。 -/
theorem layer_true_counts_differ : layerTrueCount demoExt 6 ≠ layerTrueCount demoExt 5 := by
  rw [demo_true_layer6]
  decide

/-- **`≠`（层空间大小）**：第 `2` 层可放 `2^(2^2) = 16` 个函数，第 `1` 层只有
    `2^(2^1) = 4` 个，`16 ≠ 4`——层与层不是同一个空间（与 A3 的跨层 `≠` 呼应）。 -/
theorem layer_space_sizes_differ : (2 : ℕ) ^ (2 ^ 2) ≠ 2 ^ (2 ^ 1) := by decide

/-! ## §5 公理自检 -/

#print axioms world_exists_iff_slice_subset
#print axioms collapse_ext_iff_slice_subset_exists
#print axioms upspace_collapse_iff
#print axioms upspace_collapse_of_sliceGap
#print axioms collapse_ext_uncond_of_sliceGap
#print axioms sliceGap_imp_slice_subset
#print axioms demo_true_layer6
#print axioms layer_true_counts_differ
#print axioms layer_space_sizes_differ

end PvsNP
