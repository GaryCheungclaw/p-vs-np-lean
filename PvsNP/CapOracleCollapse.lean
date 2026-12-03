/-
# A9 · 换族实验：用 `capOracle D`（有界呈现那一族）重做塌缩

**口径（必须逐字对外）**：本文件是**换族后的屏障版本**；
原 `BarrierSummary` 的三道屏障口径**一字不变**。**换不换族必须 Gary 拍板。**
本文件**不**声称「第三道屏障已修好」，只回答一件事：换族版**成立 / 不成立**。

## 背景（A8 已机检）
* `bounded_not_free : ∀ D, ¬ BoundedPresentation D` —— 原生 `upspaceOracle`
  换任何界都救不回来，必须换 oracle **族**。
* A8 造出的 `capOracle D`：只对 `d_i ≤ D` 的 tag 答 true；有界呈现
  `capOracle_bounded`、单次成本 `≤ n^D + D`（`capped_oracle_cost_le`）。

## 本卡交付
1. `capSliceGap D`：照 `UpspaceSliceGap` 形状、切片换 `oracleSliceLang (capOracle D)`（§1）。
2. 换族塌缩**精确条件**：`capSliceGap D` + `PSPACE ⊆ P^{capOracle D}` ⇒ `P^{capOracle D} = NP^{capOracle D}`（§2）。
3. 第三道屏障的换族条件链 + 和原版的差别（§3，差别可机检）。
4. 数字与 `≠`（§4）。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ {propext, Classical.choice, Quot.sound}。
-/

import PvsNP.OraclePresentation
import PvsNP.SliceGapProbe
import PvsNP.BarrierSummary

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

open Polynomial

/-! ## §1 换族：`capSliceGap D` -/

/-- 换族后的切片义务：对每个 `(j, q)`，都有**一台不带 oracle 的** `SpaceDecider`
逐字判定 `capOracle D` 下的切片语言 `oracleSliceLang (capOracle D) j q`。
形状与 `Collapse.UpspaceSliceGap` 逐字同构，只换了 oracle 族。 -/
def capSliceGap (D : ℕ) : Prop :=
  ∀ (j : ℕ) (q : ℕ[X]), ∃ s : SpaceDecider,
    ∀ x : List Bool, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔
      x ∈ oracleSliceLang (capOracle D) j q

/-- 与库里通用形状逐字相等（`rfl`）：§2 的装配线可直接复用。 -/
theorem capSliceGap_verbatim (D : ℕ) : capSliceGap D = SliceGapFor (capOracle D) := rfl

/-- **换族版的真实内容**（无条件翻面）：`capSliceGap D` ⟺ 这一族切片语言
    全部属于 `PSPACE`。它本身**不**提 `OracleP` / `OracleNP` / 坍缩。 -/
theorem capSliceGap_iff_slices_mem_pspace (D : ℕ) :
    capSliceGap D ↔ ∀ (j : ℕ) (q : ℕ[X]),
      oracleSliceLang (capOracle D) j q ∈ PSPACE := by
  rw [capSliceGap_verbatim]
  exact sliceGapFor_iff_forall_slice_mem_pspace (capOracle D)

/-! ## §2 塌缩（换族版）：精确条件 = 切片义务 + `PSPACE ⊆ P^{capOracle D}` -/

/-- 换族版第一步（只吃切片义务）：`NP^{capOracle D} ⊆ PSPACE`。 -/
theorem capNPSlice_subset_pspace (D : ℕ) (h : capSliceGap D) :
    OracleNPSlice (capOracle D) ⊆ PSPACE := by
  rw [capSliceGap_verbatim] at h
  exact oracleNPSlice_subset_pspace_of_sliceGap h

/-- **验收 2（精确条件）**：`capSliceGap D` + `PSPACE ⊆ P^{capOracle D}`
    ⇒ `P^{capOracle D} = NP^{capOracle D}`（见证就是 `capOracle D` 自身）。

    ⚠️ 第二条**不是白拿的**：原版 `PSPACE ⊆ P^{upspaceOracle}` 无条件
    （`PSPACE_subset_OracleP_tqbf`，见 §3 `upspace_pspace_subset_uncond`），
    换族后库里**没有**对应定理。 -/
theorem cap_collapse_witness (D : ℕ) (h : capSliceGap D)
    (hPS : PSPACE ⊆ OracleP (capOracle D)) :
    OracleP (capOracle D) = OracleNP (capOracle D) := by
  rw [capSliceGap_verbatim] at h
  exact (oracleNP_eq_oracleP_of_sliceGap h hPS).symm

/-- 存在形坍缩：见证是 `capOracle D`。 -/
theorem cap_collapse (D : ℕ) (h : capSliceGap D)
    (hPS : PSPACE ⊆ OracleP (capOracle D)) :
    ∃ A : List Bool → Bool, OracleP A = OracleNP A :=
  ⟨capOracle D, cap_collapse_witness D h hPS⟩

/-- 集合形等价（无条件，纯定义）：换族版的塌缩 ⟺ 它自己的 NP 切片被 P 吞掉。 -/
theorem cap_collapse_iff_slice_subset (D : ℕ) :
    OracleP (capOracle D) = OracleNP (capOracle D) ↔
      OracleNPSlice (capOracle D) ⊆ OracleP (capOracle D) := by
  rw [eq_comm]
  exact oracleNP_eq_oracleP_iff_slice_subset (capOracle D)

/-! ## §3 第三道屏障：换族版还挡不挡 -/

/-- **换族版的代数化链条（只搭条件链）**：`capSliceGap D`
    + `PSPACE ⊆ P^{capOracle D}` + 「`capOracle D` 落在代数像里」
    ⇒ `¬ Algebrizing sepStatement`。三个前提在本库都**不**无条件成立。 -/
theorem barrier_algebrization_of_capSliceGap (D : ℕ) (h : capSliceGap D)
    (hPS : PSPACE ⊆ OracleP (capOracle D))
    (himg : AlgCollapseWitness (capOracle D)) :
    ¬ Algebrizing sepStatement :=
  barrier_algebrization ⟨capOracle D, himg, cap_collapse_witness D h hPS⟩

/-- **和原版的差别 ①②（可机检）**：同一份成本模型下，换族版被 `n^D + D` 卡住
    （A8 `capped_oracle_cost_le`），原族 `upspaceOracle` 对每个次数 `C` 都有询问
    爆过 `|w|^C`（A7 `exists_query_cost_gt_every_pow`）。这就是「换的是**族**」。 -/
theorem cap_vs_upspace_cost_gap (D : ℕ) :
    (∀ i n : ℕ, (enumSpaceDecider i).d ≤ D → 1 ≤ n →
      oracleAnswerCostAt i n ≤ n ^ D + D) ∧
    (∀ C : ℕ, ∃ (i : ℕ) (x : List Bool),
      (tagEncode i x).length ^ C < oracleAnswerCostAt i x.length) :=
  ⟨fun i n hD hn => capped_oracle_cost_le D i n hD hn,
    fun C => exists_query_cost_gt_every_pow C⟩

/-- **和原版的差别 ③（可机检）**：原版那条链的 `PSPACE` 半边是**无条件**定理；
    换族版只能把它当假设（`cap_collapse_witness` 的 `hPS`）。 -/
theorem upspace_pspace_subset_uncond : PSPACE ⊆ OracleP upspaceOracle :=
  PSPACE_subset_OracleP_tqbf

/-! ## §4 数字 -/

#eval queryAnswerCost 3 4   -- 67 = 4^3 + 3（D = 3，引 A8）
#eval queryAnswerCost 4 4   -- 260 = 4^4 + 4
#eval queryAnswerCost 5 4   -- 1029 = 4^5 + 5
#eval queryAnswerCost 0 4   -- 1 = 4^0 + 0

theorem cap_cost_D3 : queryAnswerCost 3 4 = 67 := by decide

/-- **`≠`（D 增大，成本真涨）**：`n = 4` 上 `D = 3` 的 `67` ≠ `D = 4` 的 `260`。 -/
theorem cap_cost_growth_ne : queryAnswerCost 3 4 ≠ queryAnswerCost 4 4 := by decide

/-- 一般形式（`n ≥ 2`）：`d < D ⇒ n^d + d < n^D + D`。 -/
theorem queryAnswerCost_strictMono_degree {n d D : ℕ} (hn : 1 < n) (hd : d < D) :
    queryAnswerCost d n < queryAnswerCost D n := by
  unfold queryAnswerCost
  have hpow : n ^ d < n ^ D := Nat.pow_lt_pow_right hn hd
  omega

/-! ## §5 口径（逐字对外，不许扩写）

* **换族塌缩成立的部分**：`capSliceGap D` + `PSPACE ⊆ P^{capOracle D}` 给出
  `P^{capOracle D} = NP^{capOracle D}`（`cap_collapse_witness`），存在形
  `∃ A, P^A = NP^A`（`cap_collapse`）。
* **和原版的差别**：原版那条链的 `PSPACE ⊆ P^{upspaceOracle}` 是**无条件**的
  （`upspace_pspace_subset_uncond`），`capSliceGap D` 也**不**蕴含
  `UpspaceSliceGap`；换族后「`PSPACE` 那一半」掉成显式假设 `hPS`，
  且成本结构可机检地不同（`cap_vs_upspace_cost_gap`）。
* **屏障强度是否等价**：**不知道**。本库既没有 `原版 ⇒ 换族版`，也没有
  `换族版 ⇒ 原版`；对照之下原版只需 `UpspaceSliceGap ∧ AlgCollapseWitness upspaceOracle`，
  换族版要 `capSliceGap D ∧ PSPACE ⊆ P^{capOracle D} ∧ AlgCollapseWitness (capOracle D)`。
* **不声称第三道屏障已修好**；原 `BarrierSummary` 口径不变；换族须 Gary 拍板。
-/

#print axioms capSliceGap_verbatim
#print axioms capSliceGap_iff_slices_mem_pspace
#print axioms capNPSlice_subset_pspace
#print axioms cap_collapse_witness
#print axioms cap_collapse
#print axioms cap_collapse_iff_slice_subset
#print axioms barrier_algebrization_of_capSliceGap
#print axioms cap_vs_upspace_cost_gap
#print axioms upspace_pspace_subset_uncond
#print axioms cap_cost_growth_ne
#print axioms queryAnswerCost_strictMono_degree

end PvsNP
