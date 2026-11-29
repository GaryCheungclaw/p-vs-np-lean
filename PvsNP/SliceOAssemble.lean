/-
# L4 · 总装收口：`SliceGapStrictForOP` ⇒ BGS 坍缩（纯粘合）

## 这个文件干什么

把「切片义务（**多项式时间** oracle 判定器口径）」一步接死成
`∃ A, OracleP A = OracleNP A`。**不造任何新机器**：

1. `SliceGapStrictForOP A`：每个切片 `(j,q)` 都有**一台多项式时间**的 oracle 判定器
   （空间 `|x|^d+d`、步数 `|x|^e+e`、到点真停机、接受 ⟺ 属于切片）。
2. `sliceOP_imp_mem`：该义务 ⇒ 每个切片 `∈ OracleP A`（`ODecidesInTime` 直接拼，
   多项式取 `X^e + C e`）——这是**无条件**的，没有 `configCount` 那条假前提。
3. `codeOracle_collapse_of_sliceOP`：**只吃一个前提** `SliceGapStrictForOP codeOracle2`
   ⇒ 坍缩。L2b 一交出实例就能拼死。

## 为什么不用 `bgs_collapse_of_pspace_and_sliceO`（现成那条）

`OSliceGlue.bgs_collapse_of_pspace_and_sliceO` 的 `_hPS : PSPACE ⊆ P^A` 参数
**证明里没用到**（下划线前缀），但 Lean 仍要求喂一个该类型的项；而
`PSPACE ⊆ OracleP codeOracle2` 恰恰是链上**另一条**还没证的义务
（目前只有 `CodeOracleStrict.DSPACEStrict_subset_OracleP_codeOracle2`，
方向经 `DSPACEStrict ⊆ PSPACE` 接不到 `PSPACE ⊆`）。
所以本文件把那段 20 行证明**逐字复制**成 `bgs_collapse_of_sliceP`（去掉 `hPS`），
这样第 3 条就真的只吃一个前提。

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/
import PvsNP.SliceStrict

set_option synthInstance.maxSize 4000

namespace PvsNP

open Polynomial

/-! ## 1. 定义：多项式时间口径的切片义务

注：`PvsNP/AnsMachine.lean` 目前**不存在**，全仓库也没有 `SliceGapStrictForOP`
这个名字（2026-11-29 查过）；若别的线以后在 `AnsMachine.lean` 里定义了同名，
**以那边为准，这里改名为 `SliceGapStrictForOP'`**。 -/

/-- 切片义务（多项式时间版）：每个 `(j,q)` 有一台 oracle 判定器，
空间 `|x|^d+d`、时间 `|x|^e+e`、到点真停机、接受 ⟺ 属于切片。 -/
def SliceGapStrictForOP (A : List Bool → Bool) : Prop :=
  ∀ (j : ℕ) (q : ℕ[X]), ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (d e : ℕ),
    ∀ x : List Bool,
      (∀ t ≤ x.length ^ e + e, (M.orun A t (M.oinit x)).cfg.space ≤ x.length ^ d + d) ∧
      M.toTM.halted (M.orun A (x.length ^ e + e) (M.oinit x)).cfg ∧
      ((M.orun A (x.length ^ e + e) (M.oinit x)).cfg.state = M.accept ↔
        x ∈ oracleSliceLang A j q)

/-! ## 2. 切片义务 ⇒ 切片 `∈ P^A`（无条件） -/

/-- 多项式 `X^e + C e` 在 `n` 上求值正是 `n^e + e`。 -/
theorem polyTime_eval (e n : ℕ) :
    (Polynomial.X ^ e + Polynomial.C e).eval n = n ^ e + e := by
  simp

/-- **切片义务 ⇒ `∈ OracleP`**：见证机本身就是判定器，预算取 `|x|^e+e`。
这里**不需要** `configCount`（那条不等式对空间界是假的，见 `OSliceGlue.not_oconfigCount_poly`）。 -/
theorem sliceOP_imp_mem (A : List Bool → Bool) (h : SliceGapStrictForOP A) :
    ∀ (j : ℕ) (q : ℕ[X]), oracleSliceLang A j q ∈ OracleP A := by
  intro j q
  obtain ⟨k, m, M, d, e, hx⟩ := h j q
  refine ⟨k, m, M, Polynomial.X ^ e + Polynomial.C e, ?_⟩
  intro x
  have hx' := hx x
  simp only [polyTime_eval e x.length]
  exact ⟨hx'.2.1, hx'.2.2⟩

/-! ## 3. 装配：只吃「切片全在 `P^A`」这一条 -/

/-- `OSliceGlue.bgs_collapse_of_pspace_and_sliceO` 的**去掉 `hPS`** 版
（那段证明里 `hPS` 本来就没用到，逐字搬运，零新机器）。 -/
theorem bgs_collapse_of_sliceP (A : List Bool → Bool)
    (hSliceP : ∀ (j : ℕ) (q : ℕ[X]), oracleSliceLang A j q ∈ OracleP A) :
    ∃ A' : List Bool → Bool, OracleP A' = OracleNP A' := by
  classical
  refine ⟨A, ?_⟩
  ext L
  constructor
  · intro h; exact Or.inl h
  · intro h
    rcases h with hP | hS
    · exact hP
    · obtain ⟨W, hW, q, hq⟩ := hS
      obtain ⟨j, hdec⟩ := OracleP.exists_enum hW
      have hL : L = oracleSliceLang A j q := by
        ext x
        constructor
        · intro hx
          obtain ⟨y, hy, hyW⟩ := (hq x).1 hx
          have hacc := (hdec y).2.2 hyW
          simp only [oracleSliceLang, Set.mem_ofPred_eq, QueryKind.eval]
          exact decide_eq_true ⟨y, hy, hacc⟩
        · intro hev
          simp only [oracleSliceLang, Set.mem_ofPred_eq, QueryKind.eval] at hev
          obtain ⟨y, hy, hacc⟩ := of_decide_eq_true hev
          have hyW : y ∈ W := (hdec y).2.1 hacc
          exact (hq x).2 ⟨y, hy, hyW⟩
      rw [hL]
      exact hSliceP j q

/-- **总装（出口）**：`SliceGapStrictForOP codeOracle2` ⇒ BGS 坍缩。
只吃**一个**前提，其余全是已证件（`sliceOP_imp_mem` 无条件 + 上面那段装配）。 -/
theorem codeOracle_collapse_of_sliceOP (h : SliceGapStrictForOP codeOracle2) :
    ∃ A : List Bool → Bool, OracleP A = OracleNP A :=
  bgs_collapse_of_sliceP codeOracle2 (fun j q => sliceOP_imp_mem codeOracle2 h j q)

/-!
## FINAL_STATUS

整条链现在**只差**一件事：L2b 交出的 `SliceGapStrictForOP codeOracle2` 实例
（即「每个切片有一台多项式时间 oracle 判定器」那台具体机器）。
它一到手，`codeOracle_collapse_of_sliceOP` 直接给出 `∃ A, P^A = NP^A`。
本文件不含任何新机器、不含 `PSPACE ⊆` 前提、不含 `configCount` 假前提。
-/

end PvsNP

#print axioms PvsNP.sliceOP_imp_mem
#print axioms PvsNP.bgs_collapse_of_sliceP
#print axioms PvsNP.codeOracle_collapse_of_sliceOP
