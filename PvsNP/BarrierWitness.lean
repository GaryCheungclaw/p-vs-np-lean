/-
# 相对化屏障 · 一对 oracle 见证（机器可检验核心）

## 一句话

**存在**一个 oracle `A` 使 `P^A = NP^A`，**也存在**一个 oracle `B` 使 `P^B ≠ NP^B`。
这就是 Baker–Gill–Solovay (1975) 相对化屏障的机器可检验内核：oracle 世界对
`P vs NP` 的答案**不唯一**。

## 两个半边各自的真实状态（引用时原样照抄，别加工）

1. **不等号半边：无条件。**
   `bgs_separation : ∃ B, OracleP B ≠ OracleNP B`（`PvsNP/Verifier.lean`，
   对角化：`bgsOracle` + 测试语言 `testLang`）。本文件另给指名版
   `bgsOracle_separates`（同一个见证，结论里不再有 `∃`）。

2. **等号半边：在本仓库里是条件的，缺口已被机检钉死。**
   * `PSPACE ⊆ OracleP codeOracle2` **无条件**成立
     （`pspace_subset_OracleP_unconditional_final`，`PvsNP/CollapseExactD0Final.lean`）。
   * 但反向要把 `OracleNP codeOracle2` 顶回 `PSPACE` / `OracleP codeOracle2`，
     需要 `SliceGapFor codeOracle2`（逐 `(j,q)` 一台**不带 oracle** 的空间判定器）。
     仓库里没有这条义务，而且它**不是** BGS 的推论：`SliceGapProbe.lean` §7 的判定表
     （机检记录）把它归到「每格 `NP^{PSPACE} ⊆ PSPACE` 式空间判定」+ 两条机器义务
     `SpaceInterp codeOracle2`、`RelativeDecidersInP codeOracle2`；
     `BarrierSummary.lean` §1 的账本同样写的是「坍缩方向条件式」。
   * 所以本文件**不**声称无条件的 `∃ A, OracleP A = OracleNP A`。
     一旦 `SliceGapFor codeOracle2` 落地，把 `barrier_pair_of_sliceGap` 的前提删掉
     就直接得到无条件的 `barrier_pair` —— 接线在下面全部写好，只差那一格。

## 意义的边界（诚实版；对外只能说到这）

本文件形式化的是「**存在**坍缩 oracle 与**存在**分离 oracle」这一对见证。
它**不等于**、也**推不出**「`P vs NP` 不能被相对化方法解决」：后者是关于**证明方法**
的元数学陈述（任何 relativizing 的证明在 `bgsOracle` 处也成立，而那里结论为假）。
本文件没有任何关于「证明方法」的量化，也没有把那条元定理编码成命题。
能对外说的只有三句：
(i) 分离方向无条件成立（指名见证 `bgsOracle`）；
(ii) 坍缩方向在 `SliceGapFor codeOracle2` 下成立（指名见证 `codeOracle2`）；
(iii) 两件事合起来 = oracle 世界对 `P vs NP` 的答案不唯一（`barrier_pair_iff_slice_absorb`）。

纪律：零 `sorry` / `admit` / 新 `axiom`；只新建本文件；文末 `#print axioms` 自证。
-/

import PvsNP.Verifier
import PvsNP.RelativizationBarrier
import PvsNP.SliceGapProbe
import PvsNP.CollapseAssembly
import PvsNP.CollapseExactD0Final

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 不等号半边：无条件，且见证有名有姓 -/

/-- **BGS 分离（指名版）**：见证是 `bgsOracle` 本身，结论里没有 `∃`。
比 `bgs_separation` 只多一层「见证是谁」。 -/
theorem bgsOracle_separates : OracleP bgsOracle ≠ OracleNP bgsOracle := by
  intro hEq
  have hin : testLang bgsOracle ∈ OracleP bgsOracle := by
    rw [hEq]
    exact testLang_mem_OracleNP bgsOracle
  exact testLang_not_mem_OracleP_bgs hin

/-- **分离方向（存在形，无条件）**：`∃ B, P^B ≠ NP^B`。 -/
theorem barrier_separation_uncond : ∃ B : List Bool → Bool, OracleP B ≠ OracleNP B :=
  bgs_separation

/-! ## §2 等号半边：先把它化成「切片被吞」这一条纯包含式（无条件等价）

`OracleNP A = OracleP A ∪ OracleNPSlice A` 是定义，所以「某处坍缩」⟺
「某个 oracle 的 NP 切片被 `P^A` 吞掉」。这一步**无条件**、纯逻辑，
把坍缩半边从 `∃ A, ...` 的黑箱变成可枚举的对象。 -/

/-- **坍缩半边 ⟺ 切片吸收存在性**（无条件，纯定义展开）。 -/
theorem barrier_collapse_iff_slice_absorb :
    (∃ A : List Bool → Bool, OracleP A = OracleNP A) ↔
      ∃ A : List Bool → Bool, OracleNPSlice A ⊆ OracleP A := by
  constructor
  · rintro ⟨A, hA⟩
    exact ⟨A, (oracleNP_eq_oracleP_iff_slice_subset A).1 hA.symm⟩
  · rintro ⟨A, hA⟩
    exact ⟨A, ((oracleNP_eq_oracleP_iff_slice_subset A).2 hA).symm⟩

/-! ## §3 `codeOracle2` 上的夹逼：`P ⊆ NP ⊆ PSPACE ⊆ P`

上半段 `P^{codeOracle2} ⊆ NP^{codeOracle2}` 无条件（定义 `Or.inl`），
下半段 `PSPACE ⊆ P^{codeOracle2}` 无条件（`pspace_subset_OracleP_unconditional_final`）。
中间两条是**显式前提**：`P^{codeOracle2} ⊆ PSPACE` 与 `NP 切片 ⊆ PSPACE`。
写出来是为了让「还缺什么」一字不差地摆在签名里。 -/

/-- **夹逼（两条中间包含显式）**：`OracleP ⊆ OracleNP ⊆ PSPACE ⊆ OracleP`
⇒ `P^{codeOracle2} = NP^{codeOracle2}`。 -/
theorem oracleP_eq_oracleNP_codeOracle2_of_middle
    (hP : OracleP codeOracle2 ⊆ PSPACE)
    (hS : OracleNPSlice codeOracle2 ⊆ PSPACE) :
    OracleP codeOracle2 = OracleNP codeOracle2 :=
  Set.Subset.antisymm (OracleP_subset_OracleNP codeOracle2)
    (Set.Subset.trans (oracleNP_subset_pspace_of_slice hP hS)
      pspace_subset_OracleP_unconditional_final)

/-- **夹逼（只留那条具名缺口）**：`SliceGapFor codeOracle2` ⇒ 坍缩。
切片义务既给「切片 ⊆ `PSPACE`」，也经 `PSPACE ⊆ P^{codeOracle2}` 给「切片 ⊆ `P^A`」，
于是连 `OracleP ⊆ PSPACE` 都不再需要——这是库里 `TqbfRoute` 那条直达路。 -/
theorem oracleP_eq_oracleNP_codeOracle2_of_sliceGap_final (h : SliceGapFor codeOracle2) :
    OracleP codeOracle2 = OracleNP codeOracle2 :=
  oracleP_eq_oracleNP_codeOracle2_of_sliceGap h

/-! ## §4 一对见证：三种接线强度 -/

/-- **一对见证（最强可用形态，一条前提）**：只要是 `codeOracle2` 的切片义务，
就有「坍缩世界 ∧ 分离世界」。 -/
theorem barrier_pair_of_sliceGap :
    SliceGapFor codeOracle2 →
      (∃ A : List Bool → Bool, OracleP A = OracleNP A) ∧
        (∃ B : List Bool → Bool, OracleP B ≠ OracleNP B) :=
  fun h => ⟨exists_collapse_of_sliceGap h, bgs_separation⟩

/-- **一对见证（夹逼形态，两条中间包含显式）**：正是任务书里
「`P ⊆ NP ⊆ PSPACE` 夹出等号」的接线；两条前提就是缺的那两块。 -/
theorem barrier_pair_of_middle
    (hP : OracleP codeOracle2 ⊆ PSPACE)
    (hS : OracleNPSlice codeOracle2 ⊆ PSPACE) :
    (∃ A : List Bool → Bool, OracleP A = OracleNP A) ∧
      (∃ B : List Bool → Bool, OracleP B ≠ OracleNP B) :=
  ⟨⟨codeOracle2, oracleP_eq_oracleNP_codeOracle2_of_middle hP hS⟩, bgs_separation⟩

/-- **一对见证（纯接线）**：坍缩世界存在 ⇒ 一对见证。
把「等号那一半」原封不动当输入，说明接线本身零代价、缺口不在这层。 -/
theorem barrier_pair_of_collapse
    (h : ∃ A : List Bool → Bool, OracleP A = OracleNP A) :
    (∃ A : List Bool → Bool, OracleP A = OracleNP A) ∧
      (∃ B : List Bool → Bool, OracleP B ≠ OracleNP B) :=
  ⟨h, bgs_separation⟩

/-- **核心等价（无条件）**：一对见证 ⟺ 「某个 oracle 的 NP 切片被 `P^A` 吞掉」
∧ 分离世界存在。这条把「相对化屏障的机器可检验内容」压成一条可枚举的包含式，
让缺口不是一个黑箱而是一个具名对象。 -/
theorem barrier_pair_iff_slice_absorb :
    ((∃ A : List Bool → Bool, OracleP A = OracleNP A) ∧
        (∃ B : List Bool → Bool, OracleP B ≠ OracleNP B)) ↔
      ((∃ A : List Bool → Bool, OracleNPSlice A ⊆ OracleP A) ∧
        (∃ B : List Bool → Bool, OracleP B ≠ OracleNP B)) := by
  rw [barrier_collapse_iff_slice_absorb]

/-! ## §5 公理自检 -/

#print axioms bgsOracle_separates
#print axioms barrier_separation_uncond
#print axioms barrier_collapse_iff_slice_absorb
#print axioms oracleP_eq_oracleNP_codeOracle2_of_middle
#print axioms oracleP_eq_oracleNP_codeOracle2_of_sliceGap_final
#print axioms barrier_pair_of_sliceGap
#print axioms barrier_pair_of_middle
#print axioms barrier_pair_of_collapse
#print axioms barrier_pair_iff_slice_absorb

end PvsNP
