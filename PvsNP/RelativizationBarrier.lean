/-
# S2-N65 · 相对化屏障：四问答 + 能证的那一半 + 缺口清单

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`。

## §1 四问（先读代码，答案在这）

**Q1. `OracleP` / `OracleNP` 定义在哪？**
* `OracleP` —— `PvsNP/Relativization.lean:115`：
  `{L | ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (p : ℕ[X]), ODecidesInTime M A L (fun n => p.eval n)}`。
  `OTM`（:31）是单带 `TM` + **只写查询缓冲** `buf` + 三个专用状态
  `ask` / `yes` / `no`；一步里若 `state = ask` 就调 oracle 一次（`buf` 清空、
  按答案进 `yes`/`no`），否则走普通一步并往 `buf` 追加一位（`OTM.ostep` / `OTM.plain`）。
  旧空间口径 `Cfg.space = left.length + 1 + right.length`（**不含 `buf`**）。
* `OracleNP` —— 同文件 `:141`：`OracleP A ∪ OracleNPSlice A`，其中
  `OracleNPSlice`（:127）是「x-无关切片」：`∃ W ∈ OracleP A, ∃ q : ℕ[X], ∀ x,
  x ∈ L ↔ ∃ y, y.length = q.eval x.length ∧ y ∈ W`。**证书在 `x` 外面被验证**；
  这是本工程的 NP 口径（`OracleNPPair`（:132）只作文档）。

**Q2. `codeOracle2` 是什么？对应哪个类？**
* 定义在 `PvsNP/CodeOracleRoute.lean:99`（`noncomputable`）：解码一个串
  `w = codeQuery s z S`（机器代码 + 输入 + **一元空间预算**）后回答
  `acceptsInSpace s.M z S`；不是这个形状的串一律 `false`。
* 于是它是一台**宇宙 PSPACE oracle**：一次查询自带「哪台机、什么输入、多少空间」。
  两个机检事实：（i）`codeQuery_budget_lt_length : S < |codeQuery s z S|`
  （预算被查询长度卡死 ⇒ 回答一条查询只需 `poly(|查询|)` 空间）；
  （ii）`PSPACE ⊆ OracleP codeOracle2` **无条件**
  （`CollapseExactD0Final:388` `pspace_subset_OracleP_unconditional_final`）。
  所以 `codeOracle2` 在本库里扮演 PSPACE 完全 oracle，且这一点不是假设。

**Q3. 库里有没有 `OracleP A ⊆ PSPACE` 或 `NP ⊆ PSPACE`？**
* `OracleP A ⊆ PSPACE`：**没有无条件版**。有的只有两条：
  `oracleP_subset_pspaceWithB (A) : OracleP A ⊆ PSPACEWithB A`（`PSPACEWithB.lean:332`，
  新口径 = `space + buf.length`，**无条件**），以及
  `pspaceWith_subset_pspace_of_spaceInterp : SpaceInterp A → PSPACEWith A ⊆ PSPACE`
  （`SpaceInterp.lean`；`spaceInterp_iff_subset` 证了它与 `SpaceInterp` **等价**）。
  旧口径的 `oracleP_subset_pspaceWith` 同样停在 `PSPACEWith A`。
  ⇒ 差的是一台**机器**（`SpaceInterp` / `SpaceInterpB`：有限状态通用空间模拟机），
  不是一条引理。
* `NP ⊆ PSPACE`：**库里完全没有**（`NP` 是验证器形式，`PSPACE` 是确定性空间；
  要证得「逐条枚举 `poly` 证书、复用同一块空间」，仓库里只有 `SliceSemBridge`
  的注释提到这条路及其 Savitch 依赖，没有代码）。

**Q4. `P^A ⊆ NP^A` 是什么形状？**
* `OracleMono.P_oracle_subset_NP_oracle (A) : OracleP A ⊆ OracleNP A`
  （`OracleMono.lean:125`），证明体 `fun _ h => Or.inl h` —— **定义级平凡**
  （`OracleNP` 定义里并了 `OracleP`）。另有 `Verifier.OracleP_subset_OracleNP` 同义。

## 本文件交付什么（诚实清单）

| 条目 | 状态 |
|---|---|
| §2.1 `testLang` 四条结构事实（长度封闭 / 命中即全层 / 单调 / 空 oracle）| ✅ 无条件 |
| §2.2 `oracleNP_eq_oracleP_iff_slice_subset`：坍缩 ⟺ 切片 ⊆ `P^A` | ✅ 无条件 |
| §2.2 `oracleNPSlice_subset_oracleP_of_sliceGap`：切片义务 + `PSPACE ⊆ P^A` ⇒ 切片 ⊆ `P^A` | ✅ 无条件（吃两条假设） |
| §2.2 `pspace_subset_OracleNP_codeOracle2`：`PSPACE ⊆ NP^{codeOracle2}` | ✅ 无条件 |
| §2.2 `oracleP_eq_oracleNP_codeOracle2_of_sliceGap` / `exists_collapse_of_sliceGap` | ✅ 无条件（吃一条假设） |
| §2.2 `not_sliceGapFor_codeOracle2_of_no_collapse`（逆否，钉「这就是全部缺口」）| ✅ 无条件 |
| §3 缺口清单 | 见文件尾 |

**重要更正（对着代码核过，卡里的背景已过时）**：
`∃B, P^B ≠ NP^B` **已经证完** —— `PvsNP/Verifier.lean:82 bgs_separation`，
走 `QueryDiag.exists_oracle_diag` + `enumTree` 对角化，无 `sorry`。
`testLang_mem_OracleNP : L_B ∈ NP^B` 也早在 `Verifier.lean:33`。
所以相对化屏障现在只差**第一部分** `∃A, P^A = NP^A`，且只差一格
`SliceGapFor codeOracle2`（§3 详述）。本文件不重复证已有的东西。
-/

import PvsNP.Verifier
import PvsNP.OracleMono
import PvsNP.CodeOracleRoute
import PvsNP.CollapseExactD0Final

namespace PvsNP

open Polynomial

/-! ## §2.1 BGS 测试语言 `L_B = {x | ∃ y, |y| = |x| ∧ y ∈ B}` 的结构事实

`testLang`（`Relativization.lean:119`）与「`L_B ∈ NP^B`」已有
（`Verifier.testLang_mem_OracleNPSlice` / `testLang_mem_OracleNP`）。
下面是第二部分用得到、但库里**没有**的四条结构事实。 -/

/-- `testLang B` **按长度封闭**：`x ∈ testLang B` 且 `|z| = |x|` ⇒ `z ∈ testLang B`。
（对角化里「把一个串塞进 `B`，整层 `{0,1}^n` 全进 `testLang B`」就靠这条。） -/
theorem testLang_length_closed {B : List Bool → Bool} {x : List Bool}
    (hx : x ∈ testLang B) {z : List Bool} (hz : z.length = x.length) : z ∈ testLang B := by
  obtain ⟨y, hy, hBy⟩ := hx
  exact ⟨y, by omega, hBy⟩

/-- **命中即全层**：`B y = true` ⇒ 所有与 `y` 同长的串都在 `testLang B` 里。
这是 BGS 对角化第二步的精确形状（把 `y` 放进 `B` 之后 `1^n` 必须进 `testLang B`）。 -/
theorem testLang_all_of_hits {B : List Bool → Bool} {y : List Bool} (hy : B y = true) :
    ∀ z : List Bool, z.length = y.length → z ∈ testLang B :=
  fun _ hz => ⟨y, hz.symm, hy⟩

/-- `testLang B` 对 oracle 单调：`B ⊆ B'`（逐点）⇒ `testLang B ⊆ testLang B'`。 -/
theorem testLang_mono {B B' : List Bool → Bool} (h : ∀ y : List Bool, B y = true → B' y = true) :
    testLang B ⊆ testLang B' := by
  rintro x ⟨y, hy, hBy⟩
  exact ⟨y, hy, h y hBy⟩

/-- 空 oracle ⇒ 空测试语言（对角化的「拒绝分支」：`B` 空时 `testLang B` 空）。 -/
theorem testLang_eq_empty_of_all_false {B : List Bool → Bool} (h : ∀ y : List Bool, B y = false) :
    testLang B = ∅ := by
  ext x
  constructor
  · rintro ⟨y, -, hBy⟩
    rw [h y] at hBy
    exact Bool.noConfusion hBy
  · intro hx
    exact absurd hx (by simp)

/-! ## §2.2 第一部分的精确缺口形状

`P^A = NP^A` 只差「切片掉进 `P^A`」这一格。下面把它变成可枚举的对象：
每个 `(j, q)` 一台机器（`SliceGapFor`，`TqbfRoute.lean:130`）。 -/

/-- **`P^A = NP^A` ⟺ `OracleNPSlice A ⊆ P^A`**（对任意 `A`，无条件）。
⇒：`OracleNPSlice A ⊆ OracleNP A = OracleP A`；
⇐：`OracleP A ⊆ OracleNP A` + 并集两项都在 `OracleP A` 里。 -/
theorem oracleNP_eq_oracleP_iff_slice_subset (A : List Bool → Bool) :
    OracleNP A = OracleP A ↔ OracleNPSlice A ⊆ OracleP A := by
  constructor
  · intro h L hL
    rw [← h]
    exact Or.inr hL
  · intro h
    refine Set.Subset.antisymm ?_ (P_oracle_subset_NP_oracle A)
    rintro L (hP | hS)
    · exact hP
    · exact h hS

/-- **切片义务 ⇒ 切片 ⊆ `P^A`（吃 `PSPACE ⊆ P^A`）**：
`SliceGapFor A` 把每个切片语言交给一台**不带 oracle** 的 `SpaceDecider`，
于是切片语言 ∈ `PSPACE`，再由 `PSPACE ⊆ P^A` 落进 `P^A`。
中间那步 `L = oracleSliceLang A j q` 用 `OracleP.exists_enum` 认机器编号
（与 `TqbfRoute.bgs_collapse_of_pspace_and_slice` 同一段推理，但结论是
「切片 ⊆ `P^A`」而不是整个相等）。 -/
theorem oracleNPSlice_subset_oracleP_of_sliceGap {A : List Bool → Bool}
    (hSlice : SliceGapFor A) (hPS : PSPACE ⊆ OracleP A) : OracleNPSlice A ⊆ OracleP A := by
  classical
  rintro L ⟨W, hW, q, hq⟩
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
  obtain ⟨s, hs⟩ := hSlice j q
  exact hPS ⟨s, fun x => (hs x).symm⟩

/-- **坍缩（吃两条假设）**：`SliceGapFor A` + `PSPACE ⊆ P^A` ⇒ `P^A = NP^A`。 -/
theorem oracleNP_eq_oracleP_of_sliceGap {A : List Bool → Bool}
    (hSlice : SliceGapFor A) (hPS : PSPACE ⊆ OracleP A) : OracleNP A = OracleP A :=
  (oracleNP_eq_oracleP_iff_slice_subset A).2
    (oracleNPSlice_subset_oracleP_of_sliceGap hSlice hPS)

/-- **BGS 第一部分的假设 `PSPACE ⊆ NP^A`，在 `A = codeOracle2` 上无条件成立**：
`PSPACE ⊆ P^{codeOracle2}`（`pspace_subset_OracleP_unconditional_final`）并进 `NP`。
（经典 BGS 正是用「PSPACE 完全 oracle」把 `NP^A` 顶进 `PSPACE`；这里是它的
「`⊆ NP`」那一半，不需要 `SpaceInterp`。） -/
theorem pspace_subset_OracleNP_codeOracle2 : PSPACE ⊆ OracleNP codeOracle2 :=
  fun _ hL => Or.inl (pspace_subset_OracleP_unconditional_final hL)

/-- **第一部分只剩一格**：`SliceGapFor codeOracle2` ⇒ `P^{codeOracle2} = NP^{codeOracle2}`。
`hPS` 那一头已无条件（`pspace_subset_OracleP_unconditional_final`）。 -/
theorem oracleP_eq_oracleNP_codeOracle2_of_sliceGap (h : SliceGapFor codeOracle2) :
    OracleP codeOracle2 = OracleNP codeOracle2 :=
  (oracleNP_eq_oracleP_of_sliceGap h pspace_subset_OracleP_unconditional_final).symm

/-- **`SliceGapFor codeOracle2` ⇒ `∃A, P^A = NP^A`**（BGS 第一部分，只吃这一条）。 -/
theorem exists_collapse_of_sliceGap (h : SliceGapFor codeOracle2) :
    ∃ A : List Bool → Bool, OracleP A = OracleNP A :=
  ⟨codeOracle2, oracleP_eq_oracleNP_codeOracle2_of_sliceGap h⟩

/-- 逆否形状：若对所有 `A` 都不坍缩，则 `SliceGapFor codeOracle2` 必假。
（这条只用来钉死「缺口就是它」，不是新内容。） -/
theorem not_sliceGapFor_codeOracle2_of_no_collapse
    (h : ∀ A : List Bool → Bool, OracleP A ≠ OracleNP A) : ¬ SliceGapFor codeOracle2 :=
  fun hS => h codeOracle2 (oracleP_eq_oracleNP_codeOracle2_of_sliceGap hS)

end PvsNP

/-! ## §3 缺口清单（大白话）

**先说结论：相对化屏障在库里只剩一半，而且卡里的背景已过时。**

* `∃B, P^B ≠ NP^B`：**已完成** —— `Verifier.bgs_separation`
  （`Verifier.lean:82`，`⟨bgsOracle, …⟩`，`bgsOracle := Classical.choose (exists_oracle_diag
  enumTree enumTree_depth_lt_two_pow)`）。硬内容在 `QueryDiag.exists_oracle_diag`
  （查询树模型的对角化，约 260 行：`exists_length_not_mem` 鸽笼 + `diagState_*` 冻结不变量），
  桥在 `Enumeration.enumTree` + `enumTree_depth_lt_two_pow`（`unfold_depth` 一步）。
  所以第二条**不需要新行数**；本文件只在 §2.1 补了它用得到、库里没有的四条结构事实。
* `∃A, P^A = NP^A`：**未完成，只差一格** `SliceGapFor codeOracle2`
  （`TqbfRoute.lean:130`）：对每个 `(j, q)` 要给一台**不带 oracle** 的 `SpaceDecider`
  判定切片语言 `{x | ∃ y, |y| = q(|x|) ∧ 第 j 台相对机用 A 接受 y}` ——
  也就是把 oracle 查询**内联**成实算，整体只能烧 `|x|^{固定次数}` 空间。
  有了它，`PSPACE ⊆ P^{codeOracle2}`（已证）+ 本文件
  `oracleP_eq_oracleNP_codeOracle2_of_sliceGap` ⇒ 坍缩。

**为什么这格难，以及为什么 `codeOracle2` 是对的路**：
* `L239` 已机检地否掉了朴素版：`upspaceOracle` 里 `d_i` 无上界
  （`exists_spaceDecider_degree_gt` + `no_uniform_degree_bound`）⇒ 回答查询要的空间
  不是任何单一 `poly` ⇒ 切片不在 `PSPACE` ⇒ 旧路不是「接线」而是语义假；
* `codeOracle2` 的优势只有一条：查询**自带预算** `S`，且
  `codeQuery_budget_lt_length : S < |w|` ⇒ 内联所需空间被查询长度卡死。

**库里还缺什么（三条，都在机器层）**：
1. `codeQuery` 的**解码机**（打印机线 L257–L284 已有一半）；
2. 一台**有界空间的通用模拟机**：给定「机器代码 + 输入 + 预算 `S`」，用
   `poly(|查询串|)` 空间跑完（要单步前进 + 存档，不能重跑整条轨迹）；
3. 证书枚举循环 + 峰值空间记账 `n^d + d`（`SpaceInterp.interp_space_le` / `Growth`）。

**估行数 600–1200**，依据：
* 最接近的装配件 `InterpBSeg2Assemble`（约 350 行）+ `SpaceInterp`（约 560 行）
  都**停在通用模拟机之前**，所以模拟机本身要从头写；
* `InlineSimSpec` 从 L100 追到 L300（约 40 份 `NOTES_L*`）仍未落地 —— 这台机器是
  反复出现的唯一卡点；
* 其中解码部分可复用，估 200–300 行；模拟机 + 枚举 + 记账 400–900 行。

**第二部分如果要从头做（当前不需要）要多少**：`exists_oracle_diag` 已扛掉全部组合内容、
`unfold_depth`/`unfold_eval`/`poly_lt_two_pow_infinitely_often` 都现成，剩下的只是
索引解码（`enumDecider_surjective` 已给）+ 约 100 行接线 ⇒ 300–600 行。
**实际情况是 0 行：`bgs_separation` 已经在库里了。** -/
#print axioms PvsNP.testLang_length_closed
#print axioms PvsNP.testLang_all_of_hits
#print axioms PvsNP.testLang_mono
#print axioms PvsNP.testLang_eq_empty_of_all_false
#print axioms PvsNP.oracleNP_eq_oracleP_iff_slice_subset
#print axioms PvsNP.oracleNPSlice_subset_oracleP_of_sliceGap
#print axioms PvsNP.oracleNP_eq_oracleP_of_sliceGap
#print axioms PvsNP.pspace_subset_OracleNP_codeOracle2
#print axioms PvsNP.oracleP_eq_oracleNP_codeOracle2_of_sliceGap
#print axioms PvsNP.exists_collapse_of_sliceGap
#print axioms PvsNP.not_sliceGapFor_codeOracle2_of_no_collapse
#print axioms PvsNP.pspace_subset_OracleP_unconditional_final
#print axioms PvsNP.bgs_separation
