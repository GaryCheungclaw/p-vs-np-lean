import PvsNP.SpaceEnum
import PvsNP.TagDecide
import PvsNP.CollapseAssembly

/-!
# 方案三：把 oracle 的空间指数**限死**（`boundedOracle D`）

`upspaceOracle` 的麻烦（见 `../pvsnp/TARGET_BGS.md` 15:0x 那节）：
它按编号 `i` 的空间指数 `d_i` 跑 `acceptsInSpace m_i z (|z|^{d_i} + d_i)`，
而 `d_i` 关于 `i` **无界**（`spaceDeciderOf_d_unbounded`）。查询串只有 poly 长、
能问到的 `i` 也只到 poly，但这些 `i` 上的 `d_i` 没有统一多项式界 —— 于是
「回答查询」可能要 `|z|^{d_i}` 空间，不是 poly。

本文件试的方案：**把指数截到常数 `D`**。

    boundedOracle D w =
      match tagDecode w with
      | none => false
      | some (i, x) => if d_i ≤ D then acceptsInSpace m_i x (|x|^D + D) else false

`D` 是**定理里的固定参数**（对全称量化在语言之前），不是查询的一部分，也不随 `|x|` 变。
这样回答任何查询只需 `|w|^D + D` 空间 —— 关于 `|w|` 是**固定次数**的多项式。

## 本文件证到什么（都不带 sorry / 新 axiom）

* `boundedOracle_tag_iff`：`tagEncode i x` 上的取值判据
  `= true ↔ d_i ≤ D ∧ acceptsInSpace m_i x (|x|^D + D) = true`。
* `boundedOracle_high_d` / `spaceLangBD_eq_empty_of_high_d`：
  **指数超界 = 永远答 false**（该编号对应的 tag 语言是空集）。
* `spaceLangBD_mem_OracleP`：`{x | boundedOracle D (tagEncode i x) = true} ∈ P^{A_D}`
  —— 直接吃现成的 `tagQueryOTM_decides_oracle`，**不需要解释器**。
* `PSPACED_subset_OracleP`：让 `PSPACED D` = 「存在 `d ≤ D` 的判定机、界 `|x|^D + D`」，
  则 `PSPACED D ⊆ P^{A_D}`。这是方案三**真正**给出的正结果。
* `PSPACED_subset_PSPACE`：`PSPACED D ⊆ PSPACE`（把 `d` 换成 `D` 就对上 `PSPACE` 的口径）。
  → 三明治：`PSPACED D ⊆ PSPACE ∩ P^{A_D}`。
* `boundedOracleD_bound_le`：查询串上界定位 —— 答案只用到 `|w|^D + D` 的空间。
* `boundedOracle_collapse_of_hyp`：把「还差什么」写死成两条显式假设
  （`PSPACE ⊆ P^{A_D}` 与 `NP^{A_D} ⊆ PSPACE`），合起来才给 `∃ A, P^A = NP^A`。

## 没证到什么（诚实）

* `PSPACE ⊆ OracleP (boundedOracle D)`：**证不出来，而且方向上是错的**（见文末讨论）。
* `OracleNP (boundedOracle D) ⊆ PSPACE`：要「带 oracle 的多项式时间机 → 多项式空间机」
  这一步，缺 oracle-TM 通用解释器（`SpaceEnum` 那层只解决「编号 ↦ 表」可计算，
  没解决「跑起来」）。见 `../pvsnp/notes_option3_boundedD.md`。

判据：`lake build` 绿、零 sorry、零新 axiom。
-/

namespace PvsNP

open Polynomial

/-! ## 1. 定义 -/

/-- 方案三的 oracle：只有 `d_i ≤ D` 的编号才答，且按**固定**指数 `D` 跑。
`D` 是外部固定参数（全称于语言之前），不来自查询。 -/
def boundedOracle (D : ℕ) (w : List Bool) : Bool :=
  match tagDecode w with
  | none => false
  | some (i, x) =>
      if (spaceDeciderOf i).d ≤ D then
        acceptsInSpace (spaceDeciderOf i).M x (x.length ^ D + D)
      else false

/-- `tagEncode i x` 上的展开式（`if` 保留）。 -/
theorem boundedOracle_tag (D i : ℕ) (x : List Bool) :
    boundedOracle D (tagEncode i x) =
      (if (spaceDeciderOf i).d ≤ D then
        acceptsInSpace (spaceDeciderOf i).M x (x.length ^ D + D)
      else false) := by
  simp [boundedOracle, tagDecode_tagEncode]

/-- **取值判据**：`tagEncode i x` 上为真 ⟺ 指数没超 `D` 且按 `D` 次方跑接受。 -/
theorem boundedOracle_tag_iff (D i : ℕ) (x : List Bool) :
    boundedOracle D (tagEncode i x) = true ↔
      (spaceDeciderOf i).d ≤ D ∧
        acceptsInSpace (spaceDeciderOf i).M x (x.length ^ D + D) = true := by
  rw [boundedOracle_tag]
  by_cases h : (spaceDeciderOf i).d ≤ D
  · simp [h]
  · simp [h]

/-- 非 tag 的串恒答 false。 -/
theorem boundedOracle_of_decode_none (D : ℕ) {w : List Bool} (h : tagDecode w = none) :
    boundedOracle D w = false := by
  simp [boundedOracle, h]

/-! ## 2. 超界编号：永远答 false -/

/-- 指数超 `D` 的编号，其 tag 上的答案恒为 `false`。 -/
theorem boundedOracle_high_d {D i : ℕ} (h : D < (spaceDeciderOf i).d) (x : List Bool) :
    boundedOracle D (tagEncode i x) = false := by
  rw [boundedOracle_tag]
  have hle : ¬ ((spaceDeciderOf i).d ≤ D) := by omega
  simp [hle]

/-! ## 3. 每个 tag 语言都在 `P^{A_D}` 里（不需要解释器） -/

/-- 第 `i` 个 tag 在 `boundedOracle D` 下对应的语言。 -/
def spaceLangBD (D i : ℕ) : Language :=
  {x | boundedOracle D (tagEncode i x) = true}

/-- 展开：超界就是空集，否则是 `|x|^D + D` 空间那台机的语言。 -/
theorem spaceLangBD_eq (D i : ℕ) :
    spaceLangBD D i =
      {x | (spaceDeciderOf i).d ≤ D ∧
        acceptsInSpace (spaceDeciderOf i).M x (x.length ^ D + D) = true} := by
  ext x
  simp [spaceLangBD, boundedOracle_tag_iff]

/-- 超界编号的 tag 语言是空集。 -/
theorem spaceLangBD_eq_empty_of_high_d {D i : ℕ} (h : D < (spaceDeciderOf i).d) :
    spaceLangBD D i = ∅ := by
  ext x
  simp [spaceLangBD, boundedOracle_high_d h]

/-- **正结果**：`{x | A_D (tagEncode i x) = true} ∈ P^{A_D}`。
只用现成的 `tagQueryOTM_decides_oracle`（对任意 oracle 都成立），
所以方案三在这一支上**不欠任何基础设施**。 -/
theorem spaceLangBD_mem_OracleP (D i : ℕ) :
    spaceLangBD D i ∈ OracleP (boundedOracle D) := by
  refine ⟨i + 6, 3, tagQueryOTM i, X + C (i + 4), ?_⟩
  intro x
  have h := tagQueryOTM_decides_oracle i (boundedOracle D) x
  simpa [spaceLangBD, eval_add, eval_X, eval_C, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    using h

/-! ## 4. `D` 次方那一层空间类：在 `PSPACE` 里、也在 `P^{A_D}` 里 -/

/-- 「存在 `d ≤ D` 的判定机，界 `|x|^D + D`」。这是方案三实际覆盖的空间类。 -/
def PSPACED (D : ℕ) : Set Language :=
  {L | ∃ s : SpaceDecider, s.d ≤ D ∧
    ∀ x, x ∈ L ↔ acceptsInSpace s.M x (x.length ^ D + D) = true}

/-- 它是 `PSPACE` 的子集（把判定机的 `d` 换成 `D`，界正好是 `|x|^D + D`）。 -/
theorem PSPACED_subset_PSPACE (D : ℕ) : PSPACED D ⊆ PSPACE := by
  rintro _L ⟨s, -, hL⟩
  exact ⟨⟨s.k, s.m, s.M, D⟩, hL⟩

/-- 它也在 `P^{A_D}` 里：取该判定机在 `spaceDeciderOf` 里的编号即可。 -/
theorem PSPACED_subset_OracleP (D : ℕ) : PSPACED D ⊆ OracleP (boundedOracle D) := by
  rintro L ⟨s, hd, hL⟩
  have hmem := spaceLangBD_mem_OracleP D (spaceDeciderCode s)
  have hi : spaceDeciderOf (spaceDeciderCode s) = s := spaceDeciderOf_code s
  have hset : L = spaceLangBD D (spaceDeciderCode s) := by
    ext x
    rw [spaceLangBD_eq, Set.mem_ofPred_eq, hi]
    exact ⟨fun hx => ⟨hd, (hL x).mp hx⟩, fun h => (hL x).mpr h.2⟩
  rw [hset]
  exact hmem

/-- **三明治**：`D` 次方空间类同时落在 `PSPACE` 和 `P^{A_D}` 里。 -/
theorem PSPACED_subset_PSPACE_and_OracleP (D : ℕ) :
    PSPACED D ⊆ PSPACE ∩ OracleP (boundedOracle D) :=
  fun _ hL => ⟨PSPACED_subset_PSPACE D hL, PSPACED_subset_OracleP D hL⟩

/-! ## 5. 空间账：答案只用到 `|w|^D + D` -/

/-- tag 解出来的内层长度不超过查询串长，所以 `D` 次方的预算被 `|w|^D + D` 卡住。 -/
theorem boundedOracleD_bound_le (D : ℕ) {w : List Bool} {i : ℕ} {x : List Bool}
    (h : tagDecode w = some (i, x)) :
    x.length ^ D + D ≤ w.length ^ D + D := by
  have hin := tagDecode_inner_le h
  exact Nat.add_le_add_right (Nat.pow_le_pow_left hin D) D

/-! ## 6. 把「还差两条假设」写死 -/

/-- 方案三要凑出 `∃ A, P^A = NP^A`，只需要这两条；本文件只交了左边那条的一半。 -/
theorem boundedOracle_collapse_of_hyp (D : ℕ)
    (hPSPACE : PSPACE ⊆ OracleP (boundedOracle D))
    (hNP : OracleNP (boundedOracle D) ⊆ PSPACE) :
    ∃ A, OracleP A = OracleNP A :=
  ⟨boundedOracle D, oracleP_eq_oracleNP_of_pspace hPSPACE hNP⟩

/-- 超界编号的存在性（方案三覆盖不到的那部分机器永远在）。 -/
theorem exists_high_d (D : ℕ) : ∃ i : ℕ, D < (spaceDeciderOf i).d :=
  spaceDeciderOf_d_unbounded D

/-! ## 7. 关键副作用：`PSPACE` 里本来就有任意高次的机器 -/

/-- 第 `i` 台枚举机（按它**自己的**指数 `d_i`）的语言仍在 `PSPACE` 里。
这就是「固定 `D` 盖不住 `PSPACE`」的形式内核：`PSPACE` 的成员横跨**所有**次数。 -/
theorem spaceLangC_mem_PSPACE (i : ℕ) : spaceLangC i ∈ PSPACE :=
  ⟨spaceDeciderOf i, fun _ => Iff.rfl⟩

/-- 经典枚举机版本。 -/
theorem spaceLang_mem_PSPACE (i : ℕ) : spaceLang i ∈ PSPACE :=
  ⟨enumSpaceDecider i, fun _ => Iff.rfl⟩

/-- **任何** `D` 都能找到一个「`PSPACE` 里、但指数超过 `D`」的语言。
注意这**不是**「它不在 `PSPACED D`」的证明（那要空间层次定理），只是一个警示。 -/
theorem exists_high_degree_mem_PSPACE (D : ℕ) :
    ∃ i : ℕ, D < (spaceDeciderOf i).d ∧ spaceLangC i ∈ PSPACE :=
  let ⟨i, hi⟩ := exists_high_d D
  ⟨i, hi, spaceLangC_mem_PSPACE i⟩

/-- 于是：**任何** `D` 都有一批编号不在 `A_D` 的射程内（它们的 tag 答 false）。 -/
theorem exists_boundedOracle_blind_spot (D : ℕ) :
    ∃ i : ℕ, ∃ x : List Bool,
      D < (spaceDeciderOf i).d ∧ boundedOracle D (tagEncode i x) = false := by
  obtain ⟨i, hi⟩ := exists_high_d D
  exact ⟨i, [], hi, boundedOracle_high_d hi []⟩

end PvsNP

#print axioms PvsNP.boundedOracle_tag
#print axioms PvsNP.boundedOracle_tag_iff
#print axioms PvsNP.boundedOracle_of_decode_none
#print axioms PvsNP.boundedOracle_high_d
#print axioms PvsNP.spaceLangBD_eq
#print axioms PvsNP.spaceLangBD_eq_empty_of_high_d
#print axioms PvsNP.spaceLangBD_mem_OracleP
#print axioms PvsNP.PSPACED_subset_PSPACE
#print axioms PvsNP.PSPACED_subset_OracleP
#print axioms PvsNP.PSPACED_subset_PSPACE_and_OracleP
#print axioms PvsNP.boundedOracleD_bound_le
#print axioms PvsNP.boundedOracle_collapse_of_hyp
#print axioms PvsNP.spaceLangC_mem_PSPACE
#print axioms PvsNP.spaceLang_mem_PSPACE
#print axioms PvsNP.exists_high_degree_mem_PSPACE
#print axioms PvsNP.exists_boundedOracle_blind_spot
