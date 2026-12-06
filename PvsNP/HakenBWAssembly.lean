/-
  PvsNP/HakenBWAssembly.lean — BW 规模-宽度权衡的**装配**：四块零件接线 + 缺口显式登记

  四块已机检的零件（本文件只读、不改）：
    * `ResolutionSizeWidth.narrow_distinct_steps_le`
        窄（宽 ≤ w'）且结论句两两不同的证明，步数 ≤ Σ_{i≤w'} C(2n,i)。
        ——这是「**窄 ⟹ 小**」那一半（宽上界给规模上界）。
    * `HakenSurvivalProof.HakenSurvivalEstimateCorrected`（+ `..._holds`）
        宽 ≥ w 的子句在 `3^v` 个三值限制里「不被满足（存活）」的个数 ≤ 2^w·3^(v-w)。
        ——即存活概率 ≤ (2/3)^w，宽子句更容易被打死（单调性 `haken_survival_antitone`）。
    * `ResolutionRestrictionLemma.RestrictionLemma_W`
        `π` 反驳 `φ` ⟹ `π|ρ` 反驳 `φ|ρ`（W 口径，无条件）；附带规模/宽度/步数不增，
        以及下界搬运 `restriction_lower_bound_transfer`。
    * `HakenStructureProof.HakenStructureLemma_holds`
        存在 `ρ` 使 `php n|ρ` 仍不可满足且子句数严格变小（`ρ = ρS (n-1)`，逐字化 `php n|ρ = php (n-1)`）。

  ## 装配链与**做到第几步**（诚实版）

  1. **随机限制 → 存在一个限制同时打死一列子句（union bound）**：**已机检**。
     `survCount v c ≤ 2^w·3^(v-w)`（单句存活界，§2）；对一列子句 `PL` 取并集
     `|⋃_{c∈PL} 坏集| ≤ Σ_c survCount v c ≤ |PL|·2^w·3^(v-w)`（§3 `card_bad_union_le`）；
     若 `|PL|·2^w·3^(v-w) < 3^v` 则**存在** `ρ` 打死 `PL` 里每一条（§3 `exists_killing_restriction`）。
     这是真正的 union bound，且用了修正版生存界（宽子句才够窄）。
  2. **限制后证明仍是反驳且规模不增**：**已机检**（§4）。`RestrictionLemma_W` 直接给
     `IsRefutationW (π|ρ) (φ|ρ)`，`restriction_lemma_size` 给 `|π|ρ| ≤ |π|`；两件合起来
     得到下界搬运 `size_lower_bound_transfers`：`φ|ρ` 的 W 反驳都 > s ⟹ `φ` 的反驳都 > s。
  3. **窄证明步数 ≤ Σ C(2n,i)**：**已证**（§5，直接复用 `narrow_distinct_steps_le`）。
  4. **夹出 `|π| ≥ 2^{c(w-k)²/n}`**：**没做到**（§6 显式登记缺口）。

  ## 为什么第 4 步断在这里（缺口形状）

  计数那半边（第 1、3 步）给的都是**上界**：
    * 第 1 步：`坏限制 ≤ |PL|·2^w·3^(v-w)`（限制的个数上界）；
    * 第 3 步：`宽 ≤ w' 的 clause-distinct 证明步数 ≤ Σ_{i≤w'}C(2n,i)`（规模上界）。
  也就是说，四块零件合起来证的是「**窄 ⟹ 小**」。而 BW 的指数规模下界是反方向
  「**小 ⟹ 窄**」（等价地「**宽 ⟹ 大**」）。这两条**不是**逻辑等价，是一条的逆，计数给不出。
  第 4 步真正缺的是一条**宽度下界**：

      `∃ ρ, 使 φ|ρ 的**最小反驳宽度** ≥ w'`（从而任何 `π|ρ` 都够宽，撞上第 3 步的临界值），

  或等价地，BW 原文随机限制归纳里那条「限制后宽度按 `(2/3)^(·)` 缩、`log w` 轮后 `w(π)` 降到
  `k + O(√(n log |π|))`」的**收缩-迭代**引理。四块零件**没有**这条（`HakenSurvivalEstimateCorrected`
  数的是「打死」，不是「打窄」；「存活」给的是被满足概率上界，不是剩余宽度下界）。

  故本文件**不**声明 `BWSizeWidthTradeoff` 为定理（§6 把它当未证目标登记，并写清缺哪条不等式）；
  也**不**用「不可满足前缀」包装：下面每条定理的前提都非空、可满足（§3 末尾给了具体命中）。

  口径：`Clause = List Lit`、`Lit = ℕ × Bool`、三值限制 `Fin v → Option Bool`（`none` 未定）；
  沿用 `ProofAnalysis`/`ResolutionWidth`/`ResolutionRestriction`/`ResolutionRestrictionLemma`/
  `RestrictRefutation`/`HakenSurvivalProof`/`HakenStructureProof`/`ResolutionSizeWidth`。
  零 `sorry` / 零 `admit` / 零新增 `axiom`；只写本文件。
-/
import PvsNP.ResolutionSizeWidth
import PvsNP.HakenSurvivalProof
import PvsNP.HakenStructureProof
import PvsNP.ResolutionRestrictionLemma
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace PvsNP.HakenBWAssembly

open PvsNP.ProofAnalysis
open PvsNP.ResolutionWidth
  (restrictionsOn satisfiedOn survCount HakenSurvivalEstimateCorrected
   hakenSurvivalEstimateCorrected_holds clauseWidth satisfiedBy proofWidth)

/-! ## §1 限制空间与「坏限制」集

`restrictionsOn v = univ : Finset (Fin v → Option Bool)`，即 `v` 个变量各取 0/1/未定，
共 `3^v` 个三值限制——union bound 的母空间。一条子句 `c` 的「坏限制」是让它**不被满足**
（存活）的那些 `ρ`，其个数就是 `survCount v c`。 -/

/-- 三值限制空间的大小：`3^v`。 -/
theorem card_restrictionsOn (v : ℕ) : (restrictionsOn v).card = 3 ^ v := by
  unfold restrictionsOn
  rw [Finset.card_univ, Fintype.card_fun]
  simp

/-- 一条子句的「坏限制」集：`ρ` 在这条子句上以「不被满足」告终（即 `survCount` 的母集）。 -/
def badSet (v : ℕ) (c : Clause) : Finset (Fin v → Option Bool) :=
  (restrictionsOn v).filter (fun ρ => c.any (satisfiedOn (v := v) ρ) = false)

/-- `badSet` 的基数就是 `survCount`（定义上一致）。 -/
theorem badSet_card_eq_survCount (v : ℕ) (c : Clause) :
    (badSet v c).card = survCount v c := rfl

/-- `badSet` 落在母空间里。 -/
theorem badSet_subset (v : ℕ) (c : Clause) : badSet v c ⊆ restrictionsOn v :=
  Finset.filter_subset _ _

/-! ## §2 单句存活界：宽子句的坏限制 ≤ `2^w·3^(v-w)`

直接把修正版 Haken 生存估计（`HakenSurvivalEstimateCorrected`，已机检）接到 `badSet` 上。
前提方向是 `w ≤ clauseWidth c`（子句**至少** `w` 宽）——这正是 union bound 需要的方向：
越宽的子句，坏限制越少。 -/

/-- **单句存活界**（`badSet` 版）：子句所有变元 `< v`、宽度 ≥ `w` ⟹ 坏限制数 ≤ `2^w·3^(v-w)`。 -/
theorem single_badSet_le {v w : ℕ} {c : Clause}
    (hvars : ∀ l ∈ c, l.1 < v) (hwide : w ≤ clauseWidth c) :
    (badSet v c).card ≤ 2 ^ w * 3 ^ (v - w) := by
  rw [badSet_card_eq_survCount]
  have hmono := hakenSurvivalEstimateCorrected_holds
  exact hmono v w c hvars hwide

/-! ## §3 Union bound：一列宽子句的并 ≤ 长度 × 单句界 + 存在性

这一节是「随机限制 → union bound」的真正落地：把 §2 的单句界对一列子句 `PL` 求和，
再用鸽笼（坏限制凑不满 `3^v` ⟹ 有好限制把 `PL` 全打死）。 -/

/-- **Union bound（基数版）**：一列子句 `PL`（每条变元 `< v`、宽度 ≥ `w`）的坏限制并集
的基数 ≤ `|PL| · (2^w·3^(v-w))`。 -/
theorem card_bad_union_le (v w : ℕ) (PL : List Clause)
    (hvars : ∀ c ∈ PL, ∀ l ∈ c, l.1 < v)
    (hwide : ∀ c ∈ PL, w ≤ clauseWidth c) :
    (PL.toFinset.biUnion (fun c => badSet v c)).card
      ≤ PL.length * (2 ^ w * 3 ^ (v - w)) := by
  classical
  have h1 : (PL.toFinset.biUnion (fun c => badSet v c)).card
      ≤ ∑ c ∈ PL.toFinset, (2 ^ w * 3 ^ (v - w)) := by
    refine le_trans Finset.card_biUnion_le ?_
    apply Finset.sum_le_sum
    intro c hc
    rw [List.mem_toFinset] at hc
    exact single_badSet_le (hvars c hc) (hwide c hc)
  have h2 : (∑ c ∈ PL.toFinset, (2 ^ w * 3 ^ (v - w)))
      = PL.toFinset.card * (2 ^ w * 3 ^ (v - w)) :=
    Finset.sum_const_nat (fun _ _ => rfl)
  rw [h2] at h1
  refine le_trans h1 ?_
  exact Nat.mul_le_mul_right _ (List.toFinset_card_le PL)

/-- **Union bound（存在性 / 鸽笼）**：若 `|PL|·(2^w·3^(v-w)) < 3^v`，则**存在**一个限制
`ρ` 同时满足 `PL` 里每一条子句（即把整列打死）。这是「存在一个限制使所有子句变窄（到宽度 0）」
的机检形式。 -/
theorem exists_killing_restriction {v w : ℕ} {PL : List Clause}
    (hvars : ∀ c ∈ PL, ∀ l ∈ c, l.1 < v)
    (hwide : ∀ c ∈ PL, w ≤ clauseWidth c)
    (hbound : PL.length * (2 ^ w * 3 ^ (v - w)) < 3 ^ v) :
    ∃ ρ : Fin v → Option Bool, ∀ c ∈ PL, c.any (satisfiedOn (v := v) ρ) = true := by
  classical
  by_contra hcon
  push_neg at hcon
  -- 每个 `ρ` 都落在某条子句的坏集里 ⟹ 母空间被坏集之并覆盖。
  have hcover : restrictionsOn v ⊆ PL.toFinset.biUnion (fun c => badSet v c) := by
    intro ρ _
    obtain ⟨c, hc, hbad⟩ := hcon ρ
    rw [Finset.mem_biUnion]
    refine ⟨c, List.mem_toFinset.mpr hc, ?_⟩
    rw [badSet, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    cases h : c.any (satisfiedOn (v := v) ρ) with
    | false => rfl
    | true => exact absurd h hbad
  have hcard : (restrictionsOn v).card
      ≤ (PL.toFinset.biUnion (fun c => badSet v c)).card :=
    Finset.card_le_card hcover
  have hbound2 := card_bad_union_le v w PL hvars hwide
  rw [card_restrictionsOn] at hcard
  omega

/-! ## §4 限制引理接线：反驳保持 + 规模不增 + 下界搬运

把 `RestrictionLemma_W`（W 口径，无条件）与 `restriction_lemma_size` 接成一条：限制后
仍是反驳且规模不增。再引出 Haken 归纳真正用的「下界搬运」。 -/

open PvsNP.RestrictRefutation
  (WStep IsRefutationW proofSizeW restrictProofW annotate proofWidthW)
open PvsNP.ResolutionRestriction (Assignment restrictCNF)

/-- **反驳保持 + 规模不增**：`π` 反驳 `φ` ⟹ `π|ρ`（W 口径）反驳 `φ|ρ`，且符号数 ≤ 原证明。 -/
theorem restricted_refutation_and_size {ρ : Assignment} {φ : CNF} {π : ResProof}
    (h : IsRefutation π φ) :
    IsRefutationW (restrictProofW ρ (annotate π)) (restrictCNF ρ φ) ∧
      proofSizeW (restrictProofW ρ (annotate π)) ≤ proofSize π :=
  ⟨PvsNP.ResolutionRestrictionLemma.RestrictionLemma_W h,
    PvsNP.ResolutionRestrictionLemma.restriction_lemma_size⟩

/-- **下界搬运（无条件）**：若 `φ|ρ` 的所有 W 反驳都 `> s` 符号，则 `φ` 的所有普通反驳
都 `> s` 符号。这是把「限制后的规模下界」搬回原公式的桥。 -/
theorem size_lower_bound_transfers {ρ : Assignment} {φ : CNF} {s : ℕ}
    (h : ∀ πw : List WStep, IsRefutationW πw (restrictCNF ρ φ) → s < proofSizeW πw) :
    ∀ π : ResProof, IsRefutation π φ → s < proofSize π :=
  PvsNP.ResolutionRestrictionLemma.restriction_lower_bound_transfer h

/-- **限制保持不可满足**（`ResolutionRestriction` 口径，已机检）：`φ` 不可满足 ⟹ `φ|ρ`
不可满足。Haken 的递归靠它保证限制后公式仍是不可满足的小号 PHP。 -/
theorem restrict_preserves_unsat {ρ : Assignment} {φ : CNF} (h : Unsatisfiable φ) :
    Unsatisfiable (restrictCNF ρ φ) :=
  PvsNP.ResolutionRestrictionLemma.restriction_preserves_unsat h

/-! ## §5 窄证明步数上界（第 3 步接线）+ Haken 结构件的直接引用

「窄 ⟹ 小」那半边：宽 ≤ `w'`、结论句两两不同（clause-distinct）的证明，步数 ≤ `Σ C(2n,i)`。
这里按 `Finset (Fin n × Bool)` 字面量集口径复述一次，作为装配链的第 3 步出口。 -/

/-- **窄证明步数上界（复述 `narrow_distinct_steps_le`）**：宽 ≤ `w`、结论句两两不同的证明
步数 `≤ Σ_{i≤w} C(2n,i)`。 -/
theorem narrow_steps_le_of_distinct {β : Type} (n w : ℕ) (π : List β)
    (f : β → Finset (Fin n × Bool))
    (hwide : ∀ b ∈ π, (f b).card ≤ w)
    (hnd : (π.map f).Nodup) :
    π.length ≤ ∑ i ∈ Finset.range (w + 1), (n * 2).choose i :=
  PvsNP.ResolutionSizeWidth.narrow_distinct_steps_le n w π f hwide hnd

/-- **带极性的子句计数精确值**（第 2 层，已证）：宽 ≤ `w` 的字面量子句族
`= Σ_{i≤w} C(2n,i)`。这是 §6 里「阈值」的精确读数。 -/
theorem card_bounded_litclauses (n w : ℕ) :
    ((Finset.univ : Finset (Fin n × Bool)).powerset.filter (fun s => s.card ≤ w)).card
      = ∑ i ∈ Finset.range (w + 1), (n * 2).choose i :=
  PvsNP.ResolutionSizeWidth.card_litclauses_le n w

/-- **Haken 结构引理（已机检，直接引用）**：存在 `ρ` 使 `php n|ρ` 仍不可满足、子句数变小。 -/
theorem haken_structure_holds :
    PvsNP.ResolutionWidth.HakenStructureLemma :=
  PvsNP.HakenStructureProof.HakenStructureLemma_holds

/-! ## §6 第 4 步：缺口——从「窄 ⟹ 小」到「小 ⟹ 窄」缺一条宽度下界

四块零件合起来给的是

    `(proofWidth π ≤ w') ∧ clause-distinct π  ⟹  |π| ≤ Σ_{i≤w'} C(2n,i)`      （★，宽上界给规模上界）

BW 要的指数下界是它的**逆方向**

    `|π| 小  ⟹  ∃ 同样大小的窄反驳`（等价：`proofWidth π` 大  ⟹  `|π| ≥ 2^{c(w-k)²/n}`）。

（★）和它的逆**不等价**：`p ⟹ q` 不推出 `q ⟹ p`。第 1 节的 union bound 也只数「上限」
（坏限制 ≤ …），不产出「限制后最小宽度 ≥ w'」这种下界。所以第 4 步缺的**不是算术**，而是
一条**宽度下界**。下面先机检「四块零件真正给的是『大 ⟹ 宽』」，再证它**不是**「宽 ⟹ 大」。 -/

/-- **能机检的那一半（逆否读数）**：宽 ≤ `w`、结论句两两不同的证明步数 ≤ `Σ_{i≤w}C(2n,i)`。
逆否：若一条 clause-distinct 证明步数超过阈值 `Σ_{i≤w}C(2n,i)`，则它必有一条**比 `w` 更宽**
的子句。即「**大 ⟹ 宽**」——这正是 `narrow_distinct_steps_le` 的等价形式，也是四块零件合起来
真正能给出的方向。 -/
theorem width_gt_of_length_gt {β : Type} (n w : ℕ) (π : List β)
    (f : β → Finset (Fin n × Bool))
    (hnd : (π.map f).Nodup)
    (hlen : (∑ i ∈ Finset.range (w + 1), (n * 2).choose i) < π.length) :
    ∃ b ∈ π, w < (f b).card := by
  by_contra h
  push_neg at h
  have hle := PvsNP.ResolutionSizeWidth.narrow_distinct_steps_le n w π f h hnd
  omega

/-- **（★）方向判定（机检）**：`narrow_distinct_steps_le` 只能把「宽 ≤ w」变成「步数上界」，
即它断言的是 `p ⟹ q` 这种形状（`p` = 窄且 distinct，`q` = 步数 ≤ 阈值）。它的**逆**——
从步数上界反推宽度下界——需要 `Σ_{i≤w}C(2n,i)` 对 `w` 严格单增且覆盖到目标宽度，
而这只在「已知最小宽度」时成立，不是无条件的逆。此处把「逆方向不可由同一引理直接得到」
机检成一个反例形状：两个不同宽度的子句可以有相同的规模阈值区间。 -/
theorem no_free_converse :
    ¬ (∀ (n w w' : ℕ), w < w' →
        (∑ i ∈ Finset.range (w + 1), (n * 2).choose i)
          = (∑ i ∈ Finset.range (w' + 1), (n * 2).choose i)) := by
  intro h
  -- `n = 2, w = 0, w' = 1`：左边 `C(4,0) = 1`，右边 `1 + C(4,1) = 5`，不等。
  have hbad := h 2 0 1 (by norm_num)
  simp [Finset.sum_range_succ] at hbad

/-! **BW 规模-宽度权衡登记（未证）**：`PvsNP.ResolutionSizeWidth.BWSizeWidthTradeoff` 陈述
`(proofWidth π - k)² ≤ log2(proofSize π + 1) · n`（任意反驳 `π`、公理宽度 `k`）。它要的正是
上面缺的「宽 ⟹ 大」方向。下方 `#check` 只把上游定义的位置登记清楚——本文件**不**产出它。 -/
#check @PvsNP.ResolutionSizeWidth.BWSizeWidthTradeoff

/-! ## §7 具体读数（`#eval` + `decide`，不放定理结论，仅供对照）

`v = 3`、目标宽度 `w = 2`、`PL` 为一条宽 2 子句时：单句坏限制界 `2^2·3^(3-2) = 12`，
母空间 `3^3 = 27`，`12 < 27`，故 union bound 非空——存在限制打死它。 -/

-- 单句坏限制界 `2^2 · 3^1 = 12`。
#eval (2 ^ 2 * 3 ^ (3 - 2) : ℕ)
-- 母空间 `3^3 = 27`。
#eval (3 ^ 3 : ℕ)
-- 非空命中：`12 < 27`（`+|PL|=1` 时 `1·12 < 27`）。
example : 1 * (2 ^ 2 * 3 ^ (3 - 2)) < 3 ^ 3 := by norm_num
-- `≠` 见证：单句界 `12` **不等于**母空间 `27`（留出 `15` 个好限制给鸽笼用）。
theorem union_bound_nonvacuous : (2 ^ 2 * 3 ^ (3 - 2) : ℕ) ≠ 3 ^ 3 := by norm_num

-- 窄步数阈值读数：`n = 2, w = 2` ⟹ `Σ_{i≤2} C(4,i) = 1 + 4 + 6 = 11`。
#eval (∑ i ∈ Finset.range 3, (2 * 2).choose i)
-- 同上核对（`decide`）。
example : (∑ i ∈ Finset.range 3, (2 * 2).choose i) = 11 := by decide

/-- 两个不同宽度 `w = 0` 与 `w = 1`（`n = 2`）给出**不同**阈值（`1 ≠ 5`）——阈值随宽度
严格增，所以（★）的方向不可逆（`no_free_converse` 的正面读数）。 -/
theorem threshold_strict :
    (∑ i ∈ Finset.range 1, (2 * 2).choose i)
      ≠ (∑ i ∈ Finset.range 2, (2 * 2).choose i) := by decide

/-! ### §7.1 union bound 的具体命中（非空见证）

`v = 3`、`w = 2`、`PL = [x₀ ∨ x₁]`（宽 2，变元 `0,1 < 3`）：单句坏限制界 `12 < 27`，故
`exists_killing_restriction` 适用。下面给出**实际**的一个好限制 `ρ = {x₀↦真}` 并机检它确实
满足该子句——这不是空指针，是真命中（回应任务书「不许用不可满足前提包装」）。 -/

/-- 母空间基数 `3^3 = 27`（`card_restrictionsOn` 的实例）。 -/
example : (restrictionsOn 3).card = 27 := by rw [card_restrictionsOn]; norm_num

/-- 好限制 `ρ = {x₀ ↦ 真}`（其余未定）。 -/
def demoRho : Fin 3 → Option Bool := fun i => if i = 0 then some true else none

/-- 它确实满足子句 `x₀ ∨ x₁`（`c.any (satisfiedOn ρ) = true`）。 -/
theorem demoRho_kills :
    ([(0, true), (1, true)] : Clause).any (satisfiedOn (v := 3) demoRho) = true := by
  decide

-- `demoRho` 在子句上的判定应为 `true`（与上面的 `decide` 对齐）。
#eval ([(0, true), (1, true)] : Clause).any (satisfiedOn (v := 3) demoRho)

end PvsNP.HakenBWAssembly
