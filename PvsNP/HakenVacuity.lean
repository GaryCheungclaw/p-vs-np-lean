/-
  PvsNP/HakenVacuity.lean — 独立机检：`HakenIterate.php_size_lower_conditional` 在 n = 2 上是否空真

  任务书的口径：n = 2、ρ : Fin 9 → Partial、ρ₀ = 空、π = `phpOneProof`，问是否存在 ρ 同时满足
  (a) `∀ i, mu 2 (ρ i) < mu 2 ρ₀`（μ = 3）；
  (b) `∀ c ∈ clausesOf π, (wideSet 2 ρ c).card ≤ 2`；
  (c) `hcard`。

  ## 结论（三条，全部机检）
  1. **(a) + (b) 可满足**，`no_family_n2` 是**假**的。显式见证：所有 `i` 取同一个 `crit 0 0`
     （把鸽子 0 钉到洞 0）。此时 μ 从 3 降到 2（`hdropN2_rhoStar`），
     `clausesOf phpOneProof` 六条子句限制后的宽度表是 `[0,1,1,1,1,0]`，全部 < 2，
     故每条子句的 `wideSet` 为空、card = 0 ≤ 2（`hB_n2_rhoStar`）。
  2. **hcard 有两种读法，别混**。按 (b) 的 `B = 2`、`t = n/4 = 0`，
     `4·2·2^0 = 8 ≤ 9` 为真，于是 (a)(b)(c) 一起可满足（`family_n2_with_hcard`）。
     若用 `php_size_lower_conditional` 内部实际推出的 `B = 2^n = 4`，则
     `4·4·1 = 16 ≤ 9` 为假——但这与 ρ 无关，且该定理本身要求 `n = 4k, k ≥ 2`，
     n = 2 根本不在定义域（`main_hk_hn_not_two`）。所以「n=2 无族」只是算术常数，
     不是组合结构障碍，不能据此说主定理空真。
  3. **π 也配错了**：`phpOneProof` 是 `php 1` 的反驳（`phpOneProof_refutes_php1`），
     **不是** `php 2` 的反驳（`phpOneProof_not_refutes_php2`）。把 n = 2 与该 π 一起
     代入主定理，第一前提 `href : IsRefutation π (php 2)` 就直接失败，与 ρ 无关。

  因此：主定理**没有**被这条路线证明空真；`no_family_n2` 不应写进账本。
  真正的缺口仍是 `hwidth`（G2 残余宽度下界），与本文件的 (a)(b) 无关。
  零 `sorry` / 零新 `axiom`；只写本文件，只读 import 三个 Haken 文件。
-/
import PvsNP.HakenIterate
import PvsNP.HakenStep
import PvsNP.HakenMeasure

namespace PvsNP.HakenVacuity

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.HakenMeasure
open PvsNP.ResolutionRestriction (restrictClause)
open PvsNP.ResolutionWidth (clauseWidth)

/-! ## §0 任务书三条条件的精确定义（n = 2、ι = Fin 9、W = 2） -/

/-- (a) 每条限制都使测度严格下降；ρ₀ = 空限制（μ = 3）。 -/
def HdropN2 (ρ : Fin 9 → Partial) : Prop :=
  ∀ i : Fin 9, mu 2 (ρ i) < mu 2 (fun _ => (none : Option Bool))

/-- (b) 对 π 的每条子句，限制后仍宽 ≥ 2 的索引数 ≤ 2（即 B = 2）。 -/
def HBn2 (π : ResProof) (ρ : Fin 9 → Partial) : Prop :=
  ∀ c ∈ clausesOf π, (wideSet 2 ρ c).card ≤ 2

/-- (c) 主定理算术前提的通用形状：`4·B·2^t ≤ |ι| = 9`。 -/
def HcardN2 (B t : ℕ) : Prop := 4 * B * 2 ^ t ≤ Fintype.card (Fin 9)

/-- 任务书猜的「不存在族」。 -/
def NoFamilyN2 : Prop := ¬ ∃ ρ : Fin 9 → Partial, HdropN2 ρ ∧ HBn2 phpOneProof ρ

/-! ## §1 见证：所有索引都取 `crit 0 0` -/

/-- 常数族：九个限制全等于「把鸽子 0 钉到洞 0」。 -/
def rhoStar : Fin 9 → Partial := fun _ => crit 0 0

/-- `clausesOf phpOneProof` 在 `crit 0 0` 下的宽度表：六条全 < 2。 -/
theorem width_table_rhoStar :
    (clausesOf phpOneProof).map (fun c => clauseWidth (restrictClause (crit 0 0) c))
      = [0, 1, 1, 1, 1, 0] := by decide

/-- 逐条：`phpOneProof` 的每条子句限制后宽度 < 2。 -/
theorem width_lt_two {c : Clause} (hc : c ∈ clausesOf phpOneProof) :
    clauseWidth (restrictClause (crit 0 0) c) < 2 := by
  simp only [clausesOf, phpOneProof, phpOneStepA, phpOneStepB, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- 因而 `wideSurvivesB 2` 在每条子句上为假。 -/
theorem wideSurvivesB_false {c : Clause} (hc : c ∈ clausesOf phpOneProof) :
    wideSurvivesB 2 (crit 0 0) c = false := by
  unfold wideSurvivesB
  simp [Nat.not_le.mpr (width_lt_two hc)]

/-- 每条子句的宽集为空（九个索引没有一个「宽存活」）。 -/
theorem wideSet_empty {c : Clause} (hc : c ∈ clausesOf phpOneProof) :
    wideSet 2 rhoStar c = ∅ := by
  ext i
  simp [wideSet, rhoStar, wideSurvivesB_false hc]

/-- (b) 成立：宽集 card = 0 ≤ 2。 -/
theorem hB_n2_rhoStar :
    ∀ c ∈ clausesOf phpOneProof, (wideSet 2 rhoStar c).card ≤ 2 := by
  intro c hc
  rw [wideSet_empty hc]
  simp

/-- (a) 成立：μ(crit 0 0) = 2 < 3 = μ(空)。 -/
theorem hdropN2_rhoStar :
    ∀ i : Fin 9, mu 2 (rhoStar i) < mu 2 (fun _ => (none : Option Bool)) := by
  intro i
  have h3 : mu 2 (fun _ => (none : Option Bool)) = 3 := mu_empty 2
  have h2 : mu 2 (crit 0 0) = 2 := mu_crit (by norm_num) (by norm_num)
  simp [rhoStar, h3, h2]

/-- **主见证**：(a) + (b) 同时成立 ⇒ 任务书的「不存在族」是假命题。 -/
theorem family_n2_exists :
    ∃ ρ : Fin 9 → Partial, HdropN2 ρ ∧ HBn2 phpOneProof ρ :=
  ⟨rhoStar, hdropN2_rhoStar, hB_n2_rhoStar⟩

/-- 直接否定任务书要的 `no_family_n2`。 -/
theorem no_family_n2_false : ¬ NoFamilyN2 :=
  fun h => h family_n2_exists

/-! ## §2 hcard 的两种读法：算术常数，与 ρ 无关 -/

/-- 读法一（与 (b) 的 B = 2、t = n/4 = 0 对齐）：`4·2·1 = 8 ≤ 9`，为真。 -/
theorem hcard_two_zero : HcardN2 2 0 := by
  unfold HcardN2
  norm_num

/-- 读法二（主定理内部实际用的 B = 2^n = 4、t = 0）：`16 ≤ 9`，为假。 -/
theorem hcard_four_zero_false : ¬ HcardN2 4 0 := by
  unfold HcardN2
  norm_num

/-- 把 (c) 按读法一放进来，三条一起仍可满足。 -/
theorem family_n2_with_hcard :
    ∃ ρ : Fin 9 → Partial, HdropN2 ρ ∧ HBn2 phpOneProof ρ ∧ HcardN2 2 0 :=
  ⟨rhoStar, hdropN2_rhoStar, hB_n2_rhoStar, hcard_two_zero⟩

/-- 若把 (c) 取成主定理内部的 `B = 2^n` 读法，则 (a)(b)(c) 确实不可满足 ——
    但原因是 `16 ≤ 9` 本身为假（`hcard_four_zero_false`），与 ρ 无关。 -/
theorem no_family_n2_with_theorem_hcard :
    ¬ ∃ ρ : Fin 9 → Partial, HdropN2 ρ ∧ HBn2 phpOneProof ρ ∧ HcardN2 4 0 := by
  rintro ⟨-, -, -, hc⟩
  exact hcard_four_zero_false hc

/-- 主定理的 `n = 4k, k ≥ 2` 前提把 n = 2 排除在定义域之外。 -/
theorem main_hk_hn_not_two (k : ℕ) (hk : 2 ≤ k) : 2 ≠ 4 * k := by omega

/-! ## §3 π 的错配：`phpOneProof` 反驳的是 `php 1`，不是 `php 2` -/

/-- `phpOneProof` 确实是 `php 1` 的反驳（复用 `PHP.lean` 的机检结果）。 -/
theorem phpOneProof_refutes_php1 : IsRefutation phpOneProof (php 1) := php_one_refutable

/-- 但它**不是** `php 2` 的反驳：`href : IsRefutation π (php 2)` 在此直接失败。 -/
theorem phpOneProof_not_refutes_php2 : ¬ IsRefutation phpOneProof (php 2) := by
  intro h
  have hb : isRefutationB phpOneProof (php 2) = true := (isRefutationB_iff _ _).mpr h
  have hf : isRefutationB phpOneProof (php 2) = false := by decide
  rw [hf] at hb
  exact Bool.noConfusion hb

/-! ## §4 处置建议（文字，不增加定理）

  * **不要**新增 `no_family_n2`：本文件的 `family_n2_exists` 是它的反例。
  * n = 2 既不在主定理的定义域（`n = 4k, k ≥ 2`），其 π 也不是 `php 2` 的反驳；
    即使强行代入，`hcard` 的 `B = 2^n` 读法下界 `16 ≤ 9` 也直接为假，且与 ρ 无关。
  * 主定理真正的可空真风险只在 `hwidth`：它要求每个受限公式的所有 W-反驳都宽 ≥ n。
    仓库已有 `RestrictDiff.restrict_width_lower`（n = 2、ρ = crit 0 0 的旧口径宽度下界 2），
    但 `IsRefutationW` 允许 weakening，尚未桥接；这才是该审计的下一块，而不是 (a)(b)。
-/

end PvsNP.HakenVacuity
