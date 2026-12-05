/-
  PvsNP/RestrictDiff.lean — 真实限制 vs 残余公式：n = 2 的逐字差异机检

  `applyCNF`/`restrictCNF` 作用在 `php n` 上得到**真实受限公式**；`residualCNF ps hs` 是
  「存活鸽子 × 可用洞」那块的重命名 `php k`。文献常一句「限制后剩下 php k」带过，本文件在
  n = 2、ρ = 鸽子 0 钉到洞 0 上把两边子句表摆出来对账（§1 对象，§2 不等，§3 差异，§4 宽度，
  §5 能搬/不能搬的下界，§6 语义旁注与 `#eval`）。

  ## 结论（三条，均有 `decide` 机检）
  1. 不等：真实限制 8 条子句，`residualCNF [1] [1]` 只有 3 条且退化（ps.length ≠ hs.length+1）；
     合式残余 `residualCNF [1,2] [1]` 也不等。
  2. 多出：单位句 `(¬q₁₀)`、`(¬q₂₀)`，整洞 0 的二元句 `(¬q₁₀∨¬q₂₀)`，以及洞 1 上仍带被钉
     鸽子的 `(¬q₀₁∨¬q₁₁)`、`(¬q₀₁∨¬q₂₁)`；反方向残余的 `(q₁₁)`、`(q₂₁)` 不在真实限制里
     （对应句是更宽的 `(q₁₀∨q₁₁)`、`(q₂₀∨q₂₁)`）。两边互不包含。
  3. 对 hwidth：`residual_width_lower`（k ≤ proofWidth）**不能直接搬**。语义蕴含是空话（两式
     都 unsat），可用的桥是宽 2 的投影派生（残余 3 条全部由真实限制公理 + 2 步宽 2 归结得到），
     费用 2 = n > k = n-1，搬过去只得 k ≤ max(proofWidth, n)，无信息；真实限制的直接下界是
     `2 ≤ proofWidth`（= n，钉鸽子不降宽）。G2 要接 G3 必须换成宽度不涨（≤ k）的投影引理。
  零 `sorry` / `admit` / 新 `axiom`；只 import 三个只读文件，不改任何既有文件。
-/
import PvsNP.PHPRestriction
import PvsNP.PHPRestrictEmbed
import PvsNP.HakenMeasure

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.ResolutionRestriction (restrictCNF)
open PvsNP.PHPRestrictEmbed (residualCNF residualCNF_eq_explicit embVar renameClause
  residual_width_lower width_ge_of_positive_clauses)
open PvsNP.ResolutionWidth (clauseWidth proofWidth axiomWidth stepWidth)

namespace PvsNP.RestrictDiff
/-! ## §1 具体对象：ρ、真实受限公式、残余候选 -/

/-- 限制 ρ：鸽子 0 钉到洞 0，其余不赋值（`HakenMeasure.crit` 与 `PHPRestriction.crit` 同值）。 -/
def rho : PvsNP.HakenMeasure.Partial := PvsNP.HakenMeasure.crit 0 0

/-- `restrictCNF ρ (php 2)` 的显式子句表（`#eval` 结果，见 §6）。 -/
def trueList : CNF :=
  [[(2, true), (3, true)], [(6, true), (7, true)], [(2, false)], [(6, false)],
   [(2, false), (6, false)], [(1, false), (3, false)], [(1, false), (7, false)],
   [(3, false), (7, false)]]

/-- `residualCNF [1] [1]` 的显式值：只有 3 条，且退化（两条 `(3,true)`、一条 `(3,F),(3,F)`）。 -/
def residualList : CNF := [[(3, true)], [(3, true)], [(3, false), (3, false)]]

/-- 合式残余 `residualCNF [1,2] [1]`：真正的 `php 1` 重命名（变量 `q₁₁ = 3`、`q₂₁ = 7`）。 -/
def residualList2 : CNF := [[(3, true)], [(7, true)], [(3, false), (7, false)]]

theorem rho_eq_crit : PvsNP.HakenMeasure.crit 0 0 = PvsNP.PHPRestriction.crit 0 0 := rfl

/-- `applyCNF` 与 `restrictCNF` 在这个实例上逐字相同（两种实现的一致性检查）。 -/
theorem applyCNF_eq_restrictCNF :
    PvsNP.PHPRestriction.applyCNF (PvsNP.PHPRestriction.crit 0 0) (php 2)
      = restrictCNF rho (php 2) := by decide

/-! ## §2 显式值与不等（全部 `decide` 机检） -/

theorem restrictCNF_php2 : restrictCNF rho (php 2) = trueList := by decide

theorem residualCNF_11 : residualCNF [1] [1] = residualList := by
  have h0 : embVar [1] [1] (0 : ℕ) = 3 := by
    unfold PvsNP.PHPRestrictEmbed.embVar
    rw [Nat.unpair_zero]; simp [List.getD, phpVar]; decide
  have h2v : embVar [1] [1] (2 : ℕ) = 3 := by
    unfold PvsNP.PHPRestrictEmbed.embVar
    rw [show (2 : ℕ) = Nat.pair 1 0 from rfl, Nat.unpair_pair]
    simp [List.getD, phpVar]; decide
  have hphp : php 1 = [[(0, true)], [(2, true)], [(0, false), (2, false)]] := by decide
  have e1 : renameClause (embVar [1] [1]) [(0, true)] = [(3, true)] := by
    simp [PvsNP.PHPRestrictEmbed.renameClause, PvsNP.PHPRestrictEmbed.renameLit, h0]
  have e2 : renameClause (embVar [1] [1]) [(2, true)] = [(3, true)] := by
    simp [PvsNP.PHPRestrictEmbed.renameClause, PvsNP.PHPRestrictEmbed.renameLit, h2v]
  have e3 : renameClause (embVar [1] [1]) [(0, false), (2, false)]
      = [(3, false), (3, false)] := by
    simp [PvsNP.PHPRestrictEmbed.renameClause, PvsNP.PHPRestrictEmbed.renameLit, h0, h2v]
  change List.map (renameClause (embVar [1] [1])) (php 1) = residualList
  rw [hphp, List.map_cons, List.map_cons, List.map_cons, List.map_nil, e1, e2, e3]
  rfl

/-- 合式残余（`ps.length = hs.length + 1`）走现成的 `residualCNF_eq_explicit`。 -/
theorem residualCNF_12_1 : residualCNF [1, 2] [1] = residualList2 := by
  rw [residualCNF_eq_explicit [1, 2] [1] (by decide)]
  decide

/-- **主对账定理**：真实限制 ≠ 残余公式（任务书要求的 `[1] [1]`）。 -/
theorem restrict_ne_residual : restrictCNF rho (php 2) ≠ residualCNF [1] [1] := by
  rw [restrictCNF_php2, residualCNF_11]; decide

/-- 换成合式残余也一样不等。 -/
theorem restrict_ne_residual2 : restrictCNF rho (php 2) ≠ residualCNF [1, 2] [1] := by
  rw [restrictCNF_php2, residualCNF_12_1]; decide

theorem restrict_length : (restrictCNF rho (php 2)).length = 8 := by decide
theorem residual_length : (residualCNF [1] [1]).length = 3 := by decide

/-! ## §3 逐条差异：多出什么、少了什么 -/

theorem unit_neg_mem : [(phpVar 1 0, false)] ∈ restrictCNF rho (php 2) := by decide

/-- 它不在残余里（残余没提变量 2）——「多出来」的字面意思。 -/
theorem unit_neg_not_mem : [(phpVar 1 0, false)] ∉ residualCNF [1, 2] [1] := by
  rw [residualCNF_12_1]; decide

theorem residual_pigeon_not_mem : [(phpVar 1 1, true)] ∉ restrictCNF rho (php 2) := by decide

/-- 双向都不包含：残余有真实限制没有的，真实限制也有残余没有的。 -/
theorem neither_contains :
    (∃ c ∈ residualCNF [1, 2] [1], c ∉ restrictCNF rho (php 2)) ∧
    (∃ c ∈ restrictCNF rho (php 2), c ∉ residualCNF [1, 2] [1]) := by
  rw [restrictCNF_php2, residualCNF_12_1]; decide

/-! ## §4 宽度账：残余投影要 2 = n，而不是 k = n-1 -/

theorem trueList_axiomWidth : axiomWidth (restrictCNF rho (php 2)) = 2 := by decide

/-- 残余的宽度表：两条鸽子句宽 1（= k = n-1），唯一的宽 2 句是负的洞子句（不含正文字）。 -/
theorem residual_width_table : (residualCNF [1, 2] [1]).map clauseWidth = [1, 1, 2] := by
  rw [residualCNF_12_1]; decide

def proj1 : ResStep := ⟨2, [(2, true), (3, true)], [(2, false)], [(3, true)]⟩

def proj2 : ResStep := ⟨6, [(6, true), (7, true)], [(6, false)], [(7, true)]⟩

theorem proj1_legal : proj1.Legal := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem proj2_legal : proj2.Legal := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- 两条投影步对真实限制合法（父句都是它的公理）。 -/
theorem proj_valid : ValidFrom (restrictCNF rho (php 2)) [proj1, proj2] := by
  refine ⟨proj1_legal, ?_, ?_, proj2_legal, ?_, ?_, trivial⟩ <;> decide

/-- 投影证明的最大宽度 = 2 = n（不是 k = 1）。 -/
theorem proj_width : proofWidth [proj1, proj2] = 2 := by decide

/-- **残余 ⊆ 真实限制的宽 2 闭包**：每条残余子句或是真实限制公理（`(¬q₁₁∨¬q₂₁)`），
    或由宽 2 投影步导出（`(q₁₁)`、`(q₂₁)`）。 -/
theorem residual_in_width2_closure :
    ∀ c ∈ residualCNF [1, 2] [1],
      c ∈ restrictCNF rho (php 2) ++ [proj1, proj2].map ResStep.out := by
  rw [residualCNF_12_1]; decide

/-! ## §5 能搬的下界：真实限制的直接宽度下界 = n，不随 μ 降 -/

/-- 真实限制里带正文字的子句只有两条鸽子句，宽都是 2。 -/
theorem trueList_pos_width :
    ∀ c ∈ trueList, (∃ v, (v, true) ∈ c) → 2 ≤ clauseWidth c := by
  intro c hc
  unfold trueList at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rintro ⟨v, hv⟩; decide
  · rintro ⟨v, hv⟩; decide
  · rintro ⟨v, hv⟩; simp at hv
  · rintro ⟨v, hv⟩; simp at hv
  · rintro ⟨v, hv⟩; simp at hv
  · rintro ⟨v, hv⟩; simp at hv
  · rintro ⟨v, hv⟩; simp at hv
  · rintro ⟨v, hv⟩; simp at hv

/-- **真实限制的直接下界**：任何反驳都宽 ≥ 2（= n）。μ 从 3 降到 2，宽度下界不降。 -/
theorem restrict_width_lower {π : ResProof}
    (h : IsRefutation π (restrictCNF rho (php 2))) : 2 ≤ proofWidth π := by
  refine width_ge_of_positive_clauses (φ := restrictCNF rho (php 2)) (k := 2) ?_ h
  rw [restrictCNF_php2]
  exact trueList_pos_width

/-- 对照：残余公式自己（合式版）只有 `residual_width_lower` 给的 `1 ≤ proofWidth`。 -/
theorem residual_width_lower_inst {π : ResProof}
    (h : IsRefutation π (residualCNF [1, 2] [1])) : 1 ≤ proofWidth π :=
  residual_width_lower 1 [1, 2] [1] (by decide) rfl (by decide) h
/-! ## §6 语义旁注与 `#eval` -/

theorem trueList_unsat : Unsatisfiable trueList := by
  rw [← restrictCNF_php2]
  exact PvsNP.HakenMeasure.restrict_unsat 2 rho

/-- 合式残余也不可满足（`php 1` 的重命名）。两式都 unsat ⇒ 语义蕴含是空话，差异只在子句表与宽度。 -/
theorem residualList2_unsat : Unsatisfiable residualList2 := by
  rintro ⟨σ, hσ⟩
  have h1 : σ 3 = true := by
    simpa [ClauseSat] using hσ [(3, true)] (by simp [residualList2])
  have h2 : σ 7 = true := by
    simpa [ClauseSat] using hσ [(7, true)] (by simp [residualList2])
  have h3 := hσ [(3, false), (7, false)] (by simp [residualList2])
  obtain ⟨l, hl, hsl⟩ := h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

-- 真实限制（8 条）/ 任务书残余（3 条，退化）/ 合式残余（3 条，真正的 php 1 重命名）
#eval restrictCNF rho (php 2)
#eval residualCNF [1] [1]
#eval residualCNF [1, 2] [1]
-- 条款数、宽度表、投影宽度
#eval ((restrictCNF rho (php 2)).length, (residualCNF [1] [1]).length)
#eval ((restrictCNF rho (php 2)).map clauseWidth, (residualCNF [1, 2] [1]).map clauseWidth)
#eval (proofWidth [proj1, proj2], axiomWidth (restrictCNF rho (php 2)))
end PvsNP.RestrictDiff
