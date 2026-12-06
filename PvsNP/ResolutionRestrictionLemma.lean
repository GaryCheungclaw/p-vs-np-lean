/-
  PvsNP/ResolutionRestrictionLemma.lean — 限制引理的**真值**：一个证成、一个证伪

  `ResolutionWidth.lean` §4 把 BW/Haken 流水线缺的四个接口登记成 `Prop` 定义
  （`RestrictionLemma`、`RestrictionPreservesUnsat`、`HakenSurvivalEstimate`、
  `HakenStructureLemma`）。本文件处理前两个，结论不是「都证了」，而是：

  ## 一、`RestrictionPreservesUnsat` —— **真，已证**
  ```
  RestrictionPreservesUnsat := ∀ ρ φ, Unsatisfiable φ → Unsatisfiable (restrictCNF ρ φ)
  ```
  证明走语义：`φ|ρ` 可满足 ⇒ 把限制赋值 `ρ` 与见证 `τ` 合并成 `extend ρ τ` ⇒ 它满足 `φ`。
  本文件把它加强成**精确刻画**（`satisfiable_restrictCNF_iff`）：
  `Satisfiable (φ|ρ) ↔ ∃ σ, σ 与 ρ 相容 ∧ σ ⊨ φ`。
  反向不成立：`(x∨y)|{x↦0,y↦0} = [[]]` 不可满足，而 `(x∨y)` 可满足——限制只可能
  「杀掉」可满足性，不会制造它。

  ## 二、`RestrictionLemma` —— 按登记的**普通口径**是**假命题**，已机检证伪
  ```
  RestrictionLemma := ∀ ρ φ π, IsRefutation π φ → ∃ π', IsRefutation π' (φ|ρ) ∧ |π'| ≤ |π|
  ```
  反例（`not_RestrictionLemma`）：`φ = (x₀)∧(¬x₀)`，`ρ = {x₀↦真}`。`ρ` 满足 `(x₀)`、
  证伪 `(¬x₀)`，故 `φ|ρ = [[]]`。任何普通反驳的末步必须从两个父句归出 `[]`，
  而 `[]` 的唯一「公理」是空句本身，父句不在 `avail` ⇒ `[[]]` **没有**普通反驳
  （`no_refutation_emptyFormula`）。这里 `|π| = 2`，所以连「规模不增」都救不了——
  存在性本身断了。

  ## 三、修正：W 口径（resolution + weakening）的主定理成立且无条件
  ```
  RestrictionLemma_W : IsRefutation π φ → IsRefutationW (π|ρ) (φ|ρ)
  ```
  外加 `|π|ρ| ≤ |π|`（符号数）、宽度、步数三件不增，以及 Haken 真正要用的
  **下界搬运** `restriction_lower_bound_transfer`：
  若 `φ|ρ` 的所有 W 反驳都 > `s` 符号，则 `φ` 的所有普通反驳都 > `s` 符号。

  根因一句话：`(x)`, `(¬x∨y)` 在 `ρ(x)=真` 下归出 `(y)`，普通口径丢掉被满足的父句
  就断了链；W 口径记成 `weakR`（右父句限制 `(y)` 直接 weaken 到结论）。文献的
  「resolution + weakening」正是这个口径，普通口径只能在 `ρ 不碰 pivot 且不杀公理`
  时用（`RestrictionLemma_ordinary`，条件版，已证）。

  ## 口径与依赖
  `ProofAnalysis`（`Clause`/`CNF`/`proofSize`/`IsRefutation`）、`ResolutionWidth`
  （登记的 `Prop`、`Restriction`、`stepWidth`、`proofWidth`）、`ResolutionRestriction`
  （`Assignment`、`ClauseKilled`、`restrictClause/restrictCNF/restrictProof`、
  `unsatisfiable_of_restrictCNF`、`restrict_isRefutation`）、`RestrictRefutation`
  （`WStep`/`IsRefutationW`/`annotate`/`restrictProofW`/`proofSizeW`）。
  零 `sorry` / 零 `admit` / 零新增 `axiom`；只写本文件。
-/
import PvsNP.ResolutionWidth
import PvsNP.RestrictRefutation
import Mathlib.Tactic

namespace PvsNP.ResolutionRestrictionLemma

open PvsNP.ProofAnalysis
open PvsNP.ResolutionWidth (proofWidth stepWidth)
open PvsNP.ResolutionRestriction
  (Assignment ClauseKilled killedB killedB_iff restrictClause restrictCNF restrictStep
   restrictProof mem_restrictClause mem_restrictCNF extend extend_eq_of_some
   cnfsat_extend_of_restrictCNF satisfiable_of_restrictCNF unsatisfiable_of_restrictCNF
   restrict_isRefutation tryRestrict tryRestrict_eq_some_iff cnfPair ρkill0 proofPair
   no_refutation_emptyFormula)
open PvsNP.RestrictRefutation
  (WStep WKind IsRefutationW annotate restrictProofW proofSizeW proofWidthW stepSizeW
   restriction_of_refutationW annotate_refutation proofSizeW_restrictProofW_le
   proofWidthW_restrictProofW_le restrictProofW_length_le restrictClause_length_le
   sum_map_filterMap_le restriction_unconditional_false)

/-! ## §1 两个 `restrictCNF` 的桥：`ResolutionWidth` 版与 `ResolutionRestriction` 版

登记的接口用的是 `ResolutionWidth.restrictClause : Clause → Option Clause`
（满足 ⇒ 整条消失；否则只删**被证伪**的字面量）。`ResolutionRestriction` 用的是
`Clause → Clause`（保留**未定**字面量）+ 外部 `filterMap (if killed …)`。
两者逐句同一分派，本节的桥让后面可以直接搬语义引理。 -/

/-- `ResolutionWidth` 的 `satisfiedBy` 与 `killedB` 同义（逐字面量）。 -/
theorem rw_satisfiedBy_iff_any (ρ : Assignment) (c : Clause) :
    c.any (PvsNP.ResolutionWidth.satisfiedBy ρ) = true ↔ killedB ρ c = true := by
  rw [killedB_iff, List.any_eq_true]
  constructor
  · rintro ⟨l, hl, hs⟩
    exact ⟨l, hl, by simpa [PvsNP.ResolutionWidth.satisfiedBy] using hs⟩
  · rintro ⟨l, hl, hv⟩
    exact ⟨l, hl, by simp [PvsNP.ResolutionWidth.satisfiedBy, hv]⟩

/-- 逐句桥：两个 `restrictClause` 的分派完全相同。 -/
theorem rw_restrictClause_eq (ρ : Assignment) (c : Clause) :
    PvsNP.ResolutionWidth.restrictClause ρ c =
      (if killedB ρ c then none else some (restrictClause ρ c)) := by
  by_cases hk : killedB ρ c = true
  · have hsat : c.any (PvsNP.ResolutionWidth.satisfiedBy ρ) = true :=
      (rw_satisfiedBy_iff_any ρ c).mpr hk
    simp [PvsNP.ResolutionWidth.restrictClause, hsat, hk]
  · have hsat : c.any (PvsNP.ResolutionWidth.satisfiedBy ρ) = false := by
      cases h : c.any (PvsNP.ResolutionWidth.satisfiedBy ρ) with
      | false => rfl
      | true => exact absurd ((rw_satisfiedBy_iff_any ρ c).mp h) hk
    have hfilter : c.filter (fun l => decide (ρ l.1 = none)) =
        c.filter (fun l => (ρ l.1).isNone) := by
      apply List.filter_congr
      intro l _
      cases h : ρ l.1 <;> simp
    simp [PvsNP.ResolutionWidth.restrictClause, hsat, hk, hfilter, restrictClause]

/-- `filterMap` 的点态同余（`List.filterMap_congr` 不在此版本 Mathlib，手写）。 -/
theorem filterMap_congr {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: t, h => by
      rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
        filterMap_congr (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- **公式级桥**：`ResolutionWidth.restrictCNF = ResolutionRestriction.restrictCNF`。 -/
theorem rw_restrictCNF_eq (ρ : Assignment) (φ : CNF) :
    PvsNP.ResolutionWidth.restrictCNF ρ φ = restrictCNF ρ φ := by
  unfold PvsNP.ResolutionWidth.restrictCNF restrictCNF
  exact filterMap_congr (fun c _ => rw_restrictClause_eq ρ c)

/-! ## §2 `RestrictionPreservesUnsat`：语义精确刻画 + 证成登记的 `Prop` -/

/-- `σ` 与 `ρ` **相容**：`ρ` 定值处 `σ` 取同值。 -/
def Agrees (ρ : Assignment) (σ : ℕ → Bool) : Prop := ∀ v b, ρ v = some b → σ v = b

/-- 合并出来的赋值总与 `ρ` 相容。 -/
theorem agrees_extend (ρ : Assignment) (τ : ℕ → Bool) : Agrees ρ (extend ρ τ) := by
  intro v b h
  exact extend_eq_of_some h

/-- 相容赋值下，未被杀子句的满足性可以**下降**到限制后的子句。 -/
theorem clauseSat_restrictClause_of_agrees {ρ : Assignment} {σ : ℕ → Bool} {c : Clause}
    (hag : Agrees ρ σ) (hk : ¬ ClauseKilled ρ c) (h : ClauseSat c σ) :
    ClauseSat (restrictClause ρ c) σ := by
  obtain ⟨l, hl, hsl⟩ := h
  refine ⟨l, (mem_restrictClause ρ c l).mpr ⟨hl, ?_⟩, hsl⟩
  cases hρ : ρ l.1 with
  | none => rfl
  | some b =>
      have hb : b = l.2 := by
        have h' := hag l.1 b hρ
        rw [hsl] at h'
        exact h'.symm
      exact absurd ⟨l, hl, by rw [hρ, hb]⟩ hk

/-- 相容赋值满足 `φ` ⇒ 满足 `φ|ρ`。 -/
theorem cnfsat_restrictCNF_of_agrees {ρ : Assignment} {σ : ℕ → Bool} {φ : CNF}
    (hag : Agrees ρ σ) (h : CNFSat φ σ) : CNFSat (restrictCNF ρ φ) σ := by
  intro c' hc'
  obtain ⟨c, hc, hk, rfl⟩ := (mem_restrictCNF ρ φ c').mp hc'
  exact clauseSat_restrictClause_of_agrees hag hk (h c hc)

/-- **精确刻画**：`φ|ρ` 可满足 ⟺ 存在与 `ρ` 相容的赋值满足 `φ`。
向右那步就是「合并 `ρ` 得 `φ` 的满足赋值」（`extend ρ τ`）。 -/
theorem satisfiable_restrictCNF_iff {ρ : Assignment} {φ : CNF} :
    Satisfiable (restrictCNF ρ φ) ↔ ∃ σ, Agrees ρ σ ∧ CNFSat φ σ := by
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨extend ρ τ, agrees_extend ρ τ, cnfsat_extend_of_restrictCNF hτ⟩
  · rintro ⟨σ, hag, hσ⟩
    exact ⟨σ, cnfsat_restrictCNF_of_agrees hag hσ⟩

/-- 登记口径（`ResolutionWidth.restrictCNF`）下的同一刻画。 -/
theorem satisfiable_rwRestrictCNF_iff {ρ : Assignment} {φ : CNF} :
    Satisfiable (PvsNP.ResolutionWidth.restrictCNF ρ φ) ↔
      ∃ σ, Agrees ρ σ ∧ CNFSat φ σ := by
  rw [rw_restrictCNF_eq]
  exact satisfiable_restrictCNF_iff

/-- **接口 2 证成**：`RestrictionPreservesUnsat`（登记的那个 `Prop`，真）。 -/
theorem RestrictionPreservesUnsat_holds : PvsNP.ResolutionWidth.RestrictionPreservesUnsat := by
  intro ρ φ h
  rw [rw_restrictCNF_eq]
  exact unsatisfiable_of_restrictCNF h

/-- 与任务书同名的朴素写法（同一个 `Prop` 的再次陈述）。 -/
theorem restriction_preserves_unsat {ρ : Assignment} {φ : CNF} (h : Unsatisfiable φ) :
    Unsatisfiable (restrictCNF ρ φ) :=
  unsatisfiable_of_restrictCNF h

/-- 「没有与 `ρ` 相容的满足赋值」版。 -/
theorem unsatisfiable_iff_no_compatible_sat {ρ : Assignment} {φ : CNF} :
    Unsatisfiable (restrictCNF ρ φ) ↔ ¬ ∃ σ, Agrees ρ σ ∧ CNFSat φ σ := by
  rw [Unsatisfiable, satisfiable_restrictCNF_iff]

/-! ## §3 规模/宽度：`annotate` 保数值，限制只减不增 -/

/-- 一步的符号数（与 `proofSize` 的被加数逐字相同）。 -/
def stepSyms (s : ResStep) : ℕ := s.left.length + s.right.length + s.out.length

/-- `annotate` 不改变规模：`proofSizeW (annotate π) = proofSize π`。 -/
theorem proofSizeW_annotate (π : ResProof) : proofSizeW (annotate π) = proofSize π := by
  induction π with
  | nil => rfl
  | cons s t ih =>
      simp only [annotate, List.map_cons, proofSizeW, proofSize, List.sum_cons, stepSizeW] at ih ⊢
      rw [ih]

/-- `annotate` 不改变宽度：`proofWidthW (annotate π) = proofWidth π`。 -/
theorem proofWidthW_annotate (π : ResProof) : proofWidthW (annotate π) = proofWidth π := by
  induction π with
  | nil => rfl
  | cons s t ih =>
      simp only [annotate, List.map_cons, proofWidthW, proofWidth, List.foldr_cons] at ih ⊢
      rw [ih]

/-- 步数不增：过滤只删步。 -/
theorem restriction_lemma_steps {ρ : Assignment} {π : ResProof} :
    (restrictProofW ρ (annotate π)).length ≤ π.length := by
  have h := restrictProofW_length_le ρ (annotate π)
  simpa [annotate] using h

/-- **规模不增**：限制后 W 证明的符号数 ≤ 原证明的符号数。 -/
theorem restriction_lemma_size {ρ : Assignment} {π : ResProof} :
    proofSizeW (restrictProofW ρ (annotate π)) ≤ proofSize π := by
  rw [← proofSizeW_annotate π]
  exact proofSizeW_restrictProofW_le ρ (annotate π)

/-- **宽度不增**：限制后 W 证明的宽度 ≤ 原证明的宽度。 -/
theorem restriction_lemma_width {ρ : Assignment} {π : ResProof} :
    proofWidthW (restrictProofW ρ (annotate π)) ≤ proofWidth π := by
  rw [← proofWidthW_annotate π]
  exact proofWidthW_restrictProofW_le ρ (annotate π)

/-! ## §4 主定理：W 口径限制引理（无条件）与下界搬运 -/

/-- **主定理（Restriction Lemma，W 口径）**：`π` 反驳 `φ` ⇒ `π|ρ` 反驳 `φ|ρ`。 -/
theorem RestrictionLemma_W {ρ : Assignment} {φ : CNF} {π : ResProof}
    (h : IsRefutation π φ) :
    IsRefutationW (restrictProofW ρ (annotate π)) (restrictCNF ρ φ) :=
  restriction_of_refutationW (annotate_refutation h)

/-- 与任务书同名的朴素写法。 -/
theorem restriction_lemma_W {ρ : Assignment} {φ : CNF} {π : ResProof}
    (h : IsRefutation π φ) :
    IsRefutationW (restrictProofW ρ (annotate π)) (restrictCNF ρ φ) :=
  RestrictionLemma_W h

/-- **下界搬运（W 口径，无条件）**：`φ|ρ` 的所有 W 反驳 > `s` 符号
⇒ `φ` 的所有普通反驳 > `s` 符号。这是 Haken 归纳的搬运步。 -/
theorem restriction_lower_bound_transfer {ρ : Assignment} {φ : CNF} {s : ℕ}
    (h : ∀ πw : List WStep, IsRefutationW πw (restrictCNF ρ φ) → s < proofSizeW πw) :
    ∀ π : ResProof, IsRefutation π φ → s < proofSize π := by
  intro π hπ
  have hW := RestrictionLemma_W (ρ := ρ) hπ
  have hle := restriction_lemma_size (ρ := ρ) (π := π)
  have hlt := h _ hW
  omega

/-! ## §5 登记的 `RestrictionLemma` 是假命题（机检证伪）+ 普通口径条件版 -/

/-- `cnfPair = (x₀) ∧ (¬x₀)` 经 `ρ = {x₀↦真}` 限制成 `[[]]`（登记口径下）。 -/
theorem rw_restrictCNF_cnfPair : PvsNP.ResolutionWidth.restrictCNF ρkill0 cnfPair = [[]] := by
  decide

/-- **接口 1 证伪**：登记的 `RestrictionLemma`（普通口径、存在性）是假命题。
反例：`π = proofPair` 反驳 `(x₀)∧(¬x₀)`（规模 2），`ρ = {x₀↦真}` 后公式是 `[[]]`，
而 `[[]]` 没有任何普通反驳（父句无所依附）。**规模不增在这里无关紧要**——目标本身不存在。 -/
theorem not_RestrictionLemma : ¬ PvsNP.ResolutionWidth.RestrictionLemma := by
  intro H
  have hπ : IsRefutation proofPair cnfPair :=
    isRefutationB_iff proofPair cnfPair |>.mp (by decide)
  obtain ⟨π', hπ', _⟩ := H ρkill0 cnfPair proofPair hπ
  rw [rw_restrictCNF_cnfPair] at hπ'
  exact no_refutation_emptyFormula π' hπ'

/-- 限制一步不增符号数（三个子句各自 `filter` 变短）。 -/
theorem stepSyms_restrictStep_le (ρ : Assignment) (s : ResStep) :
    stepSyms (restrictStep ρ s) ≤ stepSyms s := by
  unfold stepSyms restrictStep
  have h1 := restrictClause_length_le ρ s.left
  have h2 := restrictClause_length_le ρ s.right
  have h3 := restrictClause_length_le ρ s.out
  dsimp only
  omega

/-- **普通口径规模不增**：`proofSize (π|ρ) ≤ proofSize π`。 -/
theorem proofSize_restrictProof_le (ρ : Assignment) (π : ResProof) :
    proofSize (restrictProof ρ π) ≤ proofSize π := by
  unfold proofSize restrictProof
  exact sum_map_filterMap_le stepSyms (tryRestrict ρ) π (fun a b h => by
    have hb : b = restrictStep ρ a := ((tryRestrict_eq_some_iff ρ a b).mp h).2
    rw [hb]
    exact stepSyms_restrictStep_le ρ a)

/-- **普通口径条件版**：`ρ` 不杀公理、不碰任何 pivot ⇒ `π|ρ` 是 `φ|ρ` 的普通反驳，
且规模不增。`not_RestrictionLemma` 说明这两个前提**不可去掉**（去掉即假）。 -/
theorem RestrictionLemma_ordinary {ρ : Assignment} {φ : CNF} {π : ResProof}
    (haxiom : ∀ c ∈ φ, ¬ ClauseKilled ρ c)
    (hpiv : ∀ s ∈ π, ρ s.pivot = none) (h : IsRefutation π φ) :
    IsRefutation (restrictProof ρ π) (restrictCNF ρ φ) ∧
      proofSize (restrictProof ρ π) ≤ proofSize π :=
  ⟨restrict_isRefutation haxiom hpiv h, proofSize_restrictProof_le ρ π⟩

/-- 无条件的普通版（即登记接口的逐字形式）为假。 -/
theorem ordinary_unconditional_fails :
    ¬ (∀ (ρ : Assignment) (φ : CNF) (π : ResProof),
        IsRefutation π φ → IsRefutation (restrictProof ρ π) (restrictCNF ρ φ)) :=
  restriction_unconditional_false

/-! ## §6 `#eval`：n = 3 规模对照（三变量、四子句、三步反驳）

`x3formula = (x₀) ∧ (x₁) ∧ (¬x₀∨x₂) ∧ (¬x₁∨¬x₂)`，`x3proof` 三步归到 `[]`。
限制 `ρ0 = {x₀↦真}` 杀掉公理 `(x₀)`：W 口径保 3 步（首步退化 `weakR`，只少 2 符号）；
普通口径丢 1 步剩 2 步（本例仍收在 `[]`，属运气；`cnfPair` 就断）。
-/

/-- n = 3 的不可满足实例（3 个变元、4 个子句）。 -/
def x3formula : CNF :=
  [[(0, true)], [(1, true)], [(0, false), (2, true)], [(1, false), (2, false)]]

/-- 上面实例的三步反驳。 -/
def x3proof : ResProof :=
  [ ⟨0, [(0, true)], [(0, false), (2, true)], [(2, true)]⟩,
    ⟨1, [(1, true)], [(1, false), (2, false)], [(2, false)]⟩,
    ⟨2, [(2, true)], [(2, false)], []⟩ ]

/-- 限制 `ρ0 = {x₀↦真}`（杀公理 `(x₀)` = `x3proof` 第 1 步的左父句）。 -/
def ρ0 : Assignment := fun v => if v = 0 then some true else none

/-- `x3proof` 确实是 `x3formula` 的反驳（Bool 机检 + 现成桥 `isRefutationB_iff`）。 -/
example : IsRefutation x3proof x3formula :=
  isRefutationB_iff x3proof x3formula |>.mp (by decide)

/-- 主定理在 n=3 实例上的具体命中：限制后仍是 W 反驳。 -/
example : IsRefutationW (restrictProofW ρ0 (annotate x3proof))
    (restrictCNF ρ0 x3formula) :=
  RestrictionLemma_W (isRefutationB_iff x3proof x3formula |>.mp (by decide))

-- 规模对照：10 → 8（W 口径）；10 → 6（普通口径，丢了一步）。
#eval proofSize x3proof
#eval proofSizeW (restrictProofW ρ0 (annotate x3proof))
#eval proofSize (restrictProof ρ0 x3proof)
#eval (restrictProofW ρ0 (annotate x3proof)).length
#eval (restrictProof ρ0 x3proof).length
#eval (restrictCNF ρ0 x3formula).length

-- 上表逐项钉死（`decide` 复算，避免 `#eval` 输出与实际脱节）。
example : proofSize x3proof = 10 := by decide
example : proofSizeW (restrictProofW ρ0 (annotate x3proof)) = 8 := by decide
example : proofSize (restrictProof ρ0 x3proof) = 6 := by decide
example : (restrictProofW ρ0 (annotate x3proof)).length = 3 := by decide
example : (restrictProof ρ0 x3proof).length = 2 := by decide
example : (restrictCNF ρ0 x3formula).length = 3 := by decide

/-- `≠` 见证 1：W 口径只少 2 个符号（10 ≠ 8），步数 3 = 3 不变。 -/
theorem x3_size_drop : proofSizeW (restrictProofW ρ0 (annotate x3proof)) ≠ proofSize x3proof := by
  decide

/-- `≠` 见证 2：普通口径丢掉 1 步（3 ≠ 2）。 -/
theorem x3_ordinary_drop : (restrictProof ρ0 x3proof).length ≠ x3proof.length := by
  decide

/-- 反例的具体数字：`(x₀)∧(¬x₀)` 在 `ρ={x₀↦真}` 下普通限制后 **0 步**。 -/
example : (restrictProof ρkill0 proofPair).length = 0 := by decide

/-- 同一实例 W 口径保 1 步，且是 `φ|ρ = [[]]` 的 W 反驳。 -/
example : (restrictProofW ρkill0 (annotate proofPair)).length = 1 := by decide

#eval (restrictProof ρkill0 proofPair).length
#eval (restrictProofW ρkill0 (annotate proofPair)).length
#eval (restrictCNF ρkill0 cnfPair).length
#eval proofSize proofPair

/-! ## §7 缺口登记（写在文件里，不藏）

1. **登记的 `RestrictionLemma` 是假命题**（`not_RestrictionLemma`，机检）。它是普通口径的
   存在性陈述，被 `(x₀)∧(¬x₀)` + `{x₀↦真}` 一击即破。修正有两个方向：
   (a) 换 W 口径（本文件 `RestrictionLemma_W`，无条件，规模/宽度/步数不增）；
   (b) 留普通口径，加 `ρ 不杀公理` + `ρ 不碰 pivot`（`RestrictionLemma_ordinary`，已证）。
   文献用 (a)。若下游（`ResolutionSizeWidth` 第 3 层的归纳）坚持要普通 `ResProof`，
   还需一个「weakening 步展开成普通步」的编译，本仓库没有——这是接口 1 的**定义**该改，
   而不是证明欠一笔。
2. **`HakenSurvivalEstimate` 仍未证**：本文件只给「限制引理 + 不增 + 下界搬运」；
   「宽 ≤ w 的子句在随机 `ρ` 下不被满足的比例 ≤ `2^w·3^(v−w)/3^v`」属于计数/概率，
   不在本文件。两者合起来才是 Haken 的递归主循环。
3. `RestrictionPreservesUnsat` 的逆方向**不成立**（限制可以杀掉可满足性，见 §2 反例），
   故 `satisfiable_restrictCNF_iff` 是「同向精确刻画」而非可满足性等价。
-/

end PvsNP.ResolutionRestrictionLemma
