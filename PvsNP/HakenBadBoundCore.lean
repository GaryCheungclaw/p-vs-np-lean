/-
  PvsNP/HakenBadBoundCore.lean — 收紧「好限制」：μ **恰降 1** 的坏集与坏界（core 接口）

  `HakenConditionalSize` 机检出的空真：旧 `isBadB`/`badSet` 的「好」只要求 μ **严格降**，
  全赋值把 μ 从 `n+1` 一次打到 `0` 就「合格」，残差成了空句堆。`HakenGoodRestrict` 把
  *谓词* 收紧成 `GoodStep`，但坏集/坏界仍停在旧口径。本文件补这一层（不改任何既有文件）：

  §1 `GoodB2`/`IsBadB2`/`isBadB2`/`badSet2`/`BadBound2`：好 = μ 恰降 1 + 无同洞双真 +
     残差嵌入 `php (n-1)` + 全子句变窄；
  §2 `badSet ⊆ badSet2`、`BadBound2 ⇒ BadBound`、严格包含见证（μ 一次降 2 的限制）；
  §3 `BadBound2 ⇒ ∃ 好限制`（μ 恰降 1 + 结构四件套）；
  §4 一致性：`GoodB2`（空限制为基）⇒ `GoodStep`，故 `¬ GoodStep ⇒ isBadB2`，全赋值必坏；
  §5 非空真：`goodRho` 是新好限制，`n = 2, π = phpOneProof, W = 3` 具体见证。

  诚实条款：**没有**证 `BadBound2` 本身（需把 union bound 改成「恰降 1」的计数）；本文件
  只交付谓词/坏集/取好限制的接口与单调性。零 `sorry`/零新增 `axiom`。
-/
import PvsNP.HakenIterate
import PvsNP.HakenGoodRestrict

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace PvsNP.HakenBadBoundCore

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.HakenMeasure
open PvsNP.HakenIterate (BadBound)
open PvsNP.ResolutionRestriction (restrictClause restrictCNF restrictClause_width_le)
open PvsNP.ResolutionWidth (clauseWidth)
open PvsNP.HakenGoodRestrict
  (noDoubleTrue PhpEmbeds GoodStep goodRho goodRho_isGood goodRho_mu fullAssign mu_fullAssign
   not_goodStep_fullAssign)

/-! ## §1 定义：μ 恰降 1 的「好」与对应的「坏集/坏界」 -/

/-- **新「好限制」**：`μ` 从 `ρ₀` 到 `ρi` **恰降 1**（`mu ρi + 1 = mu ρ₀`）、无同洞双真、
    残差仍逐字嵌入 `php (n-1)`、且 `π` 的每条子句限制后都窄于 `W`。
    与旧口径的区别只在第一项：旧口径是「严格降」，这里是「恰降 1」。 -/
def GoodB2 (n : ℕ) (ρ₀ : Partial) (W : ℕ) (π : ResProof) (ρi : Partial) : Prop :=
  mu n ρi + 1 = mu n ρ₀ ∧
    noDoubleTrue n ρi ∧
    PhpEmbeds n ρi ∧
    ∀ c ∈ clausesOf π, clauseWidth (restrictClause ρi c) < W

/-- **新「坏限制」的命题形态**：`¬ GoodB2`。 -/
def IsBadB2 (n : ℕ) (ρ₀ : Partial) (W : ℕ) (π : ResProof) (ρi : Partial) : Prop :=
  ¬ GoodB2 n ρ₀ W π ρi

/-- 新「坏」的可判定封装（与旧 `isBadB : … → Bool` 同形）。
    结构条件（`noDoubleTrue`/`PhpEmbeds`）是命题，这里用经典可判定性包成 `Bool`；
    一切使用都走 `isBadB2_eq_true_iff`。 -/
noncomputable def isBadB2 (n : ℕ) (ρ₀ : Partial) (W : ℕ) (π : ResProof) (ρi : Partial) : Bool :=
  by classical exact if IsBadB2 n ρ₀ W π ρi then true else false

theorem isBadB2_eq_true_iff {n : ℕ} {ρ₀ : Partial} {W : ℕ} {π : ResProof} {ρi : Partial} :
    isBadB2 n ρ₀ W π ρi = true ↔ IsBadB2 n ρ₀ W π ρi := by
  classical
  rw [isBadB2]
  by_cases h : IsBadB2 n ρ₀ W π ρi <;> simp [h]

/-- `isBadB2` 的「坏 ⇔ ¬好」形式（后续证明直接用这一条）。 -/
theorem isBadB2_true_iff_not_good {n : ℕ} {ρ₀ : Partial} {W : ℕ} {π : ResProof}
    {ρi : Partial} :
    isBadB2 n ρ₀ W π ρi = true ↔ ¬ GoodB2 n ρ₀ W π ρi :=
  isBadB2_eq_true_iff

/-- 好限制一定不坏。 -/
theorem isBadB2_eq_false_of_goodB2 {n : ℕ} {ρ₀ : Partial} {W : ℕ} {π : ResProof}
    {ρi : Partial} (h : GoodB2 n ρ₀ W π ρi) : isBadB2 n ρ₀ W π ρi = false := by
  cases hb : isBadB2 n ρ₀ W π ρi with
  | false => rfl
  | true => exact absurd h (isBadB2_true_iff_not_good.mp hb)

section Family

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **新坏集**：族 `ρ : ι → Partial` 里使 `isBadB2` 成立的指标（与旧 `badSet` 同形）。 -/
noncomputable def badSet2 (n : ℕ) (ρ₀ : Partial) (W : ℕ) (π : ResProof)
    (ρ : ι → Partial) : Finset ι :=
  Finset.univ.filter (fun i => isBadB2 n ρ₀ W π (ρ i) = true)

omit [DecidableEq ι] in
theorem mem_badSet2 {n : ℕ} {ρ₀ : Partial} {W : ℕ} {π : ResProof} {ρ : ι → Partial} {i : ι} :
    i ∈ badSet2 n ρ₀ W π ρ ↔ isBadB2 n ρ₀ W π (ρ i) = true := by
  simp only [badSet2, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **新坏界**：新坏集严格小于限制总数（旧 `BadBound` 的收紧版）。 -/
def BadBound2 (n : ℕ) (ρ₀ : Partial) (W : ℕ) (π : ResProof) (ρ : ι → Partial) : Prop :=
  (badSet2 n ρ₀ W π ρ).card < Fintype.card ι

/-! ## §2 单调性：新坏集更大；新坏界更强

旧坏 =「μ 没降 或 有子句仍宽」；新坏 =「μ 没**恰降 1** 或 缺结构 或 有子句仍宽」。
新「好」⇒ 旧「好」，故旧坏 ⊆ 新坏。 -/

/-- 好限制（新口径）⇒ `noDropB = false`（μ 确实降了）。 -/
theorem noDropB_eq_false_of_goodB2 {n : ℕ} {ρ₀ : Partial} {W : ℕ} {π : ResProof}
    {ρi : Partial} (h : GoodB2 n ρ₀ W π ρi) : noDropB n ρ₀ ρi = false := by
  have hlt : mu n ρi < mu n ρ₀ := by have := h.1; omega
  unfold noDropB
  have hdec : decide (mu n ρi < mu n ρ₀) = true := decide_eq_true hlt
  rw [hdec]; rfl

/-- 好限制（新口径）⇒ 没有任何子句「宽存留」。 -/
theorem any_wideSurvivesB_eq_false_of_goodB2 {n : ℕ} {ρ₀ : Partial} {W : ℕ} {π : ResProof}
    {ρi : Partial} (h : GoodB2 n ρ₀ W π ρi) :
    (clausesOf π).any (fun c => wideSurvivesB W ρi c) = false := by
  apply List.any_eq_false.mpr
  intro c hc
  have hlt : clauseWidth (restrictClause ρi c) < W := h.2.2.2 c hc
  unfold wideSurvivesB
  intro h
  have hle : W ≤ clauseWidth (restrictClause ρi c) := of_decide_eq_true h
  omega

/-- 好限制（新口径）⇒ 旧 `isBadB = false`。 -/
theorem isBadB_eq_false_of_goodB2 {n : ℕ} {ρ₀ : Partial} {W : ℕ} {π : ResProof}
    {ρi : Partial} (h : GoodB2 n ρ₀ W π ρi) : isBadB n ρ₀ W π ρi = false := by
  unfold isBadB
  rw [noDropB_eq_false_of_goodB2 h, any_wideSurvivesB_eq_false_of_goodB2 h]
  rfl

omit [DecidableEq ι] in
/-- **旧坏集 ⊆ 新坏集**（新坏集更大：条件更严）。 -/
theorem badSet_subset_badSet2 (n : ℕ) (ρ₀ : Partial) (W : ℕ) (π : ResProof)
    (ρ : ι → Partial) : badSet n ρ₀ W π ρ ⊆ badSet2 n ρ₀ W π ρ := by
  intro i hi
  rw [mem_badSet2, isBadB2_true_iff_not_good]
  intro hgood
  simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [isBadB_eq_false_of_goodB2 hgood] at hi
  exact Bool.noConfusion hi

/-- **`BadBound2 ⇒ BadBound`**：新坏界成立时旧坏界也成立（同一个不等式沿子集传）。 -/
theorem badBound_of_badBound2 {n : ℕ} {ρ₀ : Partial} {W : ℕ} {π : ResProof}
    {ρ : ι → Partial} (h : BadBound2 n ρ₀ W π ρ) : BadBound n ρ₀ W π ρ := by
  unfold BadBound BadBound2 at *
  exact lt_of_le_of_lt (Finset.card_le_card (badSet_subset_badSet2 n ρ₀ W π ρ)) h

/-- **旧「坏集满员」⇒ 新「坏集满员」**：旧假设 `¬ BadBound` 推不出新界需要的 `¬ BadBound2`
    的反面——它反而蕴含 `¬ BadBound2`。这条说明主定理的假设必须同步改成 `¬ BadBound2`，
    否则仍是空真（见 `paper/IMPACT_badbound.md`）。 -/
theorem not_badBound2_of_not_badBound {n : ℕ} {ρ₀ : Partial} {W : ℕ} {π : ResProof}
    {ρ : ι → Partial} (h : ¬ BadBound n ρ₀ W π ρ) : ¬ BadBound2 n ρ₀ W π ρ := by
  intro h2
  exact h (badBound_of_badBound2 h2)

end Family

/-! ### §2.1 严格包含见证：μ 一次降 2 的限制

`n = 3, ρi = pin (crit 0 0) 1 1`：`μ` 从 4 掉到 2——旧口径合格（`isBadB = false`），
新口径坏（`isBadB2 = true`）；取 `π = []` 把差异隔离在 `μ` 一项上。 -/
theorem old_good_not_new_good :
    isBadB 3 (fun _ => (none : Option Bool)) 0 [] (pin (crit 0 0) 1 1) = false ∧
      isBadB2 3 (fun _ => (none : Option Bool)) 0 [] (pin (crit 0 0) 1 1) = true := by
  have hμ2 : mu 3 (pin (crit 0 0) 1 1) = 2 := by
    have h := mu_pin_add_one (n := 3) (ρ := crit 0 0) (p := 1) (h := 1)
      (by norm_num) (by norm_num)
      (not_pinned_pin_of_ne (n := 3) (ρ := fun _ => (none : Option Bool)) (p := 0) (q := 1)
        (h := 0) (by norm_num) (not_pinned_empty 3 1))
    have hc : mu 3 (crit 0 0) = 3 := mu_crit (by norm_num) (by norm_num)
    omega
  constructor
  · unfold isBadB noDropB
    have hlt : mu 3 (pin (crit 0 0) 1 1) < mu 3 (fun _ => (none : Option Bool)) := by
      rw [mu_empty]; omega
    have hdec : decide (mu 3 (pin (crit 0 0) 1 1) < mu 3 (fun _ => none)) = true :=
      decide_eq_true hlt
    rw [hdec]
    rfl
  · rw [isBadB2_true_iff_not_good]
    intro hg
    have h1 : mu 3 (pin (crit 0 0) 1 1) + 1 = mu 3 (fun _ => (none : Option Bool)) := hg.1
    rw [hμ2, mu_empty] at h1
    omega

/-- 具体成员关系：指标 `0 : Fin 1` 在新坏集里、不在旧坏集里。 -/
theorem badSet_ssubset_witness :
    ∃ i : Fin 1,
      i ∈ badSet2 3 (fun _ => (none : Option Bool)) 0 []
          (fun _ => pin (crit 0 0) 1 1) ∧
        i ∉ badSet 3 (fun _ => (none : Option Bool)) 0 []
          (fun _ => pin (crit 0 0) 1 1) := by
  obtain ⟨hold, hnew⟩ := old_good_not_new_good
  refine ⟨0, ?_, ?_⟩
  · rw [mem_badSet2]; exact hnew
  · intro hmem
    simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [hold] at hmem
    exact Bool.noConfusion hmem

/-! ## §3 `BadBound2 ⇒ ∃ 好限制`（带 μ 恰降 1 + 结构） -/

section Family2

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **`BadBound2` ⇒ 存在新口径的好限制**（镜像 `good_of_badBound`，只是换了坏集）。 -/
theorem exists_goodB2_of_badBound2 (n : ℕ) (ρ₀ : Partial) (W : ℕ) (π : ResProof)
    (ρ : ι → Partial) (hbad : BadBound2 n ρ₀ W π ρ) :
    ∃ i : ι, GoodB2 n ρ₀ W π (ρ i) := by
  by_contra hall
  have huniv : badSet2 n ρ₀ W π ρ = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    rw [mem_badSet2, isBadB2_true_iff_not_good]
    intro hg
    exact hall ⟨i, hg⟩
  unfold BadBound2 at hbad
  rw [huniv, Finset.card_univ] at hbad
  exact absurd hbad (lt_irrefl _)

/-- 展开形态：μ **恰降 1** + 无同洞双真 + 残差嵌入 `php (n-1)` + 全子句变窄。 -/
theorem exists_exact_good_of_badBound2 (n : ℕ) (ρ₀ : Partial) (W : ℕ) (π : ResProof)
    (ρ : ι → Partial) (hbad : BadBound2 n ρ₀ W π ρ) :
    ∃ i : ι,
      mu n (ρ i) + 1 = mu n ρ₀ ∧
        noDoubleTrue n (ρ i) ∧
          PhpEmbeds n (ρ i) ∧
            ∀ c ∈ clausesOf π, clauseWidth (restrictClause (ρ i) c) < W := by
  obtain ⟨i, hi⟩ := exists_goodB2_of_badBound2 n ρ₀ W π ρ hbad
  exact ⟨i, hi⟩

/-- 兼容版：新口径直接给旧口径的「μ 降 + 全子句变窄」（旧定理的结论形态）。 -/
theorem exists_weak_good_of_badBound2 (n : ℕ) (ρ₀ : Partial) (W : ℕ) (π : ResProof)
    (ρ : ι → Partial) (hbad : BadBound2 n ρ₀ W π ρ) :
    ∃ i : ι, mu n (ρ i) < mu n ρ₀ ∧
      ∀ c ∈ clausesOf π, clauseWidth (restrictClause (ρ i) c) < W := by
  obtain ⟨i, hmu, -, -, hw⟩ := exists_exact_good_of_badBound2 n ρ₀ W π ρ hbad
  exact ⟨i, by omega, hw⟩

end Family2

/-! ## §4 与 `GoodStep` 的一致性：全赋值必坏

以空限制为基（`ρ₀ = fun _ => none`，`μ = n+1`）时，`GoodB2` 就是 `GoodStep`；
于是 `¬ GoodStep` 与 `isBadB2 = true` 是同一件事。 -/

/-- **`GoodB2`（空限制为基）⇒ `GoodStep`**：`mu ρi + 1 = n + 1` 即 `mu ρi = n`。 -/
theorem goodB2_imp_goodStep {n : ℕ} {W : ℕ} {π : ResProof} {ρi : Partial}
    (h : GoodB2 n (fun _ => (none : Option Bool)) W π ρi) : GoodStep n ρi := by
  obtain ⟨hmu, hnd, hemb, -⟩ := h
  refine ⟨?_, hnd, hemb⟩
  have he := mu_empty n
  omega

/-- **`¬ GoodStep` ⇒ 坏**（一致性：新坏集正好拒掉所有旧漏洞见证）。 -/
theorem isBadB2_of_not_goodStep {n : ℕ} {W : ℕ} {π : ResProof} {ρi : Partial}
    (h : ¬ GoodStep n ρi) :
    isBadB2 n (fun _ => (none : Option Bool)) W π ρi = true := by
  rw [isBadB2_true_iff_not_good]
  intro hg
  exact h (goodB2_imp_goodStep hg)

/-- **全赋值必坏**（与 `HakenGoodRestrict.not_goodStep_fullAssign` 对齐）：
    全赋值把 `μ` 从 `n+1` 一次打到 `0`，不满足「恰降 1」，故是新坏限制。 -/
theorem isBadB2_fullAssign {n : ℕ} (hn : 2 ≤ n) {W : ℕ} {π : ResProof} :
    isBadB2 n (fun _ => (none : Option Bool)) W π fullAssign = true :=
  isBadB2_of_not_goodStep (not_goodStep_fullAssign hn)

/-- 对照（旧口径的漏洞）：全赋值在旧 `isBadB` 下**不坏**（μ 严格降即可）。 -/
theorem old_not_bad_fullAssign {n : ℕ} (hn : 2 ≤ n) :
    isBadB n (fun _ => (none : Option Bool)) 0 [] fullAssign = false := by
  unfold isBadB noDropB
  have hlt : mu n fullAssign < mu n (fun _ => (none : Option Bool)) := by
    rw [mu_fullAssign (by omega), mu_empty]; omega
  have hdec : decide (mu n fullAssign < mu n (fun _ => none)) = true := decide_eq_true hlt
  rw [hdec]
  rfl

/-! ## §5 非空真：新的好限制确实存在

`goodRho n`（`HakenGoodRestrict`）钉死最后一只鸽子：`μ` 从 `n+1` 恰降到 `n`，无同洞双真，
残差逐字含 `php (n-1)`；「全子句变窄」只依赖 `π` 的原始宽度（限制只删字面量）。 -/
/-- **非空真（一般形态）**：`π` 的每条子句原本就窄于 `W` ⇒ `goodRho n` 是新好限制。 -/
theorem goodB2_goodRho {n : ℕ} (hn : 2 ≤ n) {W : ℕ} {π : ResProof}
    (hW : ∀ c ∈ clausesOf π, clauseWidth c < W) :
    GoodB2 n (fun _ => (none : Option Bool)) W π (goodRho n) := by
  obtain ⟨hmu, hnd, hemb⟩ := goodRho_isGood hn
  refine ⟨?_, hnd, hemb, ?_⟩
  · rw [mu_empty]; omega
  · intro c hc
    have hb : clauseWidth c < W := hW c hc
    have hle := restrictClause_width_le (goodRho n) c
    omega

/-- 可计算宽度检查（`#eval`/`decide` 用；避免对无限域做 `∀` 的 `decide`）。 -/
def widthsLtB (W : ℕ) (l : List Clause) : Bool :=
  l.all (fun c => decide (clauseWidth c < W))

theorem widthsLtB_iff {W : ℕ} {l : List Clause} :
    widthsLtB W l = true ↔ ∀ c ∈ l, clauseWidth c < W := by
  unfold widthsLtB
  rw [List.all_eq_true]
  exact ⟨fun h c hc => of_decide_eq_true (h c hc), fun h c hc => decide_eq_true (h c hc)⟩
/-- 具体见证：`n = 2`、`π = phpOneProof`（两条归结步）、`W = 3`。 -/
theorem goodB2_witness :
    GoodB2 2 (fun _ => (none : Option Bool)) 3 phpOneProof (goodRho 2) :=
  goodB2_goodRho (by norm_num) (widthsLtB_iff.mp (by decide))
/-- 该见证的 μ 读数：空限制 3 → `goodRho 2` 的 2（**恰降 1**）。 -/
example : mu 2 (goodRho 2) = 2 := goodRho_mu (by norm_num)

/-! ## §6 `#eval` 读数 -/

-- 空限制与好限制的 μ：`php 8` 上 9 → 8（恰降 1）
#eval (mu 8 (fun _ => (none : Option Bool)), mu 8 (goodRho 8))
-- 全赋值的 μ：0（一次降到底 ⇒ 新口径必坏）
#eval mu 8 fullAssign
-- `phpOneProof` 的 clause 宽度检查（见证 `goodB2_witness` 用的就是它）
#eval widthsLtB 3 (clausesOf phpOneProof)
-- `php 8` 限制后的残差条数（与 `php 7` 条数对照，结构仍在）
#eval ((restrictCNF (goodRho 8) (php 8)).length, (php 7).length)

end PvsNP.HakenBadBoundCore
