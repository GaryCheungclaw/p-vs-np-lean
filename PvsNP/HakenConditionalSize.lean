/-
  PvsNP/HakenConditionalSize.lean — 条件式 PHP 规模下界的收口 + 非空真审计

  1. **主定理** `php_resolution_size_lower_conditional`：把
     `HakenSpaceV4.php_size_lower_noDrop_final` 的前提逐条显式列出
     （`href`/`hvars`/`hwidth`/`hnotbad`），结论写成实际可得的 `2^(n/4) ≤ proofSize π`。

  2. **非空真审计 —— 结论是负的，且已机检（不是「未证」）**：
     前提集**不可满足**。对任意 `π`（只要 `hvars` 成立、`n ≥ 2`），全赋值限制
     `fullIdx` 都是「非坏限制」：`μ` 从 `n+1` 掉到 `0`；且每条子句变元都 `< vOf n`，
     全赋值后限制成空句、宽度 `0 < n-1`。故 `BadBound` 恒真、`¬ BadBound` 恒假。
     于是主定理（及 V4 `php_size_lower_noDrop_final`）**是空真的**。
     根因：`BadBound` 的「好限制」只要求 `μ` 严格下降，没要求「只降 1、残余仍含
     `php k` 结构」；全赋值把 `μ` 一次打到 0，绕过 Haken 归纳真正需要的那步。

  3. **结构限制版**：`struct_width_ge_k` 给结构残余任何 W 反驳宽度 `≥ k`；配合显式
     宽度-规模权衡前提得条件式下界。缺口：残余公理宽度恰为 `k`
     （`residual_axiomWidth_eq`），故纯结构下界保证的指数 `proofWidthW σ - k` 可能是 0。
     §4 另给具体实例（`n = 8, k = 1`），说明 `struct_width_ge_k` 本身不空真且界紧。

  只读 import `HakenSpaceV4`/`HakenStructWidth`/`HakenStructRestrict`；
  零 `sorry`、零 `admit`、零新增 `axiom`；只写本文件。
-/
import PvsNP.HakenSpaceV4
import PvsNP.HakenStructWidth
import PvsNP.HakenStructRestrict

set_option linter.unusedVariables false

namespace PvsNP.HakenConditionalSize

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.HakenMeasure
open PvsNP.ResolutionWidth (clauseWidth)
open PvsNP.ResolutionRestriction (restrictClause restrictCNF mem_restrictCNF)
open PvsNP.HakenSurvival (RV)
open PvsNP.RestrictRefutation (WStep IsRefutationW proofWidthW proofSizeW annotate
  annotate_isRefutation)

/-! ## §1 与 V4 同型的口径别名 -/

/-- 窗口宽度（与 `HakenSpaceV4.vOf` 同一定义）。 -/
abbrev vOf (n : ℕ) : ℕ := PvsNP.HakenSpaceV4.vOf n

/-- 全限制族指标 `Fin (3^v)`。 -/
abbrev iotaOf (n : ℕ) : Type := PvsNP.HakenSpaceV4.iotaOf4 n

/-- 标准全限制族。 -/
noncomputable abbrev rhoOf (n : ℕ) : iotaOf n → Partial := PvsNP.HakenSpaceV4.rhoOf4 n

/-! ## §2 主定理：条件式规模下界（前提逐条显式） -/

/-- **条件式 PHP 规模下界**（`n = 4k`、`k ≥ 2`）。

    前提：
    * `href`：`π` 是 `php n` 的反驳；
    * `hvars`：`π` 每条子句的变元都落在窗口 `< vOf n` 内；
    * `hwidth`：`π` 每条子句宽 `≤ n`；
    * `hnotbad`：坏集满员（`¬ BadBound`，即不存在「`μ` 降且所有子句变窄」的限制）。

    结论：`2^(n/4) ≤ proofSize π`。

    ⚠️ 见 §3：`hnotbad` 与 `hvars` 不可同时成立（`n ≥ 2`），故本定理空真。
    保留它只是把既有条件式结果的接口原样固化，便于审计。 -/
theorem php_resolution_size_lower_conditional {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k)
    {π : ResProof}
    (href : IsRefutation π (php n))
    (hvars : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < vOf n)
    (hwidth : ∀ c ∈ clausesOf π, clauseWidth c ≤ n)
    (hnotbad : ¬ PvsNP.HakenIterate.BadBound n
      (fun _ => (none : Option Bool)) (n - 1) π (rhoOf n)) :
    2 ^ (n / 4) ≤ proofSize π :=
  PvsNP.HakenSpaceV4.php_size_lower_noDrop_final hk hn href hvars hwidth hnotbad

/-! ## §3 非空真审计：全赋值限制恒为「非坏限制」

`hvars` 成立、`n ≥ 2` 时 `badSet` 永远不是全集，即 `BadBound` 恒真、
`¬ BadBound` 恒假。故 §2 的前提集不可满足。 -/

/-- 全赋值函数：窗口每个变量都取 `some true`。 -/
def fullTrue (n : ℕ) : Fin (vOf n) → RV := fun _ => some true

/-- 全赋值在 `iotaOf n` 里的指标（`decode` 的原像）。 -/
noncomputable def fullIdx (n : ℕ) : iotaOf n :=
  (PvsNP.HakenWideSetCount.decode (vOf n)).symm (fullTrue n)

/-- 全赋值限制就是 `toPartialV` 铺出来的全 `some true`。 -/
theorem rhoOf_fullIdx (n : ℕ) :
    rhoOf n (fullIdx n) =
      PvsNP.HakenWideSetCount.toPartialV (vOf n) (fullTrue n) := by
  simp [rhoOf, fullIdx, PvsNP.HakenSpaceV4.rhoOf4,
    PvsNP.HakenWideSetCount.rhoOf]

/-- 全赋值下测度 `μ = 0`：每只鸽子都在洞 `0` 上被钉住。 -/
theorem mu_fullIdx (n : ℕ) (hn : 1 ≤ n) : mu n (rhoOf n (fullIdx n)) = 0 := by
  rw [rhoOf_fullIdx]
  unfold mu
  have halive : alive n (PvsNP.HakenWideSetCount.toPartialV (vOf n) (fullTrue n)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_alive] at hp
    obtain ⟨hpn, hnpin⟩ := hp
    apply hnpin
    refine ⟨0, by omega, ?_⟩
    rw [PvsNP.HakenWideSetCount.toPartialV_of_lt (fullTrue n)
      (PvsNP.HakenEncode.phpVar_lt_vOf hpn (by omega))]
    rfl
  rw [halive]; simp

/-- 全赋值下 `π` 的每条子句（变元都在窗口内）限制成空句。 -/
theorem restrictClause_fullIdx_nil {n : ℕ} {π : ResProof}
    (hvars : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < vOf n)
    {c : Clause} (hc : c ∈ clausesOf π) :
    restrictClause (rhoOf n (fullIdx n)) c = [] := by
  rw [rhoOf_fullIdx]; unfold restrictClause
  apply List.filter_eq_nil_iff.mpr
  intro l hl hnone
  rw [PvsNP.HakenWideSetCount.toPartialV_of_lt (fullTrue n) (hvars c hc l hl)] at hnone
  simp [fullTrue] at hnone

/-- 全赋值限制下 `isBadB = false`：
    * `μ` 严格下降（`0 < n+1`），故 `noDropB = false`；
    * 每条子句宽度 `0 < n-1`（`n ≥ 2`），故宽存留谓词全假。 -/
theorem isBadB_fullIdx {n : ℕ} (hn : 2 ≤ n) {π : ResProof}
    (hvars : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < vOf n) :
    isBadB n (fun _ => (none : Option Bool)) (n - 1) π (rhoOf n (fullIdx n)) = false := by
  unfold isBadB
  have hnd : noDropB n (fun _ => (none : Option Bool)) (rhoOf n (fullIdx n)) = false := by
    unfold noDropB
    have hmu : mu n (rhoOf n (fullIdx n)) = 0 := mu_fullIdx n (by omega)
    have he : mu n (fun _ => (none : Option Bool)) = n + 1 := mu_empty n
    rw [hmu, he]; simp
  have hwide : (clausesOf π).any
      (fun c => wideSurvivesB (n - 1) (rhoOf n (fullIdx n)) c) = false := by
    apply List.any_eq_false.mpr
    intro c hc
    unfold wideSurvivesB
    rw [restrictClause_fullIdx_nil hvars hc]
    have hzero : clauseWidth ([] : Clause) = 0 := by
      simp [clauseWidth, PvsNP.ResolutionWidth.clauseVars]
    rw [hzero]
    have hlt : ¬ (n - 1 ≤ 0) := by omega
    exact fun h => hlt (of_decide_eq_true h)
  rw [hnd, hwide]
  rfl

/-- 全赋值指标不在坏集里。 -/
theorem fullIdx_not_mem_badSet {n : ℕ} (hn : 2 ≤ n) {π : ResProof}
    (hvars : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < vOf n) :
    fullIdx n ∉ badSet n (fun _ => (none : Option Bool)) (n - 1) π (rhoOf n) := by
  simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [isBadB_fullIdx hn hvars]; exact Bool.false_ne_true

/-- **`hvars` ⇒ `BadBound`（坏集严格小于全族）**。 -/
theorem badBound_of_hvars {n : ℕ} (hn : 2 ≤ n) {π : ResProof}
    (hvars : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < vOf n) :
    PvsNP.HakenIterate.BadBound n (fun _ => (none : Option Bool)) (n - 1) π (rhoOf n) := by
  unfold PvsNP.HakenIterate.BadBound
  have hne : badSet n (fun _ => (none : Option Bool)) (n - 1) π (rhoOf n)
      ≠ (Finset.univ : Finset (iotaOf n)) := by
    intro heq
    have hmem : fullIdx n ∈
        badSet n (fun _ => (none : Option Bool)) (n - 1) π (rhoOf n) := by
      rw [heq]
      exact Finset.mem_univ _
    exact fullIdx_not_mem_badSet hn hvars hmem
  have hssub : badSet n (fun _ => (none : Option Bool)) (n - 1) π (rhoOf n)
      ⊂ (Finset.univ : Finset (iotaOf n)) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩
  have hlt := Finset.card_lt_card hssub
  rwa [Finset.card_univ] at hlt

/-- **前提集不可满足**：`hvars` 与 `hnotbad` 不能同时成立（`n ≥ 2`）。
    这正是 §2 主定理空真的机器证明。 -/
theorem conditional_hypotheses_inconsistent {n : ℕ} (hn : 2 ≤ n) {π : ResProof}
    (hvars : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < vOf n)
    (hnotbad : ¬ PvsNP.HakenIterate.BadBound n
      (fun _ => (none : Option Bool)) (n - 1) π (rhoOf n)) :
    False :=
  hnotbad (badBound_of_hvars hn hvars)

/-- **不存在满足前提的见证**：没有任何 `π` 同时满足 `hvars` 与 `hnotbad`。 -/
theorem no_nonvacuous_witness {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ π : ResProof,
      (∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < vOf n) ∧
      (¬ PvsNP.HakenIterate.BadBound n
        (fun _ => (none : Option Bool)) (n - 1) π (rhoOf n)) := by
  rintro ⟨π, hvars, hnotbad⟩
  exact conditional_hypotheses_inconsistent hn hvars hnotbad

/-- 空真的「任意结论」形态：满足 §2 全部前提时，任何命题都成立。
    这是把「前提不可满足」直接展示出来的版本。 -/
theorem conditional_proof_is_vacuous {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k)
    {π : ResProof}
    (href : IsRefutation π (php n))
    (hvars : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < vOf n)
    (hwidth : ∀ c ∈ clausesOf π, clauseWidth c ≤ n)
    (hnotbad : ¬ PvsNP.HakenIterate.BadBound n
      (fun _ => (none : Option Bool)) (n - 1) π (rhoOf n))
    (P : Prop) : P :=
  False.elim (conditional_hypotheses_inconsistent (by omega) hvars hnotbad)

/-! ## §4 结构限制版：`struct_width_ge_k` + 条件计数

`struct_width_ge_k`（`HakenStructWidth`）只给**宽度**下界。要用它推规模，
必须外加一条宽度-规模权衡。这里把权衡写成显式前提（不假装它是定理），
并把缺口机检出来：残余公式的公理宽度恰为 `k`，所以纯结构数据能保证的
指数 `proofWidthW σ - k` 可能为 0。 -/

/-- 结构残差的子句形状：要么是留鸽句 `pigeonClause k p`，要么是留洞句
    `holeClause a b h`（`a < b ≤ k`、`h < k`）。 -/
theorem residual_clause_shape {n k : ℕ} (hk : k ≤ n) {c : Clause}
    (hc : c ∈ restrictCNF (PvsNP.HakenStructRestrict.ρS k) (php n)) :
    (∃ p, p ≤ k ∧ c = pigeonClause k p) ∨
      (∃ a b h, a < b ∧ b ≤ k ∧ h < k ∧ c = holeClause a b h) := by
  obtain ⟨c₀, hc₀, hnk, rfl⟩ :=
    (mem_restrictCNF (PvsNP.HakenStructRestrict.ρS k) (php n) c).mp hc
  rcases PvsNP.ResolutionWidth.mem_php_cases hc₀ with
    ⟨p, hp, rfl⟩ | ⟨a, b, h, hab, hb, hh, rfl⟩
  · by_cases hpk : p ≤ k
    · exact Or.inl ⟨p, hpk, PvsNP.HakenStructRestrict.restrictClause_pigeonClause_S hpk hk⟩
    · exact absurd (PvsNP.HakenStructRestrict.pigeonClause_S_killed (by omega) hp) hnk
  · have hcond : ¬ (k ≤ h ∨ k < a ∨ k < b) :=
      fun hc' => hnk (PvsNP.HakenStructRestrict.holeClause_S_killed hab hc')
    push Not at hcond
    obtain ⟨hhlt, hak, hbk⟩ := hcond
    exact Or.inr ⟨a, b, h,
      hab, hbk, hhlt, PvsNP.HakenStructRestrict.holeClause_S_unchanged hak hbk hhlt⟩

/-- 结构残差每条子句宽度 `≤ k`（需 `k ≥ 2` 处理洞句的宽度 2）。 -/
theorem residual_width_le {n k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ n) {c : Clause}
    (hc : c ∈ restrictCNF (PvsNP.HakenStructRestrict.ρS k) (php n)) :
    clauseWidth c ≤ k := by
  rcases residual_clause_shape hk hc with ⟨p, -, rfl⟩ | ⟨a, b, h, hab, -, -, rfl⟩
  · rw [PvsNP.ResolutionWidth.pigeonClause_width]
  · have hne : a ≠ b := by omega
    rw [PvsNP.HakenStructRestrict.holeClause_width_two hne]
    omega

/-- 结构残差里存在宽恰为 `k` 的子句（留鸽句 `pigeonClause k 0`）。 -/
theorem residual_exists_width_k {n k : ℕ} (hk : k ≤ n) :
    ∃ c ∈ restrictCNF (PvsNP.HakenStructRestrict.ρS k) (php n), clauseWidth c = k := by
  refine ⟨pigeonClause k 0, ?_, PvsNP.ResolutionWidth.pigeonClause_width k 0⟩
  rw [mem_restrictCNF]
  exact ⟨pigeonClause n 0, pigeonClause_mem_php (by omega),
    PvsNP.HakenStructRestrict.pigeonClause_S_notKilled (by omega),
    (PvsNP.HakenStructRestrict.restrictClause_pigeonClause_S (by omega) hk).symm⟩

/-- **缺口机检**：结构残差的公理宽度恰为 `k`。
    因此任何 BW 型权衡的指数 `proofWidthW σ - axiomWidth` 只能从
    `proofWidthW σ - k` 起步；而 `struct_width_ge_k` 只保证它 `≥ 0`。 -/
theorem residual_axiomWidth_eq {n k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ n) :
    PvsNP.ResolutionWidth.axiomWidth
      (restrictCNF (PvsNP.HakenStructRestrict.ρS k) (php n)) = k := by
  apply le_antisymm
  · unfold PvsNP.ResolutionWidth.axiomWidth
    apply PvsNP.ResolutionWidth.foldr_max_le
    intro w hw
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
    exact residual_width_le hk2 hk hc
  · obtain ⟨c, hc, hwc⟩ := residual_exists_width_k hk
    have hmem : clauseWidth c ∈
        (restrictCNF (PvsNP.HakenStructRestrict.ρS k) (php n)).map clauseWidth :=
      List.mem_map.mpr ⟨c, hc, rfl⟩
    have := PvsNP.ResolutionWidth.le_foldr_max hmem
    rwa [hwc] at this

/-- **结构限制版条件式规模下界**：
    * `struct_width_ge_k` 给 `k ≤ proofWidthW σ`；
    * 外加显式的宽度-规模权衡前提（唯一未证的一块）给规模界。

    结论把两块并排列出，方便审计：宽度界无条件，规模界条件于 `htrade`。 -/
theorem struct_size_lower_conditional {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    {σ : List WStep}
    (hσ : PvsNP.RestrictRefutation.IsRefutationW σ
      (restrictCNF (PvsNP.HakenStructRestrict.ρS k) (php n)))
    (htrade : ∀ {τ : List WStep},
      PvsNP.RestrictRefutation.IsRefutationW τ
        (restrictCNF (PvsNP.HakenStructRestrict.ρS k) (php n)) →
      2 ^ (PvsNP.RestrictRefutation.proofWidthW τ -
        PvsNP.ResolutionWidth.axiomWidth
          (restrictCNF (PvsNP.HakenStructRestrict.ρS k) (php n))) ≤
        PvsNP.RestrictRefutation.proofSizeW τ) :
    k ≤ PvsNP.RestrictRefutation.proofWidthW σ ∧
      2 ^ (PvsNP.RestrictRefutation.proofWidthW σ -
        PvsNP.ResolutionWidth.axiomWidth
          (restrictCNF (PvsNP.HakenStructRestrict.ρS k) (php n))) ≤
        PvsNP.RestrictRefutation.proofSizeW σ :=
  ⟨PvsNP.HakenStructWidth.struct_width_ge_k hk1 hk hσ, htrade hσ⟩

/-! ### §4.1 具体实例：`n = 8, k = 1`（`struct_width_ge_k` 不空真、界紧）

`php 1` 的公理逐字落在残差 `restrictCNF (ρS 1) (php 8)` 里，`phpOneProof` 因此是其
反驳；标注后 `struct_width_ge_k` 给 `1 ≤ 宽度`，实际宽度 2，界被公理宽度 `k = 1` 取到。 -/

/-- `php 1` 的每条公理都在 `restrictCNF (ρS 1) (php 8)` 里。 -/
theorem php1_embeds_residual_k1 :
    ∀ c ∈ php 1, c ∈ restrictCNF (PvsNP.HakenStructRestrict.ρS 1) (php 8) := by
  intro c hc
  rcases PvsNP.ResolutionWidth.mem_php_cases hc with
    ⟨p, hp, rfl⟩ | ⟨a, b, h, hab, hb, hh, rfl⟩
  · rw [mem_restrictCNF]
    exact ⟨pigeonClause 8 p, pigeonClause_mem_php (by omega),
      PvsNP.HakenStructRestrict.pigeonClause_S_notKilled (by omega),
      (PvsNP.HakenStructRestrict.restrictClause_pigeonClause_S (by omega)
        (by norm_num : (1 : ℕ) ≤ 8)).symm⟩
  · have ha : a = 0 := by omega
    have hb1 : b = 1 := by omega
    have hh0 : h = 0 := by omega
    subst a
    subst b
    subst h
    rw [mem_restrictCNF]
    exact ⟨holeClause 0 1 0,
      holeClause_mem_php (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      PvsNP.HakenStructRestrict.holeClause_S_notKilled
        (by norm_num) (by norm_num) (by norm_num),
      (PvsNP.HakenStructRestrict.holeClause_S_unchanged
        (by norm_num) (by norm_num) (by norm_num)).symm⟩

/-- 于是 `phpOneProof` 也是该残差的反驳。 -/
theorem residual_k1_refutable :
    IsRefutation phpOneProof (restrictCNF (PvsNP.HakenStructRestrict.ρS 1) (php 8)) :=
  ⟨PvsNP.ProofAnalysis.ValidFrom.mono (php 1)
      (restrictCNF (PvsNP.HakenStructRestrict.ρS 1) (php 8))
      (fun c hc => php1_embeds_residual_k1 c hc) phpOneProof php_one_refutable.1,
    php_one_refutable.2⟩

/-- 标注成 W 证明后仍是该残差的反驳。 -/
theorem residual_k1_Wrefutable :
    PvsNP.RestrictRefutation.IsRefutationW
      (PvsNP.RestrictRefutation.annotate phpOneProof)
      (restrictCNF (PvsNP.HakenStructRestrict.ρS 1) (php 8)) :=
  PvsNP.RestrictRefutation.annotate_isRefutation residual_k1_refutable

/-- 非空真实例：`struct_width_ge_k` 在 `n = 8, k = 1` 上真的被用到了。 -/
theorem struct_width_ge_k_instance :
    1 ≤ PvsNP.RestrictRefutation.proofWidthW
      (PvsNP.RestrictRefutation.annotate phpOneProof) :=
  PvsNP.HakenStructWidth.struct_width_ge_k (n := 8) (k := 1)
    (by norm_num) (by norm_num) residual_k1_Wrefutable

/-- 该 W 证明的宽度是 2（`annotate` 不改变宽度）。 -/
theorem residual_k1_width :
    PvsNP.RestrictRefutation.proofWidthW
      (PvsNP.RestrictRefutation.annotate phpOneProof) = 2 := by
  decide

end PvsNP.HakenConditionalSize
