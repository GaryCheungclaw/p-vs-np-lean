/-
  PvsNP/WStepElim.lean — 弱反驳口径 `IsRefutationW` 的**语义**与**消去**

  `RestrictRefutation.lean` 只做了「restriction 不破坏弱反驳」那一半；本文件补：

  §1 `validFromW_sound`：σ 满足 `avail` ⇒ σ 满足派生出的每个结论句
     （弱步靠 `weakL_sat`/`weakR_sat`，归结步靠 `clauseSat_of_legal`）。
  §2 主定理 `isRefutationW_unsat`（+ 逆否 `satisfiable_not_isRefutationW`）。
  §3 `avail` 单调 `validFromW_mono` / `WStep.OK` 单调 `wstep_OK_mono`。
  §4 消去桥（真的一半）：全 `res` 时标签可丢（`isRefutationW_res_last`），
     由此 `IsRefutationW (annotate π) φ ↔ IsRefutation π φ`（需 `π.lastOut = some []`）。
  §5 消去桥（反例）：任务书那条**无条件**桥是**假的**——`φ = [[]]` 有弱反驳
     （`emptyFormula_isRefutationW`）但无普通反驳（`no_refutation_single_empty`）。
  §6 缺口定位：唯一不可消去的自由就是 `[] ∈ φ` 快捷分支
     （`lastOutW_nil_of_no_empty_axiom`；单步弱收空 ⟺ `[] ∈ φ`）。

  零 `sorry` / 零 `admit` / 零新增 `axiom`；只写本文件。`#eval` 只报具体数字，非证明。
-/
import PvsNP.RestrictRefutation

namespace PvsNP.WStepElim

open PvsNP.ProofAnalysis
open PvsNP.RestrictRefutation

/-! ## §1 序列级可靠性 -/

/-- **弱派生的可靠性**：`avail` 全被 σ 满足 ⇒ 派生里出现的每个结论句都被 σ 满足。
对 `steps` 归纳；`avail` 每步只追加结论句，故不变式逐层保持。 -/
theorem validFromW_sound (σ : ℕ → Bool) :
    ∀ (steps : List WStep) (avail : CNF),
      (∀ c ∈ avail, ClauseSat c σ) → ValidFromW avail steps →
      ∀ c ∈ avail ++ steps.map (fun w => w.step.out), ClauseSat c σ := by
  intro steps
  induction steps with
  | nil =>
      intro avail hav _ c hc
      have hc' : c ∈ avail := by simpa using hc
      exact hav c hc'
  | cons w rest ih =>
      intro avail hav hv c hc
      obtain ⟨s, k⟩ := w
      obtain ⟨hok, hrest⟩ := hv
      -- 把第一步的结论句并入 `avail`，继续保持「全被满足」
      have hav' : ∀ c ∈ avail ++ [s.out], ClauseSat c σ := by
        intro c hc
        rcases List.mem_append.mp hc with h | h
        · exact hav c h
        · rw [List.mem_singleton] at h
          subst h
          cases k
          · -- 真归结步：`clauseSat_of_legal`
            obtain ⟨hleg, hl, hr⟩ := hok
            exact clauseSat_of_legal hleg (hav s.left hl) (hav s.right hr)
          · -- 单亲弱化：父句被满足 ⇒ 结论（父句子集）被满足
            exact weakL_sat hok rfl (hav s.left hok.1)
          · exact weakR_sat hok rfl (hav s.right hok.1)
      have ih' := ih (avail ++ [s.out]) hav' hrest
      have hc' : c ∈ (avail ++ [s.out]) ++ rest.map (fun w => w.step.out) := by
        simpa [List.map_cons, List.append_assoc] using hc
      exact ih' c hc'

/-- 推论（可直接用的形态）：弱派生的**每个**公理 + 每个结论句都被满足。 -/
theorem validFromW_all_sat {σ : ℕ → Bool} {φ : CNF} {π : List WStep}
    (hσ : CNFSat φ σ) (h : ValidFromW φ π) :
    ∀ c ∈ π.map (fun w => w.step.out), ClauseSat c σ := by
  have hall := validFromW_sound σ π φ hσ h
  intro c hc
  exact hall c (List.mem_append.mpr (Or.inr hc))

/-! ## §2 主定理：弱反驳 ⇒ 不可满足 -/

/-- 可满足的公式**没有**弱反驳（逆否形态，最常用）。 -/
theorem satisfiable_not_isRefutationW {φ : CNF} (h : Satisfiable φ) (π : List WStep) :
    ¬ IsRefutationW π φ := by
  obtain ⟨σ, hσ⟩ := h
  rintro ⟨hvalid, hend⟩
  rcases hend with hlast | hempty
  · -- 末句是空句：它是某一步的结论，被 σ 满足 ⇒ 与空句不可满足矛盾
    cases hg : π.getLast? with
    | none =>
        have hnone : lastOutW π = none := by simp [lastOutW, hg]
        rw [hnone] at hlast
        exact absurd hlast (by simp)
    | some w =>
        have hmem : w ∈ π := List.mem_of_getLast? hg
        have hw : w.step.out = [] := by
          have h2 : lastOutW π = some w.step.out := by simp [lastOutW, hg]
          rw [h2] at hlast
          exact Option.some.inj hlast
        have hall := validFromW_sound σ π φ hσ hvalid
        have hmem' : w.step.out ∈ φ ++ π.map (fun w => w.step.out) :=
          List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨w, hmem, rfl⟩))
        exact not_clauseSat_nil σ (hw ▸ hall w.step.out hmem')
  · -- 公理里就有空句
    exact not_clauseSat_nil σ (hσ [] hempty)

/-- **主定理**：弱反驳存在 ⇒ 公式不可满足。 -/
theorem isRefutationW_unsat {π : List WStep} {φ : CNF} (h : IsRefutationW π φ) :
    Unsatisfiable φ :=
  fun hsat => satisfiable_not_isRefutationW hsat π h

/-! ## §3 单调性（`avail` 只增不减） -/

theorem wstep_OK_mono {w : WStep} {avail avail' : CNF}
    (hsub : ∀ c ∈ avail, c ∈ avail') (h : w.OK avail) : w.OK avail' := by
  obtain ⟨s, k⟩ := w
  cases k
  · obtain ⟨hleg, hl, hr⟩ := h
    exact ⟨hleg, hsub _ hl, hsub _ hr⟩
  · exact ⟨hsub _ h.1, h.2⟩
  · exact ⟨hsub _ h.1, h.2⟩

/-- `ValidFromW` 对 `avail` 单调（父句集变大不影响合法性）。 -/
theorem validFromW_mono :
    ∀ {avail avail' : CNF} {steps : List WStep},
      (∀ c ∈ avail, c ∈ avail') → ValidFromW avail steps → ValidFromW avail' steps := by
  intro avail avail' steps
  induction steps generalizing avail avail' with
  | nil => intro _ _; trivial
  | cons w rest ih =>
      intro hsub h
      obtain ⟨hok, hrest⟩ := h
      obtain ⟨s, k⟩ := w
      refine ⟨wstep_OK_mono hsub hok, ih ?_ hrest⟩
      intro c hc
      rcases List.mem_append.mp hc with h' | h'
      · exact List.mem_append_left _ (hsub c h')
      · rw [List.mem_singleton] at h'
        subst h'
        exact List.mem_append_right _ (List.mem_singleton_self _)

/-! ## §4 消去桥（可做的一半）：全 `res` 证明丢标签 -/

/-- 若证明里没有弱步，则 `ValidFromW` 就是 `ValidFrom`（标签可丢）。 -/
theorem validFromW_res_elim :
    ∀ {avail : CNF} {steps : List WStep},
      (∀ w ∈ steps, w.kind = WKind.res) →
      ValidFromW avail steps → ValidFrom avail (steps.map WStep.step) := by
  intro avail steps
  induction steps generalizing avail with
  | nil => intro _ _; trivial
  | cons w rest ih =>
      intro hk h
      obtain ⟨hok, hrest⟩ := h
      obtain ⟨s, k⟩ := w
      have hk0 : k = WKind.res := hk ⟨s, k⟩ (by simp)
      cases k
      · obtain ⟨hleg, hl, hr⟩ := hok
        exact ⟨hleg, hl, hr, ih (fun w hw => hk w (List.mem_cons_of_mem _ hw)) hrest⟩
      · cases hk0
      · cases hk0

/-- 标签与结论句的对应：`π.map WStep.step` 的末句正是 `lastOutW π`。 -/
theorem lastOutW_map_step (π : List WStep) :
    ResProof.lastOut (π.map WStep.step) = lastOutW π := by
  unfold ResProof.lastOut lastOutW
  rw [List.getLast?_map, Option.map_map]
  rfl

/-- **消去桥（全 `res` 版，无条件成立）**：无弱步且末句为空的弱反驳
可直接丢掉标签变成普通反驳。 -/
theorem isRefutationW_res_last {φ : CNF} {π : List WStep}
    (hk : ∀ w ∈ π, w.kind = WKind.res) (hvalid : ValidFromW φ π)
    (hlast : lastOutW π = some []) : IsRefutation (π.map WStep.step) φ :=
  ⟨validFromW_res_elim hk hvalid, by rw [lastOutW_map_step]; exact hlast⟩

/-- `annotate` 上的两口径**等价**：标准形状的证明（全部 `res`）里，
「弱反驳」与「普通反驳」是同一件事。
⚠️ 必须带 `π.lastOut = some []`：否则 `φ = [[]]`、`π = []` 仍是反例
（`IsRefutationW [] [[]]` 真、`IsRefutation [] [[]]` 假）。 -/
theorem isRefutationW_annotate_iff {φ : CNF} {π : ResProof}
    (hlast : π.lastOut = some []) :
    IsRefutationW (annotate π) φ ↔ IsRefutation π φ := by
  constructor
  · rintro ⟨hvalid, -⟩
    have hk : ∀ w ∈ annotate π, w.kind = WKind.res := by
      intro w hw
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp hw
      rfl
    have hv := validFromW_res_elim hk hvalid
    have hmap : (annotate π).map WStep.step = π := by
      rw [annotate, List.map_map]
      have hcomp : (WStep.step ∘ fun s => (⟨s, WKind.res⟩ : WStep)) = id := by
        funext s; rfl
      rw [hcomp]
      simp
    rw [hmap] at hv
    exact ⟨hv, hlast⟩
  · exact annotate_isRefutation

/-! ## §5 无条件消去桥是**假的**：`φ = [[]]` 反例 -/

/-- 从 `[[]]` 出发**不可能**走任何一步：唯一可用的父句是空句，
而合法步要求 `left` 含 `(pivot,true)`。故任何初始为 `[[]]` 的派生都是空序列。 -/
theorem validFrom_single_empty_eq_nil {π : ResProof} (h : ValidFrom [[]] π) : π = [] := by
  cases π with
  | nil => rfl
  | cons s rest =>
      obtain ⟨hleg, hl, -, -⟩ := h
      have hl' : s.left = [] := by simpa using hl
      have hmem : (s.pivot, true) ∈ s.left := hleg.1
      rw [hl'] at hmem
      exact absurd hmem (by simp)

/-- `[[]]` 没有普通反驳（空句不在任何合法步的父句位置上，也就无法收口）。 -/
theorem no_refutation_single_empty : ¬ ∃ π : ResProof, IsRefutation π [[]] := by
  rintro ⟨π, hvalid, hlast⟩
  have hnil := validFrom_single_empty_eq_nil hvalid
  subst hnil
  simp [ResProof.lastOut] at hlast

/-- 任务书里那条无条件的消去桥是**假的**（`φ = [[]]` 即反例）。 -/
theorem bridge_false :
    ¬ (∀ (π : List WStep) (φ : CNF), IsRefutationW π φ → ∃ π' : ResProof, IsRefutation π' φ) := by
  intro h
  obtain ⟨π', hπ'⟩ := h [] [[]] emptyFormula_isRefutationW
  exact no_refutation_single_empty ⟨π', hπ'⟩

/-! ## §6 缺口精确定位：唯一的「不可消去」自由来自 `[] ∈ φ` -/

/-- `[] ∉ φ` 时，弱反驳必须走真归结收口（`[] ∈ φ` 那支被排除）。 -/
theorem lastOutW_nil_of_no_empty_axiom {π : List WStep} {φ : CNF}
    (h : IsRefutationW π φ) (hne : [] ∉ φ) : lastOutW π = some [] := by
  obtain ⟨-, hend⟩ := h
  rcases hend with hlast | hempty
  · exact hlast
  · exact absurd hempty hne

/-- 单步 `weakL` 收成空句 ⇒ 父句是空句 ⇒ `[] ∈ φ`：单步弱反驳完全归约到 `[] ∈ φ`。 -/
theorem single_weakL_forces_empty_axiom {φ : CNF} {w : WStep}
    (h : IsRefutationW [w] φ) (hk : w.kind = WKind.weakL) : [] ∈ φ := by
  obtain ⟨hvalid, hend⟩ := h
  obtain ⟨s, k⟩ := w
  have hk' : k = WKind.weakL := hk
  cases k
  · cases hk'
  · obtain ⟨hok, -⟩ := hvalid
    rcases hend with hlast | hempty
    · have hout : s.out = [] := by
        have h2 : lastOutW [⟨s, WKind.weakL⟩] = some s.out := by simp [lastOutW]
        rw [h2] at hlast
        exact Option.some.inj hlast
      have hleft_nil : s.left = [] := by
        have hsub := hok.2
        rw [hout] at hsub
        cases hl : s.left with
        | nil => rfl
        | cons l ls =>
            have hmem : l ∈ s.left := by rw [hl]; simp
            exact absurd (hsub l hmem) (by simp)
      have hmem : s.left ∈ φ := hok.1
      rw [hleft_nil] at hmem
      exact hmem
    · exact hempty
  · cases hk'

/-- 单步 `weakR` 收成空句 ⇒ `[] ∈ φ`（与 `weakL` 对称）。 -/
theorem single_weakR_forces_empty_axiom {φ : CNF} {w : WStep}
    (h : IsRefutationW [w] φ) (hk : w.kind = WKind.weakR) : [] ∈ φ := by
  obtain ⟨hvalid, hend⟩ := h
  obtain ⟨s, k⟩ := w
  have hk' : k = WKind.weakR := hk
  cases k
  · cases hk'
  · cases hk'
  · obtain ⟨hok, -⟩ := hvalid
    rcases hend with hlast | hempty
    · have hout : s.out = [] := by
        have h2 : lastOutW [⟨s, WKind.weakR⟩] = some s.out := by simp [lastOutW]
        rw [h2] at hlast
        exact Option.some.inj hlast
      have hright_nil : s.right = [] := by
        have hsub := hok.2
        rw [hout] at hsub
        cases hr : s.right with
        | nil => rfl
        | cons l ls =>
            have hmem : l ∈ s.right := by rw [hr]; simp
            exact absurd (hsub l hmem) (by simp)
      have hmem : s.right ∈ φ := hok.1
      rw [hright_nil] at hmem
      exact hmem
    · exact hempty

/-! ## §7 具体数字（`#eval` 级证据，非证明） -/

/-- `annotate proofPair` 只 1 步（但 `proofSizeW` 是 2 个符号：1+1+0）：
  「步数」与「符号数」是两个数，别混。 -/
example : (annotate PvsNP.ResolutionRestriction.proofPair).length = 1 := by decide

/-- 丢标签逐字还原原证明（不是「长度相等」，而是列表相等）。 -/
example :
    (annotate PvsNP.ResolutionRestriction.proofPair).map WStep.step =
      PvsNP.ResolutionRestriction.proofPair := by decide

/-- `[[]]` 这个反例对象本身：`IsRefutationW [] [[]]` 非空真，但无普通反驳。 -/
example : IsRefutationW ([] : List WStep) [[]] := emptyFormula_isRefutationW

end PvsNP.WStepElim
