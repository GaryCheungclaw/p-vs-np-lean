/-
  PvsNP/ResolutionComplete.lean
  ## Resolution 完备性（不可满足 ⇒ 有反驳）
  地基：`PvsNP/ProofAnalysis.lean`（可靠性 `no_refutation_of_sat` 已证）。
  本文件补它 §5 登记为「未证」的那一半：
  §1  变量分裂 `restrictVar φ v b`（置 `x_v = b`：删掉含 `(v,b)` 的子句，
      其余子句删掉 `(v,¬b)` 字面量）
  §2  `unsat_split`：`φ` 不可满足 ⇒ 两半都不可满足（已证）
  §3  可导出性 `Deriv` / `Avail`，及其**对归结封闭**（已证，含 `ValidFrom` 的拼接引理）
  §4  模型存在引理：`Avail φ` 里没有「被部分赋值全 falsify 的子句」时，可以逐个变量
      赋值而不产生这种子句 —— 关键一步是**双分支都冲突 ⇒ 归结出更短的冲突子句**
      （这是标准「模型存在 / 归结闭包 ⇒ 可满足」证明，不需要 lifting，绕开了
       `ValidFrom` 的语法脆性）
  §5  **主定理 `resolution_complete`**：`φ` 不可满足 **且无空子句** ⇒ 存在反驳。
  §6  **诚实边界**：`ProofAnalysis.ResolutionComplete` 的**无前提版本是假的** ——
      `φ = [[]]` 不可满足但没有反驳（空子句不能当父句：`Legal` 要求 pivot 正文字出现）。
      本文件给出反例证明 `not_resolutionComplete`。所以完备性的正确陈述必须带
      「无空子句」前提（教科书写法也是先假定公式非空句）。
  §7  单变量实例 `resolution_complete_one_var`（主定理的推论；退化情形即 `[(x)]∧[(¬x)]`）
  §8  `#eval` 实测
  口径：`Lit := ℕ × Bool`、子句是 `List Lit`（可含重复/重言），`Legal` 要求
  pivot 正出现于左、负出现于右且两侧都无 pivot 对偶（非重言），结论句只需**包含**归结句
  （允许 weakening）。零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/
import Mathlib.Tactic
import PvsNP.ProofAnalysis
namespace PvsNP.Resolution
open PvsNP.ProofAnalysis
/-! ## §1 变量分裂 -/
/-- 置 `x_v = b` 后的 CNF：含 `(v,b)` 的子句被满足、直接删掉；其余子句删掉 `(v,¬b)` （以及任何 `v` 上的字面量 —— 若还含 `(v,¬b)` 就一并删）。 -/
def restrictVar (φ : CNF) (v : ℕ) (b : Bool) : CNF :=
  φ.filterMap (fun c =>
    if (v, b) ∈ c then none else some (c.filter (fun l => decide (l.1 ≠ v))))
/-- 分裂后的子句恰好是「不含 `(v,b)` 的原子句去掉全部 `v` 字面量」。 -/
theorem mem_restrict {φ : CNF} {v : ℕ} {b : Bool} {c' : Clause} : c' ∈ restrictVar φ v b ↔ ∃ c ∈ φ, (v, b) ∉ c ∧ c.filter (fun l => decide (l.1 ≠ v)) = c' := by
  simp only [restrictVar, List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, h⟩
    by_cases hv : (v, b) ∈ c
    · rw [if_pos hv] at h; exact absurd h (by simp)
    · rw [if_neg hv] at h
      exact ⟨c, hc, hv, Option.some.inj h⟩
  · rintro ⟨c, hc, hv, rfl⟩
    exact ⟨c, hc, by rw [if_neg hv]⟩
/-! ## §2 `unsat_split` -/
/-- 若 `σ` 满足 `φ|v=b`，则「`σ` 但把 `v` 改成 `b`」满足 `φ`。 -/
theorem sat_of_sat_restrict {φ : CNF} {v : ℕ} {b : Bool} {σ : ℕ → Bool} (h : CNFSat (restrictVar φ v b) σ) : CNFSat φ (fun x => if x = v then b else σ x) := by
  intro c hc
  by_cases hv : (v, b) ∈ c
  · exact ⟨(v, b), hv, by simp⟩
  · have hmem : c.filter (fun l => decide (l.1 ≠ v)) ∈ restrictVar φ v b :=
      (mem_restrict).mpr ⟨c, hc, hv, rfl⟩
    obtain ⟨l, hl, hsl⟩ := h _ hmem
    obtain ⟨hlc, hdec⟩ := List.mem_filter.mp hl
    have hlne : l.1 ≠ v := of_decide_eq_true hdec
    refine ⟨l, hlc, ?_⟩
    simpa [hlne] using hsl
/-- **分裂引理**：不可满足的公式，两个分支都不可满足。 -/
theorem unsat_split {φ : CNF} {v : ℕ} (h : Unsatisfiable φ) : Unsatisfiable (restrictVar φ v true) ∧ Unsatisfiable (restrictVar φ v false) :=
  ⟨fun ⟨σ, hσ⟩ => h ⟨_, sat_of_sat_restrict hσ⟩,
   fun ⟨σ, hσ⟩ => h ⟨_, sat_of_sat_restrict hσ⟩⟩
/-! ## §3 可导出性与归结封闭 -/
/-- `c` 可由 `φ` **导出**（有一条以 `c` 为末句的合法派生）。 -/
def Deriv (φ : CNF) (c : Clause) : Prop :=
  ∃ π : ResProof, ValidFrom φ π ∧ π.lastOut = some c
/-- 可用：公理，或已导出。 -/
def Avail (φ : CNF) (c : Clause) : Prop := c ∈ φ ∨ Deriv φ c
/-- 合法派生的拼接：先 `π₁`，再在扩充的可用集上跑 `π₂`。 -/
theorem validFrom_append {avail : CNF} {π₁ π₂ : ResProof} (h1 : ValidFrom avail π₁) (h2 : ValidFrom (avail ++ π₁.map ResStep.out) π₂) : ValidFrom avail (π₁ ++ π₂) := by
  induction π₁ generalizing avail with
  | nil => simpa using h2
  | cons s rest ih =>
      obtain ⟨hleg, hl, hr, hrest⟩ := h1
      have h2' : ValidFrom ((avail ++ [s.out]) ++ rest.map ResStep.out) π₂ := by
        simpa [List.map_cons, List.append_assoc] using h2
      exact ⟨hleg, hl, hr, ih hrest h2'⟩
/-- 追加一步后末句就是它的结论句。 -/
theorem lastOut_append_single (π : ResProof) (s : ResStep) : (π ++ [s]).lastOut = some s.out := by
  simp [ResProof.lastOut]
/-- **归结封闭**：两个可用子句做一步合法归结，结论句可导出。 -/
theorem deriv_of_legal {φ : CNF} {s : ResStep} (hleg : s.Legal) (hl : Avail φ s.left) (hr : Avail φ s.right) : Deriv φ s.out := by
  classical
  have key : ∀ c : Clause, Avail φ c →
      ∃ π : ResProof, ValidFrom φ π ∧ (c ∈ φ ∨ π.lastOut = some c) := by
    rintro c (hc | ⟨π, hv, hl'⟩)
    · exact ⟨[], trivial, Or.inl hc⟩
    · exact ⟨π, hv, Or.inr hl'⟩
  obtain ⟨π₁, hv₁, hc₁⟩ := key s.left hl
  obtain ⟨π₂, hv₂, hc₂⟩ := key s.right hr
  have hv₂' : ValidFrom (φ ++ π₁.map ResStep.out) π₂ :=
    ValidFrom.mono φ (φ ++ π₁.map ResStep.out)
      (fun c hc => List.mem_append_left _ hc) π₂ hv₂
  have h12 : ValidFrom φ (π₁ ++ π₂) :=
    validFrom_append (π₁ := π₁) (π₂ := π₂) hv₁ hv₂'
  have hstep : ValidFrom (φ ++ (π₁ ++ π₂).map ResStep.out) [s] := by
    refine ⟨hleg, ?_, ?_, trivial⟩
    · rcases hc₁ with h | h
      · exact List.mem_append_left _ h
      · obtain ⟨t, ht, hto⟩ := mem_of_lastOut h
        exact List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_append_left _ ht, hto⟩)
    · rcases hc₂ with h | h
      · exact List.mem_append_left _ h
      · obtain ⟨t, ht, hto⟩ := mem_of_lastOut h
        exact List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_append_right _ ht, hto⟩)
  refine ⟨π₁ ++ π₂ ++ [s],
    validFrom_append (π₁ := π₁ ++ π₂) (π₂ := [s]) h12 hstep, ?_⟩
  simpa [List.append_assoc] using lastOut_append_single (π₁ ++ π₂) s
/-! ## §4 模型存在（部分赋值 + 无冲突 ⇒ 可继续赋值） -/
/-- 部分赋值（`none` = 未赋值）**全 falsify** 子句 `c`。空句被真空 falsify —— 所以主定理必须假定 `φ` 里没有空子句。 -/
def Falsifies (α : ℕ → Option Bool) (c : Clause) : Prop :=
  ∀ l ∈ c, α l.1 = some (!l.2)
/-- 可用子句里有被全 falsify 的（即当前部分赋值已经「逼死」某条可用子句）。 -/
def Conflict (α : ℕ → Option Bool) (φ : CNF) : Prop :=
  ∃ c, Avail φ c ∧ Falsifies α c
/-- 把变量 `v` 赋成 `b`。 -/
def setVar (α : ℕ → Option Bool) (v : ℕ) (b : Bool) : ℕ → Option Bool :=
  fun x => if x = v then some b else α x
theorem Falsifies.append {α : ℕ → Option Bool} {a b : Clause} (ha : Falsifies α a) (hb : Falsifies α b) : Falsifies α (a ++ b) := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact ha l h
  · exact hb l h
/-- 全 falsify 在「删掉 `v` 字面量」后仍然全 falsify（用给 `v` 赋值前的 `α`）。 -/
theorem Falsifies.filter {α : ℕ → Option Bool} {v : ℕ} {b : Bool} {c : Clause} (h : Falsifies (setVar α v b) c) : Falsifies α (c.filter (fun l => decide (l.1 ≠ v))) := by
  intro l hl
  obtain ⟨hlc, hdec⟩ := List.mem_filter.mp hl
  have hlne : l.1 ≠ v := of_decide_eq_true hdec
  have := h l hlc
  simpa [setVar, hlne] using this
/-- 子句里 `v` 上的字面量必须是 `(v, ¬b)`，才可能被 `setVar α v b` falsify。 -/
theorem falsifies_polarity {α : ℕ → Option Bool} {v : ℕ} {b : Bool} {c : Clause} {b' : Bool} (hmem : (v, b') ∈ c) (h : Falsifies (setVar α v b) c) : b' = !b := by
  have hh := h (v, b') hmem
  have h1 : setVar α v b v = some b := by unfold setVar; exact if_pos rfl
  rw [h1] at hh
  have hb : b = !b' := Option.some.inj hh
  subst hb
  exact (Bool.not_not b').symm
/-- **核心引理**：若当前无冲突，则两个分支不可能都冲突。 -/
theorem not_conflict_both {φ : CNF} {α : ℕ → Option Bool} {v : ℕ} (h : ¬ Conflict α φ) : ¬ (Conflict (setVar α v true) φ ∧ Conflict (setVar α v false) φ) := by
  rintro ⟨⟨c₁, ha₁, hf₁⟩, ⟨c₂, ha₂, hf₂⟩⟩
  by_cases h1 : (v, false) ∈ c₁
  · by_cases h2 : (v, true) ∈ c₂
    · -- 两个分支的子句给出一个 `v` 上的归结，结论也在 `Avail` 里且被 `α` 全 falsify
      have hnf1 : (v, true) ∉ c₁ := by
        intro hmem
        have := falsifies_polarity hmem hf₁
        simp at this
      have hnf2 : (v, false) ∉ c₂ := by
        intro hmem
        have := falsifies_polarity hmem hf₂
        simp at this
      let st : ResStep :=
        { pivot := v, left := c₂, right := c₁,
          out := c₂.filter (fun l => decide (l.1 ≠ v)) ++
            c₁.filter (fun l => decide (l.1 ≠ v)) }
      have hres : st.resolventLits = st.out := rfl
      have hlegal : st.Legal :=
        ⟨h2, hnf2, h1, hnf1, by
          rw [hres]
          exact List.all_eq_true.mpr (fun l hl => by simp [hl])⟩
      have hout : Falsifies α st.out :=
        Falsifies.append (Falsifies.filter (v := v) (b := false) hf₂)
          (Falsifies.filter (v := v) (b := true) hf₁)
      exact h ⟨st.out, Or.inr (deriv_of_legal hlegal
        (show Avail φ st.left from ha₂) (show Avail φ st.right from ha₁)), hout⟩
    · -- `c₂` 没有 `v` 字面量 ⇒ 它已经被 `α` falsify
      have hnov : ∀ l ∈ c₂, l.1 ≠ v := by
        intro l hl hlv
        have hEq : (l.1, l.2) = l := rfl
        rw [hlv] at hEq
        have hl' : (v, l.2) ∈ c₂ := hEq ▸ hl
        have hb : l.2 = true := by
          have h := falsifies_polarity hl' hf₂
          simpa using h
        have hmem : (v, true) ∈ c₂ := by rw [← hb]; exact hl'
        exact h2 hmem
      have hf : Falsifies α c₂ := by
        intro l hl
        simpa [setVar, hnov l hl] using hf₂ l hl
      exact h ⟨c₂, ha₂, hf⟩
  · -- `c₁` 没有 `v` 字面量 ⇒ 它已经被 `α` falsify
    have hnov : ∀ l ∈ c₁, l.1 ≠ v := by
      intro l hl hlv
      have hEq : (l.1, l.2) = l := rfl
      rw [hlv] at hEq
      have hl' : (v, l.2) ∈ c₁ := hEq ▸ hl
      have hb : l.2 = false := by
        have h := falsifies_polarity hl' hf₁
        simpa using h
      have hmem : (v, false) ∈ c₁ := by rw [← hb]; exact hl'
      exact h1 hmem
    have hf : Falsifies α c₁ := by
      intro l hl
      simpa [setVar, hnov l hl] using hf₁ l hl
    exact h ⟨c₁, ha₁, hf⟩
/-- **逐变量赋值**：从空部分赋值出发，可以在任意有限变量表 `vs` 上赋值， 始终保持「无冲突」。 -/
theorem exists_assignment_avoiding : ∀ (vs : List ℕ) (φ : CNF) (α : ℕ → Option Bool), vs.Nodup → (∀ v ∈ vs, α v = none) → ¬ Conflict α φ → ∃ β, (∀ v ∈ vs, β v ≠ none) ∧ (∀ x, x ∉ vs → β x = α x) ∧ ¬ Conflict β φ := by
  intro vs
  induction vs with
  | nil =>
      intro φ α _ _ h
      exact ⟨α, by simp, by simp, h⟩
  | cons v vs ih =>
      intro φ α hnd hnone hconf
      have hnd' : vs.Nodup := (List.nodup_cons.mp hnd).2
      have hfresh : ∀ x ∈ vs, α x = none := fun x hx => hnone x (List.mem_cons_of_mem v hx)
      have hxnev : ∀ x ∈ vs, x ≠ v := by
        intro x hx hxv
        subst hxv
        exact (List.nodup_cons.mp hnd).1 hx
      have hnotboth := not_conflict_both (φ := φ) (α := α) (v := v) hconf
      -- 在某个分支上继续：`hb` 是该分支无冲突的证据
      have go : ∀ b : Bool, ¬ Conflict (setVar α v b) φ →
          ∃ β, (∀ u ∈ v :: vs, β u ≠ none) ∧
            (∀ x, x ∉ v :: vs → β x = α x) ∧ ¬ Conflict β φ := by
        intro b hb
        have hα1 : ∀ x ∈ vs, setVar α v b x = none := by
          intro x hx
          simp [setVar, hxnev x hx, hfresh x hx]
        obtain ⟨β, hβ1, hβ2, hβ3⟩ := ih φ (setVar α v b) hnd' hα1 hb
        refine ⟨β, ?_, ?_, hβ3⟩
        · intro u hu
          rcases List.mem_cons.mp hu with hEq | hu
          · rw [hEq]
            have hv : v ∉ vs := (List.nodup_cons.mp hnd).1
            rw [hβ2 v hv]
            unfold setVar
            simp
          · exact hβ1 u hu
        · intro x hx
          have hxv : x ≠ v := by
            intro h
            exact hx (by simpa [h] using (List.mem_cons_self v vs))
          rw [hβ2 x (fun h => hx (List.mem_cons_of_mem v h))]
          unfold setVar
          simp [hxv]
      by_cases hc : Conflict (setVar α v true) φ
      · exact go false (fun h2 => hnotboth ⟨hc, h2⟩)
      · exact go true hc
/-! ## §5 主定理：完备性（无空子句前提） -/
/-- **Resolution 完备性**：不可满足、且**不含空子句**的 CNF 一定有反驳。 证明走「模型存在」路线，绕开 lifting：设 `Avail φ`（公理 ∪ 可导出的子句）， 它对归结封闭（`deriv_of_legal`）。若没有 `[]` 可导出，则以空部分赋值起步， 逐变量赋值：两个分支都「冲突」时会归结出一个更短的冲突子句（`not_conflict_both`）， 矛盾；故总能选到无冲突的赋值。最终得到 `φ` 的满足赋值 —— 与不可满足性矛盾。 `φ` 不含空子句是必要的（见 §6 反例）。 -/
theorem resolution_complete {φ : CNF} (hne : ∀ c ∈ φ, c ≠ []) (hunsat : Unsatisfiable φ) : ∃ π : ResProof, IsRefutation π φ := by
  classical
  by_contra hno
  have hnoDeriv : ¬ Deriv φ [] := fun ⟨π, hv, hl⟩ => hno ⟨π, hv, hl⟩
  -- 空部分赋值下没有子句被全 falsify（否则它必须是空子句）
  have h0 : ¬ Conflict (fun _ => (none : Option Bool)) φ := by
    rintro ⟨c, hc, hf⟩
    have hc0 : c = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro l hl
      have hh := hf l hl
      exact nomatch hh
    rcases hc with hc | hc
    · exact hne c hc hc0
    · exact hnoDeriv (hc0 ▸ hc)
  -- 变量表：φ 里出现的所有变量
  let vs : List ℕ := (φ.flatten.map (fun l => l.1)).dedup
  have hnd : vs.Nodup := List.nodup_dedup _
  obtain ⟨β, hβ1, -, hβ3⟩ :=
    exists_assignment_avoiding vs φ (fun _ => none) hnd (by simp) h0
  -- 从 β 读出一个全赋值
  have hsat : CNFSat φ (fun x => (β x).getD false) := by
    intro c hc
    have hnf : ¬ Falsifies β c := fun hf => hβ3 ⟨c, Or.inl hc, hf⟩
    unfold Falsifies at hnf
    push_neg at hnf
    obtain ⟨l, hl, hlne⟩ := hnf
    have hmemvs : l.1 ∈ vs := by
      show l.1 ∈ (φ.flatten.map (fun l => l.1)).dedup
      rw [List.mem_dedup, List.mem_map]
      exact ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩
    have hbne : β l.1 ≠ none := hβ1 l.1 hmemvs
    obtain ⟨b, hb⟩ : ∃ b, β l.1 = some b := by
      cases h : β l.1 with
      | none => exact absurd h hbne
      | some b => exact ⟨b, rfl⟩
    refine ⟨l, hl, ?_⟩
    change (β l.1).getD false = l.2
    rw [hb]
    simp only [Option.getD_some]
    have hnb : b ≠ !l.2 := fun h => hlne (by rw [hb]; exact congrArg some h)
    cases hb' : b <;> cases hl' : l.2 <;> simp_all
  exact hunsat ⟨_, hsat⟩
/-! ## §6 诚实边界：无前提的 `ResolutionComplete` 是**假的** -/
/-- `[[]]`（只含空子句）不可满足。 -/
theorem unsat_singleton_nil : Unsatisfiable ([[]] : CNF) := by
  rintro ⟨σ, hσ⟩
  exact not_clauseSat_nil σ (hσ [] (by simp))
/-- 但 `[[]]` **没有**反驳：`ValidFrom` 要求父句 ∈ 可用集，而 `Legal` 要求 pivot 正文字出现在父句中 —— 空子句两者都做不到。 -/
theorem no_refutation_singleton_nil : ¬ ∃ π : ResProof, IsRefutation π [[]] := by
  rintro ⟨π, hv, hl⟩
  cases π with
  | nil => simp [ResProof.lastOut] at hl
  | cons s rest =>
      obtain ⟨hleg, hmem, -, -⟩ := hv
      have hleft : s.left = [] := by simpa using hmem
      have hp : (s.pivot, true) ∈ s.left := hleg.1
      rw [hleft] at hp
      exact absurd hp (by simp)
/-- 所以 `ProofAnalysis` 里登记的 `ResolutionComplete`（无前提版）**可被反驳**。 -/
theorem not_resolutionComplete : ¬ ResolutionComplete := by
  intro h
  obtain ⟨π, hπ⟩ := h [[]] unsat_singleton_nil
  exact no_refutation_singleton_nil ⟨π, hπ⟩
/-- 修正版（带无空子句前提）就是 §5 的 `resolution_complete`。 -/
def ResolutionCompleteNoEmpty : Prop :=
  ∀ φ : CNF, (∀ c ∈ φ, c ≠ []) → Unsatisfiable φ → ∃ π : ResProof, IsRefutation π φ
theorem resolutionCompleteNoEmpty_holds : ResolutionCompleteNoEmpty :=
  fun _ hne hunsat => resolution_complete hne hunsat
/-! ## §7 单变量实例（主定理推论） -/
/-- **单变量完备性**：字面量只用变量 `v` 的 CNF 也适用主定理（由 `resolution_complete` 直接得到；退化情形就是 `[(x)]∧[(¬x)]` 的一步反驳）。 -/
theorem resolution_complete_one_var {φ : CNF} {v : ℕ} (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 = v) (hne : ∀ c ∈ φ, c ≠ []) (hunsat : Unsatisfiable φ) : ∃ π : ResProof, IsRefutation π φ :=
  resolution_complete hne hunsat

/-! ## §8 可计算实例（`#eval`） -/
/-- `(x₀) ∧ (¬x₀)`。 -/
def cnfPair : CNF := [[(0, true)], [(0, false)]]
/-- 可满足：`(x₀ ∨ x₁) ∧ (¬x₀)`（`x₀=false` 即可）。 -/
def cnfSatOne : CNF := [[(0, true), (1, true)], [(0, false)]]
/-- Bool 版子句求值。 -/
def clauseB (σ : ℕ → Bool) (c : Clause) : Bool := c.any (fun l => σ l.1 == l.2)
/-- Bool 版 CNF 求值。 -/
def cnfB (σ : ℕ → Bool) (φ : CNF) : Bool := φ.all (clauseB σ)
/-- 在「变量 < n」的 `2^n` 个赋值上暴力判可满足。 -/
def satB (n : ℕ) (φ : CNF) : Bool :=
  (List.range (2 ^ n)).any (fun m => cnfB (fun v => (m / 2 ^ v) % 2 == 1) φ)
-- 1) 分裂 `(x₀)∧(¬x₀)` 置 x₀=true：含 (0,true) 的子句被删，另一句变空句 → [[]]
#eval restrictVar cnfPair 0 true
-- 2) 置 x₀=false：对称，另一句被删，这句变空句 → [[]]
#eval restrictVar cnfPair 0 false
-- 3) `(x₀∨x₁)∧(¬x₀)` 置 x₀=true：第一句被满足删掉，第二句变空句
#eval restrictVar cnfSatOne 0 true
-- 4) 置 x₀=false：第一句删掉 ¬x₀ 变 (x₁)，第二句被满足删掉
#eval restrictVar cnfSatOne 0 false
-- 5) 两支都不可满足（暴力，n=3）
#eval (satB 3 (restrictVar cnfPair 0 true), satB 3 (restrictVar cnfPair 0 false))
-- 6) 原公式也不可满足；可满足的那个公式两支至少一支可满足
#eval (satB 3 cnfPair, satB 3 (restrictVar cnfSatOne 0 true),
        satB 3 (restrictVar cnfSatOne 0 false))
-- 7) 单变量实例：一步反驳确实通过校验器
#eval isRefutationB [unitStep 0] cnfPair
-- 8) `[[]]` 没有任何反驳候选能过校验器（空父句过不了 Legal）
#eval isRefutationB [{ pivot := 0, left := [], right := [], out := [] }] [[]]
end PvsNP.Resolution