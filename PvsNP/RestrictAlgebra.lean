/-
  PvsNP/RestrictAlgebra.lean — AC⁰ 发动机 R1：限制的代数结构
  把 `Restriction.lean` 的「部分赋值 / 限制」升级成**能复合的代数对象**：
  §1 `comp ρ₂ ρ₁`（先 `ρ₁`，未定处按 `ρ₂` 补）+ 幺半群律（空限制为单位元）。
  §2 `litVal` 接口：已定处取内层、未定处取外层。
  §3 `residual ρ t`：`t` 中 `ρ` 仍未定的文字（确定了的对 AND/OR 都可丢）。
  §4 **主定理 `restrict_comp` / `restrictDNF_comp`**：
       `F (comp ρ₂ ρ₁) t = match F ρ₁ t with
          | some b => some b | none => F ρ₂ (residual ρ₁ t)`。
     不是 `Option.bind`——`bind` 把「内层未定」直接变 `none`，丢掉「外层还能定」
     的信息；§6 `bind_law_fails` 给了机检反例。
  §5 单调性 `restrict_mono`；§6 退化（空限制 / 全限制 = 直接求值）；
  §7 支撑集 `support ρ s`（有限窗口：`Partial` 是 `ℕ → Option Bool`，支撑可无穷）
     `⊆ support ρ₁ s ∪ support ρ₂ s`；§8 三个具体限制复合的 `#eval` 表。
  零 `sorry` / `admit` / 新 `axiom`；只 import `PvsNP.Restriction`。
-/
import PvsNP.Restriction
namespace PvsNP
/-! ## §1 复合与幺半群 -/
/-- `comp ρ₂ ρ₁`：先施加 `ρ₁`；`ρ₁` 已定处以 `ρ₁` 为准，未定处取 `ρ₂`。 -/
def comp (ρ₂ ρ₁ : Partial) : Partial :=
  fun n => match ρ₁ n with
    | some b => some b
    | none => ρ₂ n
@[simp] lemma comp_apply (ρ₂ ρ₁ : Partial) (n : ℕ) :
    comp ρ₂ ρ₁ n = (match ρ₁ n with | some b => some b | none => ρ₂ n) := rfl
@[simp] lemma comp_empty_left (ρ : Partial) : comp ρ (fun _ => none) = ρ := by funext n; cases h : ρ n <;> simp [comp, h]
@[simp] lemma comp_empty_right (ρ : Partial) : comp (fun _ => none) ρ = ρ := by funext n; cases h : ρ n <;> simp [comp, h]
/-- **结合律**：`(Partial, comp, 空限制)` 是幺半群。 -/
theorem comp_assoc (ρ₃ ρ₂ ρ₁ : Partial) :
    comp (comp ρ₃ ρ₂) ρ₁ = comp ρ₃ (comp ρ₂ ρ₁) := by
  funext n; simp only [comp]
  cases ρ₁ n with
  | some b => rfl
  | none => cases ρ₂ n <;> rfl
/-! ## §2 `litVal` 接口 -/
lemma litVal_eq_none_iff (ρ : Partial) (l : Lit) : litVal ρ l = none ↔ ρ l.1 = none := by cases h : ρ l.1 <;> simp [litVal, h]
lemma litVal_comp_of_some (ρ₂ ρ₁ : Partial) (l : Lit) {b : Bool}
    (h : ρ₁ l.1 = some b) : litVal (comp ρ₂ ρ₁) l = litVal ρ₁ l := by
  simp [litVal, comp, h]
lemma litVal_comp_of_none (ρ₂ ρ₁ : Partial) (l : Lit)
    (h : ρ₁ l.1 = none) : litVal (comp ρ₂ ρ₁) l = litVal ρ₂ l := by
  simp [litVal, comp, h]
/-! ## §3 残余文字 -/
/-- `t` 中 `ρ` 仍未定的文字（`litVal ρ l = none`）。 -/
def residual (ρ : Partial) (t : List Lit) : List Lit :=
  t.filter (fun l => (litVal ρ l).isNone)
lemma mem_residual {ρ : Partial} {t : List Lit} {l : Lit} :
    l ∈ residual ρ t ↔ l ∈ t ∧ litVal ρ l = none := by
  rw [residual, List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    cases hv : litVal ρ l with
    | none => rfl
    | some b => simp [hv] at h2
  · rintro ⟨h1, h2⟩; exact ⟨h1, by simp [h2]⟩
/-! ## §4 主定理：复合律（AND / OR 共用泛型证明） -/
/-- `Option Bool` 的元素只能是互异的 `z, e`（都是 `some _`）或 `none`。 -/
lemma option_bool_cases (z e : Option Bool) (hze : z ≠ e)
    (hz : z = some true ∨ z = some false) (he : e = some true ∨ e = some false)
    (o : Option Bool) : o = z ∨ o = e ∨ o = none := by
  revert z e o; decide
/-- 泛型复合律：`F` 只须对「吸收值 `z`」「单位值 `e`」有结构刻画。 -/
theorem compose_generic {F : Partial → List Lit → Option Bool} {z e : Option Bool}
    (hF_z : ∀ (ρ : Partial) (t : List Lit), F ρ t = z ↔ ∃ l ∈ t, litVal ρ l = z)
    (hF_e : ∀ (ρ : Partial) (t : List Lit), F ρ t = e ↔ ∀ l ∈ t, litVal ρ l = e)
    (hz : z = some true ∨ z = some false) (he : e = some true ∨ e = some false)
    (hze : z ≠ e) (ρ₂ ρ₁ : Partial) (t : List Lit) :
    F (comp ρ₂ ρ₁) t
      = (match F ρ₁ t with | some b => some b | none => F ρ₂ (residual ρ₁ t)) := by
  have hzn : (none : Option Bool) ≠ z := by rcases hz with h | h <;> simp [h]
  have hen : (none : Option Bool) ≠ e := by rcases he with h | h <;> simp [h]
  have hcase := option_bool_cases z e hze hz he
  by_cases hP : F ρ₁ t = none
  · -- 内层未定（`F ρ₁ t = none`）：复合 = 外层作用在残余文字上
    rw [hP]
    have hno_z : ∀ l ∈ t, litVal ρ₁ l ≠ z :=
      fun l hl hv => hzn (hP ▸ (hF_z ρ₁ t).mpr ⟨l, hl, hv⟩)
    have hz_iff : F (comp ρ₂ ρ₁) t = z ↔ F ρ₂ (residual ρ₁ t) = z := by
      constructor
      · intro h
        obtain ⟨l, hl, hv⟩ := (hF_z (comp ρ₂ ρ₁) t).mp h
        by_cases h1 : ρ₁ l.1 = none
        · refine (hF_z ρ₂ _).mpr ⟨l, mem_residual.mpr
            ⟨hl, (litVal_eq_none_iff ρ₁ l).mpr h1⟩, ?_⟩
          rw [litVal_comp_of_none ρ₂ ρ₁ l h1] at hv; exact hv
        · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h1
          rw [litVal_comp_of_some ρ₂ ρ₁ l hc] at hv
          exact absurd hv (hno_z l hl)
      · intro h
        obtain ⟨l, hl, hv⟩ := (hF_z ρ₂ _).mp h
        obtain ⟨ht, hfree⟩ := mem_residual.mp hl
        refine (hF_z (comp ρ₂ ρ₁) t).mpr ⟨l, ht, ?_⟩
        rw [litVal_comp_of_none ρ₂ ρ₁ l ((litVal_eq_none_iff ρ₁ l).mp hfree)]; exact hv
    have he_iff : F (comp ρ₂ ρ₁) t = e ↔ F ρ₂ (residual ρ₁ t) = e := by
      constructor
      · intro h
        refine (hF_e ρ₂ _).mpr fun l hl => ?_
        obtain ⟨ht, hfree⟩ := mem_residual.mp hl
        have hv := (hF_e (comp ρ₂ ρ₁) t).mp h l ht
        rw [litVal_comp_of_none ρ₂ ρ₁ l ((litVal_eq_none_iff ρ₁ l).mp hfree)] at hv
        exact hv
      · intro h
        refine (hF_e (comp ρ₂ ρ₁) t).mpr fun l hl => ?_
        by_cases h1 : ρ₁ l.1 = none
        · have hv := (hF_e ρ₂ _).mp h l (mem_residual.mpr
            ⟨hl, (litVal_eq_none_iff ρ₁ l).mpr h1⟩)
          rw [litVal_comp_of_none ρ₂ ρ₁ l h1]; exact hv
        · cases hvl : litVal ρ₁ l with
          | none => exact absurd ((litVal_eq_none_iff ρ₁ l).mp hvl) h1
          | some c =>
            obtain ⟨cc, hcc⟩ := Option.ne_none_iff_exists'.mp h1
            rcases hcase (some c) with h' | h' | h'
            · exact absurd (hvl.trans h') (hno_z l hl)
            · rw [litVal_comp_of_some ρ₂ ρ₁ l hcc]; exact hvl.trans h'
            · exact absurd h' (by simp)
    by_cases hQz : F ρ₂ (residual ρ₁ t) = z
    · rw [hQz]; exact hz_iff.mpr hQz
    by_cases hQe : F ρ₂ (residual ρ₁ t) = e
    · rw [hQe]; exact he_iff.mpr hQe
    · have hQn : F ρ₂ (residual ρ₁ t) = none := by
        rcases hcase (F ρ₂ (residual ρ₁ t)) with h | h | h
        · exact absurd h hQz
        · exact absurd h hQe
        · exact h
      rw [hQn]
      rcases hcase (F (comp ρ₂ ρ₁) t) with h | h | h
      · exact absurd (hz_iff.mp h) hQz
      · exact absurd (he_iff.mp h) hQe
      · exact h
  · -- 内层已定：复合保持该值
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hP
    rw [hb]
    show F (comp ρ₂ ρ₁) t = some b
    rcases hcase (some b) with h | h | h
    · rw [h]
      obtain ⟨l, hl, hv⟩ := (hF_z ρ₁ t).mp (h ▸ hb)
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (by
        intro hn
        rw [show litVal ρ₁ l = none from (litVal_eq_none_iff ρ₁ l).mpr hn] at hv
        exact hzn hv)
      refine (hF_z (comp ρ₂ ρ₁) t).mpr ⟨l, hl, ?_⟩
      rw [litVal_comp_of_some ρ₂ ρ₁ l hc]; exact hv
    · rw [h]
      refine (hF_e (comp ρ₂ ρ₁) t).mpr fun l hl => ?_
      have hv := (hF_e ρ₁ t).mp (h ▸ hb) l hl
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (by
        intro hn
        rw [show litVal ρ₁ l = none from (litVal_eq_none_iff ρ₁ l).mpr hn] at hv
        exact hen hv)
      rw [litVal_comp_of_some ρ₂ ρ₁ l hc]; exact hv
    · exact absurd h (by simp)
/-- **主定理（AND 型项）**。 -/
theorem restrict_comp (ρ₂ ρ₁ : Partial) (t : List Lit) :
    restrictTerm (comp ρ₂ ρ₁) t
      = (match restrictTerm ρ₁ t with
         | some b => some b
         | none => restrictTerm ρ₂ (residual ρ₁ t)) :=
  compose_generic (F := restrictTerm) (z := some false) (e := some true)
    (fun ρ t => restrictTerm_some_false ρ t) (fun ρ t => restrictTerm_some_true ρ t)
    (Or.inr rfl) (Or.inl rfl) (by simp) ρ₂ ρ₁ t
/-- **主定理（OR 型子句）**：对偶形式，同一套 `residual`。 -/
theorem restrictDNF_comp (ρ₂ ρ₁ : Partial) (c : List Lit) :
    restrictDNF (comp ρ₂ ρ₁) c
      = (match restrictDNF ρ₁ c with
         | some b => some b
         | none => restrictDNF ρ₂ (residual ρ₁ c)) :=
  compose_generic (F := restrictDNF) (z := some true) (e := some false)
    (fun ρ t => restrictDNF_some_true ρ t) (fun ρ t => restrictDNF_some_false ρ t)
    (Or.inl rfl) (Or.inr rfl) (by simp) ρ₂ ρ₁ c
/-! ## §5 单调性 -/
/-- `Refines ρ' ρ`：`ρ'` 在 `ρ` 已定处取同值（信息更多）。 -/
def Refines (ρ' ρ : Partial) : Prop := ∀ n b, ρ n = some b → ρ' n = some b
lemma litVal_extends {ρ' ρ : Partial} (h : Refines ρ' ρ) (l : Lit) {b : Bool}
    (hv : litVal ρ l = some b) : litVal ρ' l = some b := by
  obtain ⟨c, hc⟩ : ∃ c, ρ l.1 = some c := by
    cases h' : ρ l.1 with
    | none => simp [litVal, h'] at hv
    | some c => exact ⟨c, rfl⟩
  have hcb : (c == l.2) = b := Option.some.inj (by simpa [litVal, hc] using hv)
  have h2 : litVal ρ' l = some (c == l.2) := by simp [litVal, h (l.1) c hc]
  rw [h2, hcb]
/-- **单调性**：`ρ'` 更确定 ⇒ 已定的化简结果原样保留。 -/
theorem restrict_mono {ρ' ρ : Partial} (h : Refines ρ' ρ) (t : List Lit) {b : Bool}
    (hv : restrictTerm ρ t = some b) : restrictTerm ρ' t = some b := by
  rcases b with _ | _
  · exact (restrictTerm_some_false ρ' t).mpr
      (by obtain ⟨l, hl, hf⟩ := (restrictTerm_some_false ρ t).mp hv
          exact ⟨l, hl, litVal_extends h l hf⟩)
  · exact (restrictTerm_some_true ρ' t).mpr
      (fun l hl => litVal_extends h l ((restrictTerm_some_true ρ t).mp hv l hl))
lemma refines_comp (ρ₂ ρ₁ : Partial) : Refines (comp ρ₂ ρ₁) ρ₁ := by
  intro n b h; simp [comp, h]
/-- 复合律的「内层已定」半边（下游常用形式）。 -/
theorem restrict_comp_determined (ρ₂ ρ₁ : Partial) (t : List Lit) {b : Bool}
    (h : restrictTerm ρ₁ t = some b) : restrictTerm (comp ρ₂ ρ₁) t = some b :=
  restrict_mono (refines_comp ρ₂ ρ₁) t h
/-! ## §6 退化情形与 `bind` 反例 -/
@[simp] lemma restrict_empty_nil : restrictTerm (fun _ => none) ([] : List Lit) = some true := rfl
lemma restrict_empty_cons (l : Lit) (t : List Lit) :
    restrictTerm (fun _ => none) (l :: t) = none := by
  have h1 : restrictTerm (fun _ => none) (l :: t) ≠ some false := by
    intro h
    obtain ⟨l', -, hl'⟩ := (restrictTerm_some_false _ _).mp h
    simp [litVal] at hl'
  have h2 : restrictTerm (fun _ => none) (l :: t) ≠ some true := by
    intro h
    have hh := (restrictTerm_some_true _ _).mp h l (by simp)
    simp [litVal] at hh
  rcases hv : restrictTerm (fun _ => none) (l :: t) with _ | b
  · rfl
  · cases b
    · exact absurd hv h1
    · exact absurd hv h2
/-- 全赋值下 AND 型的直接求值。 -/
def evalTerm (σ : ℕ → Bool) (t : List Lit) : Bool := t.all (fun l => σ l.1 == l.2)
/-- **全限制**：整赋值下的化简 = 直接求值。 -/
theorem restrict_full (σ : ℕ → Bool) : ∀ t : List Lit,
    restrictTerm (fun n => some (σ n)) t = some (evalTerm σ t)
  | [] => rfl
  | l :: t => by
      have ih := restrict_full σ t
      have hcons : restrictTerm (fun n => some (σ n)) (l :: t)
          = andStep (some (σ l.1 == l.2)) (restrictTerm (fun n => some (σ n)) t) := rfl
      rw [hcons, ih]
      show andStep (some (σ l.1 == l.2)) (some (evalTerm σ t))
        = some ((σ l.1 == l.2) && evalTerm σ t)
      cases hσ : (σ l.1 == l.2) <;> cases hy : evalTerm σ t <;> simp [andStep]
/-- **`bind` 版复合律不成立**（机检反例）：`t = [x₀, x₁]`，`ρ₁` 只定 `x₀=1`，
    `ρ₂` 把 `x₁` 定假 ⇒ 左边 `some false`，右边 `none.bind _ = none`。 -/
theorem bind_law_fails :
    let ρ₁ : Partial := fun n => if n = 0 then some true else none
    let ρ₂ : Partial := fun n => if n = 1 then some false else none
    let t : List Lit := [(0, true), (1, true)]
    restrictTerm (comp ρ₂ ρ₁) t = some false ∧
      (restrictTerm ρ₁ t).bind (fun _ => restrictTerm ρ₂ t) = none := by
  decide
/-! ## §7 支撑集（有限窗口） -/
/-- `Partial` 的支撑可能无穷；在有限窗口 `s` 上取支撑。 -/
def support (ρ : Partial) (s : Finset ℕ) : Finset ℕ := s.filter (fun n => (ρ n).isSome)
lemma mem_support {ρ : Partial} {s : Finset ℕ} {n : ℕ} : n ∈ support ρ s ↔ n ∈ s ∧ ρ n ≠ none := by
  simp [support, Finset.mem_filter, Option.isSome_iff_ne_none]
/-- 复合的支撑落在两个支撑的并里。 -/
theorem support_comp_subset (ρ₂ ρ₁ : Partial) (s : Finset ℕ) :
    support (comp ρ₂ ρ₁) s ⊆ support ρ₁ s ∪ support ρ₂ s := by
  intro n hn
  obtain ⟨hns, hne⟩ := mem_support.mp hn
  by_cases h1 : ρ₁ n = none
  · refine Finset.mem_union.mpr (Or.inr (mem_support.mpr ⟨hns, ?_⟩))
    rwa [comp_apply, h1] at hne
  · exact Finset.mem_union.mpr (Or.inl (mem_support.mpr ⟨hns, h1⟩))
/-! ## §8 `#eval`：三个具体限制的复合表 -/
/-- ℝ：`x₀=1, x₁=0` -/
def ρR : Partial := fun n => match n with | 0 => some true | 1 => some false | _ => none
/-- 𝔹：`x₁=1, x₂=0`（与 ℝ 在 `x₁` 上冲突，测优先级） -/
def ρB : Partial := fun n => match n with | 1 => some true | 2 => some false | _ => none
/-- ℂ：`x₀=0, x₃=1` -/
def ρC : Partial := fun n => match n with | 0 => some false | 3 => some true | _ => none
-- 变量 0..3 上的有效赋值
#eval (List.range 4).map (fun n => comp ρB ρR n)           -- [1, 0, 0, 未定]
#eval (List.range 4).map (fun n => comp ρR ρB n)           -- [1, 1, 0, 未定]
#eval (List.range 4).map (fun n => comp ρC (comp ρB ρR) n) -- [1, 0, 0, 1]
def termT1 : List Lit := [(0, true), (3, true)]  -- 要 x₀=1, x₃=1
def termT2 : List Lit := [(1, true)]             -- 要 x₁=1（测 ℝ/𝔹 冲突）
def termT3 : List Lit := [(4, true)]             -- x₄ 谁都定不了
#eval restrictTerm (comp ρB ρR) termT2   -- x₁ 以 ℝ 为准（0）⇒ some false
#eval restrictTerm (comp ρR ρB) termT2   -- x₁ 以 𝔹 为准（1）⇒ some true
#eval restrictTerm (comp ρB ρR) termT1   -- ℂ 还没上，x₃ 未定 ⇒ none
#eval restrictTerm (comp ρC (comp ρB ρR)) termT1  -- x₀←ℝ(1), x₃←ℂ(1) ⇒ some true
#eval restrictTerm (comp ρC (comp ρB ρR)) termT3  -- none
-- 主定理两边对拍：内层（𝔹）未定 ⇒ 取外层（ℂ）作用在残余上，两侧相等
#eval (restrictTerm (comp ρC ρB) termT1, restrictTerm ρC (residual ρB termT1))
#eval (residual ρB termT1)               -- 期望 [(0, true), (3, true)]
-- DNF 对偶
#eval restrictDNF (comp ρB ρR) [(0, false), (1, true)]  -- 两个文字都假 ⇒ some false
#eval restrictDNF (comp ρB ρR) [(1, false)]             -- x₁=0 ⇒ ¬x₁ 真 ⇒ some true
-- 支撑
#eval (List.range 5).filter (fun n => decide (n ∈ support (comp ρB ρR) (Finset.range 5)))
-- 期望 [0, 1, 2]
#eval (List.range 5).filter (fun n => decide (n ∈ support (comp ρC (comp ρB ρR)) (Finset.range 5)))
-- 期望 [0, 1, 2, 3]
end PvsNP
