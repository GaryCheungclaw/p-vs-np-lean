/-
  PvsNP/Residual.lean — AC⁰ 发动机 R6：残余文字与限制迭代

  R1（`RestrictAlgebra.lean`）证了 `restrict_comp`：复合的化简不是 `Option.bind`，
  而是「内层已定则照抄，内层未定则外层作用在 `residual` 上」。本文件把这个
  `residual` 做**正式**，并把它变成**可迭代**的东西——深度 d 的必要条件。

  ## 内容与诚实条款

  * §1 `residual_eq_nil_iff`：`residual ρ t = []` ⟺ `t` 中每个文字都被 `ρ` 决定。
  * §2 **三条独立 spec**（任务书原文写「`residual = []` ⇒ `some true`」——
    **这句话是假的**：`t = [x₀]`、`ρ x₀ = 0` 时 `residual = []` 但结果是 `some false`。
    §5 给了机检反例 `residual_nil_does_not_decide`）。正确的三态刻画是：
      - `residual = []` **且**无被否证文字 ⇒ `some true`（`residual_spec_true`）
      - 存在被否证文字 ⇒ `some false`（`residual_spec_false`，语义方向即 R1 的
        `restrictTerm_some_false` 的 `mpr`；本文件新增的是**定量伴随**
        `residual_spec_false_shrinks`：此时残余严格变短）
      - 其余（残余非空且无被否证文字）⇒ `none`（`residual_spec_none`），
        其逆否 `residual_spec_none_ne`：结果 `none` ⇒ 残余**非空**。
  * §3 **`residual_comp`**：`residual (comp ρ₂ ρ₁) t = residual ρ₂ (residual ρ₁ t)`。
      这正是 R1 里 `bind` 版**失效**之后仍然成立的那条复合律（`bind_law_fails`）。
  * §4 `iterate`：列表从左到右依次复合；`iterate_spec` 把它对 `restrictTerm`
      的作用写成一次 `foldl`（状态 = 当前结果 × 当前残余）。
      `iterate_length`：迭代任意多个限制，残余长度**单调不增**且 ≤ 初始长度。
  * §6 `#eval`：三个限制依次打在 5 个文字的项上，打印残余链。

  零 `sorry` / `admit` / 新 `axiom`；只 import `PvsNP.RestrictAlgebra`。
-/
import PvsNP.RestrictAlgebra

namespace PvsNP

/-! ## §1 残余何时为空 -/

/-- `residual` 为空 ⟺ 项中每个文字都已被决定。 -/
theorem residual_eq_nil_iff (ρ : Partial) (t : List Lit) :
    residual ρ t = [] ↔ ∀ l ∈ t, litVal ρ l ≠ none := by
  rw [residual, List.filter_eq_nil_iff]
  simp [Option.isNone_iff_eq_none]

/-! ## §2 三态刻画（三条独立定理） -/

/-- spec ①：残余为空 + 无被否证文字 ⇒ `some true`。 -/
theorem residual_spec_true (ρ : Partial) (t : List Lit)
    (hres : residual ρ t = [])
    (hnf : ∀ l ∈ t, litVal ρ l ≠ some false) :
    restrictTerm ρ t = some true := by
  refine (restrictTerm_some_true ρ t).mpr fun l hl => ?_
  have hnn : litVal ρ l ≠ none := (residual_eq_nil_iff ρ t).mp hres l hl
  rcases hv : litVal ρ l with _ | b
  · exact absurd hv hnn
  · cases b
    · exact absurd hv (hnf l hl)
    · rfl

/-- spec ②（语义向）：存在被否证文字 ⇒ `some false`（R1 结构引理的直接使用）。 -/
theorem residual_spec_false (ρ : Partial) (t : List Lit)
    (h : ∃ l ∈ t, litVal ρ l = some false) :
    restrictTerm ρ t = some false :=
  (restrictTerm_some_false ρ t).mpr h

/-- spec ②（定量伴随，本文件新增）：被否证的文字一定被 `residual` 丢掉，
    所以残余**严格变短**。这是「残余长度」第一次真正下降的地方。 -/
theorem residual_spec_false_shrinks (ρ : Partial) (t : List Lit)
    (h : ∃ l ∈ t, litVal ρ l = some false) :
    (residual ρ t).length < t.length := by
  obtain ⟨l, hl, hlv⟩ := h
  have hle : (residual ρ t).length ≤ t.length := List.length_filter_le _ t
  have hne : (residual ρ t).length ≠ t.length := by
    intro heq
    have h' : (List.filter (fun l => (litVal ρ l).isNone) t).length = t.length := heq
    have hall := List.length_filter_eq_length_iff.mp h'
    have hh := hall l hl
    rw [hlv] at hh
    exact absurd hh (by simp)
  exact Nat.lt_of_le_of_ne hle hne

/-- spec ③（正向）：残余非空且无被否证文字 ⇒ `none`。 -/
theorem residual_spec_none (ρ : Partial) (t : List Lit)
    (hne : residual ρ t ≠ [])
    (hnf : ∀ l ∈ t, litVal ρ l ≠ some false) :
    restrictTerm ρ t = none := by
  have hex : ∃ l ∈ t, litVal ρ l = none := by
    by_contra hc
    push Not at hc
    exact hne ((residual_eq_nil_iff ρ t).mpr hc)
  obtain ⟨l, hl, hlv⟩ := hex
  rcases hh : restrictTerm ρ t with _ | b
  · rfl
  · cases b
    · obtain ⟨l', hl', hf⟩ := (restrictTerm_some_false ρ t).mp hh
      exact absurd hf (hnf l' hl')
    · exact absurd ((restrictTerm_some_true ρ t).mp hh l hl) (by rw [hlv]; simp)

/-- 全文字已定时结果必已定（`none` 不可能）。 -/
theorem restrictTerm_ne_none_of_all (ρ : Partial) : ∀ t : List Lit,
    (∀ l ∈ t, litVal ρ l ≠ none) → restrictTerm ρ t ≠ none
  | [], _ => by simp [restrictTerm]
  | l :: t, h => by
      have h1 : litVal ρ l ≠ none := h l (by simp)
      have h2 : restrictTerm ρ t ≠ none :=
        restrictTerm_ne_none_of_all ρ t (fun l' hl' => h l' (by simp [hl']))
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp h1
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h2
      show andStep (litVal ρ l) (restrictTerm ρ t) ≠ none
      rw [hb, hc]
      cases b <;> cases c <;> simp [andStep]

/-- spec ③（逆向/逆否）：结果 `none` ⇒ 残余**非空**。 -/
theorem residual_spec_none_ne (ρ : Partial) (t : List Lit)
    (h : restrictTerm ρ t = none) : residual ρ t ≠ [] :=
  fun hnil => restrictTerm_ne_none_of_all ρ t
    ((residual_eq_nil_iff ρ t).mp hnil) h

/-! ## §3 残余的真正复合律 -/

/-- 复合后「仍未定」⟺ 两层都未定。 -/
lemma isNone_litVal_comp (ρ₂ ρ₁ : Partial) (l : Lit) :
    (litVal (comp ρ₂ ρ₁) l).isNone = ((litVal ρ₁ l).isNone && (litVal ρ₂ l).isNone) := by
  cases h : ρ₁ l.1 with
  | some b => simp [litVal, h]
  | none => simp [litVal, h]

/-- **复合律（残余版）**：`bind` 版失效（`bind_law_fails`），但残余版成立——
    先施加 `ρ₁` 再取残余，与先复合再取残余，结果一致。 -/
theorem residual_comp (ρ₂ ρ₁ : Partial) (t : List Lit) :
    residual (comp ρ₂ ρ₁) t = residual ρ₂ (residual ρ₁ t) := by
  simp only [residual]
  rw [List.filter_filter]
  refine List.filter_congr fun l _ => ?_
  rw [isNone_litVal_comp]
  simp [Bool.and_comm]

/-! ## §4 迭代：依次施加一串限制 -/

/-- `iterate [ρ₁, ρ₂, …]`：先 `ρ₁`、再 `ρ₂`……（`ρs.foldl (comp · acc) 空`）。 -/
def iterate : List Partial → Partial
  | [] => fun _ => none
  | ρ :: ρs => comp (iterate ρs) ρ

/-- 头一步的展开。 -/
theorem iterate_cons (ρ : Partial) (ρs : List Partial) :
    iterate (ρ :: ρs) = comp (iterate ρs) ρ := rfl

/-- 逐步推进的残余（foldl 的「函数式」形式）。 -/
def foldRestrict : List Partial → List Lit → Option Bool
  | [], t => restrictTerm (fun _ => none) t
  | ρ :: ρs, t =>
      match restrictTerm ρ t with
      | some b => some b
      | none => foldRestrict ρs (residual ρ t)

/-- `iterate` 对 `restrictTerm` 的作用就是这条 foldl：已定即停，未定则带着残余前进。 -/
theorem iterate_spec : ∀ (ρs : List Partial) (t : List Lit),
    restrictTerm (iterate ρs) t = foldRestrict ρs t
  | [], t => rfl
  | ρ :: ρs, t => by
      show restrictTerm (comp (iterate ρs) ρ) t
        = (match restrictTerm ρ t with
           | some b => some b
           | none => foldRestrict ρs (residual ρ t))
      rw [restrict_comp]
      cases h : restrictTerm ρ t with
      | some b => rfl
      | none => exact iterate_spec ρs (residual ρ t)

/-- 把 `iterate` 写成**字面 foldl**：`ρs.foldl (fun acc ρ => comp ρ acc) 空`。 -/
lemma foldl_comp_acc (ρs : List Partial) (a b : Partial) :
    ρs.foldl (fun acc ρ' => comp ρ' acc) (comp a b)
      = comp (ρs.foldl (fun acc ρ' => comp ρ' acc) a) b := by
  induction ρs generalizing a with
  | nil => rfl
  | cons ρ ρs ih =>
      rw [List.foldl_cons, List.foldl_cons, ← comp_assoc]
      exact ih (a := comp ρ a)

lemma foldl_comp_start (ρs : List Partial) (ρ : Partial) :
    ρs.foldl (fun acc ρ' => comp ρ' acc) ρ
      = comp (ρs.foldl (fun acc ρ' => comp ρ' acc) (fun _ => none)) ρ := by
  have h := foldl_comp_acc ρs (fun _ => none) ρ
  rwa [comp_empty_right] at h

theorem iterate_foldl (ρs : List Partial) :
    iterate ρs = ρs.foldl (fun acc ρ => comp ρ acc) (fun _ => none) := by
  induction ρs with
  | nil => rfl
  | cons ρ ρs ih =>
      rw [iterate_cons, ih, List.foldl_cons]
      exact (foldl_comp_start ρs ρ).symm

/-! ## §5 迭代的残余长度单调不增 -/

lemma residual_length_le (ρ : Partial) (t : List Lit) :
    (residual ρ t).length ≤ t.length :=
  List.length_filter_le _ t

/-- 迭代一步的残余恒等式。 -/
theorem residual_iterate_step (ρ : Partial) (ρs : List Partial) (t : List Lit) :
    residual (iterate (ρ :: ρs)) t = residual (iterate ρs) (residual ρ t) := by
  rw [iterate_cons, residual_comp]

/-- **单调性**：迭代 k 个限制后，残余长度 ≤ 初始长度（具体归纳形式）。 -/
theorem iterate_length : ∀ (ρs : List Partial) (t : List Lit),
    (residual (iterate ρs) t).length ≤ t.length
  | [], t => by simpa [iterate] using residual_length_le (fun _ => none) t
  | ρ :: ρs, t => by
      rw [residual_iterate_step]
      exact le_trans (iterate_length ρs (residual ρ t)) (residual_length_le ρ t)

/-- 若迭代后结果仍是 `none`，则残余非空——长度至少 1。这是「深度 d 还需继续」的信号。 -/
theorem iterate_residual_none_nonempty (ρs : List Partial) (t : List Lit)
    (h : restrictTerm (iterate ρs) t = none) :
    0 < (residual (iterate ρs) t).length := by
  have hne := residual_spec_none_ne (iterate ρs) t h
  rcases hh : residual (iterate ρs) t with _ | ⟨a, as⟩
  · exact absurd hh hne
  · simp

/-! ## §6 反例：任务书里「残余空 ⇒ `some true`」是假的 -/

theorem residual_nil_does_not_decide :
    ¬ ∀ (ρ : Partial) (t : List Lit), residual ρ t = [] → restrictTerm ρ t = some true := by
  intro h
  have h1 := h (fun n => if n = 0 then some false else none) [(0, true)] (by decide)
  simp [restrictTerm, litVal, andStep] at h1

/-! ## §7 `#eval`：三个限制依次打在 5 个文字的项上 -/

/-- 只定 `x₀ = 1`。 -/
def rx0 : Partial := fun n => if n = 0 then some true else none
/-- 只定 `x₂ = 1`。 -/
def rx2 : Partial := fun n => if n = 2 then some true else none
/-- 只定 `x₁ = 1`。 -/
def rx1 : Partial := fun n => if n = 1 then some true else none
/-- 5 个正文字。 -/
def term5 : List Lit := [(0, true), (1, true), (2, true), (3, true), (4, true)]

-- 残余链：5 → 4 → 3 → 2
#eval residual rx0 term5
#eval residual rx2 (residual rx0 term5)
#eval residual rx1 (residual rx2 (residual rx0 term5))
-- 复合律两侧一致（残余版）：下面两行输出必须相同
#eval residual (iterate [rx0, rx2, rx1]) term5
#eval residual (comp (comp rx1 rx2) rx0) term5
-- 长度：迭代后 ≤ 初始（`iterate_length`）
#eval ((residual (iterate [rx0, rx2, rx1]) term5).length, term5.length)
-- 三个限制都没能定死 ⇒ none，且残余仍非空
#eval restrictTerm (iterate [rx0, rx2, rx1]) term5
-- 只上两个限制：仍 none（残余两个文字）
#eval restrictTerm (iterate [rx0, rx2]) term5
-- 加一个把 x₃ 定假的限制 ⇒ 立刻 some false（残余严格变短）
def rx3false : Partial := fun n => if n = 3 then some false else none
#eval restrictTerm (iterate [rx0, rx2, rx3false]) term5
#eval ((residual (iterate [rx0, rx2, rx3false]) term5).length, term5.length)

end PvsNP
