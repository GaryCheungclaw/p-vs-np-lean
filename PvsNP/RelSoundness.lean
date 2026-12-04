/-
  PvsNP/RelSoundness.lean  —  包 C2：无公理系统的「相对化可靠性」

  ## 主张（以及一处必须诚实修正的地方）

  底座是 `PvsNP/ProofSystem.lean` 的 `Fml = atom | imp` 与 `Derives`（有限步闭包）。
  本文把「公式在 oracle 世界里的真值」抽象成 `Interp : Fml → Oracle → Prop`，
  并假设 `Interp` 与蕴含相容（`hImp`，见下）。

  1. `invariant_of_atom`：若**每个原子**的解释都不随 oracle 变（`hAtom`），
     则**每个公式**的解释都不变（对 `Fml` 结构归纳）。
     —— 这条是「没有 oracle 词汇 ⇒ 表达不了 oracle 依赖」的最干净版本。

  2. `derives_valid` / `derives_oracle_invariant`：在闭包上真归纳。
     若前提行在**每个世界**都为真（`∀ x ∈ p, ∀ A, I x A`），
     则可导出的 `φ` 在每个世界都为真，因而跨 oracle 取同值。
     归纳必须走 `step`/`close`：一步闭包新增的 `b` 来自 `imp a b` 与 `a`
     同时在场，要用 `hImp` 把 `I (imp a b) A` 拆成 `I a A → I b A`，
     再用两条前提在同一世界的真值得到 `I b A`。这一步无法用 `hAtom` 一句打发。

  3. **诚实修正（重要）**：卡的原始形式
     `Derives p φ → (∀ x ∈ p, ∀ A B, I x A ↔ I x B) → ∀ A B, I φ A ↔ I φ B`
     **是假的**。反例（`invariance_hypothesis_is_insufficient`，机器可检）：
     前提取 `atom a`（解释恒 False）与 `imp (atom a) (atom b)`（解释恒 True，因前件假），
     两条前提都跨 oracle 不变，但 `Derives p (atom b)` 为真而 `atom b` 的解释随 oracle 变。
     根因：分离规则只在**前件真**时传递真值；只知「不变」不知「真」，传递不了。
     故正确前提是「前提在每个世界都真」。这不是退让，是这条线唯一真的命题。

  4. `no_oracle_tracking`：若 `hAtom` 成立，则不存在公式能表达
     「随 oracle 改变的谓词 `P`」（`hvar : ∃ A B, ¬ (P A ↔ P B)`）。
     对偶形式 `tracking_breaks_atom_invariance`：把原子直接解释成 `P` 的那个解释
     （`trackInterp P`）**必然违反** `hAtom` —— 这正是「要跟踪 oracle 就得放弃原子不变性」。

  5. `#eval`：三个**可计算** oracle（`stageOracle` 是 `Classical.choose`，noncomputable，
     无法 `#eval`；这里用同类型 `List Bool → Bool` 的具体见证代替）在原子探针下的取值。
-/

import PvsNP.ProofSystem

namespace PvsNP.RelSoundness

open PvsNP.ProofSystem

/-- oracle：判「长度为 n 的串集合」的成员表，与仓库 `Oracle`（`List Bool → Bool`）同型。 -/
abbrev Oracle := List Bool → Bool

/-- 解释：每个公式在每个 oracle 世界里取一个命题。 -/
abbrev Interp := Fml → Oracle → Prop

/-! ## §1 原子不变 ⇒ 全体公式不变（对 `Fml` 结构归纳） -/

/-- 若每个原子的解释跨 oracle 不变，则每个公式的解释跨 oracle 不变。 -/
theorem invariant_of_atom (I : Interp)
    (hImp : ∀ (a b : Fml) (A : Oracle), I (Fml.imp a b) A = (I a A → I b A))
    (hAtom : ∀ (s : String) (A B : Oracle), I (Fml.atom s) A ↔ I (Fml.atom s) B) :
    ∀ (φ : Fml) (A B : Oracle), I φ A ↔ I φ B
  | Fml.atom s, A, B => hAtom s A B
  | Fml.imp a b, A, B => by
      have ha : I a A ↔ I a B := invariant_of_atom I hImp hAtom a A B
      have hb : I b A ↔ I b B := invariant_of_atom I hImp hAtom b A B
      rw [hImp a b A, hImp a b B]
      exact ⟨fun h x => hb.mp (h (ha.mpr x)), fun h x => hb.mpr (h (ha.mp x))⟩

/-! ## §2 真归纳：闭包保持「每个世界都真」 -/

/-- 一步闭包保持「在每个世界都真」。新增行只来自分离规则。 -/
theorem step_valid (I : Interp)
    (hImp : ∀ (a b : Fml) (A : Oracle), I (Fml.imp a b) A = (I a A → I b A))
    {p : Proof} (hp : ∀ x, x ∈ p → ∀ A, I x A) :
    ∀ x, x ∈ step p → ∀ A, I x A := by
  intro x hx A
  unfold ProofSystem.step at hx
  rw [List.mem_append] at hx
  rcases hx with h | h
  · exact hp x h A
  · rw [List.mem_filterMap] at h
    obtain ⟨y, hy, hyx⟩ := h
    cases y with
    | atom s => simp at hyx
    | imp a b =>
      simp only at hyx
      by_cases ha : a ∈ p
      · simp [ha] at hyx
        subst hyx
        have h1 : I (Fml.imp a b) A := hp (Fml.imp a b) hy A
        have h2 : I a A := hp a ha A
        rw [hImp a b A] at h1
        exact h1 h2
      · simp [ha] at hyx

/-- 任意步闭包保持「在每个世界都真」——对步数归纳，每步调用 `step_valid`。 -/
theorem close_valid (I : Interp)
    (hImp : ∀ (a b : Fml) (A : Oracle), I (Fml.imp a b) A = (I a A → I b A)) :
    ∀ (k : Nat) (p : Proof), (∀ x, x ∈ p → ∀ A, I x A) →
      ∀ x, x ∈ close k p → ∀ A, I x A
  | 0, _, hp, x, hx => hp x hx
  | k + 1, p, hp, x, hx => step_valid I hImp (close_valid I hImp k p hp) x hx

/-- **可靠性（Prop 版）**：前提在每个世界都真 ⇒ 可导出的一切在每个世界都真。 -/
theorem derives_valid (I : Interp)
    (hImp : ∀ (a b : Fml) (A : Oracle), I (Fml.imp a b) A = (I a A → I b A))
    (p : Proof) (φ : Fml) (hd : Derives p φ)
    (hp : ∀ x, x ∈ p → ∀ A, I x A) : ∀ A, I φ A := by
  unfold Derives at hd
  exact close_valid I hImp p.length p hp φ (of_decide_eq_true hd)

/-- **主定理（相对化可靠性，修正形式）**：前提在每个世界都真 ⇒ 结论跨 oracle 不变。
    归纳是对 `close`（即 `step`）做的，不是把 `hAtom` 套到 `φ` 上。 -/
theorem derives_oracle_invariant (I : Interp)
    (hImp : ∀ (a b : Fml) (A : Oracle), I (Fml.imp a b) A = (I a A → I b A))
    (p : Proof) (φ : Fml) (hd : Derives p φ)
    (hp : ∀ x, x ∈ p → ∀ A, I x A) (A B : Oracle) : I φ A ↔ I φ B :=
  ⟨fun _ => derives_valid I hImp p φ hd hp B, fun _ => derives_valid I hImp p φ hd hp A⟩

/-- 原子不变 + 可导出 ⇒ 结论跨 oracle 不变（由 §1 直接得到，作为对照）。 -/
theorem derives_invariant_of_atoms (I : Interp)
    (hImp : ∀ (a b : Fml) (A : Oracle), I (Fml.imp a b) A = (I a A → I b A))
    (hAtom : ∀ (s : String) (A B : Oracle), I (Fml.atom s) A ↔ I (Fml.atom s) B)
    (_p : Proof) (φ : Fml) (A B : Oracle) : I φ A ↔ I φ B :=
  invariant_of_atom I hImp hAtom φ A B

/-! ## §3 卡片原始（只假设前提「不变」）形式是假的 —— 反例 -/

/-- 反例解释：原子 `"b"` 跟随 oracle（`A [] = true`），其余原子恒假。 -/
def cexInterp : Interp
  | Fml.atom s => fun A => (s == "b") = true ∧ A [] = true
  | Fml.imp x y => fun A => (cexInterp x A → cexInterp y A)

theorem cexInterp_imp (a b : Fml) (A : Oracle) :
    cexInterp (Fml.imp a b) A = (cexInterp a A → cexInterp b A) := rfl

/-- 反例的两条前提都跨 oracle 不变。 -/
theorem cex_premises_invariant :
    ∀ x ∈ [Fml.atom "a", Fml.imp (Fml.atom "a") (Fml.atom "b")],
      ∀ A B, cexInterp x A ↔ cexInterp x B := by
  intro x hx A B
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : ("a" == "b") = false := by decide
    simp [cexInterp, h]
  · have h : ("a" == "b") = false := by decide
    simp [cexInterp, h]

/-- 但结论 `atom "b"` 跨 oracle **不**同值。 -/
theorem cex_conclusion_varies :
    ¬ (∀ A B : Oracle, cexInterp (Fml.atom "b") A ↔ cexInterp (Fml.atom "b") B) := by
  intro h
  have h2 : cexInterp (Fml.atom "b") (fun _ => true) := by simp [cexInterp]
  have h1 : ¬ cexInterp (Fml.atom "b") (fun _ => false) := by simp [cexInterp]
  exact h1 ((h (fun _ => false) (fun _ => true)).mpr h2)

/-- **判死点**：`Derives p φ` 为真、前提只「不变」，结论仍随 oracle 变。
    故主定理必须假设前提在每个世界为真，而不能只假设不变。 -/
theorem invariance_hypothesis_is_insufficient :
    Derives [Fml.atom "a", Fml.imp (Fml.atom "a") (Fml.atom "b")] (Fml.atom "b") = true ∧
    (∀ x ∈ [Fml.atom "a", Fml.imp (Fml.atom "a") (Fml.atom "b")],
      ∀ A B, cexInterp x A ↔ cexInterp x B) ∧
    ¬ (∀ A B : Oracle, cexInterp (Fml.atom "b") A ↔ cexInterp (Fml.atom "b") B) :=
  ⟨by decide, cex_premises_invariant, cex_conclusion_varies⟩

/-! ## §4 不存在能表达 oracle 依赖的公式 -/

/-- 把所有原子都解释成给定谓词 `P` 的解释。 -/
def trackInterp (P : Oracle → Prop) : Interp
  | Fml.atom _ => P
  | Fml.imp a b => fun A => (trackInterp P a A → trackInterp P b A)

/-- 该解释里原子的值就是 `P` 本身。 -/
theorem trackInterp_atom (P : Oracle → Prop) (s : String) :
    trackInterp P (Fml.atom s) = P := rfl

/-- 若 `P` 真的随 oracle 变，则跟踪它的解释必然破坏原子不变性 `hAtom`。 -/
theorem tracking_breaks_atom_invariance (P : Oracle → Prop)
    (hvar : ∃ A B, ¬ (P A ↔ P B)) :
    ¬ (∀ (s : String) (A B : Oracle),
        trackInterp P (Fml.atom s) A ↔ trackInterp P (Fml.atom s) B) := by
  intro h
  obtain ⟨A, B, hAB⟩ := hvar
  exact hAB (h "" A B)

/-- **推论**：`hAtom` 成立时，系统里没有公式能表达一个真随 oracle 变的谓词。 -/
theorem no_oracle_tracking (I : Interp)
    (hImp : ∀ (a b : Fml) (A : Oracle), I (Fml.imp a b) A = (I a A → I b A))
    (hAtom : ∀ (s : String) (A B : Oracle), I (Fml.atom s) A ↔ I (Fml.atom s) B)
    (P : Oracle → Prop) (hvar : ∃ A B, ¬ (P A ↔ P B)) :
    ¬ ∃ φ : Fml, ∀ A, I φ A ↔ P A := by
  rintro ⟨φ, hφ⟩
  obtain ⟨A, B, hAB⟩ := hvar
  have hinv : I φ A ↔ I φ B := invariant_of_atom I hImp hAtom φ A B
  exact hAB ((hφ A).symm.trans (hinv.trans (hφ B)))

/-! ## §5 具体取值（可计算 oracle；`stageOracle` 是 classical 选择，无法 `#eval`） -/

/-- 处处 false 的 oracle。 -/
def orNone : Oracle := fun _ => false

/-- 处处 true 的 oracle。 -/
def orAll : Oracle := fun _ => true

/-- `{[]}` 的成员表（即 `langOracle {[]}` 的可计算写法）。 -/
def orSingleton : Oracle := fun x => decide (x = [])

/-- 原子探针：`[] ∈ testLang A`，即「存在长度 0 的串在 A 里」。 -/
def probe (A : Oracle) : Bool := A []

/-- 长度 1 版本：`[false]` 或 `[true]` 在 A 里。 -/
def probe1 (A : Oracle) : Bool := A [false] || A [true]

#eval probe orNone        -- false
#eval probe orAll         -- true
#eval probe orSingleton   -- true
#eval probe1 orNone       -- false
#eval probe1 orAll        -- true
#eval probe1 orSingleton  -- false
#eval (probe orNone, probe1 orAll)  -- (false, true)

/-! ## §6 诚实条款

  * 本节只说明：一个**只含原子与蕴含、且没有公理**的系统，
    其可导出公式（在前提处处为真的解释下）在每个 oracle 世界取同值；
    因此它表达不了「某个类随 oracle 改变」这类陈述。
  * 这**不说明**任何真实形式系统（PA、ZFC）不能证 `P ≠ NP`。
    真实系统有公理；一旦把 oracle 相关的公理加进来，`hAtom`/`hImp` 前提就被破坏
    （见 `tracking_breaks_atom_invariance`），本定理随即失效。
  * `Derives` 只迭代 `p.length` 步、只有分离与重述两条规则，本就极弱；
    本文件的结论不能外推到任何有算术/集合论词汇的系统。
-/

end PvsNP.RelSoundness
