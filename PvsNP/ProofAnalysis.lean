/-
  PvsNP/ProofAnalysis.lean

  ## 证明分析（proof analysis）：Resolution 反驳系统的最小骨架

  背景（前沿扫描）：arXiv:2506.16956（Arteche–Atserias–de Rezende–Khaniki,
  *The Proof Analysis Problem*）的主结论是
  **「从 `Ref(φ)` 的任意短 Resolution 反驳 π 出发，多项式时间可提取 φ 的一个满足赋值」**，
  核心是构造性 Atserias–Müller 引理 `|π| ≤ s ⇒ A(π) ⊨ φ`（用时 `poly(s)`）。

  这一批新结果里它最"可形式化"：结论本身是一个算法，不依赖有界算术元理论，
  也不需要渐近电路族。

  本文件只做 **骨架 + 可靠性的完整证明**，不做 `A(π)` 提取器（下一轮）：

  §1  语法：`Lit` / `Clause` / `CNF` / `ResStep`（pivot + 两个父句 + 结论句）/ `ResProof`
  §2  语义：`ClauseSat` / `CNFSat` / `Satisfiable` / `Unsatisfiable`
  §3  一步归结的合法性：`ResStep.Legal`（pivot 正出现于左、负出现于右、
      两侧都不含对偶 pivot —— 即父句在 pivot 上不是重言式；
      结论句只需 **包含** 归结句 `resolventLits`，允许 weakening）
  §4  **可靠性**（主定理，本轮证成）：
      `ResStep.Legal` 保持满足性 ⟹ 派生句全被满足 ⟹ 空句不可能出现
      ⟹ `Satisfiable φ → ¬ IsRefutation π φ`（`no_refutation_of_sat`）
  §5  完备性：这里**不证**，只写成具名 `Prop`（`ResolutionComplete`），
      并把「短反驳」的多项式界形状记为 `PolyBoundedRefutation`（注：一般情形为假，
      Haken 1985 鸽巢原理；仅作靶子）。
  §6  可计算的实例：`(x₀) ∧ (¬x₀)` 的 1 步反驳，及可满足公式的「假」反驳被 `#eval` 否掉。

  口径说明：
  * `size π` 取 **总符号数** = Σ(左句长 + 右句长 + 结论句长)，见 `ResProof.size`。
  * 赋值 `σ : ℕ → Bool`，字面量 `(v, b)` 在 σ 下为真 ⟺ `σ v = b`。
  * 零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/
import Mathlib.Tactic

namespace PvsNP.ProofAnalysis

/-! ## §1 语法 -/

/-- 字面量：变量编号 + 极性（`true` = 正文字，`false` = 负文字 `¬x_v`）。 -/
abbrev Lit := ℕ × Bool

/-- 子句：字面量的有限列表（可含重复与重言式，见 `Legal` 的 pivot 条件）。 -/
abbrev Clause := List Lit

/-- CNF：子句的有限列表（合取）。 -/
abbrev CNF := List Clause

/-- 归结一步：消去 `pivot`，结论 `out` 由 `left`、`right` 归约而来。 -/
structure ResStep where
  pivot : ℕ
  left : Clause
  right : Clause
  out : Clause
  deriving DecidableEq, Repr

/-- 反驳（Resolution proof）：有限的归结步序列。 -/
abbrev ResProof := List ResStep

/-- 证明规模：**总符号数**（每步 = 左句长 + 右句长 + 结论句长 之和）。
这是 Resolution 文献常见的 `|π|` 口径（下游 `poly(|π|)` 提取算法用的就是它）。
⚠️ 不能叫 `ResProof.size`：`ResProof` 是 `List` 的 abbrev，会撞 `List.size` 的字段名。 -/
def proofSize (π : ResProof) : ℕ :=
  (π.map (fun s => s.left.length + s.right.length + s.out.length)).sum


/-! ## §2 语义 -/

/-- 子句 `c` 被赋值 `σ` 满足：存在一个字面量为真。空子句永远不被满足。 -/
def ClauseSat (c : Clause) (σ : ℕ → Bool) : Prop := ∃ l ∈ c, σ l.1 = l.2

/-- CNF `φ` 被 `σ` 满足：每个子句都被满足。 -/
def CNFSat (φ : CNF) (σ : ℕ → Bool) : Prop := ∀ c ∈ φ, ClauseSat c σ

/-- `φ` 可满足。 -/
def Satisfiable (φ : CNF) : Prop := ∃ σ, CNFSat φ σ

/-- `φ` 不可满足。 -/
def Unsatisfiable (φ : CNF) : Prop := ¬ Satisfiable φ

/-- 空子句不可满足。这是「反驳」意义上的终局：一旦导出空句即矛盾。 -/
theorem not_clauseSat_nil (σ : ℕ → Bool) : ¬ ClauseSat [] σ := by
  rintro ⟨l, hl, -⟩
  simp at hl

/-- 空子句等价于「假」。 -/
theorem clauseSat_nil_iff_false (σ : ℕ → Bool) : ClauseSat [] σ ↔ False :=
  ⟨not_clauseSat_nil σ, False.elim⟩

/-! ## §3 一步归结的合法性 -/

/-- 归结句：两个父句中**去掉 pivot 两个极性**后的全部字面量。 -/
def ResStep.resolventLits (s : ResStep) : Clause :=
  (s.left.filter (fun l => decide (l.1 ≠ s.pivot))) ++
  (s.right.filter (fun l => decide (l.1 ≠ s.pivot)))

/-- 一步归结合法：
1. pivot 的正文字在左句；
2. 左句**不含** pivot 的负文字（否则左句是重言式，pivot 上有「自满足」，归结不健全）；
3. pivot 的负文字在右句；
4. 右句**不含** pivot 的正文字（同上，另一侧）；
5. 结论句包含整个归结句（允许 weakening —— 加字面量只会让子句更容易被满足）。

条件 2、4 是数学上必要的：若 `c₂ = [(p,true),(p,false)]`（重言式），把 `(p,true)` 归掉
就什么也没证。标准 Resolution 系统隐含「子句非重言」，这里把它显式化成 pivot 局部条件。 -/
def ResStep.Legal (s : ResStep) : Prop :=
  (s.pivot, true) ∈ s.left ∧
  (s.pivot, false) ∉ s.left ∧
  (s.pivot, false) ∈ s.right ∧
  (s.pivot, true) ∉ s.right ∧
  s.resolventLits.all (fun l => decide (l ∈ s.out)) = true

/-- 合法一步的结论句包含归结句的每个字面量（把 `all = true` 拆成逐点形式）。 -/
theorem ResStep.Legal.mem_out {s : ResStep} (h : s.Legal) {l : Lit}
    (hl : l ∈ s.resolventLits) : l ∈ s.out := by
  have := (List.all_eq_true.mp h.2.2.2.2) l hl
  simpa using this

/-! ## §4 可靠性（本轮主定理） -/

/-- **一步归结保持满足性。**
若 σ 同时满足两个父句，则 σ 满足结论句。

证明要点：看 `σ s.pivot`。若为 `true`，右句里被满足的字面量不可能以 pivot 为正文字
（否则它等于 `(pivot,true)`，与 `Legal` 条件 4 冲突），故它属于归结句、从而属于结论句；
`false` 时对称地用左句。 -/
theorem clauseSat_of_legal {σ : ℕ → Bool} {s : ResStep}
    (hleg : s.Legal) (h1 : ClauseSat s.left σ) (h2 : ClauseSat s.right σ) :
    ClauseSat s.out σ := by
  obtain ⟨⟨lv, lb⟩, hl, hsl⟩ := h1
  obtain ⟨⟨mv, mb⟩, hm, hsm⟩ := h2
  by_cases hp : σ s.pivot = true
  · -- 右句的见证字面量不在 pivot 上
    have hmne : mv ≠ s.pivot := by
      rintro rfl
      have hmb : mb = true := by
        have h2' : mb = σ s.pivot := by simpa using hsm.symm
        rw [h2', hp]
      exact hleg.2.2.2.1 (hmb ▸ hm)
    exact ⟨(mv, mb), hleg.mem_out (List.mem_append.mpr (Or.inr
      (List.mem_filter.mpr ⟨hm, by simp [hmne]⟩))), hsm⟩
  · have hpfalse : σ s.pivot = false := by
      cases h : σ s.pivot <;> simp_all
    have hlne : lv ≠ s.pivot := by
      rintro rfl
      have hlb : lb = false := by
        have h1' : lb = σ s.pivot := by simpa using hsl.symm
        rw [h1', hpfalse]
      exact hleg.2.1 (hlb ▸ hl)
    exact ⟨(lv, lb), hleg.mem_out (List.mem_append.mpr (Or.inl
      (List.mem_filter.mpr ⟨hl, by simp [hlne]⟩))), hsl⟩

/-- 带「可用子句集合」的证明合法性：
每一步的两个父句必须出现在 `avail` 中（即公理或更早的结论句），
处理完一步后它的结论句加入 `avail`。空序列平凡合法。 -/
def ValidFrom (avail : CNF) : List ResStep → Prop
  | [] => True
  | s :: rest => s.Legal ∧ s.left ∈ avail ∧ s.right ∈ avail ∧
      ValidFrom (avail ++ [s.out]) rest

/-- 若 `avail` 的每个子句都被 σ 满足，则整条合法派生（含所有结论句）都被 σ 满足。 -/
theorem validFrom_sound (σ : ℕ → Bool) :
    ∀ (steps : List ResStep) (avail : CNF),
      (∀ c ∈ avail, ClauseSat c σ) → ValidFrom avail steps →
      ∀ c ∈ avail ++ steps.map ResStep.out, ClauseSat c σ := by
  intro steps
  induction steps with
  | nil =>
      intro avail hav _ c hc
      simp only [List.map_nil, List.append_nil] at hc
      exact hav c hc
  | cons s rest ih =>
      intro avail hav hv c hc
      obtain ⟨hleg, hl, hr, hvrest⟩ := hv
      have hav' : ∀ c ∈ avail ++ [s.out], ClauseSat c σ := by
        intro c hc
        rcases List.mem_append.mp hc with h | h
        · exact hav c h
        · rw [List.mem_singleton] at h
          subst h
          exact clauseSat_of_legal hleg (hav s.left hl) (hav s.right hr)
      have ih' := ih (avail ++ [s.out]) hav' hvrest
      have hc' : c ∈ (avail ++ [s.out]) ++ rest.map ResStep.out := by
        simpa [List.map_cons, List.append_assoc] using hc
      exact ih' c hc'

/-- 反驳的语义：整条证明合法，且**最后一步的结论是空句**。 -/
def ResProof.lastOut (π : ResProof) : Option Clause := π.getLast?.map ResStep.out

/-- `π` 是 `φ` 的反驳：`φ` 的公理出发的合法派生，末句为空。 -/
def IsRefutation (π : ResProof) (φ : CNF) : Prop :=
  ValidFrom φ π ∧ π.lastOut = some []

/-- 末句为空意味着某一步的结论是空句。 -/
theorem mem_of_lastOut {π : ResProof} {c : Clause} (h : π.lastOut = some c) :
    ∃ s ∈ π, s.out = c := by
  unfold ResProof.lastOut at h
  obtain ⟨s, hs, hsc⟩ := Option.map_eq_some_iff.mp h
  rw [List.getLast?_eq_some_iff] at hs
  obtain ⟨pre, rfl⟩ := hs
  exact ⟨s, List.mem_append_right _ (List.mem_singleton_self s), hsc⟩

/-- **主定理（可靠性 / soundness）：可满足的公式没有反驳。**
这正是 `Ref(φ) ⊆ UNSAT` 的语义形态，也是论文 Atserias–Müller 引理的第一块。 -/
theorem no_refutation_of_sat {φ : CNF} (h : Satisfiable φ) (π : ResProof) :
    ¬ IsRefutation π φ := by
  obtain ⟨σ, hσ⟩ := h
  rintro ⟨hvalid, hlast⟩
  obtain ⟨s, hmem, hout⟩ := mem_of_lastOut hlast
  have hall := validFrom_sound σ π φ hσ hvalid
  have hmem' : s.out ∈ φ ++ π.map ResStep.out :=
    List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨s, hmem, rfl⟩))
  have hsat : ClauseSat s.out σ := hall s.out hmem'
  exact not_clauseSat_nil σ (hout ▸ hsat)

/-- 有反驳 ⟹ 不可满足（主定理的逆否包装）。 -/
theorem refutation_implies_unsat {φ : CNF} {π : ResProof}
    (h : IsRefutation π φ) : Unsatisfiable φ :=
  fun hsat => no_refutation_of_sat hsat π h

/-- 「短反驳 ⇒ 不可满足」：`Ref(φ)[s] ⊆ UNSAT`，长度界在此处其实用不上 ——
正是这一点让论文的「提取满足赋值」有意义（短反驳不可能出现在可满足公式上）。 -/
theorem short_refutation_unsat {φ : CNF} {π : ResProof} {s : ℕ}
    (h : IsRefutation π φ) (_hsize : proofSize π ≤ s) : Unsatisfiable φ :=
  refutation_implies_unsat h

/-! ## §5 规模与完备性（本轮不证，只记形状） -/

/-- **完备性（弱形式）**：不可满足的 CNF 一定存在某个 Resolution 反驳（不限长度）。
本文件**未证**：标准证明要「归结闭包 + 变量消去」的有限性论证，留给下一轮。
数学上这是定理（Resolution 是反驳完备的），此处仅登记为待证目标。 -/
def ResolutionComplete : Prop :=
  ∀ φ : CNF, Unsatisfiable φ → ∃ π : ResProof, IsRefutation π φ

/-- **多项式界**：存在多项式 `c·(|φ|+1)^k` 使每个不可满足 φ 都有这么短的反驳。
⚠️ 一般情形**为假**（Haken 1985，鸽巢原理 PHP 需要指数长反驳）。写下来只作
「短反驳」的靶子形状；真命题是**按公式族**陈述的条件版本。不要当定理引用。 -/
def PolyBoundedRefutation : Prop :=
  ∃ (c k : ℕ), ∀ φ : CNF, Unsatisfiable φ →
    ∃ π : ResProof, IsRefutation π φ ∧ proofSize π ≤ c * (φ.length + 1) ^ k

/-- 论文 `A(π)` 提取器的**语义靶子**（下一轮）。
注意：若只写成「`φ` 不可满足 ⇒ 存在 σ ⊨ φ」，在经典逻辑下由排中律即刻成立，**没有内容**。
真正的内容是：提取器是**多项式时间的算法**、并且只读 `π`（构造性 Atserias–Müller）。
所以这个 Prop 只是接口占位，算法层必须在 Lean 里真的写出来才算数。 -/
def WitnessExtractionTarget : Prop :=
  ∀ (φ : CNF) (π : ResProof), IsRefutation π φ →
    ∃ σ : ℕ → Bool, CNFSat φ σ

/-! ## §6 单调性（换一套更大的公理集不破坏反驳） -/

/-- 公理集变大，合法性保持（反过来不成立）。 -/
theorem ValidFrom.mono : ∀ (avail avail' : CNF), (∀ c ∈ avail, c ∈ avail') →
    ∀ steps, ValidFrom avail steps → ValidFrom avail' steps := by
  intro avail avail' hsub steps
  revert avail avail' hsub
  induction steps with
  | nil => intro _ _ _ _; trivial
  | cons s rest ih =>
      intro avail avail' hsub hv
      obtain ⟨hleg, hl, hr, hvrest⟩ := hv
      have hsub' : ∀ c ∈ avail ++ [s.out], c ∈ avail' ++ [s.out] := by
        intro c hc
        rcases List.mem_append.mp hc with h | h
        · exact List.mem_append_left _ (hsub c h)
        · exact List.mem_append_right _ h
      exact ⟨hleg, hsub _ hl, hsub _ hr, ih _ _ hsub' hvrest⟩

/-- 反驳对公理集单调。 -/
theorem IsRefutation.mono {π : ResProof} {φ ψ : CNF}
    (hsub : ∀ c ∈ φ, c ∈ ψ) (h : IsRefutation π φ) : IsRefutation π ψ :=
  ⟨ValidFrom.mono φ ψ hsub π h.1, h.2⟩

/-! ## §7 可计算实例 -/

/-! ## §7 可执行校验器（与 §3/§4 的 `Prop` 定义逐条对应，`#eval` 走这条） -/

/-- `Legal` 的 Bool 版（构造上就是同一串条件的合取）。 -/
def ResStep.legalB (s : ResStep) : Bool :=
  decide ((s.pivot, true) ∈ s.left) && decide ((s.pivot, false) ∉ s.left) &&
  decide ((s.pivot, false) ∈ s.right) && decide ((s.pivot, true) ∉ s.right) &&
  s.resolventLits.all (fun l => decide (l ∈ s.out))

/-- `ValidFrom` 的 Bool 版：顺序处理每一步，逐步扩充可用子句集。 -/
def validFromB (avail : CNF) : List ResStep → Bool
  | [] => true
  | s :: rest =>
      s.legalB && decide (s.left ∈ avail) && decide (s.right ∈ avail) &&
        validFromB (avail ++ [s.out]) rest

/-- 「末句为空」的 Bool 版。 -/
def lastOutB (π : ResProof) : Bool :=
  match π.getLast? with
  | some s => s.out.isEmpty
  | none => false

/-- `IsRefutation` 的 Bool 版。 -/
def isRefutationB (π : ResProof) (φ : CNF) : Bool :=
  validFromB φ π && lastOutB π

theorem legalB_iff (s : ResStep) : s.legalB = true ↔ s.Legal := by
  simp [ResStep.legalB, ResStep.Legal, Bool.and_eq_true, and_assoc]

theorem validFromB_iff :
    ∀ (steps : List ResStep) (avail : CNF),
      validFromB avail steps = true ↔ ValidFrom avail steps := by
  intro steps
  induction steps with
  | nil => intro avail; simp [validFromB, ValidFrom]
  | cons s rest ih =>
      intro avail
      simp only [validFromB, ValidFrom, legalB_iff, ih, Bool.and_eq_true,
        decide_eq_true_eq, and_assoc]

theorem lastOutB_iff (π : ResProof) : lastOutB π = true ↔ π.lastOut = some [] := by
  unfold lastOutB ResProof.lastOut
  cases h : π.getLast? with
  | none => simp
  | some s => simp [List.isEmpty_iff]

theorem isRefutationB_iff (π : ResProof) (φ : CNF) :
    isRefutationB π φ = true ↔ IsRefutation π φ := by
  simp [isRefutationB, IsRefutation, Bool.and_eq_true, validFromB_iff, lastOutB_iff]

/-! ## §8 可计算实例 -/

/-- 不可满足的 CNF：`(x₀) ∧ (¬x₀)`。 -/
def cnfUnsat : CNF := [[(0, true)], [(0, false)]]

/-- 可满足的 CNF：`(x₀ ∨ x₁)`。 -/
def cnfSat : CNF := [[(0, true), (1, true)]]

/-- 消去 `x₀` 的 1 步归结：`(x₀)` 与 `(¬x₀)` 得空句。 -/
def stepUnit : ResStep :=
  { pivot := 0, left := [(0, true)], right := [(0, false)], out := [] }

/-- 那条 1 步反驳。 -/
def proofUnit : ResProof := [stepUnit]

/-- `stepUnit` 合法。 -/
theorem stepUnit_legal : stepUnit.Legal := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  simp [ResStep.resolventLits, stepUnit]

/-- **实例 1（不可满足 + 反驳）**：`proofUnit` 是 `cnfUnsat` 的合法反驳。 -/
theorem proofUnit_isRefutation : IsRefutation proofUnit cnfUnsat :=
  isRefutationB_iff _ _ |>.mp (by decide)

/-- **实例 2（可满足 ⇒ 无反驳）**：`(x₀ ∨ x₁)` 在全真赋值下可满足，
故**任何**证明都不是它的反驳（无条件成立，不只是某条具体候选）。 -/
theorem cnfSat_satisfiable : Satisfiable cnfSat := by
  refine ⟨fun _ => true, ?_⟩
  intro c hc
  simp [cnfSat] at hc
  subst hc
  exact ⟨(0, true), by simp, rfl⟩

theorem cnfSat_no_refutation (π : ResProof) : ¬ IsRefutation π cnfSat :=
  no_refutation_of_sat cnfSat_satisfiable π

/-- 一条编造的错误反驳（右句缺少 `¬x₀`，不合法）。 -/
def bogusStep : ResStep :=
  { pivot := 0, left := [(0, true), (1, true)], right := [(0, true)], out := [] }

/-- 参数化实例：任意变量 `v`，`(x_v) ∧ (¬x_v)` 都有 1 步反驳。 -/
def unitStep (v : ℕ) : ResStep :=
  { pivot := v, left := [(v, true)], right := [(v, false)], out := [] }

theorem unitStep_legal (v : ℕ) : (unitStep v).Legal := by
  refine ⟨by simp [unitStep], by simp [unitStep], by simp [unitStep],
    by simp [unitStep], ?_⟩
  simp [ResStep.resolventLits, unitStep]

/-- 完备性的**一个真实例**（非空真）：每个变量的单位对都可反驳。 -/
theorem unit_pair_refutable (v : ℕ) :
    ∃ π : ResProof, IsRefutation π [[(v, true)], [(v, false)]] := by
  refine ⟨[unitStep v], ⟨unitStep_legal v, by simp [unitStep], by simp [unitStep],
    trivial⟩, ?_⟩
  simp [ResProof.lastOut, unitStep]

/-! ## §9 `#eval` 实测 -/

-- 1) 真反驳：合法 + 末句空 → true
#eval isRefutationB proofUnit cnfUnsat
-- 2) 同一个证明套到可满足公式（公理对不上）→ false
#eval isRefutationB proofUnit cnfSat
-- 3) 编造的非法一步（右句缺 ¬x₀）→ false
#eval isRefutationB [bogusStep] cnfUnsat
-- 4) 规模：1 步，左句 1 + 右句 1 + 结论 0 = 2 个符号
#eval proofSize proofUnit
-- 5) 参数化单位对称实例（v = 7）→ true
#eval isRefutationB [unitStep 7] [[(7, true)], [(7, false)]]
-- 6) 交叉：把 v=7 的证明用到 v=0 的公式上 → false
#eval isRefutationB [unitStep 7] cnfUnsat

end PvsNP.ProofAnalysis
