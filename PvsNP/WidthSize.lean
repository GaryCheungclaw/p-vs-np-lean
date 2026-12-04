/-
  PvsNP/WidthSize.lean

  ## 宽度-规模关系（width–size tradeoff）的**极小实例**

  背景：Ben-Sasson & Wigderson, *Short proofs are narrow — resolution made simple*
  (J. ACM 48(2), 2001) 证明：对宽度 ≤ w 的 CNF 上的任意 Resolution 反驳 π，
  `|π| ≥ 2^(w(π) − w)`（宽度-规模权衡）；推论 `w(PHP_n) = n`（Haken 的指数下界
  经宽度中转）。这个是**一般定理**，本文件**不做**（见 §5 `WidthSizeTheorem`）。

  本文件只做**一个可以机检的极小实例**（3 只鸽 2 洞的 `php 2`，9 条子句）：

  * §1 `clauseWidth`：子句宽度 = 不同变元个数；
  * §2 `proofWidth`：一整条反驳里所有**派生句**宽度的最大值；
  * §3 `derived_subset`：合法一步的结论句（在**不做 weakening**时）文字 ⊆ 两个父句之并，
       连带宽度界 `clauseWidth out ≤ clauseWidth left + clauseWidth right`；
       以及**不做 weakening 时不需要**这条限制的 honest 说明（`Legal` 允许 weakening，
       所以「任意合法步骤的结论 ⊆ 父句之并」在 weakening 下是**假**的，见 §3 注释）；
  * §4 主定理 `php2_needs_width`：`php 2` 的**任何**反驳都满足 `proofWidth ≥ 2`，
       并且 `proofWidth = 2` 的反驳**真的存在**（§4.3 显式 11 步），所以「≥ 2」是**锋利**的；
  * §5 `WidthSizeTheorem`：BW 一般定理**只登记为 Prop**，不证。

  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/
import PvsNP.ProofAnalysis

namespace PvsNP.WidthSize

open PvsNP.ProofAnalysis

/-! ## §1 子句宽度

宽度口径：**不同变元**的个数（不是字面量个数）。`[(0,true),(0,false)]` 宽度 = 1
（重言式，一个变元两个极性），`[(0,true),(1,false)]` 宽度 = 2。 -/

/-- 子句宽度：`c` 中出现的不同变元编号的个数。 -/
def clauseWidth (c : Clause) : Nat := (c.map (fun l => l.1)).toFinset.card

theorem clauseWidth_nil : clauseWidth [] = 0 := by
  simp [clauseWidth]

/-- 宽度对「子句包含」单调：字面量只增不减，变元集合只会变大。 -/
theorem clauseWidth_mono {c d : Clause} (h : ∀ l ∈ c, l ∈ d) :
    clauseWidth c ≤ clauseWidth d := by
  unfold clauseWidth
  refine Finset.card_le_card ?_
  intro v hv
  simp only [List.mem_toFinset, List.mem_map] at hv ⊢
  obtain ⟨l, hl, rfl⟩ := hv
  exact ⟨l, h l hl, rfl⟩

/-! ## §2 证明宽度 -/

/-- 证明宽度：所有**派生句**（每步 `out`）宽度的最大值；空证明取 0。 -/
def proofWidth (π : ResProof) : Nat :=
  (π.map (fun s => clauseWidth s.out)).foldr max 0

/-- `foldr max 0` 是列表的上界。 -/
theorem le_foldr_max : ∀ {l : List Nat} {a : Nat}, a ∈ l → a ≤ l.foldr max 0
  | [], a, ha => by simp at ha
  | b :: t, a, ha => by
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_foldr_max ha') (Nat.le_max_right _ _)

/-- 某一步的结论宽度不超过整条证明的宽度。 -/
theorem le_proofWidth {π : ResProof} {s : ResStep} (hs : s ∈ π) :
    clauseWidth s.out ≤ proofWidth π := by
  unfold proofWidth
  exact le_foldr_max (List.mem_map.mpr ⟨s, hs, rfl⟩)

/-! ## §3 归结句 ⊆ 父句之并

`Legal` 只要求 `resolventLits ⊆ out`（允许 weakening，见 `ResStep.Legal` 条件 5），
所以**一般**合法步骤的结论**不一定** ⊆ 父句之并 —— 例如左 = `[(0,T),(1,T)]`、
右 = `[(0,F)]`、pivot = 0 时，结论取 `[(1,T),(2,T)]` 也合法（weakening 加了一个 2）。
因此下面把「结论 ⊆ 父句之并」写成**需要 no-weakening 前提**的形式，并明确记下
这个前提不是装饰：它能区别 `Legal` 和文献里通常隐含的「结论 = 归结句」口径。 -/

/-- 归结句的每个字面量都来自两个父句之一（对 `resolventLits` 的直接拆解）。 -/
theorem resolvent_subset_parents (s : ResStep) :
    ∀ l ∈ s.resolventLits, l ∈ s.left ∨ l ∈ s.right := by
  intro l hl
  simp only [ResStep.resolventLits, List.mem_append, List.mem_filter] at hl
  rcases hl with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr h

/-- **`derived_subset`**：合法步骤 + 结论不做 weakening（结论 ⊆ 归结句）时，
结论句的文字集合 ⊆ 两个父句的并集。 -/
theorem derived_subset {s : ResStep} (_h : s.Legal)
    (hnw : ∀ l ∈ s.out, l ∈ s.resolventLits) :
    ∀ l ∈ s.out, l ∈ s.left ∨ l ∈ s.right := by
  intro l hl
  exact resolvent_subset_parents s l (hnw l hl)

/-- 宽度版：不做 weakening 时，结论宽度 ≤ 左宽 + 右宽（变元并集的基数）。 -/
theorem derived_subset_width {s : ResStep} (h : s.Legal)
    (hnw : ∀ l ∈ s.out, l ∈ s.resolventLits) :
    clauseWidth s.out ≤ clauseWidth s.left + clauseWidth s.right := by
  have hsub : (s.out.map (fun l => l.1)).toFinset ⊆
      (s.left.map (fun l => l.1)).toFinset ∪ (s.right.map (fun l => l.1)).toFinset := by
    intro v hv
    simp only [List.mem_toFinset, List.mem_map] at hv
    obtain ⟨l, hl, rfl⟩ := hv
    rcases derived_subset h hnw l hl with h' | h'
    · exact Finset.mem_union.mpr (Or.inl (by
        simp only [List.mem_toFinset, List.mem_map]
        exact ⟨l, h', rfl⟩))
    · exact Finset.mem_union.mpr (Or.inr (by
        simp only [List.mem_toFinset, List.mem_map]
        exact ⟨l, h', rfl⟩))
  calc clauseWidth s.out
      ≤ ((s.left.map (fun l => l.1)).toFinset ∪ (s.right.map (fun l => l.1)).toFinset).card :=
        Finset.card_le_card hsub
    _ ≤ clauseWidth s.left + clauseWidth s.right := Finset.card_union_le _ _

/-! ## §4 `php 2`：主定理（小实例的宽度下界，且锋利）

`php 2` = 3 只鸽（变元 `2i+h`：鸽 `i` 在洞 `h`）2 个洞，9 条子句，全部宽度 2：

* 鸽句 `(2i ∨ 2i+1)`，i = 0,1,2；
* 洞冲突句 `(¬(2i+h) ∨ ¬(2j+h))`，h = 0,1，i < j ∈ {0,1,2}，共 6 条。

**为什么任何反驳宽度 ≥ 2**：反驳的第一步（`ValidFrom` 从公理出发）两个父句都必须是
`php 2` 的**公理**（此时 `avail` 里还什么都没有）。而任意两条 `php 2` 公理在合法
pivot 上的归结句都至少含 2 个不同变元（鸽句都是正文字、洞句都是负文字，故 pivot 一定
一边来自鸽句、一边来自洞句；剩下来的两个变元的「鸽/洞奇偶」不同，永远不相等）。
结论句包含归结句，故结论宽度也 ≥ 2 —— 于是 `proofWidth ≥ 2`。
这条不用一般的 BW 定理，只要 9×9 的有限表（`decide` 覆盖）。 -/

/-- `php 2` 的第 `i` 条子句（0-2 鸽句，3-5 洞 0 冲突，6-8 洞 1 冲突）。 -/
def php2Clause : Fin 9 → Clause
  | ⟨0, _⟩ => [(0, true), (1, true)]
  | ⟨1, _⟩ => [(2, true), (3, true)]
  | ⟨2, _⟩ => [(4, true), (5, true)]
  | ⟨3, _⟩ => [(0, false), (2, false)]
  | ⟨4, _⟩ => [(0, false), (4, false)]
  | ⟨5, _⟩ => [(2, false), (4, false)]
  | ⟨6, _⟩ => [(1, false), (3, false)]
  | ⟨7, _⟩ => [(1, false), (5, false)]
  | ⟨8, _⟩ => [(3, false), (5, false)]
  | ⟨_, _⟩ => []

/-- `php 2`：3 鸽 2 洞，9 条子句。 -/
def php2 : CNF := List.ofFn php2Clause

/-- 每条 `php 2` 子句的变元都 < 6（6 个布尔变元）。 -/
theorem php2Clause_all_lt (i : Fin 9) : (php2Clause i).all (fun l => l.1 < 6) = true := by
  fin_cases i <;> decide

/-- **公理对的归结句宽度 ≥ 2**：9×9×6 = 486 条有限检查，`decide` 一次过。 -/
theorem axiom_step_width :
    ∀ (i j : Fin 9) (p : Fin 6),
      (p.val, true) ∈ php2Clause i → (p.val, false) ∉ php2Clause i →
      (p.val, false) ∈ php2Clause j → (p.val, true) ∉ php2Clause j →
      2 ≤ clauseWidth (ResStep.resolventLits ⟨p.val, php2Clause i, php2Clause j, []⟩) := by
  decide

/-- 两个 `php 2` 公理上的合法一步，其结论宽度 ≥ 2。 -/
theorem axiom_step_width' {s : ResStep} (hleg : s.Legal)
    (hl : s.left ∈ php2) (hr : s.right ∈ php2) :
    2 ≤ clauseWidth s.out := by
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hl
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp hr
  -- pivot 是某个变元，故 < 6
  have hmem : (s.pivot, true) ∈ php2Clause i := hi ▸ hleg.1
  have hp : s.pivot < 6 := by
    simpa using List.all_eq_true.mp (php2Clause_all_lt i) (s.pivot, true) hmem
  have key := axiom_step_width i j ⟨s.pivot, hp⟩ hmem (hi ▸ hleg.2.1)
    (hj ▸ hleg.2.2.1) (hj ▸ hleg.2.2.2.1)
  have he : clauseWidth (ResStep.resolventLits ⟨s.pivot, php2Clause i, php2Clause j, []⟩)
      = clauseWidth s.resolventLits := by
    simp only [hi, hj, ResStep.resolventLits]
  have hres : 2 ≤ clauseWidth s.resolventLits := he ▸ key
  exact Nat.le_trans hres (clauseWidth_mono (fun l h => hleg.mem_out h))

/-- **主定理（小实例）**：`php 2` 的任何反驳，宽度都 ≥ 2。 -/
theorem php2_needs_width (π : ResProof) (h : IsRefutation π php2) :
    2 ≤ proofWidth π := by
  obtain ⟨hv, hlast⟩ := h
  cases π with
  | nil => simp [ResProof.lastOut] at hlast
  | cons s rest =>
      simp only [ValidFrom] at hv
      obtain ⟨hleg, hl, hr, -⟩ := hv
      have h2 := axiom_step_width' hleg hl hr
      exact Nat.le_trans h2 (le_proofWidth (π := s :: rest) (by simp))

/-! ### §4.3 锋利性：宽度恰 2 的反驳存在

11 步，只看「先证 ¬0（4 步），再由 ¬0 拿掉所有别的鸽」：
`(2∨3)+(¬0∨¬2) → (3∨¬0) → (¬0∨¬5) → (4∨¬0) → ¬0 → 1 → ¬3 → 2 → ¬4 → 5 → ¬1 → []`。 -/
def php2Refutation : ResProof :=
  [ ⟨2, [(2, true), (3, true)], [(0, false), (2, false)], [(3, true), (0, false)]⟩,
    ⟨3, [(3, true), (0, false)], [(3, false), (5, false)], [(0, false), (5, false)]⟩,
    ⟨5, [(4, true), (5, true)], [(0, false), (5, false)], [(4, true), (0, false)]⟩,
    ⟨4, [(4, true), (0, false)], [(0, false), (4, false)], [(0, false)]⟩,
    ⟨0, [(0, true), (1, true)], [(0, false)], [(1, true)]⟩,
    ⟨1, [(1, true)], [(1, false), (3, false)], [(3, false)]⟩,
    ⟨3, [(2, true), (3, true)], [(3, false)], [(2, true)]⟩,
    ⟨2, [(2, true)], [(2, false), (4, false)], [(4, false)]⟩,
    ⟨4, [(4, true), (5, true)], [(4, false)], [(5, true)]⟩,
    ⟨5, [(5, true)], [(1, false), (5, false)], [(1, false)]⟩,
    ⟨1, [(1, true)], [(1, false)], []⟩ ]

/-- 这 11 步确实是一条反驳（逐字用 §7 的可执行校验器核对）。 -/
theorem php2Refutation_isRefutation : IsRefutation php2Refutation php2 := by
  refine ⟨?_, ?_⟩
  · exact (validFromB_iff php2Refutation php2).mp (by decide)
  · exact (lastOutB_iff php2Refutation).mp (by decide)

/-- 它的宽度**恰**是 2 —— 和主定理的下界对上，故 `php2_needs_width` 是锋利的。 -/
theorem php2Refutation_width : proofWidth php2Refutation = 2 := by
  decide

/-! ## §5 BW 一般定理：只登记，不证 -/

/-- **Ben-Sasson–Wigderson 宽度-规模权衡**（一般定理，**本文件不证**）：
若 `φ` 的所有公理宽度 ≤ `w`，则 `φ` 的任何反驳 `π` 满足 `|π| ≥ 2^(w(π) − w)`。
出处：Ben-Sasson & Wigderson, *Short proofs are narrow — resolution made simple*,
J. ACM 48(2): 564–606, 2001（亦见 Atserias–Dalmau–Karp 的另一种证明）。
本仓库尚未形式化；`php2_needs_width` 只是它在 `php 2` 上、且只要「一步」的极小实例。 -/
def WidthSizeTheorem : Prop :=
  ∀ (w : Nat) (φ : CNF) (π : ResProof),
    (∀ c ∈ φ, clauseWidth c ≤ w) → IsRefutation π φ →
    2 ^ (proofWidth π - w) ≤ proofSize π + 1

/-! ## §6 可执行检查 -/

-- `php 2` 每条子句的宽度（应全是 2）
#eval php2.map clauseWidth

-- 宽度分布：{2 ↦ 9}
#eval (php2.map clauseWidth).dedup.map (fun w => (w, (php2.map clauseWidth).count w))

-- 宽度下界与锋利性：反驳合法 + 宽度 = 2
#eval isRefutationB php2Refutation php2
#eval proofWidth php2Refutation

end PvsNP.WidthSize
