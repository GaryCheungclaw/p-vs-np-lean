/-
  PvsNP/VertexCover.lean — §R25 用顶点覆盖消掉 `hshort`（宽度 2 情形；零 sorry）

  `SubcubeParity.conditional_removes_hypothesis` 仍假设 `hshort`（限制把每个 clause 的
  残余压到 ≤ 1）。本卡观察：对**宽度 2 的 clause**，「残余 ≤ 1」⟺「该 clause 至少有一个
  变量被固定」——这正是**顶点覆盖**问题，可以显式构造，不需要概率论（Håstad）。

  主要内容：
  * `IsCover`：抽象顶点覆盖（`S : Finset ℕ` 覆盖 `List (Finset ℕ)`）；
  * `CoversDNF3`：具体深度 3 公式上的覆盖（每个 clause 有文字的变量落在 `S` 中）；
  * `cover_gives_short`：`S` 覆盖 + 宽度 ≤ 2 ⟹ 把 `S` 全固定为 0 后 `residueLen ≤ 1`
    （即 `hshort`），**任意 S、任意 DNF3，无需前缀**；
  * `vertex_cover_lower`：接 `conditional_removes_hypothesis`，得
    `2^(n'-1) ≤ clauseCount3 d`，其中 `n' = n - S.card`（`S = Ico n' n`）；
  * `matching_gives_cover`：匹配（两两不交的 clause）大小 ≤ 任何覆盖大小（弱对偶）。
  诚实条款见 §6：只处理宽度 2；覆盖越大 `n'` 越小、下界越弱（`#eval` 给数字）。
-/
import PvsNP.SubcubeParity
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

open scoped BigOperators
namespace PvsNP.VertexCover
open PvsNP.ShortClause PvsNP.Depth3Cond PvsNP.SubcubeParity

/-! ## §1 覆盖：抽象定义与具体载体 -/

/-- 抽象顶点覆盖：变量集 `S` 覆盖 clause 族（每个 clause 至少有一个变量在 `S` 中）。 -/
def IsCover (S : Finset ℕ) (clauses : List (Finset ℕ)) : Prop :=
  ∀ c ∈ clauses, ∃ i ∈ c, i ∈ S

/-- 一个 clause（文字表）的变量集。 -/
def clauseVars {n : ℕ} (c : Clause n) : Finset ℕ := (c.map (fun l => (l.1 : ℕ))).toFinset

/-- 深度 3 公式 → 它所有 clause 的变量集列表。 -/
def dnfClauseVars {n : ℕ} (d : DNF3 n) : List (Finset ℕ) :=
  d.flatMap (fun T => T.map (fun c => clauseVars c))

/-- 具体覆盖：每个 clause 至少有一个**文字**的变量落在 `S` 中。 -/
def CoversDNF3 {n : ℕ} (S : Finset ℕ) (d : DNF3 n) : Prop :=
  ∀ T ∈ d, ∀ c ∈ T, ∃ l ∈ c, (l.1 : ℕ) ∈ S

/-- 抽象覆盖 ⟹ 具体覆盖（在 `dnfClauseVars` 上的 `IsCover` 转成 `CoversDNF3`）。 -/
theorem covers_of_isCover {n : ℕ} (d : DNF3 n) (S : Finset ℕ)
    (h : IsCover S (dnfClauseVars d)) : CoversDNF3 S d := by
  intro T hT c hc
  have hmem : clauseVars c ∈ dnfClauseVars d := by
    unfold dnfClauseVars
    rw [List.mem_flatMap]
    refine ⟨T, hT, ?_⟩
    rw [List.mem_map]
    exact ⟨c, hc, rfl⟩
  obtain ⟨i, hi, hiS⟩ := h (clauseVars c) hmem
  unfold clauseVars at hi
  rw [List.mem_toFinset, List.mem_map] at hi
  obtain ⟨l, hl, hl1⟩ := hi
  exact ⟨l, hl, by rw [hl1]; exact hiS⟩

/-! ## §2 把集合 `S` 固定为 0 的限制 -/

/-- 把 `S` 中的变量全部固定为 `false`，其余自由。 -/
def zeroOn {n : ℕ} (S : Finset ℕ) : Restr n :=
  fun i => if (i : ℕ) ∈ S then some false else none

/-- 若文字 `l` 的变量在 `S` 中，则 `zeroOn S` 给 `l` 的变量赋了值（`isNone = false`）。 -/
lemma zeroOn_isNone_of_mem {n : ℕ} (S : Finset ℕ) {l : Lit n}
    (h : (l.1 : ℕ) ∈ S) : ((zeroOn (n := n) S) l.1).isNone = false := by
  unfold zeroOn
  rw [if_pos h]
  rfl

/-! ## §3 过滤严格变短（覆盖 ⟹ 至少删掉一个文字） -/

/-- 若列表中存在使 `p` 为假的元素，则过滤后严格变短。 -/
lemma length_filter_lt_of_exists_false {α : Type*} (p : α → Bool) (l : List α)
    (h : ∃ a ∈ l, p a = false) : (l.filter p).length < l.length := by
  induction l with
  | nil => obtain ⟨a, ha, _⟩ := h; simp at ha
  | cons x xs ih =>
      rw [List.filter_cons]
      split_ifs with hx
      · obtain ⟨a, ha, hpa⟩ := h
        rcases List.mem_cons.mp ha with rfl | hax
        · rw [hpa] at hx; exact absurd hx (by decide)
        · simp only [List.length_cons]
          exact Nat.succ_lt_succ (ih ⟨a, hax, hpa⟩)
      · simp only [List.length_cons]
        exact Nat.lt_succ_of_le (List.length_filter_le p xs)

/-! ## §4 主定理：覆盖给出 `hshort`（宽度 2） -/

/-- **`cover_gives_short`**：若 `S` 覆盖 `d` 的每个 clause 且所有 clause 宽度 ≤ 2，
    则 `zeroOn S` 把每个 clause 的残余长度压到 ≤ 1（即 R19 的 `hshort`）。
    **任意 `S`、任意 `DNF3`，不需要 `S` 是前缀尾集。** -/
theorem cover_gives_short {n : ℕ} (d : DNF3 n) (S : Finset ℕ)
    (hcov : CoversDNF3 S d) (hw2 : ∀ T ∈ d, ∀ c ∈ T, c.length ≤ 2) :
    ∀ T ∈ d, ∀ c ∈ T, residueLen (zeroOn S) c ≤ 1 := by
  intro T hT c hc
  obtain ⟨l, hl, hmem⟩ := hcov T hT c hc
  have hlt : (residue (zeroOn (n := n) S) c).length < c.length := by
    unfold residue
    exact length_filter_lt_of_exists_false (fun l => ((zeroOn (n := n) S) l.1).isNone) c
      ⟨l, hl, zeroOn_isNone_of_mem S hmem⟩
  have hc2 : c.length ≤ 2 := hw2 T hT c hc
  unfold residueLen
  omega

/-! ## §5 接线到 R23：顶点覆盖版下界 -/

/-- `Ico n' n` 的基数：`n - n'`（即 `n' = n - S.card`）。 -/
lemma card_Ico_eq (n n' : ℕ) : (Finset.Ico n' n).card = n - n' := Nat.card_Ico n' n

/-- `zeroOn (Ico n' n)` 的自由坐标恰为前 `n'` 个（满足 R19 的 `hfree` 前缀形式）。 -/
lemma zeroOn_Ico_free {n n' : ℕ} :
    ∀ i : Fin n, (zeroOn (n := n) (Finset.Ico n' n)) i = none ↔ (i : ℕ) < n' := by
  intro i
  unfold zeroOn
  by_cases h : (i : ℕ) ∈ Finset.Ico n' n
  · have hsome : (if (i : ℕ) ∈ Finset.Ico n' n then some false else none)
        = some false := if_pos h
    rw [hsome]
    have hlt : ¬ ((i : ℕ) < n') := by
      rw [Finset.mem_Ico] at h; omega
    simp [hlt]
  · have hnone : (if (i : ℕ) ∈ Finset.Ico n' n then some false else none) = none :=
      if_neg h
    rw [hnone]
    have hnlt : (i : ℕ) < n := i.2
    have hlt' : (i : ℕ) < n' := by
      by_contra hge
      push_neg at hge
      exact h (Finset.mem_Ico.mpr ⟨hge, hnlt⟩)
    simp [hlt']

/-- **`vertex_cover_lower`**：若 `S = Ico n' n` 覆盖 `d`、clause 宽度 ≤ 2、且 `d` 算
    `PARITY_n`，则 `2^(n'-1) ≤ clauseCount3 d`。注意 `n' = n - S.card`
    （`card_Ico_eq`）。这是在**宽度 2**上加顶点覆盖构造、消掉 `hshort` 后的下界。 -/
theorem vertex_cover_lower {n n' : ℕ} (hn' : 0 < n') (hn : n' ≤ n) (d : DNF3 n)
    (hcov : CoversDNF3 (Finset.Ico n' n) d) (hw2 : ∀ T ∈ d, ∀ c ∈ T, c.length ≤ 2)
    (hpar : ∀ x : Fin n → Bool, dnf3Eval x d = ParityDnf.parity x) :
    2 ^ (n' - 1) ≤ clauseCount3 d :=
  conditional_removes_hypothesis hn' hn d (zeroOn (Finset.Ico n' n))
    (zeroOn_Ico_free) (cover_gives_short d (Finset.Ico n' n) hcov hw2) hpar

/-! ## §6 匹配 ≤ 覆盖（弱对偶） -/

/-- **`matching_gives_cover`**：若 `M` 是两两不交的 clause 族（匹配），且 `S` 覆盖
    `M`（每个 clause 都有变量在 `S` 中），则 `M.card ≤ S.card`。只证这一条弱版：
    覆盖数 ≥ 匹配数。 -/
theorem matching_gives_cover (M : Finset (Finset ℕ)) (S : Finset ℕ)
    (hdisj : ∀ c₁ ∈ M, ∀ c₂ ∈ M, c₁ ≠ c₂ → Disjoint c₁ c₂)
    (hcov : IsCover S M.toList) : M.card ≤ S.card := by
  classical
  have hcov' : ∀ c ∈ M, ∃ i ∈ c, i ∈ S := fun c hc => hcov c (Finset.mem_toList.mpr hc)
  let g : Finset ℕ → ℕ := fun c => if h : c ∈ M then (hcov' c h).choose else 0
  have g_mem : ∀ c ∈ M, g c ∈ c ∧ g c ∈ S := by
    intro c hc
    have : g c = (hcov' c hc).choose := by simp only [g, dif_pos hc]
    rw [this]
    exact (hcov' c hc).choose_spec
  apply Finset.card_le_card_of_injOn (s := M) (t := S) g
  · intro c hc
    exact (g_mem c hc).2
  · intro c₁ hc₁ c₂ hc₂ heq
    by_contra hne'
    have h1 : g c₂ ∈ c₁ := by rw [← heq]; exact (g_mem c₁ hc₁).1
    have h2 : g c₂ ∈ c₂ := (g_mem c₂ hc₂).1
    have hdis := hdisj c₁ hc₁ c₂ hc₂ hne'
    rw [Finset.disjoint_left] at hdis
    exact hdis h1 h2

/-! ## §7 非平凡实例（接口不是空真） -/

/-- `IsCover` 有非平凡实例：`{0}` 覆盖两个都含 0 的 clause。 -/
example : IsCover ({0} : Finset ℕ) [({0, 1} : Finset ℕ), ({0, 2} : Finset ℕ)] := by
  intro c hc
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩

/-- `IsCover` 不是恒真：空集不覆盖非空 clause。 -/
example : ¬ IsCover (∅ : Finset ℕ) [({0, 1} : Finset ℕ)] := by
  intro h
  obtain ⟨i, _, hiS⟩ := h {0, 1} (by simp)
  simp at hiS

/-- 具体例子：n = 6，一个 term 里 3 个宽度 2 的 clause。 -/
def exD : DNF3 6 :=
  [[[(0, true), (1, false)], [(2, true), (3, false)], [(4, true), (5, false)]]]

/-- 覆盖：从每个 clause 取一个变量。 -/
def exS : Finset ℕ := {0, 2, 4}

/-- 覆盖实例：`exS` 覆盖 `exD`（直接验证，非空真）。 -/
example : CoversDNF3 exS exD := by
  intro T hT c hc
  simp only [exD, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hT
  subst hT
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨(0, true), by decide, by decide⟩
  · exact ⟨(2, true), by decide, by decide⟩
  · exact ⟨(4, true), by decide, by decide⟩

-- zeroOn exS 把每个 clause 残余压到长度 1（= hshort 的具体数字）
#eval exD.map (fun T => T.map (fun c => residueLen (zeroOn (n := 6) exS) c))
-- 期望 [[1, 1, 1]]

/-- 三个 clause 两两不交（匹配大小 3），用 `List ℕ` 表示以便可算。 -/
def exClausesList : List (List ℕ) := [[0, 1], [2, 3], [4, 5]]

/-- 全部 2^6 个子集（可算枚举）。 -/
def subsets6 : List (List ℕ) :=
  (List.range 6).foldr (fun i acc => acc.flatMap (fun s => [s, i :: s])) [[]]

/-- `S` 是否覆盖 `exClausesList`。 -/
def coversList (S : List ℕ) : Bool :=
  exClausesList.all (fun c => c.any (fun i => decide (i ∈ S)))

/-- 最小顶点覆盖大小（穷举 2^6 个子集）：应为 3。 -/
def minCoverSize : ℕ :=
  ((subsets6.filter coversList).map List.length).foldr Nat.min 99

#eval minCoverSize
-- 期望 3（= 匹配大小：每个不交 clause 恰好取一个）

/-! ## §7.5 tradeoff：覆盖越大，n' 越小，下界 2^(n'-1) 越弱（n = 6） -/

-- (覆盖大小 s, n' = 6 - s, 下界 2^(n'-1))
#eval (List.range 5).map (fun k => (k + 1, 6 - (k + 1), 2 ^ (6 - (k + 1) - 1)))
-- s=1→n'=5→16, s=2→n'=4→8, s=3→n'=3→4, s=4→n'=2→2, s=5→n'=1→1

/-! ## §8 诚实条款（必须读） -/

/-
  (1) **只处理宽度 2 的 clause**：`cover_gives_short` 需要 `c.length ≤ 2`。宽度 ≥ 3 时
      「残余 ≤ 1」要求一个 clause 被固定 ≥ 2 个变量，那是**多重覆盖 / 强制**，不是普通
      顶点覆盖；那一步（Håstad 开关引理）本卡没做。
  (2) **tradeoff（本卡的软肋，已用 `#eval` 明示）**：`vertex_cover_lower` 的下界是
      `2^(n'-1)`，其中 `n' = n - S.card`。覆盖 `S` 越大 → `n'` 越小 → 下界越弱：
      n = 6 时 s = 1,2,3,4,5 分别给 16,8,4,2,1。要拿强下界 `2^(n-1)` 需 `S` 极小，
      但 `S` 极小又要覆盖所有 clause，这对算 PARITY 的 DNF 是硬约束（没有免费午餐）。
  (3) **前缀限制**：`conditional_removes_hypothesis` 要求自由坐标 = 前 `n'` 个，故本卡的
      `vertex_cover_lower` 取 `S = Ico n' n`（尾集）。**任意** `S` 的自由集不是前缀，
      需重排（order iso）——`cover_gives_short` 本身对任意 `S` 成立，只有下界接线用了尾集。
      诚实：`SubcubeParity` 的诚实条款 (2) 已记这条，本卡没造重排机制（避免平行定义）。
  (4) **匹配 ≤ 覆盖是弱对偶**：只证了「任何覆盖 ≥ 匹配」，没证等号（König 定理本卡不做）。
  (5) **非平凡性**：§7 给了 `IsCover` 的正例、反例、`CoversDNF3` 具体实例；`#eval` 给
      `[[1,1,1]]`（残余长度）、最小覆盖 3、tradeoff 表，均非空真。
-/

end PvsNP.VertexCover
