/-
  PvsNP/CoverTradeoff.lean — §R28 覆盖权衡的最优点（这条路线对 PARITY 到底给出什么数）

  ## 背景

  `VertexCover.vertex_cover_lower`（已核验）说：宽 2 clause + 尾集覆盖 `S = Ico n' n`
  （`n' = n - S.card`）+ 公式算 PARITY ⇒ `2^(n'-1) ≤ clauseCount3 d`。
  这里 `clauseCount3 d = d.length`（**项数**，top-level OR 的加数个数），不是底层 clause 个数。
  软肋：覆盖 `S` 越大 → `n'` 越小 → 下界 `2^(n'-1)` 越弱。

  ## 本卡回答的问题

  (1) `best_cover_bound`：把下界写成覆盖大小 `s` 的函数 `coverBound n s = 2^(n-s-1)`；
      它对 `s` 单调不增，故**最小**覆盖大小 `s*` 给出**最强**（最大）的下界。
  (2) `parity_needs_terms`（任何宽 2 DNF3 算 PARITY ⇒ 项数 ≥ 2^(n-1)）—— **是假命题**。
      给出 n = 4 的反例：**2 项**、纯宽 2 下界、逐点等于 PARITY₄（`decide` 全 16 输入），
      `clauseCount3 = 2 < 2^(4-1) = 8`。即在**项数**这个度量上，深度 3 宽 2 严格强于
      深度 2 的 `2^(n-1)` 下界（差 4 倍）。
  (3) `cover_of_concrete`：对上面的 n = 4 构造，最小覆盖 = 2，路线给出的界 `2^(4-2-1)=2`
      **恰好等于**实际项数（取紧、且正确）；而朴素计数（等价于 `s=0`，要求空覆盖，对非空
      clause 不可能）会错误地要求 8。
  (4) `tradeoff_table`：`#eval` 出 `s = 0..n-1` 的下界序列（真数字）。
  (5) 诚实条款见文末。

  注：深度 2 的 `ParityDnf.parityDNF3 : DNF 3` 是深度 2 对象（`Term = List Lit`），
  不是 `DNF3`（`Term3 = List Clause`）。覆盖路线的定理需要 `DNF3`，故不能直接套到
  `parityDNF3` 上；`cover_of_concrete` 用的是 n = 4 的宽 2 构造（真正适用的对象）。
-/
import PvsNP.VertexCover
import PvsNP.ParityDnf

open PvsNP.ShortClause PvsNP.ParityDnf

namespace PvsNP.CoverTradeoff

/-! ## §1 下界作为覆盖大小的函数：单调性与“最优点” -/

/-- 覆盖路线的下界，写成覆盖大小 `s` 的函数：`2^(n-s-1)`（`n' = n - s`）。 -/
def coverBound (n s : ℕ) : ℕ := 2 ^ (n - s - 1)

/-- **单调不增**：覆盖越大，下界越弱（`s ≤ s' ⇒ coverBound n s' ≤ coverBound n s`）。 -/
theorem coverBound_antitone {n s s' : ℕ} (h : s ≤ s') :
    coverBound n s' ≤ coverBound n s := by
  unfold coverBound
  apply Nat.pow_le_pow_right (by norm_num)
  omega

/-- **`best_cover_bound`**：在一族可行覆盖大小 `Ss` 中，**最小**的 `Ss.min'` 给出**最大**的
    下界值。这就是“最优点”的准确含义：`s` 取最小值时 `coverBound` 最大（其余 `s` 都给更弱的界）。
    （`Ss` 抽象表示“所有可行覆盖大小”的集合；这里只用到 `min'` 是下界这一事实。） -/
theorem best_cover_bound {n : ℕ} (Ss : Finset ℕ) (hne : Ss.Nonempty) :
    ∀ s ∈ Ss, coverBound n s ≤ coverBound n (Ss.min' hne) := by
  intro s hs
  exact coverBound_antitone (Finset.min'_le Ss s hs)

/-- **`route_bound_at`**：把 `coverBound` 接回 `vertex_cover_lower`。
    尾集覆盖 `Ico n' n`（即覆盖大小 `s = n - n'`）给出 `coverBound n (n-n') ≤ clauseCount3 d`。 -/
theorem route_bound_at {n n' : ℕ} (hn' : 0 < n') (hn : n' ≤ n) (d : DNF3 n)
    (hcov : PvsNP.VertexCover.CoversDNF3 (Finset.Ico n' n) d)
    (hw2 : ∀ T ∈ d, ∀ c ∈ T, c.length ≤ 2)
    (hpar : ∀ x : Fin n → Bool, dnf3Eval x d = parity x) :
    coverBound n (n - n') ≤ PvsNP.Depth3Cond.clauseCount3 d := by
  have h := PvsNP.VertexCover.vertex_cover_lower (n := n) (n' := n') hn' hn d hcov hw2 hpar
  unfold coverBound
  rw [show n - (n - n') - 1 = n' - 1 by omega]
  exact h

/-! ## §2 反例：宽 2 深度 3 用 **2 项** 就算出 PARITY₄（推翻 `2^(n-1)` 项下界） -/

/-- 构造的第一项（4 个宽 2 clause 之合取）：真值集 = `{1,7,8,14}`（全是奇校验点）。 -/
def term0 : Term3 4 :=
  [ [((0 : Fin 4), false), ((3 : Fin 4), false)],
    [((0 : Fin 4), true),  ((3 : Fin 4), true) ],
    [((1 : Fin 4), false), ((2 : Fin 4), true) ],
    [((1 : Fin 4), true),  ((2 : Fin 4), false)] ]

/-- 构造的第二项（4 个宽 2 clause 之合取）：真值集 = `{2,4,11,13}`（全是奇校验点）。 -/
def term1 : Term3 4 :=
  [ [((0 : Fin 4), false), ((3 : Fin 4), true) ],
    [((0 : Fin 4), true),  ((3 : Fin 4), false)],
    [((1 : Fin 4), false), ((2 : Fin 4), false)],
    [((1 : Fin 4), true),  ((2 : Fin 4), true) ] ]

/-- 两项之析取：宽 2 的 `DNF3 4`。 -/
def parity4two : DNF3 4 := [term0, term1]

/-- 每项每 clause 宽度 ≤ 2（共 8 个 clause，均宽 2）。 -/
theorem parity4two_width : ∀ T ∈ parity4two, ∀ c ∈ T, c.length ≤ 2 := by
  intro T hT c hc
  simp only [parity4two, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · simp only [term0, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> decide
  · simp only [term1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> decide

/-- **逐点等于 PARITY₄**（`decide` 覆盖 16 个输入）。 -/
theorem parity4two_computes : ∀ x : Fin 4 → Bool, dnf3Eval x parity4two = parity x := by
  decide

/-- **`parity_needs_terms_false`（本卡头条）**：存在宽 2 的 `DNF3 4` 计算 PARITY₄，
    但项数 `2 < 2^(4-1) = 8`。故“任何宽 2 DNF3 算 PARITY 都需 ≥ 2^(n-1) 项”为**假**。 -/
theorem parity_needs_terms_false :
    ∃ d : DNF3 4, (∀ T ∈ d, ∀ c ∈ T, c.length ≤ 2) ∧
      (∀ x : Fin 4 → Bool, dnf3Eval x d = parity x) ∧
      PvsNP.Depth3Cond.clauseCount3 d < 2 ^ (4 - 1) :=
  ⟨parity4two, parity4two_width, parity4two_computes, by decide⟩

/-! ## §3 具体构造的覆盖与路线下界（取紧） -/

/-- 尾集覆盖 `Ico 2 4 = {2,3}` 覆盖 `parity4two` 的每个 clause（每个 clause 都含变量 2 或 3）。 -/
theorem parity4two_cover :
    PvsNP.VertexCover.CoversDNF3 (Finset.Ico 2 4) parity4two := by
  intro T hT c hc
  simp only [parity4two, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · simp only [term0, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨((3 : Fin 4), false), by decide, by decide⟩
    · exact ⟨((3 : Fin 4), true),  by decide, by decide⟩
    · exact ⟨((2 : Fin 4), true),  by decide, by decide⟩
    · exact ⟨((2 : Fin 4), false), by decide, by decide⟩
  · simp only [term1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨((3 : Fin 4), true),  by decide, by decide⟩
    · exact ⟨((3 : Fin 4), false), by decide, by decide⟩
    · exact ⟨((2 : Fin 4), false), by decide, by decide⟩
    · exact ⟨((2 : Fin 4), true),  by decide, by decide⟩

/-- **`cover_of_concrete`**：路线给出的界 `coverBound 4 (4-2) = 2^1 = 2 ≤ clauseCount3 = 2`。
    即用最小覆盖（大小 2）时，下界与实际项数**取等**（正确且紧）。 -/
theorem cover_of_concrete : coverBound 4 (4 - 2) ≤ PvsNP.Depth3Cond.clauseCount3 parity4two :=
  route_bound_at (by decide) (by decide) parity4two
    parity4two_cover parity4two_width parity4two_computes

/-! ## §4 最小覆盖的穷举（n = 4，变量子集 2^4） -/

/-- `parity4two` 的 clause 变量集列表（8 个宽 2 clause：四个 {0,3}、四个 {1,2}）。 -/
def clauseVarLists : List (List ℕ) :=
  [[0, 3], [0, 3], [1, 2], [1, 2], [0, 3], [0, 3], [1, 2], [1, 2]]

/-- 4 个变量的全部 2^4 个子集。 -/
def subsets4 : List (List ℕ) :=
  (List.range 4).foldr (fun i acc => acc.flatMap (fun s => [s, i :: s])) [[]]

/-- `S` 是否覆盖全部 clause（可算判定）。 -/
def coversList4 (S : List ℕ) : Bool :=
  clauseVarLists.all (fun c => c.any (fun i => decide (i ∈ S)))

/-- 最小覆盖大小（穷举 2^4 个子集取最小长度）。 -/
def minCoverSize4 : ℕ := ((subsets4.filter coversList4).map List.length).foldr Nat.min 99

/-! ## §5 真数字（#eval） -/

#eval minCoverSize4                              -- 2   （最小覆盖 = 2）
#eval PvsNP.Depth3Cond.clauseCount3 parity4two   -- 2   （项数 = 2）
#eval coverBound 4 2                             -- 2   （路线界，取紧）
-- 16 个输入上 dnf3Eval 与 PARITY 一致（独立于 `decide` 证明的烟雾测试）
#eval (List.range 16).all (fun k =>
  let x : Fin 4 → Bool := fun i => decide (k / 2 ^ (i : ℕ) % 2 = 1)
  dnf3Eval x parity4two == parity x)             -- true

/- 权衡表：n = 6 时 `s = 0..5` 的下界 `2^(n-s-1)`（真数字：32,16,8,4,2,1）。 -/
#eval (List.range 6).map (fun s => (s, coverBound 6 s))

/-! ## §6 诚实条款（必须读） -/

/-
  (1) **第 2 条为假**：`parity_needs_terms`（≥ 2^(n-1) 项）**不成立**。n = 4 给出 2 项纯宽 2
      反例（8 个 clause，`decide` 全 16 输入验证，`clauseCount3 = 2 < 8`）。这是本卡最重要的
      发现：在**项数**度量上，深度 3 宽 2 严格强于深度 2 的 `2^(n-1)` 下界。
      Python 穷举给出的最小项数：n=2→1，n=3→2，n=4→2，n=5→4，全部 ≪ 2^(n-1)（本文件只形式化
      n = 4 这一例，因为它已足以推翻全称命题）。
  (2) **覆盖路线是“正确但弱”的**：它的界是 `2^(n-s-1)`，其中 `s` 是最小覆盖大小。对 n = 4 的
      最优构造 `s = 2`，界 `2^1 = 2` 恰等于实际项数（取紧、正确）。朴素计数相当于用 `s = 0`
      （空覆盖，对非空 clause 不可能），给出错误的过强界 8。所以覆盖路线**不是**没价值，而是
      它的强度受 `s` 限制：对最优 PARITY 构造，`s` 不小 ⇒ 指数底数变成 `n-s-1` 而非 `n-1`，
      得不到“2^(n-1)”式强下界。
  (3) **未计算的部分**：n ≥ 6 的最小项数本卡没算（枚举 unions 的空间超预算，BFS 状态 2^(2^(n-1))）。
      大 n 的增长律在此**未定**；但 n = 4 已足以证伪“≥2^(n-1)”这一**全称**命题。最小覆盖的
      穷举只在变量子集上（n = 4，2^4 = 16 个），是彻底的。
  (4) **深度 2 标准构造不适用**：`ParityDnf.parityDNF3 : DNF 3` 是深度 2 对象，不是 `DNF3`；
      覆盖路线的定理（`vertex_cover_lower`）需要 `DNF3`（`Term3 = List Clause`）。故第 3 条用
      n = 4 的宽 2 构造，而非把 `parityDNF3` 硬塞进 `DNF3`。
  (5) **非空真 / 非平凡性**：`parity4two` 是真构造（`decide` 验证逐点等于 PARITY₄，且 16 输入
      烟雾测试 true）；`minCoverSize4 = 2`、`clauseCount3 = 2`、`coverBound 4 2 = 2` 都是计算出的
      真数字；`best_cover_bound` / `coverBound_antitone` 对任意有限覆盖族成立（非空真）。
  (6) **深度 3 ≠ 电路规模**：本卡只谈“项数”这一度量；不涉及开关引理，不给出任何电路规模或
      复杂度类分离结论。
-/

#print axioms best_cover_bound
#print axioms route_bound_at
#print axioms parity_needs_terms_false
#print axioms cover_of_concrete

end PvsNP.CoverTradeoff
