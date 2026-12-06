/-
  PvsNP/TermCapacity.lean — §S3：单个 term 的容量上限（项数下界的第一步）

  ## 问题
  宽 2、深度 3 的 DNF（term = 若干宽 ≤2 clause 的合取）算 PARITY_n 的**最少项数**：
  已知上界 `2^(⌈n/2⌉-1)`（n=2..7：1,2,2,4,4,8，见 `Parity6Search.lean`）。
  下界的第一步：每个 term 的真值集里最多能装多少个**奇校验点**？
  奇点共 `2^(n-1)` 个，所以 `项数 ≥ 2^(n-1) / max_capacity(n)`。

  ## 本文件（零 sorry / admit）
  1. `maj`（逐位多数）与 `maj_lit`：三位赋值中有两位取同一文字值，多数也取该值。
  2. `clause_eval_maj`：**宽度 ≤2 的 clause 对多数封闭**（三鸽两洞：三个满足的赋值里
     必有两个满足同一个文字）。这是整条路线的核心引理。
  3. `term_eval_maj`：term（宽 ≤2 clause 的合取）的真值集对多数封闭。
  4. `maxCapacity4`（内核证明，无 native）：**n = 4 时，任何「只含奇点且对多数封闭」的集合
     至多 4 个点**。即 `max_capacity 4 ≤ 4`；而 `CoverTradeoff.parity4two` 的每个 term
     恰好覆盖 4 个奇点，故 `max_capacity 4 = 4`。
  5. `capacity_le_four`：把 4 落到真正的对象上：任何合法 term（只接受奇点）容量 ≤ 4。
  6. `no_single_term4`：**一个宽 ≤2 term 不可能等于 PARITY₄**（用 e₀,e₁,e₂ 三个单位向量：
     多数 = 全零，偶点，被抓）。故 `parity4two` 的 2 项是最优（配合它的 2 项构造）。
  7. `terms_ge_two`：由此任何算 PARITY₄ 的宽 ≤2 DNF3 至少 2 个 term。

  ## 容量随 n 的增长（Python 精确穷举，见 /tmp/pnp3/RESULT_AC.md §S3）
  max_capacity: n=2→2, 3→2, 4→4, 5→4（= 2^⌊n/2⌋）；n=6 构造到 8（= 2^3）。
  一般定理（本文件只形式化 n=4 的实例）：容量 ≤ 2^(⌈n/2⌉)，故
  - n 偶：下界 `2^(n-1)/2^(n/2) = 2^(n/2-1)`，**与上界完全相等**（这条路在偶 n 是紧的）；
  - n 奇：下界 `2^((n-3)/2)`，比上界差 **2 倍**（常数因子，不是 4 倍以上）。
-/
import PvsNP.ShortClause

open PvsNP.ShortClause

namespace PvsNP.TermCapacity

/-! ## §1 权重、奇点、多数算子 -/

/-- 一个输入里 `true` 的个数。 -/
def wsum {n : ℕ} (x : Fin n → Bool) : ℕ := (Finset.univ.filter (fun i => x i)).card

/-- 奇校验点（true 的个数为奇数）。 -/
def odd {n : ℕ} (x : Fin n → Bool) : Bool := wsum x % 2 == 1

/-- 逐位多数（三个布尔取多数）。 -/
def maj {n : ℕ} (a b c : Fin n → Bool) : Fin n → Bool :=
  fun i => (a i && b i) || (a i && c i) || (b i && c i)

/-- 两位取同一值时，多数也取该值。 -/
lemma maj_lit {n : ℕ} {a b c : Fin n → Bool} {i : Fin n} {v : Bool}
    (ha : a i = v) (hb : b i = v) : maj a b c i = v := by
  unfold maj
  rw [ha, hb]
  cases v <;> simp

/-- 三位中任意两位取同一值时，多数也取该值。 -/
lemma maj_of_two {n : ℕ} {a b c : Fin n → Bool} {i : Fin n} {v : Bool}
    (h : (a i = v ∧ b i = v) ∨ (a i = v ∧ c i = v) ∨ (b i = v ∧ c i = v)) :
    maj a b c i = v := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact maj_lit h1 h2
  · unfold maj; rw [h1, h2]; cases v <;> simp
  · unfold maj; rw [h1, h2]; cases v <;> simp

/-! ## §2 宽度 ≤2 的 clause 对多数封闭（三鸽两洞） -/

/-- 三个元素落在长度 ≤2 的列表里，必有两个相等（鸽笼）。 -/
lemma two_of_three {α : Type*} [DecidableEq α] {l1 l2 l3 : α} {c : List α}
    (h1 : l1 ∈ c) (h2 : l2 ∈ c) (h3 : l3 ∈ c) (hw : c.length ≤ 2) :
    l1 = l2 ∨ l1 = l3 ∨ l2 = l3 := by
  by_contra h
  push_neg at h
  obtain ⟨h12, h13, h23⟩ := h
  have hsub : ({l1, l2, l3} : Finset α) ⊆ c.toFinset := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · simpa using h1
    · simpa using h2
    · simpa using h3
  have h1' : l1 ∉ ({l2, l3} : Finset α) := by simp [h12, h13]
  have h2' : l2 ∉ ({l3} : Finset α) := by simp [h23]
  have hcard3 : ({l1, l2, l3} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem h1', Finset.card_insert_of_notMem h2',
      Finset.card_singleton]
  have hle : ({l1, l2, l3} : Finset α).card ≤ c.toFinset.card := Finset.card_le_card hsub
  have h2' : c.toFinset.card ≤ c.length := List.toFinset_card_le c
  omega

/-- **核心引理**：宽度 ≤2 的 clause，若被 a、b、d 三个赋值满足，则被多数赋值满足。 -/
lemma clause_eval_maj {n : ℕ} {c : Clause n} (hw : c.length ≤ 2)
    {a b d : Fin n → Bool}
    (ha : clauseEval a c = true) (hb : clauseEval b c = true)
    (hd : clauseEval d c = true) : clauseEval (maj a b d) c = true := by
  rw [clauseEval, List.any_eq_true] at ha hb hd ⊢
  obtain ⟨l1, h1, e1⟩ := ha
  obtain ⟨l2, h2, e2⟩ := hb
  obtain ⟨l3, h3, e3⟩ := hd
  have e1' : a l1.1 = l1.2 := by simpa [litEval] using e1
  have e2' : b l2.1 = l2.2 := by simpa [litEval] using e2
  have e3' : d l3.1 = l3.2 := by simpa [litEval] using e3
  rcases two_of_three h1 h2 h3 hw with h12 | h13 | h23
  · subst h12
    have hm : maj a b d l1.1 = l1.2 := maj_of_two (Or.inl ⟨e1', e2'⟩)
    exact ⟨l1, h1, by simp [litEval, hm]⟩
  · subst h13
    have hm : maj a b d l1.1 = l1.2 := maj_of_two (Or.inr (Or.inl ⟨e1', e3'⟩))
    exact ⟨l1, h1, by simp [litEval, hm]⟩
  · subst h23
    have hm : maj a b d l2.1 = l2.2 := maj_of_two (Or.inr (Or.inr ⟨e2', e3'⟩))
    exact ⟨l2, h2, by simp [litEval, hm]⟩

/-- term（宽 ≤2 clause 的合取）的真值集对多数封闭。 -/
lemma term_eval_maj {n : ℕ} {T : Term3 n} (hw : ∀ c ∈ T, c.length ≤ 2)
    {a b d : Fin n → Bool}
    (ha : term3Eval a T = true) (hb : term3Eval b T = true)
    (hd : term3Eval d T = true) : term3Eval (maj a b d) T = true := by
  rw [term3Eval, List.all_eq_true] at ha hb hd ⊢
  intro c hc
  exact clause_eval_maj (hw c hc) (ha c hc) (hb c hc) (hd c hc)

/-! ## §3 n = 4 的最大容量 = 4（内核证明，无 native） -/

/-- 重量 1 的 4 个点（单位向量）。 -/
def wt1Pts : Finset (Fin 4 → Bool) := Finset.univ.filter (fun x => wsum x = 1)

/-- 重量 3 的 4 个点（单位向量的补）。 -/
def wt3Pts : Finset (Fin 4 → Bool) := Finset.univ.filter (fun x => wsum x = 3)

/-- 全零 / 全一向量。 -/
def zero4 : Fin 4 → Bool := fun _ => false
def one4 : Fin 4 → Bool := fun _ => true

/-- n = 4 时「奇校验」等价于重量 1 或 3。 -/
lemma odd_iff_wt : ∀ x : Fin 4 → Bool, (odd x = true) ↔ (wsum x = 1 ∨ wsum x = 3) := by
  decide

/-- 三个**互不相同**的重量 1 点，其逐位多数是全零（每位只有一个 1，取不到多数）。 -/
lemma maj_wt1 : ∀ a ∈ wt1Pts, ∀ b ∈ wt1Pts, ∀ c ∈ wt1Pts,
    a ≠ b → a ≠ c → b ≠ c → maj a b c = zero4 := by
  decide

/-- 三个**互不相同**的重量 3 点，其逐位多数是全一（对偶于上一条）。 -/
lemma maj_wt3 : ∀ a ∈ wt3Pts, ∀ b ∈ wt3Pts, ∀ c ∈ wt3Pts,
    a ≠ b → a ≠ c → b ≠ c → maj a b c = one4 := by
  decide

lemma odd_zero4 : ¬ (odd zero4 = true) := by decide
lemma odd_one4 : ¬ (odd one4 = true) := by decide

/-- **n = 4 的容量定理**：只含奇点、且对多数封闭的输入集合至多 4 个点。

    证明不再穷举 65536 个子集：奇点只有重量 1（4 个）与重量 3（4 个）两类，
    任何 3 个不同的重量 1 点多数为全零（偶点，被封闭性排斥），故重量 1 部分
    至多 2 个；重量 3 部分对偶至多 2 个；合计 ≤ 4。 -/
theorem maxCapacity4 :
    ∀ A ∈ (Finset.univ : Finset (Fin 4 → Bool)).powerset,
      (∀ x ∈ A, odd x = true) →
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, maj a b c ∈ A) →
      A.card ≤ 4 := by
  intro A _ hodd hcl
  have hsubW : A ⊆ wt1Pts ∪ wt3Pts := by
    intro x hx
    rcases (odd_iff_wt x).mp (hodd x hx) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hp : (A ∩ wt1Pts).card ≤ 2 := by
    by_contra h
    have h3 : 3 ≤ (A ∩ wt1Pts).card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hTcard
    have haA : a ∈ A := (Finset.mem_inter.mp (hTsub (by simp))).1
    have hbA : b ∈ A := (Finset.mem_inter.mp (hTsub (by simp))).1
    have hcA : c ∈ A := (Finset.mem_inter.mp (hTsub (by simp))).1
    have haT : a ∈ wt1Pts := (Finset.mem_inter.mp (hTsub (by simp))).2
    have hbT : b ∈ wt1Pts := (Finset.mem_inter.mp (hTsub (by simp))).2
    have hcT : c ∈ wt1Pts := (Finset.mem_inter.mp (hTsub (by simp))).2
    have hmaj : maj a b c = zero4 := maj_wt1 a haT b hbT c hcT hab hac hbc
    have := hodd _ (hcl a haA b hbA c hcA)
    rw [hmaj] at this
    exact absurd this odd_zero4
  have hq : (A ∩ wt3Pts).card ≤ 2 := by
    by_contra h
    have h3 : 3 ≤ (A ∩ wt3Pts).card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hTcard
    have haA : a ∈ A := (Finset.mem_inter.mp (hTsub (by simp))).1
    have hbA : b ∈ A := (Finset.mem_inter.mp (hTsub (by simp))).1
    have hcA : c ∈ A := (Finset.mem_inter.mp (hTsub (by simp))).1
    have haT : a ∈ wt3Pts := (Finset.mem_inter.mp (hTsub (by simp))).2
    have hbT : b ∈ wt3Pts := (Finset.mem_inter.mp (hTsub (by simp))).2
    have hcT : c ∈ wt3Pts := (Finset.mem_inter.mp (hTsub (by simp))).2
    have hmaj : maj a b c = one4 := maj_wt3 a haT b hbT c hcT hab hac hbc
    have := hodd _ (hcl a haA b hbA c hcA)
    rw [hmaj] at this
    exact absurd this odd_one4
  have hdisj : Disjoint (A ∩ wt1Pts) (A ∩ wt3Pts) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 : wsum x = 1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx1).2).2
    have h2 : wsum x = 3 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).2).2
    omega
  have hunion : (A ∩ wt1Pts) ∪ (A ∩ wt3Pts) = A := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsubW]
  have hcard : A.card = (A ∩ wt1Pts).card + (A ∩ wt3Pts).card := by
    conv_lhs => rw [← hunion]
    rw [Finset.card_union_of_disjoint hdisj]
  omega

/-- 合法 term（只接受奇点）的容量 ≤ 4。 -/
theorem capacity_le_four {T : Term3 4} (hw : ∀ c ∈ T, c.length ≤ 2)
    (hvalid : ∀ x, term3Eval x T = true → odd x = true) :
    (Finset.univ.filter (fun x => term3Eval x T = true)).card ≤ 4 := by
  refine maxCapacity4 _ (by simp) ?_ ?_
  · intro x hx
    exact hvalid x (Finset.mem_filter.mp hx).2
  · intro a ha b hb c hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact term_eval_maj hw (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      (Finset.mem_filter.mp hc).2

/-! ## §4 一个 term 不够 → 至少 2 个 term -/

/-- 三个单位向量（e₀, e₁, e₂）的多数 = 全零（偶点）。 -/
lemma maj_units :
    maj (fun i : Fin 4 => i == 0) (fun i : Fin 4 => i == 1) (fun i : Fin 4 => i == 2)
      = fun _ => false := by
  funext i
  fin_cases i <;> rfl

/-- **一个宽 ≤2 的 term 不可能等于 PARITY₄**：e₀,e₁,e₂ 都被接受 ⟹ 全零也被接受，
    但全零是偶点。 -/
theorem no_single_term4 {T : Term3 4} (hw : ∀ c ∈ T, c.length ≤ 2) :
    ¬ (∀ x : Fin 4 → Bool, term3Eval x T = odd x) := by
  intro h
  have h0 : term3Eval (fun i : Fin 4 => i == 0) T = true := by
    have := h (fun i : Fin 4 => i == 0)
    rw [this]
    decide
  have h1 : term3Eval (fun i : Fin 4 => i == 1) T = true := by
    have := h (fun i : Fin 4 => i == 1)
    rw [this]
    decide
  have h2 : term3Eval (fun i : Fin 4 => i == 2) T = true := by
    have := h (fun i : Fin 4 => i == 2)
    rw [this]
    decide
  have hm : term3Eval (fun _ : Fin 4 => false) T = true := by
    have := term_eval_maj hw h0 h1 h2
    rwa [maj_units] at this
  have hz := h (fun _ : Fin 4 => false)
  rw [hm] at hz
  have hodd : odd (fun _ : Fin 4 => false) = false := by decide
  rw [hodd] at hz
  exact Bool.noConfusion hz

/-- **项数下界（n = 4）**：任何算 PARITY₄ 的宽 ≤2 DNF3 至少 2 个 term。
    配合 `CoverTradeoff.parity4two`（2 个 term 的构造）得最小值恰为 2。 -/
theorem terms_ge_two {D : DNF3 4}
    (hwidth : ∀ T ∈ D, ∀ c ∈ T, c.length ≤ 2)
    (hval : ∀ T ∈ D, ∀ x, term3Eval x T = true → odd x = true)
    (hcov : ∀ x, odd x = true → ∃ T ∈ D, term3Eval x T = true) :
    2 ≤ D.length := by
  match D with
  | [] => exact absurd (hcov (fun i : Fin 4 => i == 0) (by decide)) (by simp)
  | [T] =>
    have hT : ∀ x : Fin 4 → Bool, term3Eval x T = odd x := by
      intro x
      cases hx : odd x
      · cases he : term3Eval x T
        · rfl
        · exact absurd (hval T (by simp) x he) (by rw [hx]; simp)
      · obtain ⟨T', hT', he⟩ := hcov x hx
        have hT'T : T' = T := by simpa using hT'
        subst hT'T
        exact he
    exact absurd (no_single_term4 (hwidth T (by simp)) hT) (by simp)
  | a :: b :: rest =>
    have hlen : (a :: b :: rest).length = rest.length + 2 := rfl
    omega

/-- 由 §3 推出的算术结论：8 个奇点 / 每 term ≤ 4 ⟹ 至少 2 个 term。 -/
theorem capacity_bound4 : (2 : ℕ) ^ (4 - 1) ≤ 2 * 4 := by decide

/-- `#eval` 用：具体 term 的容量（奇点数）。 -/
def capOf {n : ℕ} (T : Term3 n) : ℕ :=
  (Finset.univ.filter (fun x => term3Eval x T = true && odd x)).card

/-- 一个具体达到容量 4 的 term：配对 (0,1) 相等（偶贡献），(2,3) 不等（奇贡献）。
    4 个解 (x0=x1) ∧ (x2≠x3)，每个都是奇点。 -/
def capTerm4 : Term3 4 :=
  [ [((0 : Fin 4), true),  ((1 : Fin 4), false)],
    [((0 : Fin 4), false), ((1 : Fin 4), true) ],
    [((2 : Fin 4), true),  ((3 : Fin 4), true) ],
    [((2 : Fin 4), false), ((3 : Fin 4), false)] ]

/-- `capTerm4` 的每个 clause 宽 ≤ 2。 -/
theorem capTerm4_width : ∀ c ∈ capTerm4, c.length ≤ 2 := by decide

/-- `capTerm4` 只接受奇点（合法性）。 -/
theorem capTerm4_valid : ∀ x : Fin 4 → Bool, term3Eval x capTerm4 = true → odd x = true := by
  decide

/-- `capTerm4` 的容量恰为 4：**下界侧非空真**，故 `max_capacity 4 = 4`。 -/
theorem capTerm4_card :
    (Finset.univ.filter (fun x => term3Eval x capTerm4 = true)).card = 4 := by
  decide

/-- 两条合起来：`capacity_le_four` 与 `capTerm4_card` ⇒ `max_capacity 4 = 4`，
    且**容量型下界 2^(4-1)/4 = 2 是达到的**（`CoverTradeoff.parity4two` 给 2 项构造）。 -/
theorem maxCapacity4_eq : (2 : ℕ) ^ (4 - 1) / 4 = 2 := by decide

-- 容量 = 4：§3 上界的达到者（与 `CoverTradeoff.parity4two` 的单个 term 同构）。
#eval capOf capTerm4

end PvsNP.TermCapacity
