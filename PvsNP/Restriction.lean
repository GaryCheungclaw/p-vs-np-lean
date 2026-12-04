/-
  PvsNP/Restriction.lean — 下界阶梯第一级 4/4：限制/开关引理的最小版本

  ## 这一份做了什么

  * 定义部分赋值 `Partial := ℕ → Option Bool`、文字 `Lit := ℕ × Bool`；
  * `restrictTerm`（AND 型项）/ `restrictDNF`（OR 型子句）的逐步化简，并给出
    **结构刻画**：`= some false ↔ 某个文字已假`、`= some true ↔ 全部文字已真`；
  * 把「随机限制把一个 AND 变成常数」的概率算成**精确有理数**：
    对 k 个变量独立地「以 1/2 概率不赋值、以 1/4 概率赋 0、以 1/4 概率赋 1」，
    则「至少一个文字被证伪（ADN 被强制成 `some false`）」的概率
    `= 1 - (3/4)^k = (4^k - 3^k) / 4^k`。主定理 `restrict_or_becomes_const`。
  * 计数用的是**带重数的整数计数**：把「不赋值」记作 2 份、`some b` 记 1 份，
    每个变量共 4 份 ⇒ 总样本数 `4^k`，事件数 `4^k - 3^k`；比值即上式。
    （等价于概率测度，见 `wt` 与 `total_weight`。）

  ## 诚实条款（本文件**没有**做的）

  * 这只是**深度 2**（一层 AND/OR + 一层文字）的种子，不是完整的开关引理。
  * 完整的 Håstad 开关引理需要对**深度 d 的 DNF**递归：限制一层后，剩下的每个项
    仍带概率 p 存活，再对「幸存项数」用 Markov / 期望 + 联合界（Chernoff 型）
    证明「所有项都被打死」的概率 `≥ 1 - (1 - p^{w})^m` 之类。这需要
    (a) 项宽 w 的有界性，(b) 项数 m 的界，(c) 递归/乘积测度的概率代数。
  * 本文件只证 `k` 个**互异变量**的独立情形；变量重复会破坏「逐坐标独立」，
    需要先做变量去重（那是另一块）。
  * 逼近引理（Williams 路线）还需要把限制作用在**电路**上而非单个项上，本文件不涉及。

  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/

import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Prod

namespace PvsNP

/-! ## §1 定义：部分赋值、文字、AND / OR 化简 -/

/-- 文字：变量下标 + 极性（`true` 表示正文字 `x`，`false` 表示 `¬x`）。 -/
abbrev Lit := ℕ × Bool

/-- 部分赋值：每个变量或被赋 `0/1`，或不赋值（`none`）。 -/
abbrev Partial := ℕ → Option Bool

/-- 单文字在部分赋值下的值：未赋值 ⇒ `none`；赋值后返回「是否满足」。 -/
def litVal (ρ : Partial) (l : Lit) : Option Bool :=
  match ρ l.1 with
  | none => none
  | some b => some (b == l.2)

/-- AND 的逐步合并：任一 `false` 吸收；两个 `true` 才 `true`；否则未定。 -/
def andStep : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- OR 的逐步合并：任一 `true` 吸收；两个 `false` 才 `false`；否则未定。 -/
def orStep : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- AND 型项（文字列表的合取）在部分赋值下的逐步化简。 -/
def restrictTerm (ρ : Partial) : List Lit → Option Bool
  | [] => some true
  | l :: t => andStep (litVal ρ l) (restrictTerm ρ t)

/-- OR 型子句（文字列表的析取）在部分赋值下的逐步化简。 -/
def restrictDNF (ρ : Partial) : List Lit → Option Bool
  | [] => some false
  | l :: c => orStep (litVal ρ l) (restrictDNF ρ c)

/-! ## §2 `andStep` / `orStep` 的真值表（用 `decide` 一次性验完 9 种情形） -/

lemma andStep_false_iff :
    ∀ a b : Option Bool, andStep a b = some false ↔ a = some false ∨ b = some false := by
  decide

lemma andStep_true_iff :
    ∀ a b : Option Bool, andStep a b = some true ↔ a = some true ∧ b = some true := by
  decide

lemma orStep_true_iff :
    ∀ a b : Option Bool, orStep a b = some true ↔ a = some true ∨ b = some true := by
  decide

lemma orStep_false_iff :
    ∀ a b : Option Bool, orStep a b = some false ↔ a = some false ∧ b = some false := by
  decide

/-! ## §3 结构刻画：`restrictTerm` 何时返回 `some false` / `some true` -/

/-- AND 项化简为 `some false` ⟺ 列表中某个文字已假。 -/
lemma restrictTerm_some_false (ρ : Partial) : ∀ t : List Lit,
    restrictTerm ρ t = some false ↔ ∃ l ∈ t, litVal ρ l = some false
  | [] => by simp [restrictTerm]
  | l :: t => by
      simp only [restrictTerm, List.mem_cons]
      rw [andStep_false_iff, restrictTerm_some_false ρ t]
      constructor
      · rintro (h | ⟨x, hx, hv⟩)
        · exact ⟨l, Or.inl rfl, h⟩
        · exact ⟨x, Or.inr hx, hv⟩
      · rintro ⟨x, rfl | hx, hv⟩
        · exact Or.inl hv
        · exact Or.inr ⟨x, hx, hv⟩

/-- AND 项化简为 `some true` ⟺ 列表中每个文字都已真。 -/
lemma restrictTerm_some_true (ρ : Partial) : ∀ t : List Lit,
    restrictTerm ρ t = some true ↔ ∀ l ∈ t, litVal ρ l = some true
  | [] => by simp [restrictTerm]
  | l :: t => by
      simp only [restrictTerm, List.mem_cons]
      rw [andStep_true_iff, restrictTerm_some_true ρ t]
      constructor
      · rintro ⟨h1, h2⟩
        rintro x (rfl | hx)
        · exact h1
        · exact h2 x hx
      · intro h
        exact ⟨h l (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩

/-! ## §4 结构刻画：`restrictDNF` 何时返回 `some true` / `some false` -/

/-- OR 子句化简为 `some true` ⟺ 列表中某个文字已真。 -/
lemma restrictDNF_some_true (ρ : Partial) : ∀ c : List Lit,
    restrictDNF ρ c = some true ↔ ∃ l ∈ c, litVal ρ l = some true
  | [] => by simp [restrictDNF]
  | l :: c => by
      simp only [restrictDNF, List.mem_cons]
      rw [orStep_true_iff, restrictDNF_some_true ρ c]
      constructor
      · rintro (h | ⟨x, hx, hv⟩)
        · exact ⟨l, Or.inl rfl, h⟩
        · exact ⟨x, Or.inr hx, hv⟩
      · rintro ⟨x, rfl | hx, hv⟩
        · exact Or.inl hv
        · exact Or.inr ⟨x, hx, hv⟩

/-- OR 子句化简为 `some false` ⟺ 列表中每个文字都已假。 -/
lemma restrictDNF_some_false (ρ : Partial) : ∀ c : List Lit,
    restrictDNF ρ c = some false ↔ ∀ l ∈ c, litVal ρ l = some false
  | [] => by simp [restrictDNF]
  | l :: c => by
      simp only [restrictDNF, List.mem_cons]
      rw [orStep_false_iff, restrictDNF_some_false ρ c]
      constructor
      · rintro ⟨h1, h2⟩
        rintro x (rfl | hx)
        · exact h1
        · exact h2 x hx
      · intro h
        exact ⟨h l (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩

/-! ## §5 精确计数：把随机限制算成有理数 -/

/-- 单个变量取某值时的「重数权重」：不赋值 2 份，赋 0/1 各 1 份（共 4 份）。 -/
def wt (o : Option Bool) : ℚ := match o with | none => 1/2 | some _ => 1/4

lemma sum_wt : (∑ o : Option Bool, wt o) = 1 := by
  rw [show (Finset.univ : Finset (Option Bool)) = {none, some false, some true} from by decide]
  simp [wt]; norm_num

lemma sum_wt_ite_some (c : Bool) :
    (∑ o : Option Bool, (if o = some c then (0:ℚ) else wt o)) = 3/4 := by
  rw [show (Finset.univ : Finset (Option Bool)) = {none, some false, some true} from by decide]
  cases c <;> simp [wt] <;> norm_num

/-- 逐坐标独立乘积之和 = 各坐标之和的乘积（有限乘积测度的核心恒等式）。 -/
lemma sum_prod_fin {α : Type*} [Fintype α] (w : Fin n → α → ℚ) :
    (∑ f : Fin n → α, ∏ i, w i (f i)) = ∏ i, ∑ a, w i a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (∑ f : Fin (n+1) → α, ∏ i, w i (f i))
        = ∑ p : α × (Fin n → α), w 0 p.1 * ∏ i : Fin n, w i.succ (p.2 i) := by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => α)) (fun f => ∏ i, w i (f i))]
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [h1, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ih (fun i => w i.succ), Fin.prod_univ_succ]

/-- 把「每个坐标避开禁止值」的乘积，写成「若全避开则取乘积、否则 0」。 -/
lemma prod_ite_bad (f b : Fin k → Option Bool) :
    (∏ i, (if f i = b i then (0:ℚ) else wt (f i)))
      = if (∀ i, f i ≠ b i) then ∏ i, wt (f i) else 0 := by
  by_cases h : ∀ i, f i ≠ b i
  · rw [if_pos h]
    exact Finset.prod_congr rfl (fun i _ => by rw [if_neg (h i)])
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- 全体限制的总权重 = 1（概率归一）。 -/
lemma total_weight (k : ℕ) :
    (∑ ρ : Fin k → Option Bool, ∏ i, wt (ρ i)) = 1 := by
  rw [sum_prod_fin (fun _ => wt)]
  have : (∏ i : Fin k, (∑ o : Option Bool, wt o)) = ∏ _i : Fin k, (1 : ℚ) := by
    exact Finset.prod_congr rfl (fun i _ => by rw [sum_wt])
  rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow]

/-- 「没有文字被证伪」的概率 = `(3/4)^k`。 -/
lemma prob_no_falsify (pol : Fin k → Bool) :
    (∑ ρ : Fin k → Option Bool,
        (if (∀ i, ρ i ≠ some (!(pol i))) then ∏ i, wt (ρ i) else 0))
      = (3/4 : ℚ)^k := by
  have hkey : (∑ ρ : Fin k → Option Bool,
        ∏ i, (if ρ i = some (!(pol i)) then (0:ℚ) else wt (ρ i))) = (3/4 : ℚ)^k := by
    rw [sum_prod_fin (fun i o => if o = some (!(pol i)) then (0:ℚ) else wt o)]
    simp_rw [sum_wt_ite_some]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbridge : (∑ ρ : Fin k → Option Bool,
        ∏ i, (if ρ i = some (!(pol i)) then (0:ℚ) else wt (ρ i)))
      = ∑ ρ : Fin k → Option Bool,
        (if (∀ i, ρ i ≠ some (!(pol i))) then ∏ i, wt (ρ i) else 0) := by
    exact Finset.sum_congr rfl (fun ρ _ => prod_ite_bad ρ (fun i => some (!(pol i))))
  rw [← hbridge]; exact hkey

/-- **主定理**：随机限制把 AND 项强制成 `some false`（「至少一个文字被证伪」，
    即 `¬ 全部文字都未被证伪`）的概率 `= 1 - (3/4)^k = (4^k - 3^k)/4^k`
    （`k` 个互异变量）。事件与 `∃ i, ρ i = some (!(pol i))` 等价。 -/
theorem restrict_or_becomes_const (pol : Fin k → Bool) :
    (∑ ρ : Fin k → Option Bool,
        (if ¬ (∀ i, ρ i ≠ some (!(pol i))) then ∏ i, wt (ρ i) else 0))
      = 1 - (3/4 : ℚ)^k := by
  have hA := prob_no_falsify pol
  have htot := total_weight k
  set S : ℚ := ∑ ρ : Fin k → Option Bool,
      (if ¬ (∀ i, ρ i ≠ some (!(pol i))) then ∏ i, wt (ρ i) else 0) with hS
  have hsplit : (1 : ℚ) = (3/4 : ℚ)^k + S := by
    rw [← htot, ← hA, hS, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun ρ _ => by
      by_cases h : ∀ i, ρ i ≠ some (!(pol i))
      · simp [h]
      · simp [h])
  have hSeval : S = 1 - (3/4 : ℚ)^k := by linarith
  exact hSeval

/-! ## §6 具体数值（`#eval`）——`1 - (3/4)^k` 的分数，`k = 1..5` -/

#eval (1:ℚ) - ((3:ℚ)/4)^1
#eval (1:ℚ) - ((3:ℚ)/4)^2
#eval (1:ℚ) - ((3:ℚ)/4)^3
#eval (1:ℚ) - ((3:ℚ)/4)^4
#eval (1:ℚ) - ((3:ℚ)/4)^5

end PvsNP
