/-
# 单调电路：我自己动手做的（2026-12-04 12:2x，Gary 要求先自己试）

Gary：先自己看能不能证 `monotone P ≠ monotone NP`；证不出来就说明地基里有假设是错的。

做完的部分（都过编译器）：

1. 单调电路语法（无 `not`）、规模、求值
2. **依赖集引理**：`dep_card_le : |dep c| ≤ size c`，`eval_congr`：在依赖集上一致 ⇒ 输出一致
3. **单调性**：`eval_mono`
4. **真下界**：`or_lower_bound : 算 n 元 OR 的单调电路规模 ≥ n`
   证明是纯测度论证：规模 s 只读 ≤ s 个变量 ⇒ n > s 时能找到没被读的变量 ⇒ 单独点亮它输出必须变真 ⇒
   但它不在依赖集里 ⇒ 矛盾
5. **非单调函数不可计算**：`no_mono_circuit_xor`

## 诊断（这是本轮真正想要的）

第 4 条是真的下界技术（restriction / measure），但只给线性下界。
Razborov 证 CLIQUE 要的是 **k 阶测度**（k-近似 + 随机 k-子集上的期望），而不是"读了多少变量"。
所以我们的地基缺的是 **分布与期望这一层**，逻辑层没缺。

更精确的一条：我们现在的 `Circuit`/`HasCircuitOfSize` 只谈"存在一台小电路"，
没有"电路在随机输入上的行为"这个概念。所有已知的一般电路下界（含 Razborov、
含自然证明障碍的证明）都要在这个层上做。这是缺口，不是猜想。

零 sorry / 零 admit / 零新增 axiom。
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

namespace PvsNP.Monotone

open Finset

variable {n : ℕ}

/-- 单调电路：没有 `not`。 -/
inductive MCirc (n : ℕ) where
  | var (i : Fin n) : MCirc n
  | constT : MCirc n
  | and (a b : MCirc n) : MCirc n
  | or (a b : MCirc n) : MCirc n

namespace MCirc

/-- 规模 = 门数。 -/
def size : MCirc n → ℕ
  | var _ => 1
  | constT => 1
  | and a b => 1 + a.size + b.size
  | or a b => 1 + a.size + b.size

/-- 求值。 -/
def eval : MCirc n → (Fin n → Bool) → Bool
  | var i, x => x i
  | constT, _ => true
  | and a b, x => a.eval x && b.eval x
  | or a b, x => a.eval x || b.eval x

/-- 依赖集：真正被读到的变量。 -/
def dep : MCirc n → Finset (Fin n)
  | var i => {i}
  | constT => ∅
  | and a b => a.dep ∪ b.dep
  | or a b => a.dep ∪ b.dep

/-- **依赖集不会比规模大**：整个下界论证的支点。 -/
theorem dep_card_le (c : MCirc n) : c.dep.card ≤ c.size := by
  induction c with
  | var i => simp [dep, size]
  | constT => simp [dep, size]
  | and a b iha ihb =>
      simp only [dep, size]
      calc (a.dep ∪ b.dep).card ≤ a.dep.card + b.dep.card := card_union_le _ _
        _ ≤ a.size + b.size := Nat.add_le_add iha ihb
        _ ≤ 1 + a.size + b.size := by omega
  | or a b iha ihb =>
      simp only [dep, size]
      calc (a.dep ∪ b.dep).card ≤ a.dep.card + b.dep.card := card_union_le _ _
        _ ≤ a.size + b.size := Nat.add_le_add iha ihb
        _ ≤ 1 + a.size + b.size := by omega

/-- **在依赖集上一致 ⇒ 输出一致**。带 `not` 就不成立，这正是"单调"的分量所在。 -/
theorem eval_congr (c : MCirc n) {x y : Fin n → Bool}
    (h : ∀ j ∈ c.dep, x j = y j) : c.eval x = c.eval y := by
  induction c with
  | var i =>
      have hi : i ∈ ({i} : Finset (Fin n)) := mem_singleton_self i
      simp only [eval]
      exact h i (by simp [dep])
  | constT => simp [eval]
  | and a b iha ihb =>
      have ha : ∀ j ∈ a.dep, x j = y j := fun j hj => h j (by simp [dep, hj])
      have hb : ∀ j ∈ b.dep, x j = y j := fun j hj => h j (by simp [dep, hj])
      simp only [eval, iha ha, ihb hb]
  | or a b iha ihb =>
      have ha : ∀ j ∈ a.dep, x j = y j := fun j hj => h j (by simp [dep, hj])
      have hb : ∀ j ∈ b.dep, x j = y j := fun j hj => h j (by simp [dep, hj])
      simp only [eval, iha ha, ihb hb]

/-- 逐点单调序。 -/
def PointLe (x y : Fin n → Bool) : Prop := ∀ i, x i = true → y i = true

/-- **单调性**：输入变大，输出不会从真变回假。 -/
theorem eval_mono (c : MCirc n) {x y : Fin n → Bool} (h : PointLe x y) :
    c.eval x = true → c.eval y = true := by
  induction c with
  | var i => intro hx; exact h i hx
  | constT => intro _; rfl
  | and a b iha ihb =>
      intro hx
      simp only [eval, Bool.and_eq_true] at hx ⊢
      exact ⟨iha hx.1, ihb hx.2⟩
  | or a b iha ihb =>
      intro hx
      simp only [eval, Bool.or_eq_true] at hx ⊢
      exact hx.elim (fun ha => Or.inl (iha ha)) (fun hb => Or.inr (ihb hb))

/-- n 元 OR（"至少一个为真"）。 -/
noncomputable def anyTrue (x : Fin n → Bool) : Bool :=
  if _ : ∃ i, x i = true then true else false

theorem anyTrue_eq_true {x : Fin n → Bool} (h : ∃ i, x i = true) : anyTrue x = true := by
  simp [anyTrue, h]

theorem anyTrue_eq_false {x : Fin n → Bool} (h : ∀ i, x i = false) : anyTrue x = false := by
  have hnex : ¬ ∃ i, x i = true := by
    rintro ⟨i, hi⟩
    rw [h i] at hi
    exact Bool.false_eq_true.mp hi
  simp [anyTrue, hnex]

/-- **真下界**：算 n 元 OR 的单调电路规模至少 n。 -/
theorem or_lower_bound (c : MCirc n) (h : ∀ x, c.eval x = anyTrue x) : n ≤ c.size := by
  by_contra hcon
  push_neg at hcon
  have hcard : c.dep.card < n := lt_of_le_of_lt (dep_card_le c) hcon
  have hex : ∃ i : Fin n, i ∉ c.dep := by
    by_contra hno
    push_neg at hno
    have hsub : (univ : Finset (Fin n)) ⊆ c.dep := fun i _ => hno i
    have hle := card_le_card hsub
    simp at hle
    omega
  obtain ⟨i, hi⟩ := hex
  have hx0 : anyTrue (fun _ : Fin n => false) = false :=
    anyTrue_eq_false (fun _ => rfl)
  have hx1 : anyTrue (fun j : Fin n => if j = i then true else false) = true := by
    apply anyTrue_eq_true
    exact ⟨i, by simp⟩
  have hji : ∀ j ∈ c.dep, (fun j : Fin n => if j = i then true else false) j
      = (fun _ : Fin n => false) j := by
    intro j hj
    have hne : j ≠ i := fun hEq => hi (hEq ▸ hj)
    simp [hne]
  have hcongr : c.eval (fun j : Fin n => if j = i then true else false)
      = c.eval (fun _ : Fin n => false) := eval_congr c hji
  rw [h _, hx1, h _, hx0] at hcongr
  exact Bool.noConfusion hcongr

/-- 二元异或。 -/
def xorFn (x : Fin 2 → Bool) : Bool := x 0 != x 1

/-- **非单调函数没有单调电路**：XOR 就是反例。 -/
theorem no_mono_circuit_xor : ¬ ∃ c : MCirc 2, ∀ x, c.eval x = xorFn x := by
  rintro ⟨c, hc⟩
  have hle : PointLe (fun j : Fin 2 => if j = 0 then true else false)
      (fun _ : Fin 2 => true) := by
    intro i _
    rfl
  have h1 : c.eval (fun j : Fin 2 => if j = 0 then true else false) = true := by
    rw [hc]
    simp [xorFn]
  have h2 : c.eval (fun _ : Fin 2 => true) = true := eval_mono c hle h1
  have h3 : c.eval (fun _ : Fin 2 => true) = false := by
    rw [hc]
    simp [xorFn]
  rw [h3] at h2
  exact Bool.noConfusion h2

end MCirc

end PvsNP.Monotone
