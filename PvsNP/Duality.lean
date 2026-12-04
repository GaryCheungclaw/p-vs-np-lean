/-
  PvsNP/Duality.lean — §R15：对偶归约（CNF → DNF）

  ## 为什么

  `Target.lean` 机检发现 depth ≤ 2 ≠ DNF 形：深度 2 = DNF 形 ∪ CNF 形
  （反例 `cnfWitness`）。本文件把 CNF 一侧**归约**到 DNF 一侧：定义文字取反与
  De Morgan 变换，于是「CNF 算 PARITY ⇒ size ≥ 2^(n-1)」可由已证的 DNF 下界
  （`ParityDnf.parity_dnf_lower_bound_bool`）**直接推出**，不必重证。

  ## 有什么

  1. `negLit` / `negDNF`：文字取反；DNF 逐项取反（结构上变 CNF）；
  2. `demorgan_eval`：`cnfEval x (negDNF D) = !(dnfEval x D)`（De Morgan）；
  3. `size_negDNF`：取反不变字面量总数；
  4. **对偶的第二向**：`dnf_negDNF_eval` —— 同一个变换作用在 CNF 上，
     作为 DNF 求值等于该 CNF 求值之否定（这是把 CNF 下界归约到 DNF 的关键）；
  5. `even_odd_symmetric`：翻转第 i 个坐标给出「算偶校验的 DNF ↔ 算奇校验的 DNF」
     的**规模保持双射**；
  6. `dnf_even_bound`：DNF 算 **偶**校验也需 `2^(n-1)` 个文字（由奇情形 + 翻转坐标）；
  7. 主定理 `cnf_lower_from_dnf`：CNF 算 PARITY ⇒ `cnfSize C ≥ 2^(n-1)`，
     完全由 DNF 下界经对偶得到。

  ## 诚实条款

  * 对偶只处理**纯 DNF / 纯 CNF**（列表的列表，外层结构固定）。
    **混合形**（根为 ∨ 但子节点混有 ∧/∨、或根为 ∧ 但子节点混合）不在范围；
    完整 depth-2 覆盖仍由 `CnfParity.no_small_depth2_full` 的三情形分派给出。
  * 本文件不引入新公理，不重证计数；`#print axioms` 只应看到
    `propext, Classical.choice, Quot.sound`。
-/
import PvsNP.CnfParity

namespace PvsNP.Duality

open PvsNP.ParityDnf PvsNP.CnfParity

/-! ## 1. 文字取反与 De Morgan 变换 -/

/-- 文字取反：变量不变，极性翻过来。 -/
def negLit {n : ℕ} (l : Lit n) : Lit n := (l.1, !l.2)

/-- 把 DNF 逐项取反：项内文字全翻，外层结构不变（类型上就是 CNF）。 -/
def negDNF {n : ℕ} (D : DNF n) : CNF n := D.map (List.map negLit)

/-- 单文字：取反后求值 = 求值取反。 -/
lemma litEval_negLit {n : ℕ} (x : Fin n → Bool) (l : Lit n) :
    litEval x (negLit l) = !(litEval x l) := by
  obtain ⟨i, b⟩ := l
  cases b <;> cases h : x i <;> simp [negLit, litEval]

/-- 取反把「项的全真」变成「子句的任一真」：`any(litEval ∘ neg) = !(all litEval)`。 -/
lemma clauseEval_negLit_map {n : ℕ} (x : Fin n → Bool) (T : Term n) :
    clauseEval x (T.map negLit) = !(termEval x T) := by
  induction T with
  | nil => rfl
  | cons l ls ih =>
      have h1 : clauseEval x ((l :: ls).map negLit)
          = (litEval x (negLit l) || clauseEval x (ls.map negLit)) := by
        simp [clauseEval, List.map_cons, List.any_cons]
      have h2 : termEval x (l :: ls) = (litEval x l && termEval x ls) := by
        simp [termEval, List.all_cons]
      rw [h1, h2, litEval_negLit, ih]
      cases litEval x l <;> cases termEval x ls <;> rfl

/-- 反向：取反把「子句的任一真」变成「项的全真之否定」。 -/
lemma termEval_negLit_map {n : ℕ} (x : Fin n → Bool) (cl : Clause n) :
    termEval x (cl.map negLit) = !(clauseEval x cl) := by
  induction cl with
  | nil => rfl
  | cons l ls ih =>
      have h1 : termEval x ((l :: ls).map negLit)
          = (litEval x (negLit l) && termEval x (ls.map negLit)) := by
        simp [termEval, List.map_cons, List.all_cons]
      have h2 : clauseEval x (l :: ls) = (litEval x l || clauseEval x ls) := by
        simp [clauseEval, List.any_cons]
      rw [h1, h2, litEval_negLit, ih]
      cases litEval x l <;> cases clauseEval x ls <;> rfl

/-- **任务 2（De Morgan）**：取反后的 CNF 求值 = 原 DNF 求值之否定。 -/
theorem demorgan_eval {n : ℕ} (D : DNF n) (x : Fin n → Bool) :
    cnfEval x (negDNF D) = !(dnfEval x D) := by
  induction D with
  | nil => rfl
  | cons T Ds ih =>
      have h1 : cnfEval x (negDNF (T :: Ds))
          = (clauseEval x (T.map negLit) && cnfEval x (negDNF Ds)) := by
        simp [cnfEval, negDNF, List.map_cons, List.all_cons]
      have h2 : dnfEval x (T :: Ds) = (termEval x T || dnfEval x Ds) := by
        simp [dnfEval, List.any_cons]
      rw [h1, h2, clauseEval_negLit_map, ih]
      cases termEval x T <;> cases dnfEval x Ds <;> rfl

/-- **对偶第二向（归约的关键）**：同一个变换作用在 CNF 上，把它当成 DNF 求值，
    等于原 CNF 求值之否定。 -/
theorem dnf_negDNF_eval {n : ℕ} (C : CNF n) (x : Fin n → Bool) :
    dnfEval x (negDNF C) = !(cnfEval x C) := by
  induction C with
  | nil => rfl
  | cons cl Cs ih =>
      have h1 : dnfEval x (negDNF (cl :: Cs))
          = (termEval x (cl.map negLit) || dnfEval x (negDNF Cs)) := by
        simp [dnfEval, negDNF, List.map_cons, List.any_cons]
      have h2 : cnfEval x (cl :: Cs) = (clauseEval x cl && cnfEval x Cs) := by
        simp [cnfEval, List.all_cons]
      rw [h1, h2, termEval_negLit_map, ih]
      cases clauseEval x cl <;> cases cnfEval x Cs <;> rfl

/-! ## 2. 规模保持（任务 3） -/

/-- **任务 3**：取反不变字面量总数。（`cnfSize`/`size` 是同一个定义，见注。） -/
theorem size_negDNF {n : ℕ} (D : DNF n) : size (negDNF D) = size D := by
  induction D with
  | nil => rfl
  | cons T Ds ih =>
      have h1 : size (negDNF (T :: Ds))
          = ((T.map negLit).length + size (negDNF Ds)) := by
        simp [negDNF, size, List.map_cons, List.sum_cons]
      have h2 : size (T :: Ds) = (T.length + size Ds) := by
        simp [size, List.sum_cons]
      rw [h1, h2, List.length_map, ih]

/-- 同一结论的 `cnfSize` 形式（两个函数定义逐字相同，类型也 defeq）。 -/
theorem cnfSize_negDNF {n : ℕ} (D : DNF n) : cnfSize (negDNF D) = cnfSize D :=
  size_negDNF D

/-! ## 3. 翻转一个坐标：偶 / 奇校验的对偶（任务 5） -/

/-- 若文字涉及变量 `i`，翻转其极性；否则原样。 -/
def flipLitAt {n : ℕ} (i : Fin n) (l : Lit n) : Lit n :=
  if l.1 = i then negLit l else l

/-- 把 DNF 中变量 `i` 的所有文字极性翻转（= 代入 xᵢ ↦ ¬xᵢ）。 -/
def flipVar {n : ℕ} (i : Fin n) (D : DNF n) : DNF n :=
  D.map (List.map (flipLitAt i))

/-- 求值层面：`flipVar` 等价于先把输入的第 i 位翻转。 -/
lemma litEval_flipLitAt {n : ℕ} (x : Fin n → Bool) (i : Fin n) (l : Lit n) :
    litEval x (flipLitAt i l) = litEval (PvsNP.ParityDnf.flip i x) l := by
  obtain ⟨j, b⟩ := l
  by_cases h : j = i
  · rw [h]
    cases hx : x i <;> cases b <;>
      simp [flipLitAt, negLit, litEval, PvsNP.ParityDnf.flip, Function.update, hx]
  · simp [flipLitAt, litEval, PvsNP.ParityDnf.flip, Function.update, h]

lemma termEval_flipLitAt_map {n : ℕ} (x : Fin n → Bool) (i : Fin n) (T : Term n) :
    termEval x (T.map (flipLitAt i)) = termEval (flip i x) T := by
  induction T with
  | nil => rfl
  | cons l ls ih =>
      have h1 : termEval x ((l :: ls).map (flipLitAt i))
          = (litEval x (flipLitAt i l) && termEval x (ls.map (flipLitAt i))) := by
        simp [termEval, List.map_cons, List.all_cons]
      have h2 : termEval (flip i x) (l :: ls)
          = (litEval (flip i x) l && termEval (flip i x) ls) := by
        simp [termEval, List.all_cons]
      rw [h1, h2, litEval_flipLitAt, ih]

/-- `flipVar` 的求值恒等式：`dnfEval x (flipVar i D) = dnfEval (flip i x) D`。 -/
lemma dnfEval_flipVar {n : ℕ} (x : Fin n → Bool) (i : Fin n) (D : DNF n) :
    dnfEval x (flipVar i D) = dnfEval (flip i x) D := by
  induction D with
  | nil => rfl
  | cons T Ds ih =>
      have h1 : dnfEval x (flipVar i (T :: Ds))
          = (termEval x (T.map (flipLitAt i)) || dnfEval x (flipVar i Ds)) := by
        simp [dnfEval, flipVar, List.map_cons, List.any_cons]
      have h2 : dnfEval (flip i x) (T :: Ds)
          = (termEval (flip i x) T || dnfEval (flip i x) Ds) := by
        simp [dnfEval, List.any_cons]
      rw [h1, h2, termEval_flipLitAt_map, ih]

lemma size_flipVar {n : ℕ} (i : Fin n) (D : DNF n) : size (flipVar i D) = size D := by
  induction D with
  | nil => rfl
  | cons T Ds ih =>
      have h1 : size (flipVar i (T :: Ds))
          = ((T.map (flipLitAt i)).length + size (flipVar i Ds)) := by
        simp [flipVar, size, List.map_cons, List.sum_cons]
      have h2 : size (T :: Ds) = (T.length + size Ds) := by
        simp [size, List.sum_cons]
      rw [h1, h2, List.length_map, ih]

/-- 翻转两次回到原输入。 -/
lemma flip_flip {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    PvsNP.ParityDnf.flip i (PvsNP.ParityDnf.flip i x) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [PvsNP.ParityDnf.flip, Function.update]
  · simp [PvsNP.ParityDnf.flip, Function.update, h]

/-- PARITY 在翻转一位后取反：`parity (flip i x) = !(parity x)`。 -/
lemma parity_flip {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    parity (flip i x) = !(parity x) := by
  unfold parity
  rw [psum_flip]
  rcases zmod_two_eq (psum x) with h | h
  · rw [h]; simp
  · rw [h, CharTwo.add_self_eq_zero]; simp

/-- **任务 5（偶 / 奇对称）**：翻转坐标 i 给出「算偶校验」与「算奇校验」的
    规模保持双射——`flipVar i D` 算奇校验 ⟺ `D` 算偶校验。 -/
theorem even_odd_symmetric {n : ℕ} (i : Fin n) (D : DNF n) :
    (∀ x : Fin n → Bool, dnfEval x (flipVar i D) = parity x) ↔
      (∀ x : Fin n → Bool, dnfEval x D = !(parity x)) := by
  constructor
  · intro h x
    have hx := h (flip i x)
    rw [dnfEval_flipVar, flip_flip, parity_flip] at hx
    exact hx
  · intro h x
    rw [dnfEval_flipVar, h (flip i x), parity_flip]
    simp

/-! ## 4. 偶校验的 DNF 下界（由奇情形 + 翻转坐标得到） -/

/-- DNF 若算出的是「偶校验」（= ¬parity），则字面量总数也 ≥ 2^(n-1)。 -/
theorem dnf_even_bound {n : ℕ} (hn : 0 < n) (D : DNF n)
    (h : ∀ x : Fin n → Bool, dnfEval x D = !(parity x)) :
    2 ^ (n - 1) ≤ size D := by
  let i : Fin n := ⟨0, hn⟩
  have h' : ∀ x : Fin n → Bool, dnfEval x (flipVar i D) = parity x := by
    intro x
    rw [dnfEval_flipVar, h (flip i x), parity_flip]
    simp
  have hb := parity_dnf_lower_bound_bool hn (flipVar i D) h'
  rwa [size_flipVar] at hb

/-! ## 5. 主定理（任务 4）：CNF 下界由 DNF 下界经对偶推出 -/

/-- **主定理**：若纯 CNF `C` 逐点等于 PARITY，则 `cnfSize C ≥ 2^(n-1)`。

    证明不重做计数：取对偶 `D := negDNF C`（同一字面量表，按 DNF 读），
    De Morgan 给出 `dnfEval x D = !(cnfEval x C) = !(parity x)`，
    再交给偶校验的 DNF 下界 `dnf_even_bound`，规模由 `size_negDNF` 保持。 -/
theorem cnf_lower_from_dnf {n : ℕ} (hn : 0 < n) (C : CNF n)
    (h : ∀ x : Fin n → Bool, cnfEval x C = parity x) :
    2 ^ (n - 1) ≤ cnfSize C := by
  have hD : ∀ x : Fin n → Bool, dnfEval x (negDNF C) = !(parity x) := by
    intro x
    rw [dnf_negDNF_eval, h]
  have hb := dnf_even_bound hn (negDNF C) hD
  rwa [size_negDNF] at hb

/-! ## 6. 机检证据 -/

#print axioms demorgan_eval
#print axioms dnf_negDNF_eval
#print axioms size_negDNF
#print axioms even_odd_symmetric
#print axioms dnf_even_bound
#print axioms cnf_lower_from_dnf

end PvsNP.Duality

/-! ## 7. `#eval`：n = 3 的真实数字（任务 6） -/

open PvsNP.CnfParity in
#eval minDnfSize3          -- 穷举 256 个 minterm 子集，最小 DNF 规模
open PvsNP.CnfParity in
#eval minCnfSize3          -- 穷举 256 个 maxterm 子集，最小 CNF 规模
open PvsNP.CnfParity in
#eval minDnfSize3 == minCnfSize3
open PvsNP.CnfParity PvsNP.Duality in
#eval cnfSize (negDNF PvsNP.ParityDnf.parityDNF3)   -- 对偶后的 CNF 规模（应与 DNF 相同）
open PvsNP.CnfParity PvsNP.Duality in
-- 对偶正确性烟雾测试：negDNF parityDNF3 在 8 个输入上算「偶校验」
#eval (List.range 8).all
  (fun k => cnfEval (PvsNP.ParityDnf.bits3 k) (negDNF PvsNP.ParityDnf.parityDNF3)
    == !(PvsNP.ParityDnf.psum (PvsNP.ParityDnf.bits3 k) == 1))
