/-
  PvsNP/Target.lean — §R11：把最终目标写成一句话（只定义 / 陈述 / 一致性检验，不证下界）
  1. 通用定义：`Circuit`, `depthC`, `sizeC`, `evalC`（De Morgan 基，fan-in 任意）
  2. 目标命题：`NoSmallDepth2` / `NoPolySizeDepth3` / `ParityNotInAC0`，全是 `def : Prop`，**未证**
  3. 一致性检验：DNF 形电路 ↔ `ParityDnf.DNF`（求值 + 字面量总数逐项相等），
     并搬进 `ParityDnf.parity_dnf_lower_bound` —— **根为 ∨ 的深度 2 情形已证**
  ⚠️ 核心发现（§14）：`depthC C ≤ 2` **不**等价于 DNF 形；深度 2 = DNF ∪ CNF，
     今天只搬来 DNF 那一半，CNF 那一半缺一条对偶计数（文末如实标「未证」）。
-/
import PvsNP.ParityDnf
import Mathlib.Tactic
namespace PvsNP.Target
open PvsNP.ParityDnf
inductive Circuit (n : ℕ) where
  | lit (i : Fin n) (b : Bool)
  | and (cs : List (Circuit n))
  | or (cs : List (Circuit n))
mutual
def depthC : Circuit n → ℕ
  | .lit _ _ => 0
  | .and cs => 1 + depthL cs
  | .or cs => 1 + depthL cs
def depthL : List (Circuit n) → ℕ
  | [] => 0
  | c :: cs => max (depthC c) (depthL cs)
end
mutual
def sizeC : Circuit n → ℕ
  | .lit _ _ => 1
  | .and cs => sizeL cs
  | .or cs => sizeL cs
def sizeL : List (Circuit n) → ℕ
  | [] => 0
  | c :: cs => sizeC c + sizeL cs
end
mutual
def evalC : Circuit n → (Fin n → Bool) → Bool
  | .lit i b, x => x i == b
  | .and cs, x => evalAll cs x
  | .or cs, x => evalAny cs x
def evalAll : List (Circuit n) → (Fin n → Bool) → Bool
  | [], _ => true
  | c :: cs, x => evalC c x && evalAll cs x
def evalAny : List (Circuit n) → (Fin n → Bool) → Bool
  | [], _ => false
  | c :: cs, x => evalC c x || evalAny cs x
end
def parityFn (n : ℕ) (x : Fin n → Bool) : Bool := ParityDnf.parity x
/-- DNF 形（可算判定）：文字；∧-树 of 文字；∨-树 of DNF 形。 -/
def isLitC : Circuit n → Bool
  | .lit _ _ => true
  | _ => false
mutual
def isDNF : Circuit n → Bool
  | .lit _ _ => true
  | .and cs => allLit cs
  | .or cs => allDNF cs
def allLit : List (Circuit n) → Bool
  | [] => true
  | c :: cs => isLitC c && allLit cs
def allDNF : List (Circuit n) → Bool
  | [] => true
  | c :: cs => isDNF c && allDNF cs
end
def mkLit {n : ℕ} (l : Lit n) : Circuit n := .lit l.1 l.2
def litP : Circuit n → Option (Lit n)
  | .lit i b => some (i, b)
  | _ => none
mutual
def dnfOf : Circuit n → DNF n
  | .lit i b => [[(i, b)]]
  | .and cs => [cs.filterMap litP]
  | .or cs => dnfOfL cs
def dnfOfL : List (Circuit n) → DNF n
  | [] => []
  | c :: cs => dnfOf c ++ dnfOfL cs
end
lemma termEval_append {n : ℕ} (x : Fin n → Bool) (a b : Term n) : termEval x (a ++ b) = (termEval x a && termEval x b) := by
  simp [termEval, List.all_append]
lemma dnfEval_append {n : ℕ} (x : Fin n → Bool) (a b : DNF n) : dnfEval x (a ++ b) = (dnfEval x a || dnfEval x b) := by
  simp [dnfEval, List.any_append]
lemma size_append {n : ℕ} (a b : DNF n) : ParityDnf.size (a ++ b) = ParityDnf.size a + ParityDnf.size b := by
  simp [ParityDnf.size, List.map_append, List.sum_append]
lemma isLitC_spec {n : ℕ} {c : Circuit n} (h : isLitC c = true) : ∃ i b, c = .lit i b := by
  cases c with
  | lit i b => exact ⟨i, b, rfl⟩
  | and _ => exact absurd h (by simp [isLitC])
  | or _ => exact absurd h (by simp [isLitC])
lemma allLit_cons {n : ℕ} {c : Circuit n} {cs : List (Circuit n)}
    (h : allLit (c :: cs) = true) : isLitC c = true ∧ allLit cs = true := by
  simpa [allLit] using h
lemma allDNF_cons {n : ℕ} {c : Circuit n} {cs : List (Circuit n)}
    (h : allDNF (c :: cs) = true) : isDNF c = true ∧ allDNF cs = true := by
  simpa [allDNF] using h
lemma depthC_eq_zero {n : ℕ} (c : Circuit n) : depthC c = 0 ↔ ∃ i b, c = .lit i b := by
  cases c with
  | lit i b => exact ⟨fun _ => ⟨i, b, rfl⟩, fun _ => rfl⟩
  | and cs =>
      refine ⟨fun h => by simp [depthC] at h, ?_⟩
      rintro ⟨i, b, h⟩; exact absurd h (by simp)
  | or cs =>
      refine ⟨fun h => by simp [depthC] at h, ?_⟩
      rintro ⟨i, b, h⟩; exact absurd h (by simp)
lemma depthC_le_depthL {n : ℕ} : ∀ (cs : List (Circuit n)) (c : Circuit n), c ∈ cs → depthC c ≤ depthL cs
  | [], _, h => by simp at h
  | d :: ds, c, h => by
      rw [show depthL (d :: ds) = max (depthC d) (depthL ds) from rfl]
      rcases List.mem_cons.mp h with rfl | h'
      · exact le_max_left _ _
      · exact le_trans (depthC_le_depthL ds c h') (le_max_right _ _)
lemma depthAll_zero {n : ℕ} : ∀ (cs : List (Circuit n)), depthL cs = 0 → ∀ c ∈ cs, depthC c = 0
  | [], _, c, h => by simp at h
  | d :: ds, h, c, hc => by
      have hm : max (depthC d) (depthL ds) = 0 := by simpa [depthL] using h
      obtain ⟨hd, hds⟩ := Nat.max_eq_zero_iff.mp hm
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hd
      · exact depthAll_zero ds hds c hc'
lemma allLit_of_depthL_zero {n : ℕ} : ∀ (cs : List (Circuit n)), depthL cs = 0 → allLit cs = true
  | [], _ => rfl
  | d :: ds, h => by
      have hd : depthC d = 0 := depthAll_zero (d :: ds) h d (by simp)
      obtain ⟨i, b, rfl⟩ := (depthC_eq_zero d).mp hd
      have hm : max (depthC (.lit i b)) (depthL ds) = 0 := by simpa [depthL] using h
      exact by simp [allLit, isLitC, allLit_of_depthL_zero ds (Nat.max_eq_zero_iff.mp hm).2]
lemma allDNF_of_allLit {n : ℕ} : ∀ (cs : List (Circuit n)), allLit cs = true → allDNF cs = true
  | [], _ => rfl
  | c :: cs, h => by
      obtain ⟨hc, hcs⟩ := allLit_cons h
      obtain ⟨i, b, rfl⟩ := isLitC_spec hc
      exact by simp [allDNF, isDNF, allDNF_of_allLit cs hcs]
lemma isDNF_of_depth_le_one {n : ℕ} : ∀ c : Circuit n, depthC c ≤ 1 → isDNF c = true
  | .lit _ _, _ => rfl
  | .and cs, h => allLit_of_depthL_zero cs (by
      have h1 : 1 + depthL cs ≤ 1 := h; omega)
  | .or cs, h => allDNF_of_allLit cs (allLit_of_depthL_zero cs (by
      have h1 : 1 + depthL cs ≤ 1 := h; omega))
lemma allDNF_of_depthL_le_one {n : ℕ} : ∀ (cs : List (Circuit n)), depthL cs ≤ 1 → allDNF cs = true
  | [], _ => rfl
  | c :: cs, h => by
      have hm : max (depthC c) (depthL cs) ≤ 1 := by simpa [depthL] using h
      obtain ⟨hc, hcs⟩ := max_le_iff.mp hm
      exact by simp [allDNF, isDNF_of_depth_le_one c hc, allDNF_of_depthL_le_one cs hcs]
/-- 结构化归约：根为 ∨、深度 ≤ 2 的电路是 DNF 形。 -/
theorem isDNF_of_depth_or {n : ℕ} (cs : List (Circuit n))
    (h : depthC (.or cs) ≤ 2) : isDNF (.or cs) = true := by
  have h2 : 1 + depthL cs ≤ 2 := h
  exact allDNF_of_depthL_le_one cs (by omega)
lemma evalAll_filterMap {n : ℕ} (x : Fin n → Bool) : ∀ (cs : List (Circuit n)), allLit cs = true → evalAll cs x = termEval x (cs.filterMap litP)
  | [], _ => rfl
  | c :: cs, h => by
      obtain ⟨hc, hcs⟩ := allLit_cons h
      obtain ⟨i, b, rfl⟩ := isLitC_spec hc
      show ((x i == b) && evalAll cs x) = termEval x ((i, b) :: cs.filterMap litP)
      rw [show termEval x ((i, b) :: cs.filterMap litP)
            = ((x i == b) && termEval x (cs.filterMap litP)) from rfl]
      rw [evalAll_filterMap x cs hcs]
mutual
/-- DNF 形电路的求值 = 翻译后 DNF 的求值。 -/
theorem evalC_dnfOf {n : ℕ} (x : Fin n → Bool) : ∀ c : Circuit n, isDNF c = true → evalC c x = dnfEval x (dnfOf c)
  | .lit i b, _ => by simp [evalC, dnfOf, dnfEval, termEval, litEval]
  | .and cs, h => by
      show evalAll cs x = dnfEval x [cs.filterMap litP]
      rw [show dnfEval x [cs.filterMap litP] = termEval x (cs.filterMap litP) from by
        simp [dnfEval, termEval]]
      exact evalAll_filterMap x cs h
  | .or cs, h => by
      show evalAny cs x = dnfEval x (dnfOfL cs)
      exact evalAny_dnfOfL x cs h
theorem evalAny_dnfOfL {n : ℕ} (x : Fin n → Bool) : ∀ (cs : List (Circuit n)), allDNF cs = true → evalAny cs x = dnfEval x (dnfOfL cs)
  | [], _ => by simp [evalAny, dnfOfL, dnfEval]
  | c :: cs, h => by
      obtain ⟨hc, hcs⟩ := allDNF_cons h
      show (evalC c x || evalAny cs x) = dnfEval x (dnfOf c ++ dnfOfL cs)
      rw [dnfEval_append, evalC_dnfOf x c hc, evalAny_dnfOfL x cs hcs]
end
lemma sizeL_filterMap {n : ℕ} : ∀ (cs : List (Circuit n)), allLit cs = true → sizeL cs = (cs.filterMap litP).length
  | [], _ => rfl
  | c :: cs, h => by
      obtain ⟨hc, hcs⟩ := allLit_cons h
      obtain ⟨i, b, rfl⟩ := isLitC_spec hc
      show (1 + sizeL cs) = (cs.filterMap litP).length + 1
      rw [sizeL_filterMap cs hcs]; omega
mutual
/-- DNF 形电路的规模 = 翻译后 DNF 的字面量总数。 -/
theorem sizeC_dnfOf {n : ℕ} : ∀ c : Circuit n, isDNF c = true → sizeC c = ParityDnf.size (dnfOf c)
  | .lit i b, _ => by simp [sizeC, dnfOf, ParityDnf.size]
  | .and cs, h => by
      show sizeL cs = ParityDnf.size [cs.filterMap litP]
      rw [show ParityDnf.size [cs.filterMap litP] = (cs.filterMap litP).length from by
        simp [ParityDnf.size]]
      exact sizeL_filterMap cs h
  | .or cs, h => by
      show sizeL cs = ParityDnf.size (dnfOfL cs)
      exact sizeL_dnfOfL cs h
theorem sizeL_dnfOfL {n : ℕ} : ∀ (cs : List (Circuit n)), allDNF cs = true → sizeL cs = ParityDnf.size (dnfOfL cs)
  | [], _ => by simp [sizeL, dnfOfL, ParityDnf.size]
  | c :: cs, h => by
      obtain ⟨hc, hcs⟩ := allDNF_cons h
      show (sizeC c + sizeL cs) = ParityDnf.size (dnfOf c ++ dnfOfL cs)
      rw [size_append, sizeC_dnfOf c hc, sizeL_dnfOfL cs hcs]
end
/-- **一致性检验主定理**：DNF 形电路 ↔ DNF，求值与字面量总数逐项相等。 -/
theorem dnfOf_spec {n : ℕ} (C : Circuit n) (h : isDNF C = true) : (∀ x, evalC C x = dnfEval x (dnfOf C)) ∧ sizeC C = ParityDnf.size (dnfOf C) :=
  ⟨fun x => evalC_dnfOf x C h, sizeC_dnfOf C h⟩
def ofDNF {n : ℕ} (D : DNF n) : Circuit n := .or (D.map (fun T => .and (T.map mkLit)))
lemma evalAll_map_lit {n : ℕ} (x : Fin n → Bool) : ∀ (T : Term n), evalAll (T.map mkLit) x = termEval x T
  | [] => rfl
  | l :: T => by
      show ((x l.1 == l.2) && evalAll (T.map mkLit) x) = ((x l.1 == l.2) && termEval x T)
      rw [evalAll_map_lit x T]
lemma evalAny_ofDNF {n : ℕ} (x : Fin n → Bool) : ∀ (D : DNF n), evalAny (D.map (fun T => .and (T.map mkLit))) x = dnfEval x D
  | [] => rfl
  | T :: D => by
      show (evalAll (T.map mkLit) x || evalAny (D.map (fun T => .and (T.map mkLit))) x)
          = (termEval x T || dnfEval x D)
      rw [evalAll_map_lit x T, evalAny_ofDNF x D]
lemma sizeC_and_map_lit {n : ℕ} : ∀ (T : Term n), sizeC (.and (T.map mkLit)) = T.length
  | [] => rfl
  | _ :: T => by
      show (1 + sizeC (.and (T.map mkLit))) = (T.length + 1)
      rw [sizeC_and_map_lit T]; omega
lemma sizeL_map_and {n : ℕ} : ∀ (D : DNF n), sizeL (D.map (fun T => .and (T.map mkLit))) = (D.map List.length).sum
  | [] => rfl
  | T :: D => by
      show (sizeC (.and (T.map mkLit)) + sizeL (D.map (fun T => .and (T.map mkLit))))
          = (List.map List.length (T :: D)).sum
      rw [sizeC_and_map_lit T, sizeL_map_and D]; rfl
lemma depthC_and_lit_map {n : ℕ} (T : Term n) : depthC (.and (T.map mkLit)) = 1 := by
  have h0 : depthL (T.map mkLit) = 0 := by
    induction T with
    | nil => rfl
    | cons l T ih => simp [List.map_cons, depthL, depthC, mkLit, ih]
  show 1 + depthL (T.map mkLit) = 1
  rw [h0]
lemma depthL_le_one {n : ℕ} : ∀ (cs : List (Circuit n)), (∀ c ∈ cs, depthC c ≤ 1) → depthL cs ≤ 1
  | [], _ => by simp [depthL]
  | c :: cs, h => by
      have hc : depthC c ≤ 1 := h c (by simp)
      have hs : ∀ d ∈ cs, depthC d ≤ 1 := fun d hd => h d (by simp [hd])
      show max (depthC c) (depthL cs) ≤ 1
      exact max_le hc (depthL_le_one cs hs)
lemma depthC_ofDNF {n : ℕ} (D : DNF n) : depthC (ofDNF D) ≤ 2 := by
  have h1 : ∀ c ∈ D.map (fun T => .and (T.map mkLit)), depthC c ≤ 1 := by
    intro c hc; obtain ⟨T, _, rfl⟩ := List.mem_map.mp hc
    exact le_of_eq (depthC_and_lit_map T)
  have h2 := depthL_le_one _ h1
  show 1 + depthL (D.map (fun T => .and (T.map mkLit))) ≤ 2
  omega
/-- **反方向主定理**：每个 DNF 都有深度 ≤ 2 的电路，规模与求值都不变。 -/
theorem ofDNF_spec {n : ℕ} (D : DNF n) : depthC (ofDNF D) ≤ 2 ∧ (∀ x, evalC (ofDNF D) x = dnfEval x D)
      ∧ sizeC (ofDNF D) = ParityDnf.size D := by
  refine ⟨depthC_ofDNF D, fun x => ?_, ?_⟩
  · show evalAny (D.map (fun T => .and (T.map mkLit))) x = dnfEval x D
    exact evalAny_ofDNF x D
  · show sizeL (D.map (fun T => .and (T.map mkLit))) = ParityDnf.size D
    rw [sizeL_map_and]; rfl
/-- 搬进已知定理：根为 ∨ 的深度 2 情形，PARITY 下界成立（真证明）。 -/
theorem parity_depth2_or_lower {n : ℕ} (hn : 0 < n) (cs : List (Circuit n))
    (hd : depthC (.or cs) ≤ 2) (hev : evalC (.or cs) = parityFn n) : 2 ^ (n - 1) ≤ sizeC (.or cs) := by
  classical
  have hshape : isDNF (.or cs) = true := isDNF_of_depth_or cs hd
  have hd' : ∀ x, dnfEval x (dnfOf (.or cs)) = ParityDnf.parity x := by
    intro x
    rw [← evalC_dnfOf x (.or cs) hshape]
    exact congrFun hev x
  have hb := parity_dnf_lower_bound_bool hn (dnfOf (.or cs)) hd'
  have hsz := sizeC_dnfOf (.or cs) hshape
  omega
/-- 完整深度 2 目标：任何深度 ≤ 2 的电路算 PARITY，字面量数 ≥ 2^(n-1)。**未证**。 -/
def NoSmallDepth2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ C : Circuit n, depthC C ≤ 2 → evalC C = parityFn n → 2 ^ (n - 1) ≤ sizeC C
/-- 我们实际证到的（DNF 形这一整类，比「根为 ∨」更宽）。 -/
theorem NoSmallDepth2_dnfShape : ∀ (n : ℕ), 0 < n → ∀ C : Circuit n, isDNF C = true → evalC C = parityFn n → 2 ^ (n - 1) ≤ sizeC C := by
  intro n hn C hC hev
  classical
  have hd' : ∀ x, dnfEval x (dnfOf C) = ParityDnf.parity x := by
    intro x; rw [← evalC_dnfOf x C hC]; exact congrFun hev x
  have hb := parity_dnf_lower_bound_bool hn (dnfOf C) hd'
  have hsz := sizeC_dnfOf C hC
  omega
/-- 深度 2 的 CNF 半边（根是 ∧ 的形）。**未证**。 -/
def NoSmallDepth2CNF : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ cs : List (Circuit n), depthC (.and cs) ≤ 2 → evalC (.and cs) = parityFn n → 2 ^ (n - 1) ≤ sizeC (.and cs)
/-- 深度 3 的「多项式规模不可能」目标。**未证**（需 Håstad switching lemma）。 -/
def NoPolySizeDepth3 : Prop :=
  ¬ ∃ (s : ℕ → ℕ) (C : ∀ n, Circuit n), (∃ k, ∀ n, s n ≤ n ^ k + k) ∧ (∀ n, 0 < n → depthC (C n) ≤ 3) ∧ (∀ n, 0 < n → evalC (C n) = parityFn n) ∧ (∀ n, 0 < n → sizeC (C n) ≤ s n)
/-- PARITY ∉ non-uniform AC⁰（多项式规模、常深度）。**未证**（Ajtai–Furst–Saxe–Sipser）。 -/
def ParityNotInAC0 : Prop :=
  ¬ ∃ (s d : ℕ → ℕ) (C : ∀ n, Circuit n), (∃ k, ∀ n, s n ≤ n ^ k + k) ∧ (∃ D, ∀ n, d n ≤ D) ∧ (∀ n, 0 < n → depthC (C n) ≤ d n) ∧ (∀ n, 0 < n → evalC (C n) = parityFn n) ∧ (∀ n, 0 < n → sizeC (C n) ≤ s n)
/-- 诚实条款：深度 2 但不是 DNF 形（单个子句 = CNF 形）。 -/
def cnfWitness : Circuit 2 := .and [.or [.lit 0 true, .lit 1 false]]
example : depthC cnfWitness = 2 := rfl
example : isDNF cnfWitness = false := by decide
theorem depth2_not_iff_dnf : ¬ (∀ (n : ℕ), ∀ C : Circuit n, (depthC C ≤ 2 ↔ isDNF C = true)) := by
  intro hall
  have hbad : isDNF cnfWitness = false := by decide
  have hd : depthC cnfWitness ≤ 2 := by have h0 : depthC cnfWitness = 2 := rfl; omega
  have h := hall 2 cnfWitness
  rw [hbad] at h
  exact Bool.false_ne_true (h.mp hd)
/-- 非空真检验：n = 3 的真实数字（`parityDNF3` 搬成电路：深度 2、规模 12、8 输入全对）。 -/
def parityCircuit3 : Circuit 3 := ofDNF ParityDnf.parityDNF3
def checksParity3 (C : Circuit 3) : Bool := (List.range 8).all
  (fun k => evalC C (ParityDnf.bits3 k) == parityFn 3 (ParityDnf.bits3 k))
#eval depthC parityCircuit3
#eval sizeC parityCircuit3
#eval checksParity3 parityCircuit3
#eval ParityDnf.size ParityDnf.parityDNF3
#eval depthC cnfWitness
#eval sizeC cnfWitness
#eval evalC cnfWitness (fun _ => true)
#eval parityFn 2 (fun _ => true)
end PvsNP.Target
