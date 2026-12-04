/-
  PvsNP/CnfParity.lean — §R13：深度 2 的另一半（CNF 形）+ 完整 depth-2 收口。
  主定理 `parity_cnf_lower_bound`：CNF 逐点等于 PARITY ⇒ 字面量总数 ≥ 2^(n-1)。
  对偶（不照抄 DNF）：偶输入 2^(n-1) 个；每个偶输入被某子句 falsify；该子句必提全部 n 变量
  （否则翻转漏掉的变量：子句恒 false 但奇偶性翻转，矛盾）⇒ 该子句只 falsify 唯一赋值
  ⇒ 偶输入 ↪ 子句（单射）⇒ 子句数 ≥ 2^(n-1) ⇒ size ≥ 子句数（子句非空）。
  再把 depth ≤ 1 子电路 `cnfFlat` 成 CNF，与 Target 的 DNF 半边合并 ⇒ 完整 depth-2 下界
  （根为 ∧ / ∨ / 文字 全覆盖）= `PvsNP.Target.NoSmallDepth2`（不再是未证 def）。
-/
import PvsNP.Target
import Mathlib.Tactic
namespace PvsNP.CnfParity
open PvsNP.ParityDnf PvsNP.Target
abbrev Clause (n : ℕ) := List (Lit n)
abbrev CNF (n : ℕ) := List (Clause n)
def clauseEval {n : ℕ} (x : Fin n → Bool) (cl : Clause n) : Bool :=
  cl.any (fun l => litEval x l)
def cnfEval {n : ℕ} (x : Fin n → Bool) (C : CNF n) : Bool :=
  C.all (fun cl => clauseEval x cl)
def cnfSize {n : ℕ} (C : CNF n) : ℕ := (C.map List.length).sum
abbrev cnf_eval (n : ℕ) := @cnfEval n
abbrev cnf_size (n : ℕ) := @cnfSize n
lemma any_eq_false_imp {α : Type*} {p : α → Bool} {l : List α}
    (h : l.any p = false) {a : α} (ha : a ∈ l) : p a = false := by
  by_contra hh
  have hp : p a = true := by cases hpa : p a <;> simp_all
  have h' : ¬ (l.any p = true) := by rw [h]; simp
  rw [List.any_eq_true] at h'
  exact h' ⟨a, ha, hp⟩
lemma all_eq_false_imp {α : Type*} {p : α → Bool} {l : List α}
    (h : l.all p = false) : ∃ a ∈ l, p a = false := by
  by_contra hc
  have hp : ∀ a ∈ l, p a = true := by
    intro a ha
    by_contra hh
    exact hc ⟨a, ha, by cases hpa : p a <;> simp_all⟩
  rw [List.all_eq_true.mpr hp] at h
  exact Bool.false_ne_true h.symm
lemma clauseEval_flip {n : ℕ} (cl : Clause n) (x : Fin n → Bool) (i : Fin n)
    (h : ∀ l ∈ cl, l.1 ≠ i) : clauseEval (flip i x) cl = clauseEval x cl := by
  induction cl with
  | nil => rfl
  | cons l t ih =>
      have hl : l.1 ≠ i := h l (by simp)
      have ih' : clauseEval (flip i x) t = clauseEval x t := ih (fun l' hl' => h l' (by simp [hl']))
      have hlE : litEval (ParityDnf.flip i x) l = litEval x l := by
        simp [litEval, ParityDnf.flip, Function.update, hl]
      show (litEval (ParityDnf.flip i x) l || clauseEval (ParityDnf.flip i x) t)
          = (litEval x l || clauseEval x t)
      rw [hlE, ih']
lemma clause_false_unique {n : ℕ} {cl : Clause n} {x y : Fin n → Bool}
    (hm : ∀ i : Fin n, ∃ b : Bool, (i, b) ∈ cl)
    (hx : clauseEval x cl = false) (hy : clauseEval y cl = false) : x = y := by
  funext i
  obtain ⟨b, hb⟩ := hm i
  have hfx : litEval x (i, b) = false := any_eq_false_imp hx hb
  have hfy : litEval y (i, b) = false := any_eq_false_imp hy hb
  have hx' : x i = !b := by cases h1 : x i <;> cases h2 : b <;> simp_all [litEval]
  have hy' : y i = !b := by cases h1 : y i <;> cases h2 : b <;> simp_all [litEval]
  rw [hx', hy']
noncomputable def clauseWitness {n : ℕ} (cl : Clause n) : Option (Fin n → Bool) :=
  if h : ∃ x : Fin n → Bool, clauseEval x cl = false then some (Classical.choose h) else none
lemma clauseWitness_eq_some {n : ℕ} {cl : Clause n}
    (hm : ∀ i : Fin n, ∃ b : Bool, (i, b) ∈ cl) {x : Fin n → Bool}
    (hx : clauseEval x cl = false) : clauseWitness cl = some x := by
  classical
  unfold clauseWitness
  split_ifs with h
  · exact congrArg some (clause_false_unique hm (Classical.choose_spec h) hx)
  · exact absurd ⟨x, hx⟩ h
lemma cnfEval_false_of_mem {n : ℕ} {C : CNF n} {cl : Clause n} (hcl : cl ∈ C)
    {x : Fin n → Bool} (h : clauseEval x cl = false) : cnfEval x C = false := by
  have h1 : ¬ (cnfEval x C = true) := by
    intro ht
    have := List.all_eq_true.mp ht cl hcl
    rw [h] at this
    exact Bool.false_ne_true this
  cases hv : cnfEval x C
  · rfl
  · exact absurd hv h1
lemma clause_mentions_all {n : ℕ} {C : CNF n}
    (hd : ∀ x : Fin n → Bool, cnfEval x C = true ↔ psum x = 1)
    {cl : Clause n} (hcl : cl ∈ C) {x : Fin n → Bool} (hx : clauseEval x cl = false) :
    ∀ i : Fin n, ∃ b : Bool, (i, b) ∈ cl := by
  classical
  by_contra hcon
  have hex : ∃ i : Fin n, ∀ b : Bool, (i, b) ∉ cl := by
    by_contra h
    apply hcon
    intro i
    by_contra hb
    exact h ⟨i, fun b hb' => hb ⟨b, hb'⟩⟩
  obtain ⟨i, hi⟩ := hex
  have hoff : ∀ l ∈ cl, l.1 ≠ i := by
    intro l hl; rintro rfl; exact hi l.2 hl
  have hxc : clauseEval (flip i x) cl = false := by
    rw [clauseEval_flip cl x i hoff]; exact hx
  have e1 : ¬ (cnfEval x C = true) := by rw [cnfEval_false_of_mem hcl hx]; simp
  have e2 : ¬ (cnfEval (flip i x) C = true) := by rw [cnfEval_false_of_mem hcl hxc]; simp
  have h0 : psum x = 0 := by
    rcases zmod_two_eq (psum x) with h | h
    · exact h
    · exact absurd ((hd x).mpr h) e1
  have h1 : psum (flip i x) = 0 := by
    rcases zmod_two_eq (psum (flip i x)) with h | h
    · exact h
    · exact absurd ((hd (flip i x)).mpr h) e2
  rw [psum_flip, h0] at h1
  simp at h1
def evenSet (n : ℕ) : Finset (Fin n → Bool) := Finset.univ.filter (fun x => psum x = 0)
/-- 补齐头位让总和为偶：与 `psum_cons_special` 对偶。 -/
lemma psum_cons_even {n : ℕ} (y : Fin n → Bool) : psum (Fin.cons (psum y == 1) y) = 0 := by
  rw [psum_cons]
  by_cases h : psum y = 0
  · have hb : (psum y == 1) = false := by rw [h]; decide
    rw [hb]; simp [h]
  · have hs : psum y = 1 := by
      rcases zmod_two_eq (psum y) with h0 | h1
      · exact absurd h0 h
      · exact h1
    have hb : (psum y == 1) = true := by rw [hs]; decide
    rw [hb]
    simp only [ite_true]
    rw [hs]
    decide
lemma even_card_ge {n : ℕ} (hn : 0 < n) : 2 ^ (n - 1) ≤ (evenSet n).card := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  have hinj : Function.Injective
      (fun y : Fin m → Bool =>
        (⟨Fin.cons (psum y == 1) y, psum_cons_even y⟩ :
          {x : Fin (m + 1) → Bool // psum x = 0})) := by
    intro y y' h
    have hv : (Fin.cons (psum y == 1) y : Fin (m + 1) → Bool)
        = Fin.cons (psum y' == 1) y' := congrArg Subtype.val h
    funext i
    have := congrFun hv i.succ
    simpa [Fin.cons_succ] using this
  have hle : Fintype.card (Fin m → Bool)
      ≤ Fintype.card {x : Fin (m + 1) → Bool // psum x = 0} :=
    Fintype.card_le_of_injective _ hinj
  have heq : Fintype.card {x : Fin (m + 1) → Bool // psum x = 0}
      = (evenSet (m + 1)).card := by rw [Fintype.card_subtype]; rfl
  have h2m : Fintype.card (Fin m → Bool) = 2 ^ m := by rw [Fintype.card_fun]; simp
  calc 2 ^ ((m + 1) - 1) = 2 ^ m := by simp
    _ = Fintype.card (Fin m → Bool) := h2m.symm
    _ ≤ Fintype.card {x : Fin (m + 1) → Bool // psum x = 0} := hle
    _ = (evenSet (m + 1)).card := heq
theorem parity_cnf_lower_bound {n : ℕ} (hn : 0 < n) (C : CNF n)
    (hd : ∀ x : Fin n → Bool, cnfEval x C = true ↔ psum x = 1) :
    2 ^ (n - 1) ≤ cnfSize C := by
  classical
  -- (1) 所有子句非空（空子句恒 false ⇒ CNF 恒 false ≠ PARITY）
  have hne : ∀ cl ∈ C, cl ≠ [] := by
    intro cl hcl hnil
    subst hnil
    have hx : clauseEval (fun _ : Fin n => false) ([] : Clause n) = false := rfl
    obtain ⟨b, hb⟩ := clause_mentions_all hd hcl hx ⟨0, hn⟩
    simp at hb
  -- (2) 字面量总数 ≥ 子句数
  have hlen : C.length ≤ cnfSize C := by
    have h1 : C.length = (C.map List.length).length := by simp
    have h2 : (C.map List.length).length ≤ (C.map List.length).sum := by
      apply List.length_le_sum_of_one_le
      intro i hi
      obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hi
      exact List.length_pos_of_ne_nil (hne cl hcl)
    rw [cnfSize, h1]; exact h2
  -- (3) 偶输入 ↪ 子句（每个偶输入的唯一 falsifying 子句）
  let S : Finset (Clause n) := C.toFinset
  have hsub : (evenSet n).image some ⊆ S.image clauseWitness := by
    intro o ho
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ho
    have hpx : psum x = 0 := (Finset.mem_filter.mp hx).2
    have hcx : cnfEval x C = false := by
      have : ¬ (cnfEval x C = true) := by
        intro h
        have h2 := (hd x).mp h
        rw [hpx] at h2
        exact zero_ne_one h2
      simpa using this
    obtain ⟨cl, hcl, hclx⟩ := all_eq_false_imp (p := fun cl => clauseEval x cl) hcx
    exact Finset.mem_image.mpr ⟨cl, List.mem_toFinset.mpr hcl,
      clauseWitness_eq_some (clause_mentions_all hd hcl hclx) hclx⟩
  -- (4) 合并
  calc 2 ^ (n - 1) ≤ (evenSet n).card := even_card_ge hn
    _ = ((evenSet n).image some).card :=
        (Finset.card_image_of_injective _ (Option.some_injective _)).symm
    _ ≤ (S.image clauseWitness).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ ≤ C.length := List.toFinset_card_le C
    _ ≤ cnfSize C := hlen
theorem parity_cnf_lower_bound_bool {n : ℕ} (hn : 0 < n) (C : CNF n)
    (h : ∀ x : Fin n → Bool, cnfEval x C = parity x) : 2 ^ (n - 1) ≤ cnfSize C := by
  refine parity_cnf_lower_bound hn C ?_
  intro x
  rw [h x]
  exact beq_iff_eq
mutual
def cnfFlat : Circuit n → CNF n
  | .lit i b => [[(i, b)]]
  | .or cs => [cs.filterMap litP]
  | .and cs => cnfFlatL cs
def cnfFlatL : List (Circuit n) → CNF n
  | [] => []
  | c :: cs => cnfFlat c ++ cnfFlatL cs
end
lemma cnfEval_append {n : ℕ} (x : Fin n → Bool) (a b : CNF n) :
    cnfEval x (a ++ b) = (cnfEval x a && cnfEval x b) := by
  simp [cnfEval, List.all_append]
lemma cnfSize_append {n : ℕ} (a b : CNF n) :
    cnfSize (a ++ b) = cnfSize a + cnfSize b := by
  simp [cnfSize, List.map_append, List.sum_append]
lemma evalAny_filterMap {n : ℕ} (x : Fin n → Bool) : ∀ (cs : List (Circuit n)),
    allLit cs = true → evalAny cs x = clauseEval x (cs.filterMap litP)
  | [], _ => rfl
  | c :: cs, h => by
      obtain ⟨hc, hcs⟩ := allLit_cons h
      obtain ⟨i, b, rfl⟩ := isLitC_spec hc
      show ((x i == b) || evalAny cs x) = ((i, b) :: cs.filterMap litP).any (fun l => litEval x l)
      rw [evalAny_filterMap x cs hcs]
      rfl
mutual
theorem evalC_cnfFlat {n : ℕ} (x : Fin n → Bool) : ∀ c : Circuit n,
    depthC c ≤ 1 → evalC c x = cnfEval x (cnfFlat c)
  | .lit i b, _ => by simp [evalC, cnfFlat, cnfEval, clauseEval, litEval]
  | .and cs, h => by
      show evalAll cs x = cnfEval x (cnfFlatL cs)
      have h2 : 1 + depthL cs ≤ 1 := h
      have h1 : ∀ c ∈ cs, depthC c ≤ 1 := fun c hc =>
        le_trans (depthC_le_depthL cs c hc) (by omega)
      exact evalAll_cnfFlatL x cs h1
  | .or cs, h => by
      have h2 : 1 + depthL cs ≤ 1 := h
      have hall : allLit cs = true := allLit_of_depthL_zero cs (by omega)
      have h1 : evalAny cs x = clauseEval x (cs.filterMap litP) := evalAny_filterMap x cs hall
      show evalAny cs x = cnfEval x [cs.filterMap litP]
      rw [show cnfEval x [cs.filterMap litP] = clauseEval x (cs.filterMap litP) from by
        simp [cnfEval]]
      exact h1
theorem evalAll_cnfFlatL {n : ℕ} (x : Fin n → Bool) : ∀ (cs : List (Circuit n)),
    (∀ c ∈ cs, depthC c ≤ 1) → evalAll cs x = cnfEval x (cnfFlatL cs)
  | [], _ => by simp [evalAll, cnfFlatL, cnfEval]
  | c :: cs, h => by
      show (evalC c x && evalAll cs x) = cnfEval x (cnfFlat c ++ cnfFlatL cs)
      rw [cnfEval_append, evalC_cnfFlat x c (h c (by simp)),
        evalAll_cnfFlatL x cs (fun d hd => h d (by simp [hd]))]
end
mutual
theorem sizeC_cnfFlat {n : ℕ} : ∀ c : Circuit n,
    depthC c ≤ 1 → sizeC c = cnfSize (cnfFlat c)
  | .lit i b, _ => by simp [sizeC, cnfFlat, cnfSize]
  | .and cs, h => by
      show sizeL cs = cnfSize (cnfFlatL cs)
      have h2 : 1 + depthL cs ≤ 1 := h
      exact sizeL_cnfFlatL cs (fun c hc => le_trans (depthC_le_depthL cs c hc) (by omega))
  | .or cs, h => by
      have h2 : 1 + depthL cs ≤ 1 := h
      have hall : allLit cs = true := allLit_of_depthL_zero cs (by omega)
      show sizeL cs = cnfSize [cs.filterMap litP]
      rw [show cnfSize [cs.filterMap litP] = (cs.filterMap litP).length from by simp [cnfSize]]
      exact sizeL_filterMap cs hall
theorem sizeL_cnfFlatL {n : ℕ} : ∀ (cs : List (Circuit n)),
    (∀ c ∈ cs, depthC c ≤ 1) → sizeL cs = cnfSize (cnfFlatL cs)
  | [], _ => by simp [sizeL, cnfFlatL, cnfSize]
  | c :: cs, h => by
      show (sizeC c + sizeL cs) = cnfSize (cnfFlat c ++ cnfFlatL cs)
      rw [cnfSize_append, sizeC_cnfFlat c (h c (by simp)),
        sizeL_cnfFlatL cs (fun d hd => h d (by simp [hd]))]
end
theorem cnf_lower_of_depth_le_one {n : ℕ} (hn : 0 < n) (c : Circuit n)
    (h1 : depthC c ≤ 1) (hev : evalC c = parityFn n) : 2 ^ (n - 1) ≤ sizeC c := by
  have hd : ∀ x : Fin n → Bool, cnfEval x (cnfFlat c) = parityFn n x := by
    intro x
    rw [← evalC_cnfFlat x c h1]
    exact congrFun hev x
  have := parity_cnf_lower_bound_bool hn (cnfFlat c) hd
  rwa [← sizeC_cnfFlat c h1] at this
theorem parity_depth2_and_lower {n : ℕ} (hn : 0 < n) (cs : List (Circuit n))
    (hd : depthC (.and cs) ≤ 2) (hev : evalC (.and cs) = parityFn n) :
    2 ^ (n - 1) ≤ sizeC (.and cs) := by
  have h2 : 1 + depthL cs ≤ 2 := hd
  have h1 : ∀ c ∈ cs, depthC c ≤ 1 := fun c hc =>
    le_trans (depthC_le_depthL cs c hc) (by omega)
  have hd' : ∀ x : Fin n → Bool, cnfEval x (cnfFlatL cs) = parityFn n x := by
    intro x
    rw [← evalAll_cnfFlatL x cs h1]
    exact congrFun hev x
  have hb := parity_cnf_lower_bound_bool hn (cnfFlatL cs) hd'
  rwa [← sizeL_cnfFlatL cs h1] at hb
/-- **完整 depth-2 下界**：任何深度 ≤ 2、算 PARITY 的电路，字面量数 ≥ 2^(n-1)。
    三种根情形：文字 / ∧（走 CNF 半边）/ ∨（走 Target 的 DNF 半边）。 -/
theorem no_small_depth2_full {n : ℕ} (hn : 0 < n) (C : Circuit n)
    (hd : depthC C ≤ 2) (hev : evalC C = parityFn n) : 2 ^ (n - 1) ≤ sizeC C := by
  cases C with
  | lit i b => exact cnf_lower_of_depth_le_one hn _ (by simp [depthC]) hev
  | and cs => exact parity_depth2_and_lower hn cs hd hev
  | or cs => exact parity_depth2_or_lower hn cs hd hev
theorem NoSmallDepth2_holds : PvsNP.Target.NoSmallDepth2 :=
  fun _ hn C hd hev => no_small_depth2_full hn C hd hev
theorem NoSmallDepth2CNF_holds : PvsNP.Target.NoSmallDepth2CNF :=
  fun n hn cs hd hev => parity_depth2_and_lower hn cs hd hev
abbrev bits3 := ParityDnf.bits3
def maxterm3 (k : ℕ) : Clause 3 := (List.finRange 3).map (fun i => (i, !(bits3 k i)))
def allMaxterms3 : List (Clause 3) := (List.range 8).map maxterm3
def parityCNF3 : CNF 3 := ((List.range 8).filter (fun k => psum (bits3 k) == 0)).map maxterm3
def computesParity3CNF (c : CNF 3) : Bool :=
  (List.range 8).all (fun k => cnfEval (bits3 k) c == (psum (bits3 k) == 1))
def minCnfSize3 : ℕ := ((allMaxterms3.sublists.filter computesParity3CNF).map cnfSize).foldr min 1000
/-- 对偶的 DNF 最小规模（同一族：minterm 子集）。 -/
def minDnfSize3 : ℕ :=
  ((ParityDnf.allMinterms3.sublists.filter ParityDnf.computesParity3).map ParityDnf.size).foldr min 1000
theorem cnf_bound_sharp_n3 : minCnfSize3 = 12 := by decide
#eval cnfSize parityCNF3                       -- 12（4 子句 × 3 字面量）
#eval computesParity3CNF parityCNF3            -- true
#eval minCnfSize3                              -- n=3 的 CNF 最小规模
#eval minDnfSize3                              -- n=3 的 DNF 最小规模
#eval minCnfSize3 == minDnfSize3               -- 两半边是否相等
#eval depthC (ofDNF ParityDnf.parityDNF3)      -- DNF 半边深度：2
end PvsNP.CnfParity
