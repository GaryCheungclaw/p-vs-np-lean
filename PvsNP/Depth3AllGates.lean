/-
  PvsNP/Depth3AllGates.lean — §D1 收口（三）：任意门形状（深度 ≤3、宽 ≤2）的无条件下界。

  `cnfOfC`：CNF 读法下的提取；`cnf_bound_of_ok` 走 `cnf3_lower_uncond`。
  `depth3_all_gates_uncond`：经 `normal_form3` 归一到 (深度≤2 | DNF3 形 | CNF3 形) 三类，
  三类分别落到 DNF/CNF 半边，得 sizeC ≥ `2^(n-1-⌊n/2⌋)`（无条件）。
  诚实：宽度按"归一化后每个全文字 ∧/∨ 门 ≤2 孩子"（`widthOK`）；宽度 >2 未覆盖；
  空门退化（∨[] 恒假 / ∧[] 恒真）已由 `no_nil_term`/`no_nil_clause` 排除。
-/
import PvsNP.Depth3DNFPart
import Mathlib.Tactic

namespace PvsNP.Depth3Capstone
open PvsNP.ShortClause PvsNP.Cnf3Parity PvsNP.Parity3Construct PvsNP.Depth3Normalize
open PvsNP.Target (Circuit evalC evalAll evalAny depthC depthL sizeC sizeL isLitC allLit allLit_of_depthL_zero depthC_le_depthL isLitC_spec)
variable {n : ℕ}

def term2OfC (i0 : Fin n) : Circuit n → Term2 n
  | .lit i b => [(i, b)]
  | .and ds => ds.map (toLit i0)
  | .or _ => []
mutual
def okC : Circuit n → Bool
  | .lit _ _ => true
  | .or cs => cs.all (fun c => isLitC c || isTermLitC c)
  | .and cs => okCL cs
def okCL : List (Circuit n) → Bool
  | [] => true
  | c :: cs => okC c && okCL cs
end
lemma okCL_eq : ∀ (cs : List (Circuit n)), okCL cs = cs.all (fun c => okC c)
  | [] => rfl
  | c :: cs => by simp [okCL, okCL_eq cs]
mutual
def cnfOfC (i0 : Fin n) : Circuit n → CNF3 n
  | .lit i b => [[[(i, b)]]]
  | .or es => [es.map (term2OfC i0)]
  | .and cs => cnfOfL i0 cs
def cnfOfL (i0 : Fin n) : List (Circuit n) → CNF3 n
  | [] => []
  | c :: cs => cnfOfC i0 c ++ cnfOfL i0 cs
end
lemma cnfOfL_cons (i0 : Fin n) (c : Circuit n) (cs : List (Circuit n)) : cnfOfL i0 (c :: cs) = cnfOfC i0 c ++ cnfOfL i0 cs := rfl
lemma term2OfC_eval (i0 : Fin n) {c : Circuit n} (h : isLitC c = true ∨ isTermLitC c = true) (x : Fin n → Bool) :
    term2Eval x (term2OfC i0 c) = evalC c x := by
  rcases h with h | h
  · obtain ⟨i, b, rfl⟩ := PvsNP.Target.isLitC_spec h
    simp [term2OfC, term2Eval, litEval, PvsNP.Target.evalC]
  · cases c with
    | lit i b => simp [isTermLitC] at h
    | or cs => simp [isTermLitC] at h
    | and ds =>
        have hd : ds.all isLitC = true := by simpa [isTermLitC] using h
        show (ds.map (toLit i0)).all (litEval x) = evalAll ds x
        rw [all_map', evalAll_eq]
        exact all_congr_mem _ _ _ (fun d hd' => litEval_toLit i0 (List.all_eq_true.mp hd d hd') x)
lemma term2OfC_len (i0 : Fin n) {c : Circuit n} (h : isLitC c = true ∨ isTermLitC c = true) : (term2OfC i0 c).length = sizeC c := by
  rcases h with h | h
  · obtain ⟨i, b, rfl⟩ := PvsNP.Target.isLitC_spec h; rfl
  · cases c with
    | lit i b => simp [isTermLitC] at h
    | or cs => simp [isTermLitC] at h
    | and ds =>
        have hd : ds.all isLitC = true := by simpa [isTermLitC] using h
        show (ds.map (toLit i0)).length = sizeC (.and ds)
        rw [List.length_map, show sizeC (.and ds) = sizeL ds from rfl, sizeL_eq_length hd]
lemma term2OfC_width (i0 : Fin n) {c : Circuit n} (h : isLitC c = true ∨ isTermLitC c = true) (hw : widthOK c) :
    (term2OfC i0 c).length ≤ 2 := by
  rcases h with h | h
  · obtain ⟨i, b, rfl⟩ := PvsNP.Target.isLitC_spec h; simp [term2OfC]
  · cases c with
    | lit i b => simp [isTermLitC] at h
    | or cs => simp [isTermLitC] at h
    | and ds =>
        have hd : ds.all isLitC = true := by simpa [isTermLitC] using h
        show (ds.map (toLit i0)).length ≤ 2
        rw [List.length_map]
        exact (widthOK_and hw).1 hd
lemma cnf3Eval_append (x : Fin n → Bool) : ∀ (a b : CNF3 n), cnf3Eval x (a ++ b) = (cnf3Eval x a && cnf3Eval x b)
  | [], b => by simp [cnf3Eval]
  | a :: as, b => by simp [cnf3Eval, List.all_append, Bool.and_assoc]
mutual
lemma cnfOfC_eval (i0 : Fin n) : ∀ (c : Circuit n), okC c = true → ∀ x : Fin n → Bool, cnf3Eval x (cnfOfC i0 c) = evalC c x
  | .lit i b, _, x => by
      simp [cnfOfC, cnf3Eval, cl3Eval, term2Eval, litEval, PvsNP.Target.evalC]
  | .or es, h, x => by
      have h' : ∀ c ∈ es, isLitC c = true ∨ isTermLitC c = true := by
        intro c hc; have := (List.all_eq_true.mp h) c hc; simpa using this
      simp only [cnfOfC, cnf3Eval, cl3Eval, List.all_cons, List.all_nil, Bool.and_true]
      rw [show evalC (.or es) x = evalAny es x from rfl, evalAny_eq, any_map']
      exact any_congr_mem _ _ _ (fun c hc => term2OfC_eval i0 (h' c hc) x)
  | .and cs, h, x => cnfOfC_evalL i0 cs (by rw [← okCL_eq]; exact h) x
lemma cnfOfC_evalL (i0 : Fin n) : ∀ (cs : List (Circuit n)), cs.all okC = true → ∀ x : Fin n → Bool, cnf3Eval x (cnfOfL i0 cs) = evalAll cs x
  | [], _, x => rfl
  | c :: cs, h, x => by
      have hc : okC c = true := (List.all_eq_true.mp h) c (by simp)
      have hcs : cs.all okC = true :=
        List.all_eq_true.mpr (fun a ha => (List.all_eq_true.mp h) a (by simp [ha]))
      rw [cnfOfL_cons, cnf3Eval_append, cnfOfC_eval i0 c hc x, cnfOfC_evalL i0 cs hcs x,
        evalAll_eq, evalAll_eq]
      rfl
end
lemma tSz_map_term2OfC (i0 : Fin n) : ∀ (es : List (Circuit n)), (∀ c ∈ es, isLitC c = true ∨ isTermLitC c = true) → tSz (es.map (term2OfC i0)) = sizeL es
  | [], _ => rfl
  | c :: cs, h => by
      have h' : ∀ x ∈ cs, isLitC x = true ∨ isTermLitC x = true := fun x hx => h x (by simp [hx])
      have ih := tSz_map_term2OfC i0 cs h'
      have hc := term2OfC_len i0 (h c (by simp))
      calc tSz (term2OfC i0 c :: cs.map (term2OfC i0))
          = (term2OfC i0 c).length + tSz (cs.map (term2OfC i0)) := by
              rw [tSz, List.map_cons, List.sum_cons]; rfl
        _ = sizeC c + sizeL cs := by rw [hc, ih]
        _ = sizeL (c :: cs) := rfl
mutual
lemma cnfOfC_size (i0 : Fin n) : ∀ (c : Circuit n), okC c = true → dSz (cnfOfC i0 c) = sizeC c
  | .lit i b, _ => rfl
  | .or es, h => by
      have h' : ∀ c ∈ es, isLitC c = true ∨ isTermLitC c = true := by
        intro c hc; have := (List.all_eq_true.mp h) c hc; simpa using this
      show dSz [es.map (term2OfC i0)] = sizeC (.or es)
      rw [dSz_cons]
      show tSz (es.map (term2OfC i0)) + dSz ([] : CNF3 n) = sizeC (.or es)
      rw [show dSz ([] : CNF3 n) = 0 from rfl, Nat.add_zero,
        show sizeC (.or es) = sizeL es from rfl]
      exact tSz_map_term2OfC i0 es h'
  | .and cs, h => cnfOfC_sizeL i0 cs (by rw [← okCL_eq]; exact h)
lemma cnfOfC_sizeL (i0 : Fin n) : ∀ (cs : List (Circuit n)), cs.all okC = true → dSz (cnfOfL i0 cs) = sizeL cs
  | [], _ => rfl
  | c :: cs, h => by
      have hc : okC c = true := (List.all_eq_true.mp h) c (by simp)
      have hcs : cs.all okC = true :=
        List.all_eq_true.mpr (fun a ha => (List.all_eq_true.mp h) a (by simp [ha]))
      rw [cnfOfL_cons, dSz_append, cnfOfC_size i0 c hc, cnfOfC_sizeL i0 cs hcs]
      rfl
end
lemma mem_cnfOfL (i0 : Fin n) : ∀ (cs : List (Circuit n)) (cl : Cl3 n), cl ∈ cnfOfL i0 cs → ∃ c ∈ cs, cl ∈ cnfOfC i0 c
  | [], cl, h => by simp [cnfOfL] at h
  | c :: cs, cl, h => by
      rw [cnfOfL_cons, List.mem_append] at h
      rcases h with h | h
      · exact ⟨c, by simp, h⟩
      · obtain ⟨c', hc', h'⟩ := mem_cnfOfL i0 cs cl h
        exact ⟨c', by simp [hc'], h'⟩
lemma cnfOfC_widthN (i0 : Fin n) : ∀ (c : Circuit n), okC c = true → widthOK c → widthN (cnfOfC i0 c)
  | .lit i b, _, _ => by
      intro a ha b hb
      simp only [cnfOfC, List.mem_singleton] at ha
      subst ha
      simp only [List.mem_singleton] at hb
      subst hb
      simp
  | .or es, h, hw => by
      have h' : ∀ c ∈ es, isLitC c = true ∨ isTermLitC c = true := by
        intro c hc; have := (List.all_eq_true.mp h) c hc; simpa using this
      intro a ha b hb
      simp only [cnfOfC, List.mem_singleton] at ha
      subst ha
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hb
      exact term2OfC_width i0 (h' d hd) ((widthOK_or hw).2 d hd)
  | .and cs, h, hw => by
      have h' : cs.all okC = true := by rw [← okCL_eq]; exact h
      intro a ha b hb
      obtain ⟨c, hc, ha'⟩ := mem_cnfOfL i0 cs a ha
      exact cnfOfC_widthN i0 c ((List.all_eq_true.mp h') c hc) ((widthOK_and hw).2 c hc) a ha' b hb
lemma cl3Eval_true_of_false {cl : Cl3 n} (h : liveT cl = false) (x : Fin n → Bool) : cl3Eval x cl = true := by
  obtain ⟨t, ht, hnil⟩ := liveT_false h
  exact List.any_eq_true.mpr ⟨t, ht, by simp [hnil, term2Eval]⟩
lemma all_eq_all_filter {α : Type} (l : List α) (p q : α → Bool) (hmain : ∀ a ∈ l, q a = false → p a = true) : l.all p = (l.filter q).all p := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      have ih' := ih (fun x hx hq => hmain x (by simp [hx]) hq)
      cases hq : q a
      · have hpa : p a = true := hmain a (by simp) hq
        rw [List.filter_cons_of_neg (by rw [hq]; exact Bool.false_ne_true), List.all_cons, hpa,
          Bool.true_and]
        exact ih'
      · rw [List.filter_cons_of_pos hq, List.all_cons, List.all_cons, ih']
lemma cnf3Eval_filter_live (x : Fin n → Bool) (C : CNF3 n) : cnf3Eval x (C.filter liveT) = cnf3Eval x C := by
  rw [cnf3Eval, cnf3Eval]
  exact (all_eq_all_filter C (cl3Eval x) liveT (fun cl _ hf => cl3Eval_true_of_false hf x)).symm
lemma no_nil_clause {C : CNF3 n} (hC : ∀ x : Fin n → Bool, cnf3Eval x C = PvsNP.ParityDnf.parity x) (hn : 1 ≤ n) :
    ∀ cl ∈ C, cl ≠ [] := by
  intro cl hcl hnil
  obtain ⟨x, hx⟩ := exists_parity_true hn
  have h1 : cnf3Eval x C = false := by
    refine List.all_eq_false.mpr ⟨cl, hcl, ?_⟩
    simp [cl3Eval, hnil]
  rw [hC x, hx] at h1
  exact Bool.false_ne_true h1.symm
theorem cnf_bound_of_ok (hn : 2 ≤ n) (c : Circuit n) (hok : okC c = true) (hw : widthOK c) (h : ∀ x : Fin n → Bool, evalC c x = PvsNP.ParityDnf.parity x) :
    2 ^ (n - 1 - n / 2) ≤ sizeC c := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let C : CNF3 n := cnfOfC i0 c
  have hev : ∀ x : Fin n → Bool, cnf3Eval x C = PvsNP.ParityDnf.parity x := by
    intro x
    show cnf3Eval x (cnfOfC i0 c) = _
    rw [cnfOfC_eval i0 c hok x, h x]
  have hwC : widthN C := cnfOfC_widthN i0 c hok hw
  let C' : CNF3 n := C.filter liveT
  have hev' : ∀ x : Fin n → Bool, cnf3Eval x C' = PvsNP.ParityDnf.parity x := by
    intro x
    show cnf3Eval x (C.filter liveT) = _
    rw [cnf3Eval_filter_live x C, hev x]
  have hwC' : widthN C' := fun a ha => hwC a (List.mem_of_mem_filter ha)
  have hclne : ∀ cl ∈ C', cl ≠ [] := no_nil_clause hev' (by omega)
  have hone : ∀ cl ∈ C', 1 ≤ tSz cl :=
    fun cl hcl => one_le_tSz (hclne cl hcl) (List.mem_filter.mp hcl).2
  have hb := cnf3_lower_uncond hn C' hwC' hev'
  calc 2 ^ (n - 1 - n / 2) ≤ C'.length := hb
    _ ≤ dSz C' := length_le_dSz C' hone
    _ ≤ dSz C := dSz_filter_le C liveT
    _ = sizeC c := by
        show dSz (cnfOfC i0 c) = sizeC c
        exact cnfOfC_size i0 c hok
lemma okD_of_isDNF3C {d : Circuit n} (h : isDNF3C d = true) : okD d = true := by
  cases d with
  | lit _ _ => rfl
  | and _ => simp [isDNF3C] at h
  | or cs =>
      simp only [isDNF3C] at h
      rw [show okD (.or cs) = okDL cs from rfl, okDL_eq, List.all_eq_true]
      intro c hc
      have hc' := (List.all_eq_true.mp h) c hc
      cases c with
      | lit _ _ => rfl
      | or _ => simp [isTermC] at hc'
      | and ds => simpa [okD, isTermC] using hc'
lemma okC_of_isCNF3C {d : Circuit n} (h : isCNF3C d = true) : okC d = true := by
  cases d with
  | lit _ _ => rfl
  | or _ => simp [isCNF3C] at h
  | and cs =>
      simp only [isCNF3C] at h
      rw [show okC (.and cs) = okCL cs from rfl, okCL_eq, List.all_eq_true]
      intro c hc
      have hc' := (List.all_eq_true.mp h) c hc
      cases c with
      | lit _ _ => rfl
      | and _ => simp [isClause3C, PvsNP.Target.isLitC] at hc'
      | or es =>
          have hh := hc'
          simp only [Bool.or_eq_true] at hh
          rcases hh with h1 | h1
          · simp [PvsNP.Target.isLitC] at h1
          · simpa [okC, isClause3C] using h1
lemma allLit_eq (cs : List (Circuit n)) : allLit cs = cs.all isLitC := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [PvsNP.Target.allLit, ih]
lemma okD_of_depth1 : ∀ (c : Circuit n), depthC c ≤ 1 → okD c = true
  | .lit _ _, _ => rfl
  | .and cs, h => by
      have h0 : depthL cs = 0 := by simp only [PvsNP.Target.depthC] at h; omega
      have hall : cs.all isLitC = true := by
        rw [← allLit_eq cs]; exact allLit_of_depthL_zero cs h0
      rw [show okD (.and cs) = cs.all (fun c => isLitC c || isClauseC c) from rfl,
        List.all_eq_true]
      intro c hc
      rw [List.all_eq_true.mp hall c hc]; rfl
  | .or cs, h => by
      have h0 : depthL cs = 0 := by simp only [PvsNP.Target.depthC] at h; omega
      have hall : cs.all isLitC = true := by
        rw [← allLit_eq cs]; exact allLit_of_depthL_zero cs h0
      rw [show okD (.or cs) = okDL cs from rfl, okDL_eq, List.all_eq_true]
      intro c hc
      obtain ⟨i, b, rfl⟩ := isLitC_spec (List.all_eq_true.mp hall c hc)
      rfl
lemma okC_of_depth1 : ∀ (c : Circuit n), depthC c ≤ 1 → okC c = true
  | .lit _ _, _ => rfl
  | .or cs, h => by
      have h0 : depthL cs = 0 := by simp only [PvsNP.Target.depthC] at h; omega
      have hall : cs.all isLitC = true := by
        rw [← allLit_eq cs]; exact allLit_of_depthL_zero cs h0
      rw [show okC (.or cs) = cs.all (fun c => isLitC c || isTermLitC c) from rfl,
        List.all_eq_true]
      intro c hc
      rw [List.all_eq_true.mp hall c hc]; rfl
  | .and cs, h => by
      have h0 : depthL cs = 0 := by simp only [PvsNP.Target.depthC] at h; omega
      have hall : cs.all isLitC = true := by
        rw [← allLit_eq cs]; exact allLit_of_depthL_zero cs h0
      rw [show okC (.and cs) = okCL cs from rfl, okCL_eq, List.all_eq_true]
      intro c hc
      obtain ⟨i, b, rfl⟩ := isLitC_spec (List.all_eq_true.mp hall c hc)
      rfl
lemma ok_of_depth2 {d : Circuit n} (h : depthC d ≤ 2) : okD d = true ∨ okC d = true := by
  cases d with
  | lit _ _ => exact Or.inl rfl
  | and cs =>
      right
      have h0 : depthL cs ≤ 1 := by simp only [PvsNP.Target.depthC] at h; omega
      rw [show okC (.and cs) = okCL cs from rfl, okCL_eq, List.all_eq_true]
      intro c hc
      exact okC_of_depth1 c (le_trans (depthC_le_depthL cs c hc) h0)
  | or cs =>
      left
      have h0 : depthL cs ≤ 1 := by simp only [PvsNP.Target.depthC] at h; omega
      rw [show okD (.or cs) = okDL cs from rfl, okDL_eq, List.all_eq_true]
      intro c hc
      exact okD_of_depth1 c (le_trans (depthC_le_depthL cs c hc) h0)
/-- **主定理**：深度 ≤3、宽 ≤2（归一化后）的任意电路算 PARITY₂ 都有
字面量数 ≥ `2^(n-1-⌊n/2⌋)`（无条件）。 -/
theorem depth3_all_gates_uncond (hn : 2 ≤ n) (c : Circuit n) (hd : depthC c ≤ 3) (hw : widthOK (normA c)) (h : ∀ x : Fin n → Bool, evalC c x = PvsNP.ParityDnf.parity x) :
    2 ^ (n - 1 - n / 2) ≤ sizeC c := by
  have hshape := PvsNP.Depth3Normalize.normal_form3 c hd
  have hev : ∀ x : Fin n → Bool, evalC (normA c) x = PvsNP.ParityDnf.parity x := fun x => by
    rw [evalC_norm]; exact h x
  have hsz : sizeC (normA c) = sizeC c := sizeC_norm c
  rcases hshape with h2 | hdnf | hcnf
  · rcases ok_of_depth2 h2 with hok | hok
    · rw [← hsz]; exact dnf_bound_of_ok hn (normA c) hok hw hev
    · rw [← hsz]; exact cnf_bound_of_ok hn (normA c) hok hw hev
  · rw [← hsz]; exact dnf_bound_of_ok hn (normA c) (okD_of_isDNF3C hdnf) hw hev
  · rw [← hsz]; exact cnf_bound_of_ok hn (normA c) (okC_of_isCNF3C hcnf) hw hev
#eval (List.range 6).map (fun k => (k + 2, 2 ^ (k + 2 - 1 - (k + 2) / 2),
  2 ^ ((k + 2 + 1) / 2 - 1), (PvsNP.Parity3Construct.parity3Gen (k + 2)).length))
end PvsNP.Depth3Capstone

