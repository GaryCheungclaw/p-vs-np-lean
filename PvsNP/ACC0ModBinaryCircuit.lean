/-
  PvsNP/ACC0ModBinaryCircuit.lean — S2：`ModBinary` 片段的电路级件（150–250 行，零 sorry）
  §1 `polyValsB`/`polyEvalB`/`polyUptoB`（折叠换 `polyOfGateB`，与 `polyVals` 同构）；
  §2 `eval_polyValsB` + 输出级 `ofFn` 接口（`C.ModBinary` 下的语义）；
  §3 `degree_le_of_depth_binMod`：`C.ModBinary → totalDegree ≤ 2 ^ C.depth`；
  §4 偶校验（`1 - parity`）次数下界桥 + `acc0_no_parity_of_depth_binMod`。
  口径：`Gate.mod 2 [a,b]` 是**偶校验**（`1-(x+y-2xy)`；XOR 是补），下界侧需 `(2:F) ≠ 0`。
-/
import PvsNP.ACC0ModBinary
import PvsNP.ModTwoDegreeLowerBound
set_option autoImplicit false
namespace PvsNP
open PvsNP.ACC0Syntax
open PvsNP.ACC0Algebraize

/-! ## §1 电路值表（`polyOfGateB` 版） -/
variable (F : Type*) [Field F]
noncomputable def polyStepB (n : Nat) (acc : List (MvPolynomial (Fin n) F)) (nd : Node) :
    List (MvPolynomial (Fin n) F) := acc ++ [polyOfGateB n acc nd.gate]
noncomputable def polyValsB (n : Nat) (C : Circuit) : List (MvPolynomial (Fin n) F) :=
  C.nodes.foldl (polyStepB F n) []
noncomputable def polyEvalB (n : Nat) (C : Circuit) : MvPolynomial (Fin n) F :=
  (polyValsB F n C).getD ((polyValsB F n C).length - 1) 0
noncomputable def polyUptoB (n : Nat) (C : Circuit) (k : Nat) :
    List (MvPolynomial (Fin n) F) := (C.nodes.take k).foldl (polyStepB F n) []
theorem foldl_polyStepB_length (n : Nat) (ns : List Node) (acc : List (MvPolynomial (Fin n) F)) :
    (ns.foldl (polyStepB F n) acc).length = acc.length + ns.length := by
  induction ns generalizing acc with
  | nil => simp
  | cons nd rest ih =>
      rw [List.foldl_cons, ih, polyStepB, List.length_append, List.length_singleton]; simp; omega
theorem polyValsB_length (n : Nat) (C : Circuit) : (polyValsB F n C).length = C.size := by
  rw [polyValsB, foldl_polyStepB_length]; simp [Circuit.size]
theorem polyUptoB_length (n : Nat) (C : Circuit) (k : Nat) : (polyUptoB F n C k).length = min k C.nodes.length := by
  rw [polyUptoB, foldl_polyStepB_length, List.length_take]; simp
theorem polyUptoB_full (n : Nat) (C : Circuit) : polyUptoB F n C C.nodes.length = polyValsB F n C := by
  rw [polyUptoB, polyValsB, List.take_of_length_le (le_refl _)]
theorem polyUptoB_succ (n : Nat) (C : Circuit) {k : Nat} (hk : k < C.nodes.length) :
    polyUptoB F n C (k + 1) = polyUptoB F n C k ++ [polyOfGateB n (polyUptoB F n C k) (C.nodes.get ⟨k, hk⟩).gate] := by
  have htake : C.nodes.take (k + 1) = C.nodes.take k ++ [C.nodes.get ⟨k, hk⟩] := by
    have h := List.take_concat_get hk; simpa [List.concat_eq_append] using h.symm
  rw [polyUptoB, polyUptoB, htake, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]; rfl

/-! ## §2 电路级语义（`C.ModBinary` 前提） -/
theorem foldl_polyStepB_map (n : Nat) (ns : List Node) (xs : List Bool) (v : Fin n → F)
    (hx : xs.length = n)
    (hv : ∀ i (h : i < n), v ⟨i, h⟩ = bit (xs.getD i false))
    (hmod : ∀ nd ∈ ns, nd.gate.ModBinary) :
    ∀ (acc : List (MvPolynomial (Fin n) F)) (vals : List Bool),
      acc.map (MvPolynomial.eval v) = vals.map bit →
      (ns.foldl (polyStepB F n) acc).map (MvPolynomial.eval v)
        = (ns.foldl (Circuit.step xs) vals).map bit := by
  induction ns with
  | nil => intro acc vals h; simpa using h
  | cons nd rest ih =>
      intro acc vals hacc; have hnd : nd.gate.ModBinary := hmod nd (by simp)
      have hrest : ∀ m ∈ rest, m.gate.ModBinary := fun m hm => hmod m (by simp [hm])
      have hP : ∀ j, MvPolynomial.eval v (acc.getD j 0) = bit (vals.getD j false) := by
        intro j; have h1 : (acc.map (MvPolynomial.eval v)).getD j (0 : F) = MvPolynomial.eval v (acc.getD j 0) := by
          rw [getD_map_g' (f := MvPolynomial.eval v) (l := acc)
            (d := (0 : MvPolynomial (Fin n) F)) (d' := (0 : F)) (map_zero _)]
        have h2 : (vals.map (bit (F := F))).getD j (0 : F) = bit (vals.getD j false) := by
          rw [getD_map_g' (f := bit (F := F)) (l := vals) (d := false) (d' := (0 : F)) rfl]
        rw [← h1, ← h2, hacc]
      have hstep : (polyStepB F n acc nd).map (MvPolynomial.eval v) = (Circuit.step xs vals nd).map bit := by
        have hdef : polyStepB F n acc nd = acc ++ [polyOfGateB n acc nd.gate] := rfl
        have hcs : Circuit.step xs vals nd = vals ++ [nd.gate.eval xs vals] := rfl
        rw [hdef, hcs, List.map_append, List.map_singleton, List.map_append, List.map_singleton,
          EvalPolyOfGateB (F := F) n acc xs vals v nd.gate hx hv hP hnd, hacc]
      simp only [List.foldl_cons]
      exact ih hrest (polyStepB F n acc nd) (Circuit.step xs vals nd) hstep
/-- **交付 1**：`ModBinary` 电路上，`polyValsB` 逐点求值 = 布尔值表。 -/
theorem eval_polyValsB (n : Nat) (C : Circuit) (xs : List Bool) (v : Fin n → F)
    (hx : xs.length = n)
    (hv : ∀ i (h : i < n), v ⟨i, h⟩ = bit (xs.getD i false))
    (hmod : C.ModBinary) :
    (polyValsB F n C).map (MvPolynomial.eval v) = (C.vals xs).map bit := by
  have h := foldl_polyStepB_map F n C.nodes xs v hx hv hmod
    ([] : List (MvPolynomial (Fin n) F)) ([] : List Bool) (by simp)
  simpa [polyValsB, Circuit.vals] using h
/-- 输出级：`polyEvalB` 求值 = `bit (C.eval (ofFn x))`（装配用）。 -/
theorem eval_polyEvalB_on_cube (n : Nat) (C : Circuit) (hmod : C.ModBinary) (x : Fin n → Bool) :
    MvPolynomial.eval (fun i => bit (F := F) (x i)) (polyEvalB F n C) = bit (F := F) (C.eval (List.ofFn x)) := by
  have hmap := eval_polyValsB F n C (List.ofFn x) (fun i => bit (x i)) List.length_ofFn
    (fun i h => by rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos h]; rfl) hmod
  have hlen : (polyValsB F n C).length = (C.vals (List.ofFn x)).length := by
    rw [polyValsB_length, Circuit.size, vals_length, Circuit.size]
  have hlast : ((polyValsB F n C).map (MvPolynomial.eval (fun i => bit (x i)))).getD
      ((C.vals (List.ofFn x)).length - 1) 0 = MvPolynomial.eval (fun i => bit (x i))
      ((polyValsB F n C).getD ((C.vals (List.ofFn x)).length - 1) 0) := by
    rw [getD_map_g' (f := MvPolynomial.eval (fun i => bit (F := F) (x i)))
      (l := polyValsB F n C) (d := (0 : MvPolynomial (Fin n) F)) (d' := (0 : F)) (map_zero _)]
  calc MvPolynomial.eval (fun i => bit (F := F) (x i)) (polyEvalB F n C)
      = MvPolynomial.eval (fun i => bit (x i)) ((polyValsB F n C).getD ((C.vals (List.ofFn x)).length - 1) 0) := by
          simp [polyEvalB, hlen]
    _ = ((polyValsB F n C).map (MvPolynomial.eval (fun i => bit (x i)))).getD ((C.vals (List.ofFn x)).length - 1) 0 := hlast.symm
    _ = ((C.vals (List.ofFn x)).map (bit (F := F))).getD ((C.vals (List.ofFn x)).length - 1) 0 := by rw [hmap]
    _ = bit ((C.vals (List.ofFn x)).getD ((C.vals (List.ofFn x)).length - 1) false) := by
          rw [getD_map_g' (f := bit (F := F)) (l := C.vals (List.ofFn x)) (d := false) (d' := (0 : F))
            (bit_false : bit (F := F) false = (0 : F))]
    _ = bit (C.eval (List.ofFn x)) := by rw [Circuit.eval]


/-! ## §3 低次性 -/
/-- **单步**：次数 ≤ `2^(level)`（零件用 `GateDegreeB`，不重证）。 -/
theorem degree_stepB (n : Nat) (C : Circuit) (hWF : C.WellFormed) (hmod : C.ModBinary)
    (k : Nat) (hk : k < C.nodes.length)
    (hprev : ∀ j, j < (polyUptoB F n C k).length → ((polyUptoB F n C k).getD j 0).totalDegree ≤ 2 ^ ((C.nodes.getD j defaultNode).level)) :
    (polyOfGateB n (polyUptoB F n C k) (C.nodes[k]'hk).gate).totalDegree
      ≤ 2 ^ (C.nodes[k]'hk).level := by
  generalize hnode : C.nodes[k]'hk = nd
  obtain ⟨g, ℓ⟩ := nd
  have hnd : C.nodes[k]? = some (⟨g, ℓ⟩ : Node) := by rw [← hnode]; simpa using (List.getElem?_eq_getElem hk)
  have hmem : (⟨g, ℓ⟩ : Node) ∈ C.nodes := by rw [← hnode]; exact List.getElem_mem hk
  have hWFk : ∀ i ∈ g.refs, i < k ∧ ∃ m, C.nodes[i]? = some m ∧ m.level < ℓ :=
    fun i hi => hWF.2.2 k ⟨g, ℓ⟩ hnd i hi
  have hg : g.ModBinary := hmod ⟨g, ℓ⟩ hmem
  rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓpos
  · -- level 0：无引用；`mod` 只能是 `k = 1`（`mod 2 [a,b]` 有两支引用，矛盾）
    subst hℓ
    have hno : ∀ i ∈ g.refs, False := by intro i hi; obtain ⟨-, m, -, hm⟩ := hWFk i hi; omega
    have hrefs : g.refs = [] := List.eq_nil_iff_forall_not_mem.mpr hno
    cases g with
    | inp i => by_cases hi : i < n <;> simp [polyOfGateB, polyOfGate, hi]
    | const b => simp [polyOfGateB, polyOfGate]
    | and a b | or a b | not a => simp [Gate.refs] at hrefs
    | mod k' args =>
        have hargs : args = [] := by simpa [Gate.refs] using hrefs
        have hk1 : k' = 1 := by
          rcases (Gate.modBinary_mod_iff k' args).mp hg with ⟨-, h2⟩ | h
          · rw [hargs] at h2; simp at h2
          · exact h
        subst hk1
        rw [polyOfGateB_mod_of_ne_two (n := n) (P := polyUptoB F n C k) (args := args)
          (by norm_num : (1 : Nat) ≠ 2)]
        have hpoly : polyOfGate F n (polyUptoB F n C k) (Gate.mod 1 args) = 1 := by simp [polyOfGate]
        simp only [hpoly, MvPolynomial.totalDegree_one]; norm_num
  · -- level ≥ 1：引用次数 ≤ 2^(ℓ-1)，门最多翻倍
    have hD : 1 ≤ 2 ^ (ℓ - 1) := Nat.one_le_pow _ _ (by norm_num)
    have href : ∀ i ∈ g.refs, ((polyUptoB F n C k).getD i 0).totalDegree ≤ 2 ^ (ℓ - 1) := by
      intro i hi
      obtain ⟨hik, m, hm, hml⟩ := hWFk i hi
      have hlt : i < (polyUptoB F n C k).length := by rw [polyUptoB_length]; omega
      have hdeg := hprev i hlt
      have hgd : C.nodes.getD i defaultNode = m := by rw [List.getD_eq_getElem?_getD, hm]; rfl
      rw [hgd] at hdeg
      exact Nat.le_trans hdeg (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hmain := GateDegreeB (F := F) n (2 ^ (ℓ - 1)) (polyUptoB F n C k) g hD hg href
    calc (polyOfGateB n (polyUptoB F n C k) g).totalDegree ≤ 2 * 2 ^ (ℓ - 1) := hmain
      _ = 2 ^ ℓ := by conv_rhs => rw [show ℓ = (ℓ - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
/-- **前缀不变量**：每个节点多项式次数 ≤ `2^(level)`。 -/
theorem polyUptoB_degree_le (n : Nat) (C : Circuit) (hWF : C.WellFormed) (hmod : C.ModBinary) :
    ∀ (k : Nat), k ≤ C.nodes.length → ∀ j, j < (polyUptoB F n C k).length →
        ((polyUptoB F n C k).getD j 0).totalDegree ≤ 2 ^ ((C.nodes.getD j defaultNode).level) := by
  intro k
  induction k with
  | zero => intro _ j hj; simp [polyUptoB] at hj
  | succ m ih =>
      intro hk idx hidx
      have hklt : m < C.nodes.length := by omega
      rw [polyUptoB_succ F n C hklt] at hidx ⊢
      by_cases hjold : idx < (polyUptoB F n C m).length
      · rw [getD_append_left_g _ _ _ hjold]; exact ih (by omega) idx hjold
      · have hidxeq : idx = (polyUptoB F n C m).length := by
          simp only [List.length_append, List.length_singleton] at hidx; omega
        have hidxm : idx = m := by rw [polyUptoB_length] at hidxeq; omega
        rw [hidxm, getD_concat_of_eq (polyUptoB F n C m) _ 0 (by rw [polyUptoB_length]; omega)]
        have hgd : C.nodes.getD m defaultNode = C.nodes[m]'hklt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt]; rfl
        rw [hgd]; exact degree_stepB F n C hWF hmod m hklt (fun i hi => ih (by omega) i hi)
/-- **交付 2：低次性**。`C.ModBinary → (polyEvalB).totalDegree ≤ 2 ^ C.depth`。 -/
theorem degree_le_of_depth_binMod (n : Nat) (C : Circuit) (hWF : C.WellFormed) (hmod : C.ModBinary) :
    (polyEvalB F n C).totalDegree ≤ 2 ^ C.depth := by
  rcases Nat.eq_zero_or_pos C.nodes.length with h0 | hpos
  · simp [polyEvalB, polyValsB, List.eq_nil_of_length_eq_zero h0]
  · have hk : C.nodes.length - 1 < C.nodes.length := by omega
    have hmain := polyUptoB_degree_le F n C hWF hmod C.nodes.length (le_refl _)
      (C.nodes.length - 1) (by rw [polyUptoB_length]; omega)
    rw [polyUptoB_full] at hmain
    have hlevel : (C.nodes.getD (C.nodes.length - 1) defaultNode).level < C.depth := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact hWF.2.1 _ (List.getElem_mem hk)
    have hpow : 2 ^ (C.nodes.getD (C.nodes.length - 1) defaultNode).level ≤ 2 ^ C.depth :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt hlevel)
    calc (polyEvalB F n C).totalDegree
        = ((polyValsB F n C).getD (C.nodes.length - 1) 0).totalDegree := by
          simp [polyEvalB, polyValsB_length, Circuit.size]
      _ ≤ 2 ^ C.depth := Nat.le_trans hmain hpow

/-! ## §4 偶校验下界桥 + 最终装配 -/
def evenParityBool (n : Nat) (x : Fin n → Bool) : Bool := decide (Even ((Finset.univ.filter (fun i => x i)).card))
theorem bit_evenParityBool (n : Nat) (x : Fin n → Bool) : bit (F := F) (evenParityBool n x) = 1 - ModTwoDegree.parityFn (F := F) n x := by
  unfold evenParityBool ModTwoDegree.parityFn
  by_cases h : Even ((Finset.univ.filter (fun i => x i)).card)
  · have hodd : ¬ Odd ((Finset.univ.filter (fun i => x i)).card) := Nat.not_odd_iff_even.mpr h
    simp [bit, h, hodd]
  · have hodd : Odd ((Finset.univ.filter (fun i => x i)).card) := Nat.not_even_iff_odd.mp h
    simp [bit, h, hodd]
/-- **偶校验次数下界**（char ≠ 2）：`p` 表示 `1 - parity` ⇒ `n ≤ deg p`。
    `altSum n 1 = 0`，故 `altSum n p = -altSum n (1-p)`；奇校验版本给后者非零。 -/
theorem degree_lower_bound_even_parity (h2 : (2 : F) ≠ 0) (n : Nat) (p : MvPolynomial (Fin n) F)
    (hp : ∀ x : Fin n → Bool, MvPolynomial.eval (fun i => bit (F := F) (x i)) p = 1 - ModTwoDegree.parityFn n x) :
    n ≤ p.totalDegree := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · by_contra hcon; push_neg at hcon
    have h0 : ModTwoDegree.altSum n p = 0 := ModTwoDegree.altSum_eq_zero_of_lt hcon
    have hq : ∀ x : Fin n → Bool,
        MvPolynomial.eval (fun i => bit (F := F) (x i)) (1 - p) = ModTwoDegree.parityFn n x := by
      intro x; rw [map_sub, map_one, hp x]; ring
    have hpar := ModTwoDegree.altSum_of_parity (F := F) hn h2 hq
    have hone : ModTwoDegree.altSum n (1 : MvPolynomial (Fin n) F) = 0 := ModTwoDegree.altSum_eq_zero_of_lt (p := (1 : MvPolynomial (Fin n) F)) (by simpa using hn)
    have hlin : ModTwoDegree.altSum n (1 - p) = ModTwoDegree.altSum n 1 - ModTwoDegree.altSum n p := by
      unfold ModTwoDegree.altSum; simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
    rw [hlin, hone, h0, sub_zero] at hpar
    have hne : (-1 : F) ^ (n - 1) * (2 : F) ^ (n - 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ h2)
    exact hne hpar.symm
/-- **交付 3**：`ModBinary` 片段（**允许**二元偶校验门）算不出偶校验：`n ≤ 2^C.depth`。 -/
theorem acc0_no_parity_of_depth_binMod (h2 : (2 : F) ≠ 0) (n : Nat) (C : Circuit)
    (hWF : C.WellFormed) (hmod : C.ModBinary)
    (hcomp : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = evenParityBool n x) :
    n ≤ 2 ^ C.depth := by
  have hlower : n ≤ (polyEvalB F n C).totalDegree := by
    refine degree_lower_bound_even_parity (F := F) h2 n (polyEvalB F n C) (fun x => ?_)
    rw [eval_polyEvalB_on_cube (F := F) n C hmod x, hcomp x]; exact bit_evenParityBool (F := F) n x
  exact Nat.le_trans hlower (degree_le_of_depth_binMod F n C hWF hmod)

/-! ## §5 非平凡实例（护栏） -/
/-- 真电路：`[x₀, MOD₂(x₀,x₀)]`，深度 2。 -/
def evenParityCircuit : Circuit := ⟨[⟨Gate.inp 0, 0⟩, ⟨Gate.mod 2 [0, 0], 1⟩], 2, 2⟩
theorem evenParityCircuit_wf : evenParityCircuit.WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · intro nd hnd; simp only [evenParityCircuit, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl <;> simp [Gate.arity, evenParityCircuit]
  · intro nd hnd; simp only [evenParityCircuit, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl <;> simp [evenParityCircuit]
  · intro j nd hnd i hi
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hnd
    simp only [evenParityCircuit, List.length_cons, List.length_nil] at hj
    interval_cases j
    · simp [evenParityCircuit, Gate.refs] at hi
    · simp [evenParityCircuit, Gate.refs] at hi
      subst hi; exact ⟨by norm_num, ⟨⟨Gate.inp 0, 0⟩, rfl, by simp [evenParityCircuit]⟩⟩
theorem evenParityCircuit_mb : evenParityCircuit.ModBinary := by simp [Circuit.ModBinary, evenParityCircuit, Gate.ModBinary]
/-- **具体数值**：这条含偶校验门的真电路，输出多项式次数 ≤ 4 = 2²。 -/
example : (polyEvalB (F := ℚ) 2 evenParityCircuit).totalDegree ≤ 4 := by
  have h := degree_le_of_depth_binMod (F := ℚ) 2 evenParityCircuit evenParityCircuit_wf evenParityCircuit_mb
  simpa [evenParityCircuit] using h
end PvsNP
