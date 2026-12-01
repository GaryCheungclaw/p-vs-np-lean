import PvsNP.Relativization

/-!
# Oracle monotonicity: behaviour congruence and `P^A ⊆ NP^A`

This file supplies the two facts that any "the conclusion survives an oracle change"
argument needs, and nothing else:

* **§1 behaviour congruence.** `A` and `B` agreeing *only on the strings the machine
  actually queries* (not on the whole universe) forces `M` to run identically under `A`
  and under `B`, hence to give the same accept/reject verdict. The `QTree`-level core is
  `QTree.eval_congr` (`PvsNP/QueryDiag.lean`); here it is lifted to `OTM.orun`.
  Corollary: `ODecidesInTime` is invariant under such a change of oracle.
* **§2 `P^A ⊆ NP^A`.** Definitional, because the project defines
  `OracleNP A = OracleP A ∪ OracleNPSlice A`.
* **§3 the honest boundary.** `NP^A ⊆ P^A` is *not* a theorem; it is recorded as a
  `Prop`-valued `def` (so it can be assumed as a hypothesis, never asserted).

No `sorry`, no new axioms.
-/

namespace PvsNP

open Polynomial

variable {Q Γ : Type} [DecidableEq Q]

/-! ## §1 Behaviour congruence -/

/-- The tree of `M` unfolded for `t` steps from `c` under oracle `A` is the ask node
`ask c.buf …`, and its successor subtrees are the unfoldings of `M.answer c ·`. -/
theorem unfold_succ_ask (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ)
    (hh : ¬ M.toTM.halted c.cfg) (ha : c.cfg.state = M.ask) :
    M.unfold (t + 1) c = .ask c.buf (fun b => M.unfold t (M.answer c b)) := by
  simp only [OTM.unfold, hh, ha, ite_false, ite_true]

/-- The tree of `M` unfolded for `t` steps from `c`, in the plain-step case. -/
theorem unfold_succ_plain (M : OTM Q Γ) (t : ℕ) (c : OCfg Q Γ)
    (hh : ¬ M.toTM.halted c.cfg) (ha : ¬ c.cfg.state = M.ask) :
    M.unfold (t + 1) c = M.unfold t (M.plain c) := by
  simp only [OTM.unfold, hh, ha, ite_false]

/-- **Behaviour congruence (strong form).** If `A` and `B` agree on every string that
`M` actually queries along the run of length `t` started at `c` under `A`, then the two
runs are *identical configurations* (same state, head, tape, buffer). This is the weak
hypothesis — agreement is required only on the queried strings, never globally. -/
theorem otm_congruent (M : OTM Q Γ) (A B : List Bool → Bool) :
    ∀ (t : ℕ) (c : OCfg Q Γ),
      (∀ y ∈ (M.unfold t c).asked A, A y = B y) → M.orun A t c = M.orun B t c := by
  intro t
  induction t with
  | zero => intro c _; rfl
  | succ t ih =>
    intro c h
    by_cases hhalt : M.toTM.halted c.cfg
    · have h1 := M.orun_of_halted A hhalt (t + 1)
      have h2 := M.orun_of_halted B hhalt (t + 1)
      rw [h1, h2]
    · by_cases hask : c.cfg.state = M.ask
      · have htree := unfold_succ_ask M t c hhalt hask
        have hbuf : A c.buf = B c.buf :=
          h c.buf (by rw [htree]; simp [QTree.asked])
        have hcA : M.ostep A c = M.answer c (A c.buf) := by
          simp only [OTM.ostep, hhalt, hask, ite_false, ite_true]
        have hcB : M.ostep B c = M.answer c (B c.buf) := by
          simp only [OTM.ostep, hhalt, hask, ite_false, ite_true]
        have hAB : M.answer c (A c.buf) = M.answer c (B c.buf) := by rw [hbuf]
        rw [OTM.orun, OTM.orun, hcA, hcB, hAB]
        refine ih (M.answer c (B c.buf)) (fun y hy => h y ?_)
        rw [htree]; simp only [QTree.asked, List.mem_cons]
        exact Or.inr (by rwa [← hbuf] at hy)
      · have htree := unfold_succ_plain M t c hhalt hask
        have hcB : M.ostep B c = M.plain c := by
          simp only [OTM.ostep, hhalt, hask, ite_false, OTM.plain]
        have hcA : M.ostep A c = M.plain c := by
          simp only [OTM.ostep, hhalt, hask, ite_false, OTM.plain]
        rw [OTM.orun, OTM.orun, hcA, hcB]
        refine ih (M.plain c) (fun y hy => h y ?_)
        show y ∈ (M.unfold (t + 1) c).asked A
        rw [htree]
        exact hy

/-- **Behaviour congruence (verdict form).** Under the same hypothesis, `M` gives the same
accept/reject answer under `A` and `B`. -/
theorem otm_congruent_accepts (M : OTM Q Γ) (A B : List Bool → Bool) (t : ℕ) (c : OCfg Q Γ)
    (h : ∀ y ∈ (M.unfold t c).asked A, A y = B y) :
    ((M.orun A t c).cfg.state = M.accept) ↔ ((M.orun B t c).cfg.state = M.accept) := by
  have hrun := otm_congruent M A B t c h
  rw [hrun]

/-- Same verdict, phrased with the `Bool` evaluation of the unfold tree. -/
theorem otm_congruent_eval (M : OTM Q Γ) (A B : List Bool → Bool) (t : ℕ) (c : OCfg Q Γ)
    (h : ∀ y ∈ (M.unfold t c).asked A, A y = B y) :
    (M.unfold t c).eval A = (M.unfold t c).eval B :=
  QTree.eval_congr _ A B h

/-- The hypothesis of `otm_congruent` in the shape used by decidability: at input `x`,
`A` and `B` agree on everything `M` queries within its time budget. -/
def AgreesOnRun (M : OTM Q Γ) (A B : List Bool → Bool) (T : ℕ → ℕ) : Prop :=
  ∀ x : List Bool, ∀ y ∈ (M.unfold (T x.length) (M.oinit x)).asked A, A y = B y

/-- **`ODecidesInTime` is invariant under an oracle change that only touches unqueried
strings.** This is the practical corollary: membership in `P^A` transfers to `P^B`. -/
theorem ODecidesInTime_congr (M : OTM Q Γ) (A B : List Bool → Bool) (L : Language)
    (T : ℕ → ℕ) (h : AgreesOnRun M A B T) :
    ODecidesInTime M A L T ↔ ODecidesInTime M B L T := by
  have hrun : ∀ x : List Bool,
      M.orun A (T x.length) (M.oinit x) = M.orun B (T x.length) (M.oinit x) :=
    fun x => otm_congruent M A B (T x.length) (M.oinit x) (h x)
  constructor
  · intro hA x
    have e := hrun x
    rw [← e]
    exact ⟨hA x |>.1, (hA x |>.2)⟩
  · intro hB x
    have e := hrun x
    rw [e]
    exact ⟨hB x |>.1, (hB x |>.2)⟩

/-! ## §2 `P^A ⊆ NP^A` -/

/-- `P^A ⊆ NP^A`: immediate from the project definition `OracleNP A = OracleP A ∪ …`.
The classical content (a `P` machine is an `NP` machine with an ignored empty witness) is
absorbed into the union form, exactly as for the unrelativized `P ⊆ NP`. -/
theorem P_oracle_subset_NP_oracle (A : List Bool → Bool) :
    OracleP A ⊆ OracleNP A :=
  fun _ h => Or.inl h

/-! ## §3 The honest boundary -/

/-- **Not a theorem.** `NP^A ⊆ P^A` is false in general (Baker–Gill–Solovay produce `A`
with `P^A ≠ NP^A`). This is recorded as a proposition, so it can be *assumed* as a
hypothesis but never asserted: it is a `def`, never a `theorem`. -/
def NP_oracle_subset_P_oracle (A : List Bool → Bool) : Prop :=
  OracleNP A ⊆ OracleP A

/-- What `NP^A ⊆ P^A` actually amounts to: the two classes *coincide*. So assuming
`NP_oracle_subset_P_oracle A` is assuming a collapse at `A`, not a general truth. -/
theorem oracle_eq_of_np_subset_p (A : List Bool → Bool)
    (h : NP_oracle_subset_P_oracle A) : OracleNP A = OracleP A :=
  Set.Subset.antisymm h (P_oracle_subset_NP_oracle A)

end PvsNP
