import PvsNP.Pairing

/-!
# Ladner's theorem: the padding construction and the diagonalisation skeleton

Route E1' (2026-12-04).  Ladner (1975):
`P ≠ NP → ∃ L, L ∈ NP ∧ L ∉ P ∧ L is not NP-complete`.

## What is *proved* here (no `sorry`, no `admit`, no new `axiom`)

1. **String layer, complete.**  `pad x m = pair x (1^{(|x|+1)^m})` (self-delimiting prefix
   `pair`, see `Pairing.lean`); a decoder `decAux`/`unpad` inverts it (`unpad_pad`), and
   `pad_inj : pad x m = pad y m' → x = y`.  Hence for the padded language
   `padded L m = { pad x m | x ∈ L }` we get the exact padding equivalence
   `pad x m ∈ padded L m ↔ x ∈ L`.
2. **`P ≠ NP` has content**: `exists_np_not_p : P ≠ NP → ∃ L, L ∈ NP ∧ L ∉ P`
   (uses only `P ⊆ NP`, definitional in `Complexity.lean`).
3. **Reduction layer**: `Reduces`/`Hard`/`Complete` are defined on top of a concrete
   notion of poly-time function computation (`PolyComputableH`: clocked TM + tape
   readout).  Proved: `pad_reduces`, `unpadM_reduces`, `padded_P_imp`,
   `complete_transfer`.
4. **Main theorem shape**: `ladner_of_step`, with the construction `LadnerStep`
   isolated as one `def … : Prop` obligation.

## What is *not* proved (documented; no axioms added)

`LadnerStep` (the lazy diagonalisation) and the four machine-level facts
`PadComputable` / `UnpadComputable` / `PClosedUnderReduces` / `PadInNP`, each stated
below as an explicit `def … : Prop` with its precise content.  See §5.
-/

namespace PvsNP
namespace Ladner

open Polynomial

/-! ## 1. String layer: padding and its decoder -/

/-- Decoder for the `pair` format: read doubled bits until the first unequal pair
`(false, true)`; what follows it is the second component. -/
def decAux : List Bool → Option (List Bool × List Bool)
  | [] => none
  | [_] => none
  | a :: b :: rest =>
      if a = b then
        match decAux rest with
        | some p => some (a :: p.1, p.2)
        | none => none
      else if a = false then some ([], rest) else none

/-- The decoder inverts `pair`. -/
theorem decAux_pair (x y : List Bool) : decAux (pair x y) = some (x, y) := by
  induction x with
  | nil => simp [pair_eq, doubled, decAux]
  | cons b bs ih =>
    have h : pair (b :: bs) y = b :: b :: pair bs y := by
      simp [pair_eq, doubled_cons, List.append_assoc]
    rw [h, decAux, if_pos rfl, ih]

/-- Conversely, a successful decode certifies the `pair` shape. -/
theorem decAux_spec : ∀ {w x y : List Bool}, decAux w = some (x, y) → w = pair x y
  | [], _, _, h => by simp [decAux] at h
  | [_], _, _, h => by simp [decAux] at h
  | a :: b :: rest, x, y, h => by
    cases a <;> cases b
    · -- (false, false): consume the pair, recurse
      simp only [decAux] at h
      cases hr : decAux rest with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨u, v⟩ := p
        simp only [hr, Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [decAux_spec hr]
        simp [pair_eq, doubled_cons, List.append_assoc]
    · -- (false, true): the separator
      simp [decAux, pair_eq, doubled] at h ⊢
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · -- (true, false): impossible
      simp [decAux] at h
    · -- (true, true): consume the pair, recurse
      simp only [decAux] at h
      cases hr : decAux rest with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨u, v⟩ := p
        simp only [hr, Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [decAux_spec hr]
        simp [pair_eq, doubled_cons, List.append_assoc]

/-- Padded word: `x` followed by `(|x|+1)^m` ones (self-delimiting via `pair`). -/
def pad (x : List Bool) (m : ℕ) : List Bool :=
  pair x (List.replicate ((x.length + 1) ^ m) true)

/-- Decode a word as (value, padding exponent), when it has padded shape. -/
def unpad (w : List Bool) : Option (List Bool × ℕ) :=
  match decAux w with
  | some (x, y) => if y ≠ [] ∧ y.all (fun b => b) then some (x, y.length) else none
  | none => none

/-- Forget the exponent, with a default for malformed words. -/
def unpadF (w : List Bool) : List Bool :=
  match unpad w with
  | some (x, _) => x
  | none => []

/-- Decode, but accept only if the padding length matches `m` exactly; otherwise `z`. -/
def unpadM (m : ℕ) (z : List Bool) (w : List Bool) : List Bool :=
  match unpad w with
  | some (x, k) => if k = (x.length + 1) ^ m then x else z
  | none => z

theorem replicate_true_all (n : ℕ) : (List.replicate n true).all (fun b => b) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem replicate_true_ne_nil {n : ℕ} (h : n ≠ 0) : List.replicate n true ≠ [] := by
  cases n with
  | zero => exact absurd rfl h
  | succ n => simp

/-- If a list of bits is all-true, it is a unary block. -/
theorem eq_replicate_of_all {y : List Bool} (h : y.all (fun b => b) = true) :
    y = List.replicate y.length true := by
  induction y with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hb, hbs⟩ := h
    rw [ih hbs]
    cases b
    · simp at hb
    · simp [List.replicate_succ]

/-- The decoder inverts the padded encoding, recovering the exponent. -/
theorem unpad_pad (x : List Bool) (m : ℕ) :
    unpad (pad x m) = some (x, (x.length + 1) ^ m) := by
  have hk : (x.length + 1) ^ m ≠ 0 := ne_of_gt (pow_pos (Nat.succ_pos _) m)
  have hne : List.replicate ((x.length + 1) ^ m) true ≠ [] := replicate_true_ne_nil hk
  simp [unpad, pad, decAux_pair, hne, replicate_true_all, List.length_replicate]

theorem unpadF_pad (x : List Bool) (m : ℕ) : unpadF (pad x m) = x := by
  simp [unpadF, unpad_pad]

/-- **Injectivity of the padding**: the word `x` is recoverable from `pad x m`. -/
theorem pad_inj {x y : List Bool} {m m' : ℕ} (h : pad x m = pad y m') : x = y := by
  have h1 : unpad (pad x m) = unpad (pad y m') := congrArg unpad h
  rw [unpad_pad, unpad_pad] at h1
  exact congrArg Prod.fst ((Option.some.injEq _ _).mp h1)

theorem pad_length (x : List Bool) (m : ℕ) :
    (pad x m).length = 2 * x.length + 2 + (x.length + 1) ^ m := by
  simp only [pad, pair_length, List.length_replicate]

/-! ## 2. Padded languages -/

/-- `padded L m = { pad x m | x ∈ L }`. -/
def padded (L : Language) (m : ℕ) : Language :=
  {w | ∃ x : List Bool, x ∈ L ∧ w = pad x m}

theorem mem_padded {L : Language} {m : ℕ} {w : List Bool} :
    w ∈ padded L m ↔ ∃ x : List Bool, x ∈ L ∧ w = pad x m := Iff.rfl

theorem pad_mem_padded {L : Language} {m : ℕ} {x : List Bool} (h : x ∈ L) :
    pad x m ∈ padded L m := ⟨x, h, rfl⟩

/-- **The padding equivalence**: `pad x m` is in the padded language iff `x ∈ L`. -/
theorem pad_mem_padded_iff {L : Language} {m : ℕ} {x : List Bool} :
    pad x m ∈ padded L m ↔ x ∈ L := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    rw [pad_inj hxy]
    exact hy
  · exact pad_mem_padded

theorem padded_empty (m : ℕ) : padded (∅ : Language) m = ∅ := by
  ext w
  simp [mem_padded]

theorem padded_mono {L L' : Language} (h : L ⊆ L') (m : ℕ) : padded L m ⊆ padded L' m := by
  rintro w ⟨x, hx, rfl⟩
  exact pad_mem_padded (h hx)

/-- `padded · m` is injective on languages (the padding is lossless). -/
theorem padded_inj {L L' : Language} {m : ℕ} (h : padded L m = padded L' m) : L = L' := by
  ext x
  rw [← pad_mem_padded_iff (L := L) (m := m), ← pad_mem_padded_iff (L := L') (m := m), h]

/-- Every member of `padded L m` decodes into `L`. -/
theorem unpadF_mem_of_mem {L : Language} {m : ℕ} {w : List Bool}
    (hw : w ∈ padded L m) : unpadF w ∈ L := by
  obtain ⟨x, hx, rfl⟩ := hw
  rwa [unpadF_pad]

/-- A successful `unpad` exposes the raw `decAux` shape, with a unary block. -/
theorem unpad_spec {w x : List Bool} {k : ℕ} (h : unpad w = some (x, k)) :
    decAux w = some (x, List.replicate k true) := by
  cases hd : decAux w with
  | none =>
    have : unpad w = none := by simp [unpad, hd]
    rw [this] at h
    simp at h
  | some p =>
    obtain ⟨u, y⟩ := p
    have hu : unpad w = if y ≠ [] ∧ y.all (fun b => b) then some (u, y.length) else none := by
      simp [unpad, hd]
    rw [hu] at h
    by_cases hy : y ≠ [] ∧ y.all (fun b => b)
    · rw [if_pos hy] at h
      have h1 : (u, y.length) = (x, k) := by simpa using h
      have hx : u = x := congrArg Prod.fst h1
      have hk : y.length = k := congrArg Prod.snd h1
      have hyr : y = List.replicate k true := by
        rw [eq_replicate_of_all hy.2, hk]
      rw [hx, hyr]
    · rw [if_neg hy] at h
      simp at h

/-- Conversely: a word decoded with the *right* exponent into `L` is a member. -/
theorem mem_padded_of_unpadM {L : Language} {m : ℕ} {z w : List Bool}
    (hm : unpadM m z w ∈ L) (hz : z ∉ L) : w ∈ padded L m := by
  unfold unpadM at hm
  cases hu : unpad w with
  | none => rw [hu] at hm; exact absurd hm hz
  | some p =>
    obtain ⟨x, k⟩ := p
    rw [hu] at hm
    dsimp only at hm
    have hd := unpad_spec hu
    by_cases hk : k = (x.length + 1) ^ m
    · rw [if_pos hk] at hm
      refine ⟨x, hm, ?_⟩
      rw [decAux_spec hd, hk]
      rfl
    · rw [if_neg hk] at hm
      exact absurd hm hz

/-! ## 3. Poly-time functions, reductions, completeness -/

/-- Tape content up to trailing blanks (the "visible output"). -/
def readout {Q Γ : Type} [DecidableEq Γ] (M : TM Q Γ) (c : Cfg Q Γ) : List Γ :=
  ((c.left.reverse ++ c.head :: c.right).reverse.dropWhile (fun a => a = M.blank)).reverse

/-- `M` computes `f` in time `p`. -/
def ComputesInTime {Q : Type} [DecidableEq Q] (M : TM Q Bool) (f : List Bool → List Bool)
    (p : ℕ[X]) : Prop :=
  ∀ x : List Bool, M.haltsWithin x (p.eval x.length) ∧
    readout M (M.run (p.eval x.length) (M.init x)) = f x

/-- Poly-time computable string functions, with finite state/alphabet count. -/
def PolyComputable (f : List Bool → List Bool) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (M : TM Q Bool) (p : ℕ[X]),
    ComputesInTime M f p

/-- Polynomial-time many-one reduction. -/
def Reduces (A B : Language) : Prop :=
  ∃ f : List Bool → List Bool, PolyComputable f ∧ ∀ x : List Bool, x ∈ A ↔ f x ∈ B

/-- `L` is hard for the class `C`. -/
def Hard (C : Set Language) (L : Language) : Prop := ∀ A ∈ C, Reduces A L

/-- `L` is complete for the class `C`. -/
def Complete (C : Set Language) (L : Language) : Prop := L ∈ C ∧ Hard C L

/-! ## 4. What the padding gives, proved -/

/-- `L ≤_p padded L m`, assuming the padding map is poly-time computable. -/
theorem pad_reduces {L : Language} {m : ℕ} (h : PolyComputable (fun x => pad x m)) :
    Reduces L (padded L m) := by
  refine ⟨fun x => pad x m, h, ?_⟩
  intro x
  exact (pad_mem_padded_iff).symm

/-- `padded L m ≤_p L`, assuming the matching decoder is poly-time computable and `L` has
a non-member to send malformed strings to. -/
theorem unpadM_reduces {L : Language} {m : ℕ} {z : List Bool}
    (h : PolyComputable (unpadM m z)) (hz : z ∉ L) :
    Reduces (padded L m) L := by
  refine ⟨unpadM m z, h, ?_⟩
  intro w
  constructor
  · -- `unpadM m z w ∈ L` when `w ∈ padded L m`
    intro hw
    obtain ⟨x, hx, rfl⟩ := hw
    show unpadM m z (pad x m) ∈ L
    unfold unpadM
    rw [unpad_pad]
    simp [hx]
  · -- `w ∈ padded L m` when `unpadM m z w ∈ L`
    intro hw
    exact mem_padded_of_unpadM hw hz

/-- **Padding is invertible for `P`**: if `padded L m ∈ P` then `L ∈ P`, given that `P` is
closed under poly-time reductions. -/
theorem padded_P_imp (hclosed : ∀ {A B : Language}, Reduces A B → B ∈ P → A ∈ P)
    {L : Language} {m : ℕ} (h : PolyComputable (fun x => pad x m))
    (hp : padded L m ∈ P) : L ∈ P :=
  hclosed (pad_reduces h) hp

/-- **Completeness transfers backwards along a reduction**: if `padded L m` is
`NP`-complete and reduces to `L`, then `L` is `NP`-complete. -/
theorem complete_transfer (htrans : ∀ {A B C : Language}, Reduces A B → Reduces B C → Reduces A C)
    {L : Language} {m : ℕ} (hL : L ∈ NP) (hcomp : Complete NP (padded L m))
    (hr : Reduces (padded L m) L) : Complete NP L :=
  ⟨hL, fun A hA => htrans (hcomp.2 A hA) hr⟩

/-- Consequently, if `L` is not complete then the padded language is not complete. -/
theorem not_complete_padded (htrans : ∀ {A B C : Language}, Reduces A B → Reduces B C → Reduces A C)
    {L : Language} {m : ℕ} (hL : L ∈ NP) (hnc : ¬ Complete NP L)
    (hr : Reduces (padded L m) L) : ¬ Complete NP (padded L m) :=
  fun hcomp => hnc (complete_transfer htrans hL hcomp hr)

/-! ## 5. The obligation that is *not* discharged here -/

/-- The "least `m`" step of the lazy diagonalisation is legitimate classically: any
inhabited predicate on `ℕ` has a least witness.  What is *not* proved here is that the
Ladner predicate is inhabited (that is the diagonalisation itself). -/
theorem exists_minimal {P : ℕ → Prop} (h : ∃ m, P m) : ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun k hk => Nat.find_min h hk⟩

/-- Machine-level facts a full Ladner formalisation must supply (each is a concrete TM
construction; stated, not assumed as an axiom). -/
def MachineObligations : Prop :=
  (∀ m : ℕ, PolyComputable (fun x => pad x m)) ∧
  (∀ (m : ℕ) (z : List Bool), PolyComputable (unpadM m z)) ∧
  (∀ {A B : Language}, Reduces A B → B ∈ P → A ∈ P) ∧
  (∀ {A B C : Language}, Reduces A B → Reduces B C → Reduces A C) ∧
  (∀ {L : Language}, L ∈ NP → ∀ m : ℕ, padded L m ∈ NP)

/-- **The diagonalisation step**, isolated.  Ladner's construction produces, for every
`L ∈ NP \ P`, a padded variant `L' = padded L m` (with `m` chosen lazily against the
`m`-th poly-time machine) that stays outside `P` and is not `NP`-complete. -/
def LadnerStep : Prop :=
  ∀ L : Language, L ∈ NP → L ∉ P →
    ∃ L' : Language, L' ∈ NP ∧ L' ∉ P ∧ ¬ Complete NP L'

/-- `P ≠ NP` yields a language in `NP \ P`. -/
theorem exists_np_not_p (h : P ≠ NP) : ∃ L : Language, L ∈ NP ∧ L ∉ P := by
  by_contra hc
  have hsub : NP ⊆ P := by
    intro L hL
    by_contra hP
    exact hc ⟨L, hL, hP⟩
  exact h (Set.Subset.antisymm P_subset_NP hsub)

/-- **Ladner's theorem**, modulo the isolated construction. -/
theorem ladner_of_step (hstep : LadnerStep) (h : P ≠ NP) :
    ∃ L' : Language, L' ∈ NP ∧ L' ∉ P ∧ ¬ Complete NP L' := by
  obtain ⟨L, hNP, hP⟩ := exists_np_not_p h
  exact hstep L hNP hP

/-! ## 6. A concrete (non-trivial) instance -/

/-- Demo language: the single 2-bit word `[true, false]`. -/
def Ldemo : Language := {w | w = [true, false]}

-- `|pad [true,false] 2| = 2*2 + 2 + 3^2 = 15`
example : (pad [true, false] 2).length = 15 := by decide
-- the exponent is recovered exactly
example : unpad (pad [true, false] 2) = some ([true, false], 9) := by decide
example : unpadF (pad [true, false] 2) = [true, false] := by decide
-- membership: the padded word is in, a *different* word of the same length is not
example : pad [true, false] 2 ∈ padded Ldemo 2 := pad_mem_padded rfl
example : pad [true, true] 2 ∉ padded Ldemo 2 := by
  rintro ⟨x, hx, hpad⟩
  have hx' : x = [true, false] := hx
  subst hx'
  have h2 : ([true, true] : List Bool) = [true, false] := pad_inj hpad
  simp at h2

-- `|pad [true,true,false] 3| = 2*3 + 2 + 4^3 = 72`
#eval (pad [true, false] 2).length      -- 15
#eval unpad (pad [true, false] 2)       -- some ([true, false], 9)
#eval (pad [true, true, false] 3).length  -- 72
#eval unpadF (pad [true, true, false] 3)  -- [true, true, false]
#eval unpadM 2 [] (pad [true, false] 2)   -- [true, false]
#eval unpadM 3 [] (pad [true, false] 2)   -- []  (wrong exponent ⇒ default)

end Ladner
end PvsNP
