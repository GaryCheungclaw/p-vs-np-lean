import PvsNP.Relativization

/-!
# The query-count ledger: how many oracle queries can `t` steps make?

Every later argument of the form "the two oracles agree ⇒ the machines behave the same"
must answer one question: **in a run of `t` steps, on how many distinct strings can the
oracle actually be queried?** The answer is `≤ t` — because a run of `t` steps walks a single
path through the query tree, and a path has at most `t` nodes.

Two counts have to be kept apart, and the card's phrasing conflates them:

* **queries on one path** (`t.asked O`, or the path length `t.depth`): at most `t`.
* **`.ask` nodes in the whole tree** (`t.askCount`, summing over *both* branches): at most
  `2 ^ t - 1`. This is **not** ≤ `t`; e.g. two consecutive asks give `askCount = 3 > 2`.
  Only the path count is the right notion for "how many points is the oracle inspected on".

Delivered:

* `QTree.askCount` — number of `.ask` nodes in the whole tree (both branches).
* `askCount_unfold_le` — the true bound, `askCount + 1 ≤ 2 ^ t` (the literal `≤ t` of the
  card is false; see above).
* `QTree.queries` / `asked_subset_queries` / `card_asked_le_askCount` — the strings queried on
  any path are among the tree's ask labels, so distinct queries ≤ `askCount`.
* `distinct_queries_le` — **the headline**: at most `t` distinct strings are queried in a
  `t`-step run (via `depth ≤ t`, the honest path bound).

**This is all that "the oracle is only inspected on polynomially many points" means in AW.**
It is a counting statement about one finite run — *not* a complexity-class theorem. Turning
`t` into `poly(n)` is a separate, later statement about a time-bound function.
-/

namespace PvsNP

namespace QTree

/-- Number of `.ask` nodes in the tree. Note: this counts **both** branches, so it is an
exponential quantity in the run length, not a linear one. For "queries on one run" use
`depth` (already in `QueryDiag`) or `(t.asked O).length`. -/
def askCount : QTree → ℕ
  | .ret _ => 0
  | .ask _ k => askCount (k false) + askCount (k true) + 1

/-- All strings that appear at some `.ask` node of the tree, regardless of which branch an
oracle would take. This over-approximates `asked O` for every oracle `O`. -/
def queries : QTree → List (List Bool)
  | .ret _ => []
  | .ask y k => y :: (queries (k false) ++ queries (k true))

/-- The total number of listed strings equals the number of `.ask` nodes. -/
theorem length_queries (t : QTree) : t.queries.length = t.askCount := by
  induction t with
  | ret b => rfl
  | ask y k ih =>
    simp [queries, askCount, ih false, ih true]

/-- Any string queried on a path followed by some oracle occurs somewhere in the tree. -/
theorem asked_subset_queries (t : QTree) (O : List Bool → Bool) :
    ∀ y ∈ t.asked O, y ∈ t.queries := by
  induction t with
  | ret b => intro y hy; simp [asked] at hy
  | ask y k ih =>
    intro z hz
    simp only [asked, List.mem_cons] at hz
    rcases hz with rfl | hz
    · simp [queries]
    · cases hb : O y
      · simp only [hb] at hz
        simp only [queries, List.mem_cons]
        exact Or.inr (List.mem_append_left _ (ih false z hz))
      · simp only [hb] at hz
        simp only [queries, List.mem_cons]
        exact Or.inr (List.mem_append_right _ (ih true z hz))

/-- **§2 (structural form).** The number of *distinct* strings queried along any path is at
most the number of `.ask` nodes in the whole tree. (The sharp version, `≤ t`, is
`OTM.distinct_queries_le` below.) -/
theorem card_asked_le_askCount (t : QTree) (O : List Bool → Bool) :
    (t.asked O).toFinset.card ≤ t.askCount := by
  calc (t.asked O).toFinset.card
      ≤ t.queries.toFinset.card := by
        apply Finset.card_le_card
        intro z hz
        simp only [List.mem_toFinset] at hz ⊢
        exact asked_subset_queries t O z hz
    _ ≤ t.queries.length := List.toFinset_card_le t.queries
    _ = t.askCount := length_queries t

end QTree

namespace OTM

variable {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)

/-- **§1.** A `t`-step unfolding has at most `2 ^ t - 1` ask nodes in total (over both
branches). Stated additively as `askCount + 1 ≤ 2 ^ t` to keep the arithmetic clean.

⚠️ The card asked for `askCount ≤ t`; that is **false** for the total node count — two
consecutive asks already give `3 > 2`. The true linear bound is on the *path* count:
`(M.unfold t c).depth ≤ t` (`unfold_depth`), and with it the distinct-query bound
`distinct_queries_le`. -/
theorem askCount_unfold_le (t : ℕ) (c : OCfg Q Γ) : (M.unfold t c).askCount + 1 ≤ 2 ^ t := by
  induction t generalizing c with
  | zero => simp [unfold, QTree.askCount]
  | succ t ih =>
    have hp : 0 < 2 ^ t := pow_pos (by norm_num : (0:ℕ) < 2) t
    unfold unfold
    split_ifs
    · simp only [QTree.askCount, Nat.pow_succ]; omega
    · have h1 := ih (M.answer c false)
      have h2 := ih (M.answer c true)
      simp only [QTree.askCount, Nat.pow_succ]
      omega
    · have := ih (M.plain c)
      simp only [Nat.pow_succ]
      omega

/-- **§3 (headline).** In a `t`-step run, at most `t` *distinct* strings are ever queried.

This is the entire content of the AW statement "an oracle is only inspected on polynomially
many points": a counting fact about one finite run. The `poly(n)` reading only appears after
substituting a polynomial time bound `t = t(n)`; this theorem itself says nothing about
complexity classes. -/
theorem distinct_queries_le (O : List Bool → Bool) (t : ℕ) (c : OCfg Q Γ) :
    ((M.unfold t c).asked O).toFinset.card ≤ t :=
  calc ((M.unfold t c).asked O).toFinset.card
      ≤ ((M.unfold t c).asked O).length := List.toFinset_card_le _
    _ ≤ (M.unfold t c).depth := QTree.length_asked_le _ O
    _ ≤ t := M.unfold_depth t c

end OTM

end PvsNP
