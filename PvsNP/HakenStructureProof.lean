/-
  PvsNP/HakenStructureProof.lean — 证掉接口 4 `ResolutionWidth.HakenStructureLemma`
  `HakenStructureLemma`：`∀ n ≥ 2, ∃ ρ, Unsatisfiable (php n|ρ) ∧ |php n|ρ| < |php n|`。
  本文件给出显式见证 `ρ = ρS (n-1)`（`HakenStructRestrict` 的结构限制：留 `n` 只鸽子、
  `n-1` 个洞，其余钉掉），并证明三件事：
  §1  一般 `n` 的 `php n` 子句数解析式：`2·|php n| = (n+1)(n²+2)`（鸽句 `n+1` 条、
      洞句 `n·C(n+1,2)` 条；三角和用 `gauss` 消除除法）。
  §2  `|php k|` 对 `k` 严格单调（`k<n ⇒ |php k|<|php n|`，两次乘 2 后线性比较）。
  §3  **结构限制把 `php n` 逐字化成 `php k`**：`restrictCNF (ρS k) (php n) = php k`
      （`k≤n`）。鸽句 `p≤k` 逐字保留、`p>k` 被满足丢弃；洞句仅 `h<k ∧ a,b≤k` 保留，
      恰是 `php k` 的洞句，且顺序一致（`rest`/`inner` 的 filterMap 分派）。
  §4  主定理：`ρ := ρS (n-1)`。不可满足由 `restriction_preserves_unsat (php_unsat n)`；
      长度 `|php (n-1)| < |php n|` 由 §2。
  口径：`php`/`pigeonClause`/`holeClause` 沿用 `PHP.lean`；`ρS` 与结构读数（`pigeonClause_S_*`、
  `holeClause_S_*`、`filter_range_lt`）沿用 `HakenStructRestrict.lean`；`restrictCNF`/`killedB`
  与 `restriction_preserves_unsat` 沿用 `ResolutionRestriction.lean` / `ResolutionRestrictionLemma.lean`。
  零 `sorry` / 零 `admit` / 零新增 `axiom`；只写本文件。
-/
import PvsNP.HakenStructRestrict
import PvsNP.ResolutionRestrictionLemma
namespace PvsNP.HakenStructureProof
open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.ResolutionRestriction
open PvsNP.HakenStructRestrict
theorem innerCount_eq (n p : ℕ) (hp : p ≤ n) :
    ((List.range (n+1)).filter (fun q => decide (p < q))).length = n - p := by
  induction n with
  | zero =>
      have hp0 : p = 0 := by omega
      subst hp0; simp
  | succ n ih =>
      have hstep : List.range (Nat.succ n + 1) = List.range (n + 1) ++ [n + 1] := by
        rw [show Nat.succ n + 1 = (n + 1) + 1 by rfl, List.range_succ]
      rw [hstep, List.filter_append, List.length_append]
      by_cases hpn : p ≤ n
      · have ihv : (List.filter (fun q => decide (p < q)) (List.range (n + 1))).length = n - p := ih hpn
        rw [ihv]
        have hlast : (List.filter (fun q => decide (p < q)) [n + 1]).length = 1 := by
          rw [List.filter_cons_of_pos (by simp; omega)]
          simp
        rw [hlast]; omega
      · have hp' : p = n + 1 := by omega
        subst hp'
        have hempty : List.filter (fun q => decide (n + 1 < q)) (List.range (n + 1)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro a ha
          rw [List.mem_range] at ha
          simp only [decide_eq_true_eq]
          omega
        rw [hempty]
        simp
def innerLen (n : ℕ) : ℕ :=
  ((List.range (n+1)).map (fun p =>
    ((List.range (n+1)).filter (fun q => decide (p < q))).length)).sum
theorem innerLen_eq_sum (n : ℕ) :
    innerLen n = ((List.range (n+1)).map (fun p => n - p)).sum := by
  unfold innerLen
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [List.mem_range] at hp
  exact innerCount_eq n p (by omega)
theorem gauss (n : ℕ) :
    2 * ((List.range (n+1)).map (fun p => n - p)).sum = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h := List.sum_range_succ' (fun p => (n + 1) - p) (n + 1)
      rw [show Nat.succ n + 1 = (n + 1) + 1 by rfl]
      rw [h]
      have hsucc : (List.map (fun i => (n + 1) - i.succ) (List.range (n + 1)))
          = (List.map (fun i => n - i) (List.range (n + 1))) := by
        apply List.map_congr_left
        intro i _
        omega
      rw [hsucc]
      have hz : (n + 1) - 0 = n + 1 := by omega
      rw [hz]
      nlinarith [ih]
def holePart (n : ℕ) : CNF :=
  (List.range n).flatMap (fun h =>
    (List.range (n+1)).flatMap (fun p =>
      ((List.range (n+1)).filter (fun q => decide (p < q))).map (fun q => holeClause p q h)))
theorem php_eq_parts (n : ℕ) :
    php n = (List.range (n+1)).map (pigeonClause n) ++ holePart n := rfl
theorem pigeonPart_length (n : ℕ) :
    ((List.range (n+1)).map (pigeonClause n)).length = n + 1 := by
  rw [List.length_map, List.length_range]
theorem innerFlatLen (n h : ℕ) :
    ((List.range (n+1)).flatMap (fun p =>
      ((List.range (n+1)).filter (fun q => decide (p < q))).map (fun q => holeClause p q h))).length
      = innerLen n := by
  rw [List.length_flatMap]
  unfold innerLen
  congr 1
  apply List.map_congr_left
  intro p _
  rw [List.length_map]
theorem holePart_length (n : ℕ) : (holePart n).length = n * innerLen n := by
  unfold holePart
  rw [List.length_flatMap]
  have hmap : (List.map (fun h =>
        ((List.range (n+1)).flatMap (fun p =>
          ((List.range (n+1)).filter (fun q => decide (p < q))).map (fun q => holeClause p q h))).length)
        (List.range n))
      = List.map (fun _ => innerLen n) (List.range n) := by
    apply List.map_congr_left
    intro h _
    exact innerFlatLen n h
  rw [hmap, List.map_const', List.length_range, List.sum_replicate]
  simp
theorem php_length_twice (n : ℕ) :
    2 * (php n).length = (n + 1) * (n * n + 2) := by
  have hsplit : (php n).length = (n + 1) + n * innerLen n := by
    rw [php_eq_parts, List.length_append, pigeonPart_length, holePart_length]
  have hg : 2 * innerLen n = n * (n + 1) := by
    rw [innerLen_eq_sum]; exact gauss n
  rw [hsplit]
  nlinarith [hg]
theorem php_length_lt {k n : ℕ} (hkn : k < n) :
    (php k).length < (php n).length := by
  have hk := php_length_twice k
  have hn := php_length_twice n
  have hkey : (k+1)*(k*k+2) < (n+1)*(n*n+2) := by
    have h1 : k + 1 ≤ n := by omega
    have h2 : k*k + 2 ≤ n*n + 2 := by
      have hkk : k*k ≤ n*n := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hle : (k+1)*(k*k+2) ≤ n*(n*n+2) := Nat.mul_le_mul h1 h2
    have hlt : n*(n*n+2) < (n+1)*(n*n+2) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    omega
  omega
/-! F lemmas -/
def F (k : ℕ) (c : Clause) : Option Clause :=
  if killedB (ρS k) c then none else some (restrictClause (ρS k) c)
theorem restrictCNF_eq_filterMap_F (k : ℕ) (φ : CNF) :
    restrictCNF (ρS k) φ = φ.filterMap (F k) := rfl
theorem F_eq_none_of_killed {k : ℕ} {c : Clause} (h : ClauseKilled (ρS k) c) :
    F k c = none := by
  unfold F
  have hb : killedB (ρS k) c = true := (killedB_iff (ρS k) c).mpr h
  simp [hb]
theorem F_eq_some_of_notKilled {k : ℕ} {c : Clause} (h : ¬ ClauseKilled (ρS k) c) :
    F k c = some (restrictClause (ρS k) c) := by
  unfold F
  have hb : killedB (ρS k) c = false := by
    cases hh : killedB (ρS k) c with
    | false => rfl
    | true => exact absurd ((killedB_iff (ρS k) c).mp hh) h
  simp [hb]
theorem F_pigeon_le {n k p : ℕ} (hp : p ≤ k) (hk : k ≤ n) :
    F k (pigeonClause n p) = some (pigeonClause k p) := by
  rw [F_eq_some_of_notKilled (pigeonClause_S_notKilled hp), restrictClause_pigeonClause_S hp hk]
theorem F_pigeon_gt {n k p : ℕ} (hkp : k < p) (hpn : p < n + 1) :
    F k (pigeonClause n p) = none :=
  F_eq_none_of_killed (pigeonClause_S_killed hkp hpn)
theorem F_hole {k a b h : ℕ} (hab : a < b) :
    F k (holeClause a b h) =
      (if (h < k ∧ a ≤ k ∧ b ≤ k) then some (holeClause a b h) else none) := by
  by_cases hconj : h < k ∧ a ≤ k ∧ b ≤ k
  · rw [if_pos hconj]
    obtain ⟨hc, ha, hb⟩ := hconj
    rw [F_eq_some_of_notKilled (holeClause_S_notKilled ha hb hc),
        holeClause_S_unchanged ha hb hc]
  · rw [if_neg hconj,
        F_eq_none_of_killed (holeClause_S_killed hab (by omega))]
theorem filterMap_ite_some {α β : Type} {l : List α} {g : α → β} {cond : α → Prop}
    [DecidablePred cond] :
    l.filterMap (fun x => if cond x then some (g x) else none)
      = (l.filter (fun x => decide (cond x))).map g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.filterMap_cons]
      by_cases hc : cond a
      · rw [if_pos hc, List.filter_cons_of_pos (by simp [hc])]
        simp [ih]
      · rw [if_neg hc, List.filter_cons_of_neg (by simp [hc])]
        simp [ih]
theorem range_filter_le_eq (n k : ℕ) (hk : k ≤ n) :
    (List.range (n+1)).filter (fun p => decide (p ≤ k)) = List.range (k+1) := by
  rw [show (List.range (n+1)).filter (fun p => decide (p ≤ k))
        = (List.range (n+1)).filter (fun p => decide (p < k+1)) from by
      apply List.filter_congr
      intro p _
      simp only [decide_eq_decide]
      omega]
  exact filter_range_lt (k := k+1) (n := n+1) (by omega)
theorem pigeonPart_reduce {n k : ℕ} (hk : k ≤ n) :
    ((List.range (n+1)).map (pigeonClause n)).filterMap (F k)
      = (List.range (k+1)).map (pigeonClause k) := by
  rw [List.filterMap_map]
  change (List.range (n+1)).filterMap (fun p => F k (pigeonClause n p))
      = (List.range (k+1)).map (pigeonClause k)
  have hcongr : (List.range (n+1)).filterMap (fun p => F k (pigeonClause n p))
        = (List.range (n+1)).filterMap
            (fun p => if p ≤ k then some (pigeonClause k p) else none) := by
    apply List.filterMap_congr
    intro p hp
    rw [List.mem_range] at hp
    by_cases hpk : p ≤ k
    · rw [if_pos hpk]; exact F_pigeon_le hpk hk
    · rw [if_neg hpk]; exact F_pigeon_gt (by omega) hp
  rw [hcongr, filterMap_ite_some, range_filter_le_eq n k hk]
def rest (n p h : ℕ) : CNF :=
  ((List.range (n+1)).filter (fun q => decide (p < q))).map (fun q => holeClause p q h)
def inner (n h : ℕ) : CNF :=
  (List.range (n+1)).flatMap (fun p => rest n p h)
theorem holePart_eq (n : ℕ) : holePart n = (List.range n).flatMap (inner n) := rfl
theorem F_hole' {k a b h : ℕ} (hab : a < b) (hh : h < k) :
    F k (holeClause a b h) =
      (if (a ≤ k ∧ b ≤ k) then some (holeClause a b h) else none) := by
  rw [F_hole hab]
  simp only [hh, true_and]
theorem rest_reduce {n k p h : ℕ} (hh : h < k) (hk : k ≤ n) :
    (rest n p h).filterMap (F k) = (if p ≤ k then rest k p h else []) := by
  unfold rest
  rw [List.filterMap_map]
  change ((List.range (n+1)).filter (fun q => decide (p < q))).filterMap
      (fun q => F k (holeClause p q h))
    = (if p ≤ k then
        ((List.range (k+1)).filter (fun q => decide (p < q))).map (fun q => holeClause p q h)
       else [])
  have hcongr : ((List.range (n+1)).filter (fun q => decide (p < q))).filterMap
        (fun q => F k (holeClause p q h))
      = ((List.range (n+1)).filter (fun q => decide (p < q))).filterMap
        (fun q => if (p ≤ k ∧ q ≤ k) then some (holeClause p q h) else none) := by
    apply List.filterMap_congr
    intro q hq
    have hpq : p < q := by
      obtain ⟨_, hp2⟩ := List.mem_filter.mp hq
      simpa using hp2
    rw [F_hole' hpq hh]
  rw [hcongr]
  by_cases hpk : p ≤ k
  · rw [if_pos hpk]
    have hsimp : ((List.range (n+1)).filter (fun q => decide (p < q))).filterMap
          (fun q => if (p ≤ k ∧ q ≤ k) then some (holeClause p q h) else none)
        = ((List.range (n+1)).filter (fun q => decide (p < q))).filterMap
          (fun q => if (q ≤ k) then some (holeClause p q h) else none) := by
      apply List.filterMap_congr
      intro q _
      simp only [hpk, true_and]
    rw [hsimp, filterMap_ite_some]
    have hfl : (List.range (n+1)).filter (fun q => decide (q ≤ k) && decide (p < q))
        = (List.range (k+1)).filter (fun q => decide (p < q)) := by
      rw [List.filter_congr (p := fun q => decide (q ≤ k) && decide (p < q))
            (q := fun q => decide (p < q) && decide (q ≤ k)) (fun q _ => Bool.and_comm _ _)]
      rw [← List.filter_filter, range_filter_le_eq n k hk]
    rw [List.filter_filter, hfl]
  · rw [if_neg hpk]
    apply List.filterMap_eq_nil_iff.mpr
    intro q _
    rw [if_neg]
    omega
theorem flatMap_ite_nil {α β : Type} {l : List α} {g : α → List β} {cond : α → Prop}
    [DecidablePred cond] :
    l.flatMap (fun x => if cond x then g x else [])
      = (l.filter (fun x => decide (cond x))).flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.flatMap_cons]
      by_cases hc : cond a
      · rw [if_pos hc, List.filter_cons_of_pos (by simp [hc])]
        simp [ih]
      · rw [if_neg hc, List.filter_cons_of_neg (by simp [hc])]
        simp [ih]
theorem inner_reduce {n k h : ℕ} (hh : h < k) (hk : k ≤ n) :
    (inner n h).filterMap (F k) = inner k h := by
  unfold inner
  rw [List.filterMap_flatMap]
  have hcongr : ∀ p ∈ List.range (n+1),
      (rest n p h).filterMap (F k) = (if p ≤ k then rest k p h else []) := by
    intro p _
    exact rest_reduce hh hk
  rw [List.flatMap_congr hcongr, flatMap_ite_nil, range_filter_le_eq n k hk]
theorem inner_killed {n k h : ℕ} (hh : ¬ h < k) (_hk : k ≤ n) :
    (inner n h).filterMap (F k) = [] := by
  unfold inner
  rw [List.filterMap_flatMap]
  apply List.flatMap_eq_nil_iff.mpr
  intro p _
  unfold rest
  rw [List.filterMap_map]
  change ((List.range (n+1)).filter (fun q => decide (p < q))).filterMap
      (fun q => F k (holeClause p q h)) = []
  apply List.filterMap_eq_nil_iff.mpr
  intro q hq
  have hpq : p < q := by
    obtain ⟨_, hp2⟩ := List.mem_filter.mp hq
    simpa using hp2
  exact F_eq_none_of_killed (holeClause_S_killed hpq (Or.inl (by omega)))
theorem holePart_reduce {n k : ℕ} (hk : k ≤ n) :
    (holePart n).filterMap (F k) = holePart k := by
  rw [holePart_eq, List.filterMap_flatMap]
  have hcongr : ∀ h ∈ List.range n,
      (inner n h).filterMap (F k) = (if h < k then inner k h else []) := by
    intro h _
    by_cases hh : h < k
    · rw [if_pos hh]; exact inner_reduce hh hk
    · rw [if_neg hh]; exact inner_killed hh hk
  rw [List.flatMap_congr hcongr, flatMap_ite_nil, filter_range_lt hk, holePart_eq]
theorem restrictCNF_ρS_eq_php {n k : ℕ} (hk : k ≤ n) :
    restrictCNF (ρS k) (php n) = php k := by
  rw [php_eq_parts n, restrictCNF_eq_filterMap_F, List.filterMap_append,
      pigeonPart_reduce hk, holePart_reduce hk, ← php_eq_parts k]
open PvsNP.ResolutionRestrictionLemma (rw_restrictCNF_eq restriction_preserves_unsat)
theorem HakenStructureLemma_holds : PvsNP.ResolutionWidth.HakenStructureLemma := by
  intro n hn
  refine ⟨ρS (n - 1), ?_, ?_⟩
  · rw [rw_restrictCNF_eq]
    exact restriction_preserves_unsat (php_unsat n)
  · rw [rw_restrictCNF_eq, restrictCNF_ρS_eq_php (by omega)]
    exact php_length_lt (k := n - 1) (n := n) (by omega)
-- n = 8：残差 = |php 4| = 45，原公式 = 297
#eval (restrictCNF (ρS 4) (php 8)).length
#eval (php 8).length
#eval (php 4).length
example : (php 8).length = 297 := by
  have h := php_length_twice 8
  norm_num at h
  omega
example : (restrictCNF (ρS 4) (php 8)).length = 45 := by
  rw [restrictCNF_ρS_eq_php (by norm_num)]
  have h := php_length_twice 4
  norm_num at h
  omega
example : (restrictCNF (ρS 4) (php 8)).length < (php 8).length := by
  rw [restrictCNF_ρS_eq_php (by norm_num)]
  exact php_length_lt (by norm_num)
end PvsNP.HakenStructureProof
