/-
  §R32b 深度 3（clause 宽 ≤ 2）PARITY 的显式一般构造：块 bit + 奇重子集 DNF。
  项数 2^(⌈n/2⌉-1)（n=2..8: 1,2,2,4,4,8,8）。上界构造，不是下界。
-/
import PvsNP.ShortClause
import PvsNP.ParityDnf
import Mathlib.Data.List.Sublists
import Mathlib.Tactic
open scoped BigOperators
open PvsNP.ShortClause PvsNP.ParityDnf
open List
namespace PvsNP.Parity3Construct
/-- 块数：blk 0=0, blk 1=1, blk (n+2)=blk n+1（即 ⌈n/2⌉）。 -/
@[reducible] def blk : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => blk n + 1
lemma two_mul_le : ∀ n : ℕ, 2 * blk n ≤ n + 1
  | 0 => by simp [blk]
  | 1 => by simp [blk]
  | n + 2 => by have := two_mul_le n; simp only [blk]; omega
lemma two_mul_lt : ∀ (n : ℕ) (i : Fin (blk n)), 2 * (i : ℕ) < n
  | 0, i => by exact absurd i.isLt (by simp [blk])
  | 1, i => by have := i.isLt; unfold blk at this; omega
  | n + 2, i => by
      have hb := two_mul_le n
      by_cases h : (i : ℕ) < blk n
      · have hlt := two_mul_lt n ⟨i.val, h⟩; omega
      · have hi : (i : ℕ) = blk n := by have := i.isLt; simp only [blk] at this; omega
        omega
lemma two_mul_lt_of {n i : ℕ} (h : 2 * i + 1 < n) : 2 * i < n := by omega
/-- 块 bit：成对块取「两变量不等」，单变量块取该变量。 -/
def bv {n : ℕ} (x : Fin n → Bool) (i : Fin (blk n)) : Bool :=
  if h : 2 * (i : ℕ) + 1 < n then
    (x ⟨2 * (i : ℕ), two_mul_lt_of h⟩ != x ⟨2 * (i : ℕ) + 1, h⟩)
  else x ⟨2 * (i : ℕ), two_mul_lt n i⟩
/-- 去掉前两个变量后的尾函数。 -/
def tl {n : ℕ} (x : Fin (n + 2) → Bool) : Fin n → Bool := fun j => x ⟨j.val + 2, by omega⟩
/-- 一个块的条件：成对块 2 个宽 2 clause，单变量块 1 个宽 1 clause。 -/
def clauseBlock (n : ℕ) (i : Fin (blk n)) (v : Bool) : List (Clause n) :=
  if h : 2 * (i : ℕ) + 1 < n then
    cond v
      [ [ (⟨2 * (i : ℕ), two_mul_lt_of h⟩, true),  (⟨2 * (i : ℕ) + 1, h⟩, true) ],
        [ (⟨2 * (i : ℕ), two_mul_lt_of h⟩, false), (⟨2 * (i : ℕ) + 1, h⟩, false) ] ]
      [ [ (⟨2 * (i : ℕ), two_mul_lt_of h⟩, false), (⟨2 * (i : ℕ) + 1, h⟩, true) ],
        [ (⟨2 * (i : ℕ), two_mul_lt_of h⟩, true),  (⟨2 * (i : ℕ) + 1, h⟩, false) ] ]
  else [ [ (⟨2 * (i : ℕ), two_mul_lt n i⟩, v) ] ]
/-- 项：每块要求块 bit 等于 `i ∈ S`。 -/
def termFor (n : ℕ) (S : List (Fin (blk n))) : Term3 n :=
  (List.finRange (blk n)).flatMap (fun i => clauseBlock n i (decide (i ∈ S)))
/-- 全体奇重块子集对应的项之析取。 -/
def parity3Gen (n : ℕ) : DNF3 n :=
  ((List.finRange (blk n)).sublists.filter (fun S => S.length % 2 = 1)).map (termFor n)
/-- 真实块 bit 为 1 的块集合。 -/
def trueList {n : ℕ} (x : Fin n → Bool) : List (Fin (blk n)) :=
  (List.finRange (blk n)).filter (fun i => bv x i)
lemma clauseBlock_all {n : ℕ} (x : Fin n → Bool) (i : Fin (blk n)) (v : Bool) :
    (clauseBlock n i v).all (clauseEval x) = (bv x i == v) := by
  unfold clauseBlock bv
  split
  · rename_i h
    cases v
    · cases hA : x ⟨2 * (i : ℕ), two_mul_lt_of h⟩ <;>
      cases hB : x ⟨2 * (i : ℕ) + 1, h⟩ <;>
      simp [clauseEval, PvsNP.ShortClause.litEval, hA, hB]
    · cases hA : x ⟨2 * (i : ℕ), two_mul_lt_of h⟩ <;>
      cases hB : x ⟨2 * (i : ℕ) + 1, h⟩ <;>
      simp [clauseEval, PvsNP.ShortClause.litEval, hA, hB]
  · rename_i h
    cases v <;> simp [clauseEval, PvsNP.ShortClause.litEval]
lemma termFor_eval {n : ℕ} (x : Fin n → Bool) (S : List (Fin (blk n))) :
    term3Eval x (termFor n S)
      = (List.finRange (blk n)).all (fun i => bv x i == decide (i ∈ S)) := by
  unfold term3Eval termFor
  rw [List.all_flatMap]
  apply all_congr_mem
  intro i _
  exact clauseBlock_all x i (decide (i ∈ S))
/-- `S <+ L` 且 `L` 无重复 ⇒ `L.filter (· ∈ S) = S`。 -/
lemma filter_mem_eq_of_sublist {α : Type*} [DecidableEq α] {S L : List α}
    (h : S <+ L) (hl : L.Nodup) : L.filter (fun a => a ∈ S) = S := by
  induction L generalizing S with
  | nil => cases h with | slnil => rfl
  | cons a t ih =>
      rw [List.sublist_cons_iff] at h
      have ht : t.Nodup := hl.of_cons
      have ha : a ∉ t := (List.nodup_cons.mp hl).1
      rcases h with h | ⟨r, rfl, hr⟩
      · have haS : a ∉ S := fun haS => ha (h.subset haS)
        rw [List.filter_cons_of_neg (by simp [haS])]
        exact ih h ht
      · rw [List.filter_cons_of_pos (by simp)]
        have hfil : t.filter (fun x => x ∈ (a :: r)) = t.filter (fun x => x ∈ r) := by
          apply List.filter_congr
          intro x hx
          have hxa : x ≠ a := fun h => ha (h ▸ hx)
          simp [hxa]
        rw [hfil, ih hr ht]
lemma trueList_sublist {n : ℕ} (x : Fin n → Bool) :
    trueList x <+ List.finRange (blk n) := List.filter_sublist
/-- `parity3Gen` 的求值 = 子集族上的 any。 -/
lemma parity3Gen_eval {n : ℕ} (x : Fin n → Bool) :
    dnf3Eval x (parity3Gen n)
      = ((List.finRange (blk n)).sublists.filter (fun S => S.length % 2 = 1)).any
          (fun S => term3Eval x (termFor n S)) := by
  unfold parity3Gen dnf3Eval
  rw [List.any_map]
  simp only [Function.comp_def]
/-- **核心语义**：输出 true ⇔ 真实块 bit 的 1 个数为奇数。 -/
theorem parity3Gen_spec {n : ℕ} (x : Fin n → Bool) :
    dnf3Eval x (parity3Gen n) = true ↔ (trueList x).length % 2 = 1 := by
  rw [parity3Gen_eval, List.any_eq_true]
  constructor
  · rintro ⟨S, hS, hT⟩
    rw [List.mem_filter] at hS
    obtain ⟨hSsub, hodd⟩ := hS
    have hS' : S <+ List.finRange (blk n) := List.mem_sublists.mp hSsub
    have hodd' : S.length % 2 = 1 := by simpa using hodd
    have hTall : (List.finRange (blk n)).all (fun i => bv x i == decide (i ∈ S)) = true := by
      rw [← termFor_eval]; exact hT
    rw [List.all_eq_true] at hTall
    have hpoint : ∀ i ∈ List.finRange (blk n), decide (i ∈ S) = bv x i := by
      intro i hi
      have h := hTall i hi
      rw [beq_iff_eq] at h
      exact h.symm
    have hlen : S.length = (trueList x).length := by
      have hfl := filter_mem_eq_of_sublist hS' (List.nodup_finRange (blk n))
      calc S.length = (List.filter (fun i => decide (i ∈ S)) (List.finRange (blk n))).length := by
              rw [hfl]
           _ = (List.filter (fun i => bv x i) (List.finRange (blk n))).length := by
              rw [List.filter_congr hpoint]
    rw [hlen] at hodd'
    exact hodd'
  · intro hodd
    refine ⟨trueList x, ?_, ?_⟩
    · rw [List.mem_filter]
      exact ⟨List.mem_sublists.mpr (trueList_sublist x), by simpa using hodd⟩
    · rw [termFor_eval, List.all_eq_true]
      intro i hi
      rw [beq_iff_eq]
      by_cases hb : bv x i <;> simp [trueList, List.mem_filter, hi, hb]
lemma sum_map_one : ∀ {α : Type*} (L : List α), (L.map (fun _ => (1 : ℕ))).sum = L.length
  | _, [] => rfl
  | _, _ :: t => by simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_one t]; omega
lemma sublists_odd_count {α : Type*} (l : List α) :
    (l.sublists.filter (fun s => s.length % 2 = 1)).length = 2 ^ l.length / 2 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sublists_cons, List.bind_eq_flatMap, List.filter_flatMap, List.length_flatMap]
    have h1 : ∀ x ∈ t.sublists,
        (List.filter (fun s => s.length % 2 = 1) [x, a :: x]).length = 1 := by
      intro x _
      rcases Nat.mod_two_eq_zero_or_one x.length with h | h
      · have h2 : (x.length + 1) % 2 = 1 := by omega
        simp [h, h2]
      · have h2 : (x.length + 1) % 2 ≠ 1 := by omega
        simp [h, h2]
    have hmap : List.map (fun x =>
        (List.filter (fun s => s.length % 2 = 1) [x, a :: x]).length) t.sublists
        = List.map (fun _ => 1) t.sublists := by
      apply List.map_congr_left
      intro x hx; exact h1 x hx
    rw [hmap, sum_map_one, List.length_sublists, List.length_cons, pow_succ]
    exact (Nat.mul_div_cancel (2 ^ t.length) (by norm_num)).symm
/-- **`parity3Gen_terms`**：项数 = `2 ^ (blk n) / 2`。 -/
theorem parity3Gen_terms (n : ℕ) :
    (parity3Gen n).length = 2 ^ (blk n) / 2 := by
  unfold parity3Gen
  rw [List.length_map, sublists_odd_count, List.length_finRange]
lemma clauseBlock_width {n : ℕ} (i : Fin (blk n)) (v : Bool) :
    ∀ c ∈ clauseBlock n i v, c.length ≤ 2 := by
  intro c hc
  have hall : (clauseBlock n i v).all (fun c => c.length ≤ 2) = true := by
    unfold clauseBlock
    split <;> cases v <;> rfl
  simpa using List.all_eq_true.mp hall c hc
lemma termFor_width {n : ℕ} (S : List (Fin (blk n))) :
    ∀ c ∈ termFor n S, c.length ≤ 2 := by
  intro c hc
  unfold termFor at hc
  rw [List.mem_flatMap] at hc
  obtain ⟨i, _, hci⟩ := hc
  exact clauseBlock_width i (decide (i ∈ S)) c hci
/-- **`parity3Gen_width`**：每个 clause 宽 ≤ 2。 -/
theorem parity3Gen_width (n : ℕ) :
    ∀ T ∈ parity3Gen n, ∀ c ∈ T, c.length ≤ 2 := by
  intro T hT c hc
  unfold parity3Gen at hT
  rw [List.mem_map] at hT
  obtain ⟨S, _, rfl⟩ := hT
  exact termFor_width S c hc
lemma psum_peel (n : ℕ) (x : Fin (n + 2) → Bool) :
    psum x = (if x 0 then (1 : ZMod 2) else 0) + (if x 1 then (1 : ZMod 2) else 0)
      + psum (tl x) := by
  unfold psum
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h1 : (fun i : Fin n => (if x i.succ.succ = true then (1 : ZMod 2) else 0))
      = (fun i : Fin n => (if tl x i = true then (1 : ZMod 2) else 0)) := by
    funext i; rfl
  rw [h1]
  have h2 : x (Fin.succ 0) = x 1 := rfl
  rw [h2]
  abel
lemma bv_zero {n : ℕ} (x : Fin (n + 2) → Bool) :
    bv x (0 : Fin (blk (n + 2))) = (x 0 != x 1) := by
  unfold bv
  have h : 2 * ((0 : Fin (blk (n + 2))) : ℕ) + 1 < n + 2 := by simp
  simp only [h, dite_true]
  congr 2 <;> simp
lemma bv_succ {n : ℕ} (x : Fin (n + 2) → Bool) (i : Fin (blk n)) :
    bv x ⟨i.val + 1, by simp only [blk]; omega⟩ = bv (tl x) i := by
  unfold bv tl
  by_cases h : 2 * (i : ℕ) + 1 < n
  · have h2 : 2 * ((⟨i.val + 1, by simp only [blk]; omega⟩ : Fin (blk (n + 2))) : ℕ)
        + 1 < n + 2 := by simp only [Fin.val_mk]; omega
    simp only [h, h2, dite_true]
    congr 2 <;> simp
  · have h2 : ¬ 2 * ((⟨i.val + 1, by simp only [blk]; omega⟩ : Fin (blk (n + 2))) : ℕ)
        + 1 < n + 2 := by simp only [Fin.val_mk]; omega
    simp only [h, h2, dite_false]
    congr 2 <;> simp
lemma cnt_peel (n : ℕ) (x : Fin (n + 2) → Bool) :
    (trueList x).length = (if x 0 != x 1 then 1 else 0) + (trueList (tl x)).length := by
  unfold trueList
  change ((List.finRange (blk n + 1)).filter (fun i => bv x i)).length = _
  rw [List.finRange_succ, List.filter_cons]
  have h0 : bv x (0 : Fin (blk (n + 2))) = (x 0 != x 1) := bv_zero x
  have hcomp : (fun i => bv x (Fin.succ i)) = (fun i => bv (tl x) i) := by
    funext i; exact bv_succ x i
  rw [h0, List.filter_map]
  simp only [Function.comp_def] at *
  rw [hcomp]
  split
  · simp only [List.length_cons, List.length_map]; omega
  · simp only [List.length_map]; omega
/-- 归纳桥：`psum x` = 块 bit 的 1 个数（ZMod 2）。 -/
lemma psum_eq_cnt : ∀ (n : ℕ) (x : Fin n → Bool),
    psum x = ((trueList x).length : ZMod 2)
  | 0, x => by
      have h : trueList x = [] := by unfold trueList; simp [blk]
      simp [psum, h]
  | 1, x => by
      have hp : psum x = (if x 0 then (1 : ZMod 2) else 0) := by
        unfold psum; rw [Fin.sum_univ_one]
      have h : trueList x = (if x 0 then [0] else []) := by
        unfold trueList
        simp only [blk, List.finRange_succ, List.filter_cons, List.map_nil, List.filter_nil]
        have hb : bv x (0 : Fin 1) = x 0 := by unfold bv; simp
        rw [hb]
        by_cases hx : x 0 <;> simp [hx]
      rw [h, hp]
      by_cases hx : x 0 <;> simp [hx]
  | n + 2, x => by
      rw [psum_peel, cnt_peel, psum_eq_cnt n (tl x)]
      push_cast
      have hb : (if x 0 then (1 : ZMod 2) else 0) + (if x 1 then (1 : ZMod 2) else 0)
          = (if x 0 != x 1 then (1 : ZMod 2) else 0) := by
        cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1] <;> exact ZMod.natCast_self 2
      rw [hb]
/-- **`parity` 与块 bit 奇偶的桥**。 -/
theorem parity_iff_cnt (n : ℕ) (x : Fin n → Bool) :
    parity x = true ↔ (trueList x).length % 2 = 1 := by
  have hp := psum_eq_cnt n x
  have hc : ((trueList x).length : ZMod 2) = 1 ↔ (trueList x).length % 2 = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
  rw [parity]
  show (psum x == 1) = true ↔ _
  rw [beq_iff_eq, hp]
  exact hc
/-- **`parity3Gen_computes`**：一般 n，全部输入上 `dnf3Eval = parity`。 -/
theorem parity3Gen_computes (n : ℕ) (x : Fin n → Bool) :
    dnf3Eval x (parity3Gen n) = parity x := by
  have h1 := parity3Gen_spec x
  have h2 := parity_iff_cnt n x
  have hiff : (dnf3Eval x (parity3Gen n) = true) ↔ (parity x = true) := by
    rw [h1]; exact h2.symm
  cases hd : dnf3Eval x (parity3Gen n) <;> cases hp : parity x <;> simp_all
/-- n = 2..8 的真实项数（与公式全部吻合）。 -/
def growth_table : List (ℕ × ℕ) :=
  (List.range 7).map (fun k => (k + 2, (parity3Gen (k + 2)).length))
#eval growth_table
/-- n = 4,6,8：深度 2 的 `2^(n-1)` 项是构造项数的 4/8/16 倍。 -/
theorem depth2_vs_depth3 :
    (parity3Gen 4).length = 2 ∧ (parity3Gen 6).length = 4 ∧ (parity3Gen 8).length = 8 ∧
    2 ^ (4 - 1) = 4 * (parity3Gen 4).length ∧
    2 ^ (6 - 1) = 8 * (parity3Gen 6).length ∧
    2 ^ (8 - 1) = 16 * (parity3Gen 8).length := by
  decide
/-
  这是**上界**构造：给出 2^(⌈n/2⌉-1) 项、深度 3、宽 ≤ 2 的 PARITY 公式，
  推翻「宽 2 深度 3 算 PARITY 需 ≥ 2^(n-1) 项」这一全称命题；**不是下界**，
  不涉及开关引理、电路规模或复杂度类分离。项数公式是构造算出的，不是最小性；
  已知最小 n=2..5 为 1,2,2,4，与本构造一致；n ≥ 6 的最小性未证。
-/
#print axioms parity3Gen_computes
#print axioms depth2_vs_depth3
end PvsNP.Parity3Construct
