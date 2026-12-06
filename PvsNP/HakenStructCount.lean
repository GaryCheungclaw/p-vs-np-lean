/-
  PvsNP/HakenStructCount.lean — 结构限制族的**真正 Haken 计数**（非 iid）

  与 `HakenWideSetCount` 的 iid 全限制族（每坐标独立三选一）不同，这里数的是
  **结构限制**族：选 `k+1` 只留鸽 `P ⊆ {0..n}`、`k` 个留洞 `H ⊆ {0..n-1}`，
  其余钉掉。族大小恰为 `C(n+1,k+1) · C(n,k)`。

  一条子句 `c`（变元集 `V = clauseVars c`）在结构限制 `(P,H)` 下的宽度，被它的
  「存活变元数」`survivor V (P,H) = #(V ∩ (P×H))` 上界控制（`width_restrict_le_survivor`）。
  于是「限制后宽度 ≥ W」蕴含「存活变元数 ≥ W」。坏集
  `badSet c W = {(P,H) ∈ family : W ≤ survivor V (P,H)}`。

  用**一次矩**（Markov）计数：`W·|badSet| ≤ Σ_{PH} survivor = |V|·C(n,k)·C(n-1,k-1)`，
  故 `|badSet c W| ≤ clauseWidth c · C(n,k)·C(n-1,k-1) / W`。

  令 `W = w`（证明宽度上界 `w`，对所有子句 `clauseWidth c ≤ w`），则逐子句坏集
  `|badSet c w| ≤ C(n,k)·C(n-1,k-1) =: B`。union bound：若
  `3·|π|·B < |family|`，则存在一条结构限制，把 π 的每条子句压到宽度 `< w`。
  阈值 `|π| < |family| / (3B) = C(n+1,k+1) / (3·C(n-1,k-1)) = (n+1)n / (3(k+1)k)`。

  ## 诚实条款

  * 本文件只交「一次矩 + union bound」的计数与阈值，**不给**完整 Haken 规模下界；
    要让 `W < w` 需要更细的计数（见文末「诚实障碍」：`W ≤ k` 时
    鸽子句对**所有**含鸽子的 (P,H) 都坏，阈值退化成 `(n+1)/(3(k+1)) < 1`）。
  * 结构限制 `ρPH` 只钉 `true/false`，不保证残余公式无空句 —— 那是
    `HakenStructRestrict.ρS` 的活；本文件只关心**宽度**，故取 `ρPH`（多余鸽子全钉 `false`）。
  * 零 `sorry` / 零 `admit` / 零新增 `axiom`；只读 import 两个既有文件，只写本文件。
-/
import PvsNP.HakenStructRestrict
import PvsNP.HakenTailBound

namespace PvsNP.HakenStructCount

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.ResolutionWidth (clauseVars clauseWidth)
open PvsNP.ResolutionRestriction (restrictClause mem_restrictClause)
open PvsNP.HakenMeasure (clausesOf clausesOf_length)

/-! ## §1 结构限制族与它的精确基数 -/

/-- 留鸽集合：`{0,…,n}` 的 `(k+1)`-子集。 -/
def pigeonSubsets (n k : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (n + 1)).powersetCard (k + 1)

/-- 留洞集合：`{0,…,n-1}` 的 `k`-子集。 -/
def holeSubsets (n k : ℕ) : Finset (Finset ℕ) :=
  (Finset.range n).powersetCard k

/-- 结构限制族：所有 `(P, H)` 对。 -/
def family (n k : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  pigeonSubsets n k ×ˢ holeSubsets n k

/-- **族大小**：`C(n+1,k+1) · C(n,k)`。 -/
theorem family_card (n k : ℕ) :
    (family n k).card = (n + 1).choose (k + 1) * n.choose k := by
  simp [family, pigeonSubsets, holeSubsets]

/-! ## §2 结构限制 `ρPH`：存活变元恰为 `P × H` 中的变元 -/

/-- 变元 `v`（解对 `(p,h)`）是否落在 `P × H` 里。 -/
abbrev hitVar (P H : Finset ℕ) (v : ℕ) : Prop :=
  (Nat.unpair v).1 ∈ P ∧ (Nat.unpair v).2 ∈ H

/-- 结构限制：`p ∈ P` 且 `h ∈ H` ⇒ 未赋值；其余一律 `some false`。
    （多余鸽子不钉 `true`，只为一件事：让「存活 ⇔ 落在 `P × H`」干净成立。） -/
def ρPH (P H : Finset ℕ) : PvsNP.Partial :=
  fun v =>
    if (Nat.unpair v).1 ∈ P then
      (if (Nat.unpair v).2 ∈ H then none else some false)
    else some false

/-- `ρPH` 在某变元上读 `none` ⇔ 该变元落在 `P × H`。 -/
theorem ρPH_none_iff {P H : Finset ℕ} {v : ℕ} :
    ρPH P H v = none ↔ hitVar P H v := by
  unfold ρPH hitVar
  by_cases hp : (Nat.unpair v).1 ∈ P
  · by_cases hh : (Nat.unpair v).2 ∈ H
    · simp [hp, hh]
    · simp [hp, hh]
  · simp [hp]

/-- 限制后的变元集落在「原变元集 ∩ (P×H)」里。 -/
theorem clauseVars_restrict_subset_filter (c : Clause) (P H : Finset ℕ) :
    clauseVars (restrictClause (ρPH P H) c) ⊆ (clauseVars c).filter (hitVar P H) := by
  intro v hv
  rw [clauseVars, List.mem_toFinset, List.mem_map] at hv
  obtain ⟨l, hl, rfl⟩ := hv
  rw [Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rw [clauseVars, List.mem_toFinset, List.mem_map]
    exact ⟨l, ((mem_restrictClause (ρPH P H) c l).mp hl).1, rfl⟩
  · exact ρPH_none_iff.mp ((mem_restrictClause (ρPH P H) c l).mp hl).2

/-- **宽度被存活变元数控制**：`clauseWidth (restrictClause ρPH c) ≤ #(V ∩ (P×H))`。 -/
theorem width_restrict_le_survivor (c : Clause) (P H : Finset ℕ) :
    clauseWidth (restrictClause (ρPH P H) c) ≤ ((clauseVars c).filter (hitVar P H)).card := by
  unfold clauseWidth
  exact Finset.card_le_card (clauseVars_restrict_subset_filter c P H)

/-! ## §3 坏集与一次矩计数 -/

/-- 存活变元数：`V` 中落在 `P × H` 里的变元个数。 -/
def survivor (V : Finset ℕ) (PH : Finset ℕ × Finset ℕ) : ℕ :=
  (V.filter (hitVar PH.1 PH.2)).card

/-- 坏集：限制后仍可能宽 `≥ W` 的结构限制（存活变元数 `≥ W`）。 -/
def badSet (n k : ℕ) (c : Clause) (W : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  (family n k).filter (fun PH => W ≤ survivor (clauseVars c) PH)

/-- `P` 中含指定鸽子 `p` 的留鸽集合个数：`C(n,k)`。 -/
theorem card_P_contains {n k p : ℕ} (hp : p < n + 1) :
    ((pigeonSubsets n k).filter (fun P => p ∈ P)).card = n.choose k := by
  have hcnt := Finset.card_filter_powersetCard_subset ({p} : Finset ℕ) (Finset.range (n + 1))
    (k + 1) (by simp [Finset.singleton_subset_iff, hp]) (by simp)
  have heq : (pigeonSubsets n k).filter (fun P => p ∈ P)
      = ((Finset.range (n + 1)).powersetCard (k + 1)).filter (fun P => ({p} : Finset ℕ) ⊆ P) := by
    rw [pigeonSubsets]
    apply Finset.filter_congr
    intro P _
    rw [Finset.singleton_subset_iff]
  rw [heq, hcnt]
  simp

/-- `H` 中含指定洞 `h` 的留洞集合个数：`C(n-1,k-1)`（`k ≥ 1`）。 -/
theorem card_H_contains {n k h : ℕ} (hk : 1 ≤ k) (hh : h < n) :
    ((holeSubsets n k).filter (fun H => h ∈ H)).card = (n - 1).choose (k - 1) := by
  have hcnt := Finset.card_filter_powersetCard_subset ({h} : Finset ℕ) (Finset.range n)
    k (by simp [Finset.singleton_subset_iff, hh]) (by simpa using hk)
  have heq : (holeSubsets n k).filter (fun H => h ∈ H)
      = ((Finset.range n).powersetCard k).filter (fun H => ({h} : Finset ℕ) ⊆ H) := by
    rw [holeSubsets]
    apply Finset.filter_congr
    intro H _
    rw [Finset.singleton_subset_iff]
  rw [heq, hcnt]
  simp

/-- **单变元计数上界**：固定变元 `v`，含它（即 `(v.1,v.2) ∈ P×H`）的 `(P,H)` 至多
    `C(n,k)·C(n-1,k-1)` 个。 -/
theorem coord_bound {n k v : ℕ} (hk : 1 ≤ k) :
    ((family n k).filter (fun PH => hitVar PH.1 PH.2 v)).card
      ≤ n.choose k * (n - 1).choose (k - 1) := by
  rw [family]
  have hpred : (pigeonSubsets n k ×ˢ holeSubsets n k).filter (fun PH => hitVar PH.1 PH.2 v)
      = (pigeonSubsets n k ×ˢ holeSubsets n k).filter
          (fun PH => (Nat.unpair v).1 ∈ PH.1 ∧ (Nat.unpair v).2 ∈ PH.2) := by
    apply Finset.filter_congr
    intro PH _
    rfl
  rw [hpred]
  have hfp : (pigeonSubsets n k ×ˢ holeSubsets n k).filter
        (fun PH => (Nat.unpair v).1 ∈ PH.1 ∧ (Nat.unpair v).2 ∈ PH.2)
      = (pigeonSubsets n k).filter (fun P => (Nat.unpair v).1 ∈ P)
        ×ˢ (holeSubsets n k).filter (fun H => (Nat.unpair v).2 ∈ H) :=
    Finset.filter_product (fun P => (Nat.unpair v).1 ∈ P) (fun H => (Nat.unpair v).2 ∈ H)
  rw [hfp, Finset.card_product]
  apply Nat.mul_le_mul
  · by_cases hp : (Nat.unpair v).1 < n + 1
    · rw [card_P_contains hp]
    · have hemp : (pigeonSubsets n k).filter (fun P => (Nat.unpair v).1 ∈ P) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro P hP hmem
        rw [pigeonSubsets, Finset.mem_powersetCard] at hP
        exact absurd (hP.1 hmem) (by simp [Finset.mem_range]; omega)
      rw [hemp]
      simp
  · by_cases hh : (Nat.unpair v).2 < n
    · rw [card_H_contains hk hh]
    · have hemp : (holeSubsets n k).filter (fun H => (Nat.unpair v).2 ∈ H) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro H hH hmem
        rw [holeSubsets, Finset.mem_powersetCard] at hH
        exact absurd (hH.1 hmem) (by simp [Finset.mem_range]; omega)
      rw [hemp]
      simp

/-- **一次矩求和上界**：`Σ_{(P,H)} survivor V (P,H) ≤ |V|·C(n,k)·C(n-1,k-1)`。 -/
theorem sum_survivor_le (n k : ℕ) (hk : 1 ≤ k) (V : Finset ℕ) :
    ∑ PH ∈ family n k, survivor V PH
      ≤ V.card * (n.choose k * (n - 1).choose (k - 1)) := by
  have hsurv : ∀ PH, survivor V PH
      = ∑ v ∈ V, (if hitVar PH.1 PH.2 v then 1 else 0) := by
    intro PH
    rw [survivor, Finset.card_filter]
  calc ∑ PH ∈ family n k, survivor V PH
      = ∑ PH ∈ family n k, ∑ v ∈ V, (if hitVar PH.1 PH.2 v then 1 else 0) := by
          apply Finset.sum_congr rfl; intro PH _; rw [hsurv PH]
    _ = ∑ v ∈ V, ∑ PH ∈ family n k, (if hitVar PH.1 PH.2 v then 1 else 0) :=
          Finset.sum_comm
    _ = ∑ v ∈ V, ((family n k).filter (fun PH => hitVar PH.1 PH.2 v)).card := by
          apply Finset.sum_congr rfl
          intro v _
          rw [Finset.card_filter]
    _ ≤ ∑ _v ∈ V, (n.choose k * (n - 1).choose (k - 1)) :=
          Finset.sum_le_sum (fun v _ => coord_bound hk)
    _ = V.card * (n.choose k * (n - 1).choose (k - 1)) := by
          rw [Finset.sum_const, smul_eq_mul]

/-- **坏集乘 `W` 的上界**：`W · |badSet c W| ≤ clauseWidth c · C(n,k)·C(n-1,k-1)`。 -/
theorem badSet_mul_bound (n k : ℕ) (hk : 1 ≤ k) (c : Clause) (W : ℕ) :
    W * (badSet n k c W).card
      ≤ clauseWidth c * (n.choose k * (n - 1).choose (k - 1)) := by
  have hstep1 : W * (badSet n k c W).card
      ≤ ∑ PH ∈ badSet n k c W, survivor (clauseVars c) PH := by
    rw [Finset.card_eq_sum_ones, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro PH hPH
    rw [badSet, Finset.mem_filter] at hPH
    rw [Nat.mul_one]
    exact hPH.2
  have hstep2 : ∑ PH ∈ badSet n k c W, survivor (clauseVars c) PH
      ≤ ∑ PH ∈ family n k, survivor (clauseVars c) PH :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun PH _ _ => Nat.zero_le _)
  calc W * (badSet n k c W).card
      ≤ ∑ PH ∈ badSet n k c W, survivor (clauseVars c) PH := hstep1
    _ ≤ ∑ PH ∈ family n k, survivor (clauseVars c) PH := hstep2
    _ ≤ (clauseVars c).card * (n.choose k * (n - 1).choose (k - 1)) :=
          sum_survivor_le n k hk (clauseVars c)
    _ = clauseWidth c * (n.choose k * (n - 1).choose (k - 1)) := by
          rw [clauseWidth]

/-- 逐子句坏集界（`W ≥ clauseWidth c`）：`|badSet c W| ≤ C(n,k)·C(n-1,k-1)`。 -/
theorem badSet_card_le (n k : ℕ) (hk : 1 ≤ k) (c : Clause) {W : ℕ} (hW1 : 1 ≤ W)
    (hWc : clauseWidth c ≤ W) :
    (badSet n k c W).card ≤ n.choose k * (n - 1).choose (k - 1) := by
  have hb := badSet_mul_bound n k hk c W
  have hle : clauseWidth c * (n.choose k * (n - 1).choose (k - 1))
      ≤ W * (n.choose k * (n - 1).choose (k - 1)) :=
    Nat.mul_le_mul_right _ hWc
  have hcancel : W * (badSet n k c W).card
      ≤ W * (n.choose k * (n - 1).choose (k - 1)) := le_trans hb hle
  exact Nat.le_of_mul_le_mul_left hcancel (by omega)

/-! ## §4 Union bound -/

/-- 有限并的基数不超过各项之和。 -/
theorem card_biUnion_le' {α β : Type*} [DecidableEq β] (S : Finset α) (t : α → Finset β) :
    (S.biUnion t).card ≤ ∑ a ∈ S, (t a).card := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      refine le_trans (Finset.card_union_le (t a) (s.biUnion t)) ?_
      exact Nat.add_le_add_left ih _

/-- **Union bound（结构限制版）**：若 `3·|π|·B < |family|`（`B = C(n,k)·C(n-1,k-1)`），
    则存在一条结构限制 `(P,H)`，把 π 的每条子句宽度压到 `< W`。 -/
theorem exists_narrow {n k : ℕ} (hk : 1 ≤ k) {π : ResProof} {w W : ℕ}
    (hW1 : 1 ≤ W) (hwidth : ∀ c ∈ clausesOf π, clauseWidth c ≤ w) (hWw : w ≤ W)
    (hsize : 3 * π.length * (n.choose k * (n - 1).choose (k - 1))
      < (family n k).card) :
    ∃ PH ∈ family n k, ∀ c ∈ clausesOf π,
      clauseWidth (restrictClause (ρPH PH.1 PH.2) c) < W := by
  classical
  set S : Finset Clause := (clausesOf π).toFinset with hS
  set B := n.choose k * (n - 1).choose (k - 1) with hB
  have hper : ∀ c ∈ S, (badSet n k c W).card ≤ B := by
    intro c hc
    exact badSet_card_le n k hk c hW1
      (le_trans (hwidth c (List.mem_toFinset.mp hc)) hWw)
  have hUsub : (S.biUnion (fun c => badSet n k c W)) ⊆ family n k := by
    intro PH hPH
    rw [Finset.mem_biUnion] at hPH
    obtain ⟨c, _, hc⟩ := hPH
    exact Finset.filter_subset _ _ hc
  have hUle : (S.biUnion (fun c => badSet n k c W)).card ≤ 3 * π.length * B := by
    calc (S.biUnion (fun c => badSet n k c W)).card
        ≤ ∑ c ∈ S, (badSet n k c W).card := card_biUnion_le' S _
      _ ≤ ∑ _c ∈ S, B := Finset.sum_le_sum (fun c hc => hper c hc)
      _ = S.card * B := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (clausesOf π).length * B :=
            Nat.mul_le_mul_right B (by
              rw [hS]
              exact List.toFinset_card_le (l := clausesOf π))
      _ = 3 * π.length * B := by rw [clausesOf_length]
  have hUcard : (S.biUnion (fun c => badSet n k c W)).card < (family n k).card :=
    lt_of_le_of_lt hUle hsize
  have hne : (S.biUnion (fun c => badSet n k c W)) ≠ family n k := by
    intro he
    rw [he] at hUcard
    exact Nat.lt_irrefl _ hUcard
  have hss : (S.biUnion (fun c => badSet n k c W)) ⊂ family n k :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hUsub, hne⟩
  obtain ⟨PH, hfam, hnotin⟩ := Finset.exists_of_ssubset hss
  refine ⟨PH, hfam, fun c hc => ?_⟩
  have hcS : c ∈ S := List.mem_toFinset.mpr hc
  have hnotmem : PH ∉ badSet n k c W :=
    fun hm => hnotin (Finset.mem_biUnion.mpr ⟨c, hcS, hm⟩)
  have hnle : ¬ (W ≤ survivor (clauseVars c) PH) := by
    intro hle
    apply hnotmem
    rw [badSet]
    exact Finset.mem_filter.mpr ⟨hfam, hle⟩
  have hlt : survivor (clauseVars c) PH < W := Nat.lt_of_not_le hnle
  exact lt_of_le_of_lt (width_restrict_le_survivor c PH.1 PH.2) hlt

/-- **宽度下降版**（`W = w`）：若 `3·|π|·B < |family|`，则存在结构限制把每条子句
    压到严格小于其宽度上界 `w`。 -/
theorem exists_width_drop {n k : ℕ} (hk : 1 ≤ k) {π : ResProof} {w : ℕ} (hw1 : 1 ≤ w)
    (hwidth : ∀ c ∈ clausesOf π, clauseWidth c ≤ w)
    (hsize : 3 * π.length * (n.choose k * (n - 1).choose (k - 1))
      < (family n k).card) :
    ∃ PH ∈ family n k, ∀ c ∈ clausesOf π,
      clauseWidth (restrictClause (ρPH PH.1 PH.2) c) < w :=
  exists_narrow hk hw1 hwidth le_rfl hsize

/-! ## §5 具体数字与诚实边界 -/

-- 族大小：n=8,k=4 ⇒ C(9,5)·C(8,4) = 126·70 = 8820
#eval (family 8 4).card
-- 逐子句坏集界 B = C(8,4)·C(7,3) = 70·35 = 2450
#eval ((8 : ℕ).choose 4 * (7 : ℕ).choose 3)
-- 阈值 |family|/(3B) = 8820/(3·2450) = 8820/7350 ⇒ 整数商 1（即 |π| ≤ 1）
#eval ((family 8 4).card / (3 * ((8 : ℕ).choose 4 * (7 : ℕ).choose 3)))

-- n=12,k=6 ⇒ C(13,7)·C(12,6) = 1716·924 = 1585584
#eval (family 12 6).card
-- B = C(12,6)·C(11,5) = 924·462 = 426888
#eval ((12 : ℕ).choose 6 * (11 : ℕ).choose 5)
-- 阈值整数商 1585584/(3·426888) = 1585584/1280664 ⇒ 1
#eval ((family 12 6).card / (3 * ((12 : ℕ).choose 6 * (11 : ℕ).choose 5)))

/- **诚实障碍（仅供 doc 阅读，不单独成定理）**：当 `W ≤ k` 时，鸽子句 `pigeonClause n p`
    在每一条含 `p ∈ P` 的结构限制下存活变元仍有 `k` 个（全部 `k` 个留洞），故宽度 `k ≥ W`；
    这些限制共 `C(n,k)·C(n,k)` 条，占全族比例 `(k+1)/(n+1)`。于是任何统一次矩界 `B`
    都 `≥ C(n,k)²`，阈值 `≤ (n+1)/(3(k+1))`，在 `k ≈ n/2` 时 `< 1`。这正是不能取 `W ≤ k`
    的原因，也说明本文件只能取 `W = w ≥ n > k`（`exists_width_drop`）。 -/

end PvsNP.HakenStructCount
