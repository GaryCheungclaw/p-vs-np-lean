/-
  PvsNP/HakenMeasure.lean

  ## Haken 1985（size 下界）的测度件：限制 ρ ↦ 存活鸽子数 μ(ρ)

  Haken 对 `php n`（n+1 鸽 n 洞）的指数下界骨架是三步：
  (1) 限制 ρ 同时作用到公式与反驳（`ResolutionRestriction` 已证反驳保持）；
  (2) 测度 μ(ρ) = 还没被钉死的鸽子数；每钉一只严格降 1，μ > 0 时限制后公式仍不可满足；
  (3) union bound：大小 s 的反驳只有 ≤ 3s 条子句，坏限制数 ≤ (μ 没降数) + Σ_子句 |坏限制(c)|；
      当 s 小时总数 < 限制总数 ⇒ 存在好限制 ⇒ 与宽度下界冲突。

  本文件只做**可机检的测度与计数件**，不声称 Haken 主定理：
  §1 `pinned`/`alive`/`mu`；§2 钉一只 ⇒ μ 严格降 1；§3 单调性、有界性、具体数值
  （php 2: 3→2；php 3 连钉两只: 4→3→2）；§4 限制保持不可满足 + 存活子句非空；
  §5 有限限制族上的并集计数 `haken_bad_event_bound`；§6 好限制终点 + `HakenMain`/缺口。

  ## 诚实条款
  * 本文件**没有** `size ≥ 2^Ω(n)` 的定理。`haken_good_restriction` 只断言「存在一条限制
    使 μ 降、且 π 的每条子句限制后都窄于 W」——Haken 归纳的一步，不是规模下界。
  * 缺口见 §6：G1（计数/概率估计）、G2（残余 php k 结构与宽度下界）、G3（迭代 n 轮）。
  * 零 `sorry` / 零 `admit` / 零新增 `axiom`；只 import，不改既有文件。
-/
import PvsNP.PHP
import PvsNP.ResolutionRestriction

namespace PvsNP.HakenMeasure

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.ResolutionRestriction (restrictClause restrictCNF)
open PvsNP.ResolutionWidth (clauseWidth)

/-- 部分赋值（限制）：`none` = 未定。与 `ResolutionRestriction.Assignment` 同型。 -/
abbrev Partial := ℕ → Option Bool

/-! ## §1 测度：还没被钉死的鸽子数 -/

/-- 鸽子 `p` 被 ρ 钉死：某个洞 `h < n` 上 `ρ (phpVar p h) = some true`。 -/
def pinned (n : ℕ) (ρ : Partial) (p : ℕ) : Prop := ∃ h, h < n ∧ ρ (phpVar p h) = some true

/-- `pinned` 的可计算版本。 -/
def pinnedB (n : ℕ) (ρ : Partial) (p : ℕ) : Bool :=
  (List.range n).any (fun h => ρ (phpVar p h) == some true)

theorem pinnedB_eq_true_iff {n : ℕ} {ρ : Partial} {p : ℕ} :
    pinnedB n ρ p = true ↔ pinned n ρ p := by
  simp [pinnedB, pinned, List.any_eq_true, beq_iff_eq]

theorem pinnedB_eq_false_iff {n : ℕ} {ρ : Partial} {p : ℕ} :
    pinnedB n ρ p = false ↔ ¬ pinned n ρ p := by
  constructor
  · intro h hp
    have h' := pinnedB_eq_true_iff.mpr hp
    rw [h] at h'
    exact Bool.noConfusion h'
  · intro hp; cases h : pinnedB n ρ p with
    | false => rfl
    | true => exact absurd (pinnedB_eq_true_iff.mp h) hp

/-- 还活着的鸽子集合：`range (n+1)` 里没被钉死的那些。 -/
def alive (n : ℕ) (ρ : Partial) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun p => pinnedB n ρ p = false)

/-- **测度 μ(ρ)**：存活鸽子数。 -/
def mu (n : ℕ) (ρ : Partial) : ℕ := (alive n ρ).card

theorem mem_alive {n : ℕ} {ρ : Partial} {p : ℕ} :
    p ∈ alive n ρ ↔ p < n + 1 ∧ ¬ pinned n ρ p := by
  simp [alive, pinnedB_eq_false_iff]

theorem mu_nonneg (n : ℕ) (ρ : Partial) : 0 ≤ mu n ρ := Nat.zero_le _

/-- 上界一：至多 `n+1` 只鸽子。 -/
theorem mu_le_succ (n : ℕ) (ρ : Partial) : mu n ρ ≤ n + 1 := by
  unfold mu alive
  calc ((Finset.range (n + 1)).filter (fun p => pinnedB n ρ p = false)).card
      ≤ (Finset.range (n + 1)).card := Finset.card_filter_le _ _
    _ = n + 1 := Finset.card_range _

/-- 上界二（Haken 用的那个）：只要已钉死一只，`μ ≤ n`。 -/
theorem mu_le_of_pinned {n : ℕ} {ρ : Partial} {p₀ : ℕ}
    (hp₀ : p₀ < n + 1) (hpin : pinned n ρ p₀) : mu n ρ ≤ n := by
  have hsub : alive n ρ ⊆ (Finset.range (n + 1)).erase p₀ := by
    intro q hq
    rw [mem_alive] at hq
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr hq.1⟩
    intro hqp; exact hq.2 (hqp ▸ hpin)
  have h1 : (alive n ρ).card ≤ ((Finset.range (n + 1)).erase p₀).card := Finset.card_le_card hsub
  have h2 : ((Finset.range (n + 1)).erase p₀).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp₀), Finset.card_range]; omega
  unfold mu
  omega

/-! ## §2 钉一只鸽子：μ 严格降 1 -/

/-- 在 ρ 上把鸽子 `p` 钉到洞 `h`；其余变元不动。 -/
def pin (ρ : Partial) (p h : ℕ) : Partial := fun v => if v = phpVar p h then some true else ρ v

theorem pin_self (ρ : Partial) (p h : ℕ) : pin ρ p h (phpVar p h) = some true := by simp [pin]

theorem pin_of_ne {ρ : Partial} {p h v : ℕ} (hv : v ≠ phpVar p h) : pin ρ p h v = ρ v := by
  simp [pin, hv]

theorem pinned_pin_self (ρ : Partial) (p h n : ℕ) (hh : h < n) : pinned n (pin ρ p h) p :=
  ⟨h, hh, pin_self ρ p h⟩

/-- 别的鸽子的「是否被钉死」不受影响（`phpVar` 单射）。 -/
theorem pinned_pin_iff {n : ℕ} {ρ : Partial} {p h q : ℕ} (hqp : q ≠ p) :
    pinned n (pin ρ p h) q ↔ pinned n ρ q := by
  constructor
  · rintro ⟨h', hh', hv⟩
    refine ⟨h', hh', ?_⟩
    by_cases he : phpVar q h' = phpVar p h
    · exact absurd (phpVar_inj he).1 hqp
    · rwa [pin_of_ne he] at hv
  · rintro ⟨h', hh', hv⟩
    refine ⟨h', hh', ?_⟩
    rw [pin_of_ne (v := phpVar q h') (fun he => hqp (phpVar_inj he).1)]
    exact hv

/-- **结构引理（核心）**：钉死鸽子 p，`alive` 恰少一个元素（无论 p 原先死活）。 -/
theorem alive_pin {n : ℕ} {ρ : Partial} {p h : ℕ} (hp : p < n + 1) (hh : h < n) :
    alive n (pin ρ p h) = (alive n ρ).erase p := by
  ext q
  by_cases hqp : q = p
  · rw [hqp, mem_alive, Finset.mem_erase]
    simp [hp, pinned_pin_self ρ p h n hh]
  · rw [mem_alive, Finset.mem_erase, mem_alive, pinned_pin_iff hqp]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hqp, h1, h2⟩
    · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩

/-- **μ 严格下降的定量版**：`μ(pin ρ p h) + 1 = μ(ρ)`。 -/
theorem mu_pin_add_one {n : ℕ} {ρ : Partial} {p h : ℕ}
    (hp : p < n + 1) (hh : h < n) (hnp : ¬ pinned n ρ p) : mu n (pin ρ p h) + 1 = mu n ρ := by
  have hpmem : p ∈ alive n ρ := mem_alive.mpr ⟨hp, hnp⟩
  have hcard : (alive n (pin ρ p h)).card = (alive n ρ).card - 1 := by
    rw [alive_pin hp hh, Finset.card_erase_of_mem hpmem]
  have hpos : 0 < (alive n ρ).card := Finset.card_pos.mpr ⟨p, hpmem⟩
  unfold mu; rw [hcard]; omega

/-- **结构引理（严格形态）**：钉一只活鸽子使 μ 严格下降。 -/
theorem mu_pin_lt {n : ℕ} {ρ : Partial} {p h : ℕ}
    (hp : p < n + 1) (hh : h < n) (hnp : ¬ pinned n ρ p) : mu n (pin ρ p h) < mu n ρ := by
  have := mu_pin_add_one hp hh hnp; omega

/-! ## §3 单调性、空限制、关键赋值与具体数值 -/

theorem pinnedB_empty (n p : ℕ) : pinnedB n (fun _ => (none : Option Bool)) p = false := by
  apply pinnedB_eq_false_iff.mpr
  rintro ⟨h, -, hv⟩; simp at hv

theorem not_pinned_empty (n p : ℕ) : ¬ pinned n (fun _ => (none : Option Bool)) p := by
  rw [← pinnedB_eq_false_iff]; exact pinnedB_empty n p

/-- 空限制下所有 `n+1` 只鸽子都活着：`μ = n+1`。 -/
theorem mu_empty (n : ℕ) : mu n (fun _ => none) = n + 1 := by
  have halive : alive n (fun _ => none) = Finset.range (n + 1) := by
    ext p; rw [mem_alive, Finset.mem_range]
    exact ⟨fun h => h.1, fun h => ⟨h, not_pinned_empty n p⟩⟩
  unfold mu; rw [halive, Finset.card_range]

/-- 关键赋值：空限制 + 把鸽子 `p` 钉到洞 `h`。 -/
def crit (p h : ℕ) : Partial := pin (fun _ => none) p h

/-- 关键赋值把 μ 从 `n+1` 降到 `n`（严格降 1）。 -/
theorem mu_crit {n p h : ℕ} (hp : p < n + 1) (hh : h < n) : mu n (crit p h) = n := by
  have h1 : mu n (crit p h) + 1 = mu n (fun _ => none) := mu_pin_add_one hp hh (not_pinned_empty n p)
  rw [mu_empty] at h1; omega

/-- **单调性**：ρ₂ 钉死的 ⊇ ρ₁ 钉死的 ⇒ μ(ρ₂) ≤ μ(ρ₁)。 -/
theorem mu_mono {n : ℕ} {ρ₁ ρ₂ : Partial}
    (h : ∀ q, pinned n ρ₁ q → pinned n ρ₂ q) : mu n ρ₂ ≤ mu n ρ₁ := by
  unfold mu
  refine Finset.card_le_card ?_
  intro q hq; rw [mem_alive] at hq ⊢
  exact ⟨hq.1, fun hp2 => hq.2 (h q hp2)⟩

theorem not_pinned_pin_of_ne {n : ℕ} {ρ : Partial} {p q h : ℕ}
    (hqp : q ≠ p) (hnp : ¬ pinned n ρ q) : ¬ pinned n (pin ρ p h) q :=
  fun hp => hnp ((pinned_pin_iff hqp).mp hp)

-- php 2 = 3 只鸽子：空限制 μ = 3，关键赋值后 μ = 2（**3 → 2**）
example : mu 2 (fun _ => none) = 3 := mu_empty 2
example : mu 2 (crit 0 0) = 2 := mu_crit (by norm_num) (by norm_num)

-- php 3 = 4 只鸽子：4 → 3（钉一只）→ 2（再钉一只，**中间出现 3 → 2**）
example : mu 3 (fun _ => none) = 4 := mu_empty 3
example : mu 3 (crit 0 0) = 3 := mu_crit (by norm_num) (by norm_num)
example : mu 3 (pin (crit 0 0) 1 1) = 2 := by
  have h := mu_pin_add_one (n := 3) (ρ := crit 0 0) (p := 1) (h := 1) (by norm_num) (by norm_num)
    (not_pinned_pin_of_ne (n := 3) (ρ := fun _ => none) (p := 0) (q := 1) (h := 0)
      (by norm_num) (not_pinned_empty 3 1))
  rw [mu_crit (n := 3) (p := 0) (h := 0) (by norm_num) (by norm_num)] at h; omega

/-! ## §4 与反驳的接口

μ > 0 时限制后的公式仍不可满足：反驳不能靠「公式已假」收工，必须继续付宽度。 -/

/-- **限制保持不可满足**（取 `ResolutionRestriction` 的无条件定理）。 -/
theorem restrict_unsat (n : ℕ) (ρ : Partial) : Unsatisfiable (restrictCNF ρ (php n)) :=
  PvsNP.ResolutionRestriction.unsatisfiable_of_restrictCNF (php_unsat n)

/-- 存活鸽子（且有一个洞未被赋值）⇒ 它的鸽子子句限制后**非空**。 -/
theorem alive_pigeonClause_nonempty {n : ℕ} {ρ : Partial} {p : ℕ}
    (hex : ∃ h, h < n ∧ ρ (phpVar p h) = none) : restrictClause ρ (pigeonClause n p) ≠ [] := by
  rintro hnil
  obtain ⟨h, hh, hnone⟩ := hex
  have hmem : (phpVar p h, true) ∈ restrictClause ρ (pigeonClause n p) := by
    rw [PvsNP.ResolutionRestriction.mem_restrictClause]
    exact ⟨List.mem_map.mpr ⟨h, List.mem_range.mpr hh, rfl⟩, hnone⟩
  rw [hnil] at hmem; exact List.not_mem_nil hmem

/-! ## §5 有限限制族上的并集计数（union bound 的基数版）

固定有限索引类型 ι（`i : ι` ↦ 限制 `ρ i`）。坏事件：μ 没降，或某子句限制后仍宽 ≥ W。
`haken_bad_event_bound`：|bad| ≤ |noDrop| + Σ_c |wide c| ≤ |noDrop| + 3·|π|·B。 -/

/-- 证明里出现的所有子句（每步左父句、右父句、结论句）。 -/
def clausesOf : ResProof → List Clause
  | [] => []
  | s :: t => s.left :: s.right :: s.out :: clausesOf t

theorem clausesOf_length (π : ResProof) : (clausesOf π).length = 3 * π.length := by
  induction π with
  | nil => rfl
  | cons s t ih => simp only [clausesOf, List.length_cons, ih]; omega

section Counting

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- μ 没严格下降。 -/ def noDropB (n : ℕ) (ρ₀ ρi : Partial) : Bool := !(decide (mu n ρi < mu n ρ₀))

/-- 子句 `c` 限制后仍宽 ≥ W。 -/
def wideSurvivesB (W : ℕ) (ρi : Partial) (c : Clause) : Bool := decide (W ≤ clauseWidth (restrictClause ρi c))

/-- 坏限制：μ 没降，或某条子句限制后仍宽。 -/
def isBadB (n : ℕ) (ρ₀ : Partial) (W : ℕ) (π : ResProof) (ρi : Partial) : Bool :=
  noDropB n ρ₀ ρi || (clausesOf π).any (fun c => wideSurvivesB W ρi c)

def noDropSet (n : ℕ) (ρ₀ : Partial) (ρ : ι → Partial) : Finset ι :=
  Finset.univ.filter (fun i => noDropB n ρ₀ (ρ i) = true)

def wideSet (W : ℕ) (ρ : ι → Partial) (c : Clause) : Finset ι :=
  Finset.univ.filter (fun i => wideSurvivesB W (ρ i) c = true)

def badSet (n : ℕ) (ρ₀ : Partial) (W : ℕ) (π : ResProof) (ρ : ι → Partial) : Finset ι :=
  Finset.univ.filter (fun i => isBadB n ρ₀ W π (ρ i) = true)

/-- 各子句坏集的并。 -/
def wideUnion (W : ℕ) (ρ : ι → Partial) : List Clause → Finset ι
  | [] => ∅
  | c :: l => wideSet W ρ c ∪ wideUnion W ρ l

theorem mem_wideUnion {W : ℕ} {ρ : ι → Partial} {l : List Clause} {i : ι}
    {c : Clause} (hc : c ∈ l) (hi : i ∈ wideSet W ρ c) : i ∈ wideUnion W ρ l := by
  induction l with
  | nil => simp at hc
  | cons d t ih =>
      change i ∈ wideSet W ρ d ∪ wideUnion W ρ t
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact Finset.mem_union_left _ hi
      · exact Finset.mem_union_right _ (ih hc')

theorem card_wideUnion_le_sum (W : ℕ) (ρ : ι → Partial) (l : List Clause) :
    (wideUnion W ρ l).card ≤ (l.map (fun c => (wideSet W ρ c).card)).sum := by
  induction l with
  | nil => simp [wideUnion]
  | cons c t ih =>
      change (wideSet W ρ c ∪ wideUnion W ρ t).card ≤
        (List.map (fun c => (wideSet W ρ c).card) (c :: t)).sum
      simp only [List.map_cons, List.sum_cons]
      have h := Finset.card_union_le (wideSet W ρ c) (wideUnion W ρ t); omega

theorem sum_map_le_mul_length {l : List Clause} {f : Clause → ℕ} {B : ℕ}
    (h : ∀ c ∈ l, f c ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons c t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := h c (List.mem_cons_self ..)
      have h2 := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
      rw [Nat.succ_mul]; omega

/-- 每条子句的坏限制数 ≤ B ⇒ 并集坏限制数 ≤ 子句数 × B。 -/
theorem card_wideUnion_le {W : ℕ} {ρ : ι → Partial} {l : List Clause} {B : ℕ}
    (hB : ∀ c ∈ l, (wideSet W ρ c).card ≤ B) : (wideUnion W ρ l).card ≤ l.length * B :=
  le_trans (card_wideUnion_le_sum W ρ l) (sum_map_le_mul_length hB)

/-- **并集计数（主接口）**：坏限制 ≤ (μ 没降数) + 子句数 × B。 -/
theorem haken_bad_event_bound
    (n : ℕ) (ρ₀ : Partial) (W : ℕ) (π : ResProof) (ρ : ι → Partial) {B : ℕ}
    (hB : ∀ c ∈ clausesOf π, (wideSet W ρ c).card ≤ B) :
    (badSet n ρ₀ W π ρ).card ≤ (noDropSet n ρ₀ ρ).card + (clausesOf π).length * B := by
  have hsub : badSet n ρ₀ W π ρ ⊆ noDropSet n ρ₀ ρ ∪ wideUnion W ρ (clausesOf π) := by
    intro i hi
    simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.mem_union]
    by_cases hnd : noDropB n ρ₀ (ρ i) = true
    · exact Or.inl (by simp [noDropSet, hnd])
    · have hany : (clausesOf π).any (fun c => wideSurvivesB W (ρ i) c) = true := by
        simpa [isBadB, hnd] using hi
      obtain ⟨c, hc, hctrue⟩ := List.any_eq_true.mp hany
      exact Or.inr (mem_wideUnion hc (by simp [wideSet, hctrue]))
  calc (badSet n ρ₀ W π ρ).card
      ≤ (noDropSet n ρ₀ ρ ∪ wideUnion W ρ (clausesOf π)).card := Finset.card_le_card hsub
    _ ≤ (noDropSet n ρ₀ ρ).card + (wideUnion W ρ (clausesOf π)).card := Finset.card_union_le _ _
    _ ≤ (noDropSet n ρ₀ ρ).card + (clausesOf π).length * B := by
        have := card_wideUnion_le (W := W) (ρ := ρ) (l := clausesOf π) hB; omega

/-- 把子句数 `= 3·|π|` 代进去。 -/
theorem haken_bad_event_bound_three
    (n : ℕ) (ρ₀ : Partial) (W : ℕ) (π : ResProof) (ρ : ι → Partial) {B : ℕ}
    (hB : ∀ c ∈ clausesOf π, (wideSet W ρ c).card ≤ B) :
    (badSet n ρ₀ W π ρ).card ≤ (noDropSet n ρ₀ ρ).card + 3 * π.length * B := by
  have h := haken_bad_event_bound n ρ₀ W π ρ hB
  rw [clausesOf_length] at h; simpa [Nat.mul_assoc] using h

/-- **Haken 的「好限制存在」**：坏集 < 限制总数 ⇒ 有 i 使 μ 降、且所有子句限制后窄于 W。 -/
theorem haken_good_restriction
    (n : ℕ) (ρ₀ : Partial) (W : ℕ) (π : ResProof) (ρ : ι → Partial) {B : ℕ}
    (hB : ∀ c ∈ clausesOf π, (wideSet W ρ c).card ≤ B)
    (hsmall : (noDropSet n ρ₀ ρ).card + 3 * π.length * B < Fintype.card ι) :
    ∃ i, mu n (ρ i) < mu n ρ₀ ∧ ∀ c ∈ clausesOf π, clauseWidth (restrictClause (ρ i) c) < W := by
  have hcard : (badSet n ρ₀ W π ρ).card < Fintype.card ι :=
    lt_of_le_of_lt (haken_bad_event_bound_three n ρ₀ W π ρ hB) hsmall
  obtain ⟨i, hi⟩ : ∃ i, isBadB n ρ₀ W π (ρ i) = false := by
    by_contra hall
    have hfull : (badSet n ρ₀ W π ρ) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and]
      cases h : isBadB n ρ₀ W π (ρ i) with
      | false => exact absurd ⟨i, h⟩ hall
      | true => rfl
    rw [hfull, Finset.card_univ] at hcard
    exact absurd hcard (lt_irrefl _)
  have hi' : (noDropB n ρ₀ (ρ i) || (clausesOf π).any (fun c => wideSurvivesB W (ρ i) c)) = false := hi
  obtain ⟨hnd, hany⟩ := Bool.or_eq_false_iff.mp hi'
  refine ⟨i, ?_, ?_⟩
  · have hdec : decide (mu n (ρ i) < mu n ρ₀) = true := by unfold noDropB at hnd; simpa using hnd
    exact of_decide_eq_true hdec
  · intro c hc
    have hcf : wideSurvivesB W (ρ i) c = false := by
      have := List.any_eq_false.mp hany c hc
      cases h : wideSurvivesB W (ρ i) c with
      | false => rfl
      | true => exact absurd h this
    have hnot : ¬ W ≤ clauseWidth (restrictClause (ρ i) c) := by
      apply of_decide_eq_false; simpa [wideSurvivesB] using hcf
    omega

end Counting

/-! ## §6 目标与缺口清单

`HakenMain` = `PHP.HakenLowerBound`（本文件**不证**）。`haken_good_restriction` 已给
「计数假设 ⇒ 好限制」；变成指数下界还差三块：

* **G1（计数/概率）**：证 `hsmall`，即 `|noDrop| + 3·|π|·B < |ι|`。Haken 用独立随机
  限制 + `HakenSurvivalEstimate`（`3^v` 里坏 ≤ `2^W·3^(v-W)`）得 `≈ |π|·(2/3)^W < 1`；
  本文件无概率空间，`hsmall` 只能当假设。
* **G2（残余结构与宽度下界）**：把好限制接到「限制后公式含 `php k` 残余」+「反驳它需
  宽度 ≥ k」。仓库只有整体 `n ≤ proofWidth π`（`php_width_ge`），没有残余嵌入概念。
* **G3（归纳迭代）**：G1+G2 给每步 (3/2)^W，叠 n 轮得 `2^Ω(n)`（纯算术，依赖常数对齐）。

⚠️ `haken_good_restriction` **不是**规模下界：只说明某条限制让 μ 降、子句变窄。 -/

/-- **Haken 主定理（未证）**：反驳 `php n` 需要 `2^(n/20)` 规模。 -/
def HakenMain : Prop := ∀ (n : ℕ) (π : ResProof), IsRefutation π (php n) → 2 ^ (n / 20) ≤ proofSize π

/-- 与 `PHP.lean` 登记的目标同型。 -/
theorem hakenMain_iff_php : HakenMain ↔ PvsNP.PHP.HakenLowerBound := Iff.rfl

/-! ## §7 `#eval` 实测 -/

-- php 2: 3 → 2；php 3: 4 → 3 → 2；子句表 6 = 3 × 2
#eval (mu 2 (fun _ => none), mu 2 (crit 0 0))
#eval (mu 3 (fun _ => none), mu 3 (crit 0 0), mu 3 (pin (crit 0 0) 1 1))
#eval ((clausesOf phpOneProof).length, 3 * phpOneProof.length)

end PvsNP.HakenMeasure
