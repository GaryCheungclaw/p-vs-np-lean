/-
  PvsNP/ResolutionWidth.lean

  ## Resolution 的宽度：定义、基本引理、以及宽度-规模权衡在 PHP 上的退化

  BW（Ben-Sasson–Wigderson, J. ACM 2001）的宽度-规模权衡 `|π| ≥ 2^(w(π) − w(φ))`
  是把宽度下界转成规模下界的标准工具。本文件**不**声称它能给出 PHP 的指数下界：
  把它套到鸽巢原理 `php n` 上是**退化**的，本文件把这一点机检成定理。

  * 鸽子子句 `(p,0) ∨ … ∨ (p,n−1)` 宽就是 `n`，故 `w(php n) = max n 2`（`axiomWidth_php`）；
  * 反驳第一步的两父句都是公理，左父句必是鸽子子句（洞子句无正文字），
    故 `n ≤ proofWidth π`（`php_width_ge`）——**平凡**：公理本身就宽 `n`；
  * 于是 tradeoff 的指数 `w(π) − w(φ)` 至少为 0，界退化为 `1 ≤ |π|+1`；
  * 结论强度完全由「证明比公理宽多少」决定（`tradeoff_informative_iff`：
    `1 < 2^(w(π)−w)` ⟺ `w < w(π)`）。要得 `2^Ω(n) ≤ |π|` 需 `w(π) − n ≥ Ω(n)`，
    本仓库没有这样的下界；已知窄反驳（宽度 O(n)）的存在性反而说明这条路是死的。

  Haken 1985 的指数下界走另一条路（随机限制 + union bound）：§4 给接口。
  §1 定义与引理  §2 tradeoff 与退化  §3 PHP  §4 Haken 接口  §5 缺口  §6 `#eval`

  口径：`clauseWidth` = 不同变元个数；`proofWidth` = 证明中出现过的所有子句宽度
  最大值（BW 的 `w(π)`）；`axiomWidth` = `w(φ)`。沿用 `ProofAnalysis.lean` 的语法
  与 `proofSize`/`IsRefutation`。零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/
import PvsNP.PHP
import Mathlib.Tactic

namespace PvsNP.ResolutionWidth

open PvsNP.ProofAnalysis PvsNP.PHP

/-! ## §1 定义与基本引理 -/

/-- 子句的变元集合。 -/ def clauseVars (c : Clause) : Finset ℕ := (c.map (fun l => l.1)).toFinset

/-- 子句宽度：不同变元的个数。`[(0,T),(0,F)]` 宽 1；`[(0,T),(1,F)]` 宽 2。 -/ def clauseWidth (c : Clause) : ℕ := (clauseVars c).card

/-- 一步的宽度：左父句、右父句、结论句三者宽度的最大值。 -/ def stepWidth (s : ResStep) : ℕ :=
  max (clauseWidth s.left) (max (clauseWidth s.right) (clauseWidth s.out))

/-- 证明宽度（BW 的 `w(π)`）：整条证明里出现过的所有子句的最大宽度。 -/ def proofWidth (π : ResProof) : ℕ := (π.map stepWidth).foldr max 0

/-- 公理宽度（BW 的 `w(φ)`）：公式里最宽子句的宽度。 -/ def axiomWidth (φ : CNF) : ℕ := (φ.map clauseWidth).foldr max 0

/-- 子句宽度 ≤ 字面量个数。 -/ theorem clauseWidth_le_length (c : Clause) : clauseWidth c ≤ c.length := by
  unfold clauseWidth clauseVars
  simpa using List.toFinset_card_le (c.map (fun l => l.1))

/-- 宽度对「字面量包含」单调。 -/ theorem clauseWidth_mono {c d : Clause} (h : ∀ l ∈ c, l ∈ d) :
    clauseWidth c ≤ clauseWidth d := by
  unfold clauseWidth clauseVars
  refine Finset.card_le_card ?_
  intro v hv
  simp only [List.mem_toFinset, List.mem_map] at hv ⊢
  obtain ⟨l, hl, rfl⟩ := hv
  exact ⟨l, h l hl, rfl⟩

/-- 过滤只会缩小宽度（Haken 的限制论证反复用这一条）。 -/ theorem clauseWidth_filter_le (c : Clause) (p : Lit → Bool) :
    clauseWidth (c.filter p) ≤ clauseWidth c :=
  clauseWidth_mono (fun _ hl => (List.mem_filter.mp hl).1)

/-- 拼接后宽度 ≤ 两段宽度之和（不是 max：两段可用不相交的变元）。 -/ theorem clauseWidth_append_le (a b : Clause) :
    clauseWidth (a ++ b) ≤ clauseWidth a + clauseWidth b := by
  have h : clauseVars (a ++ b) = clauseVars a ∪ clauseVars b := by
    ext v; simp [clauseVars, List.map_append]
  unfold clauseWidth
  rw [h]
  exact Finset.card_union_le _ _

/-- `foldr max 0` 是列表元素的上界。 -/ theorem le_foldr_max : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → a ≤ l.foldr max 0
  | [], a, ha => by simp at ha
  | b :: t, a, ha => by
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_foldr_max ha') (Nat.le_max_right _ _)

/-- 列表每个元素 ≤ M ⇒ `foldr max 0` ≤ M。 -/ theorem foldr_max_le : ∀ {l : List ℕ} {M : ℕ}, (∀ a ∈ l, a ≤ M) → l.foldr max 0 ≤ M
  | [], M, _ => by simp
  | b :: t, M, h => by
      simp only [List.foldr_cons]
      exact max_le (h b List.mem_cons_self)
        (foldr_max_le (fun a ha => h a (List.mem_cons_of_mem _ ha)))

/-- 一步的三个子句宽度都 ≤ 该步宽度。 -/ theorem clauseWidth_parts_le_stepWidth (s : ResStep) :
    clauseWidth s.left ≤ stepWidth s ∧ clauseWidth s.right ≤ stepWidth s ∧
      clauseWidth s.out ≤ stepWidth s :=
  ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _)⟩

/-- 某一步的宽度 ≤ 整条证明的宽度（子证明宽度单调性的逐点版）。 -/ theorem stepWidth_le_proofWidth {π : ResProof} {s : ResStep} (hs : s ∈ π) :
    stepWidth s ≤ proofWidth π := by
  unfold proofWidth
  exact le_foldr_max (List.mem_map.mpr ⟨s, hs, rfl⟩)

/-- **子证明的宽度单调**：步列表变长（作为子列表），宽度只会变大。 -/ theorem proofWidth_sublist {π₁ π₂ : ResProof} (h : ∀ s ∈ π₁, s ∈ π₂) :
    proofWidth π₁ ≤ proofWidth π₂ := by
  unfold proofWidth
  refine foldr_max_le ?_
  intro a ha
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
  exact le_foldr_max (List.mem_map.mpr ⟨s, h s hs, rfl⟩)

/-- 一步的宽度 ≤ 该步的总符号数。 -/ theorem stepWidth_le_stepSize (s : ResStep) :
    stepWidth s ≤ s.left.length + s.right.length + s.out.length := by
  unfold stepWidth
  refine max_le ?_ (max_le ?_ ?_)
  · exact le_trans (clauseWidth_le_length s.left) (by omega)
  · exact le_trans (clauseWidth_le_length s.right) (by omega)
  · exact le_trans (clauseWidth_le_length s.out) (by omega)

/-- **宽度 ≤ 规模**（第一个真关系）：`proofWidth π ≤ proofSize π`。 -/ theorem proofWidth_le_proofSize (π : ResProof) : proofWidth π ≤ proofSize π := by
  unfold proofWidth proofSize
  refine foldr_max_le ?_
  intro a ha
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
  exact le_trans (stepWidth_le_stepSize s)
    (le_sum_of_mem (List.mem_map.mpr ⟨s, hs, rfl⟩))

/-! ## §2 tradeoff 陈述与退化定理

BW 的权衡本仓库未证（`WidthSizeTradeoff`）。本节机检的是它的**退化行为**：
证明不比 `w` 宽时结论是常数 `1 ≤ |π|+1`；结论严格大于 1 当且仅当证明比 `w` 更宽。 -/

/-- **BW 宽度-规模权衡（未证目标）**。右边 `+1` 只为避免 `s = 0` 的退化空洞；
本仓库不证明它，也不把它当任何结论的依据。 -/
def WidthSizeTradeoff : Prop :=
  ∀ (w : ℕ) (φ : CNF) (π : ResProof),
    (∀ c ∈ φ, clauseWidth c ≤ w) → IsRefutation π φ →
    2 ^ (proofWidth π - w) ≤ proofSize π + 1

/-- **退化定理（机检）**：证明宽度 ≤ `w` 时结论就是 `2^0 ≤ |π|+1`，对任何证明都真。 -/
theorem tradeoff_trivial_of_width_le {π : ResProof} {w : ℕ}
    (h : proofWidth π ≤ w) : 2 ^ (proofWidth π - w) ≤ proofSize π + 1 := by
  have hz : proofWidth π - w = 0 := Nat.sub_eq_zero_of_le h
  rw [hz]; simp

/-- **信息量判定（机检）**：结论强于常数 1 ⟺ 证明里有比 `w` 更宽的子句。 -/
theorem tradeoff_informative_iff {π : ResProof} {w : ℕ} :
    1 < 2 ^ (proofWidth π - w) ↔ w < proofWidth π := by
  constructor
  · intro h
    by_contra hle
    have hz : proofWidth π - w = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [hz] at h
    simp at h
  · intro h
    exact one_lt_pow' (by norm_num) (Nat.sub_ne_zero_of_lt h)

/-! ## §3 PHP：公理宽 n ⇒ 宽度下界平凡 ⇒ tradeoff 退化 -/

/-- `php n` 公理的分类：鸽子子句或洞子句。 -/ theorem mem_php_cases {n : ℕ} {c : Clause} (hc : c ∈ php n) :
    (∃ p, p < n + 1 ∧ c = pigeonClause n p) ∨
    (∃ a b h, a < b ∧ b < n + 1 ∧ h < n ∧ c = holeClause a b h) := by
  rcases List.mem_append.mp hc with hA | hB
  · obtain ⟨p, hp, hpc⟩ := List.mem_map.mp hA
    exact Or.inl ⟨p, List.mem_range.mp hp, hpc.symm⟩
  · obtain ⟨h, hh, h1⟩ := List.mem_flatMap.mp hB
    obtain ⟨p, hp, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨q, hq, hqc⟩ := List.mem_map.mp h2
    have hlt : p < q := by simpa using (List.mem_filter.mp hq).2
    exact Or.inr ⟨p, q, h, hlt, List.mem_range.mp (List.mem_filter.mp hq).1,
      List.mem_range.mp hh, hqc.symm⟩

/-- 含正文字的公理必是鸽子子句（洞子句的字面量全是负文字）。 -/ theorem pigeon_of_pos_mem {n : ℕ} {c : Clause} (hc : c ∈ php n) {v : ℕ}
    (hv : (v, true) ∈ c) : ∃ p, c = pigeonClause n p := by
  rcases mem_php_cases hc with ⟨p, -, rfl⟩ | ⟨a, b, h, -, -, -, rfl⟩
  · exact ⟨p, rfl⟩
  · simp [holeClause] at hv

/-- 鸽子子句的宽度**恰**为 `n`（`n` 个不同变元）。 -/ theorem pigeonClause_width (n p : ℕ) : clauseWidth (pigeonClause n p) = n := by
  have hnodup : ((List.range n).map (fun h => phpVar p h)).Nodup :=
    List.nodup_range.map (fun a b hab => (phpVar_inj hab).2)
  have h : clauseVars (pigeonClause n p)
      = ((List.range n).map (fun h => phpVar p h)).toFinset := by
    simp [clauseVars, pigeonClause, List.map_map, Function.comp_def]
  unfold clauseWidth
  rw [h, List.toFinset_card_of_nodup hnodup, List.length_map, List.length_range]

/-- 洞子句的宽度 ≤ 2。 -/ theorem holeClause_width_le_two (p q h : ℕ) : clauseWidth (holeClause p q h) ≤ 2 := by
  have h1 := clauseWidth_le_length (holeClause p q h)
  simpa [holeClause] using h1

/-- `php n` 每条公理的宽度 ≤ `max n 2`。 -/ theorem clauseWidth_le_max_php {n : ℕ} {c : Clause} (hc : c ∈ php n) :
    clauseWidth c ≤ max n 2 := by
  rcases mem_php_cases hc with ⟨p, -, rfl⟩ | ⟨a, b, h, -, -, -, rfl⟩
  · rw [pigeonClause_width]; exact Nat.le_max_left _ _
  · exact le_trans (holeClause_width_le_two a b h) (Nat.le_max_right _ _)

/-- **`php n` 的公理宽度就是 `max n 2`**（`n ≥ 1`）：`n ≥ 2` 时 `w(φ) = n`。 -/
theorem axiomWidth_php {n : ℕ} (hn : 1 ≤ n) : axiomWidth (php n) = max n 2 := by
  apply le_antisymm
  · unfold axiomWidth
    refine foldr_max_le ?_
    intro a ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    exact clauseWidth_le_max_php hc
  · have h1 : n ≤ axiomWidth (php n) := by
      have hmem : pigeonClause n 0 ∈ php n := pigeonClause_mem_php (n := n) (p := 0) (by omega)
      have hle := le_foldr_max (l := (php n).map clauseWidth)
        (List.mem_map.mpr ⟨pigeonClause n 0, hmem, rfl⟩)
      rw [pigeonClause_width] at hle
      simpa [axiomWidth] using hle
    have h2 : 2 ≤ axiomWidth (php n) := by
      have hmem : holeClause 0 1 0 ∈ php n := holeClause_mem_php (n := n) (p := 0) (q := 1)
        (h := 0) (by omega) (by omega) (by omega) (by omega)
      have hle := le_foldr_max (l := (php n).map clauseWidth)
        (List.mem_map.mpr ⟨holeClause 0 1 0, hmem, rfl⟩)
      have hw : clauseWidth (holeClause 0 1 0) = 2 := by decide
      rw [hw] at hle
      simpa [axiomWidth] using hle
    exact max_le h1 h2

/-- **平凡的宽度下界**：`php n` 的任何反驳有 `n ≤ proofWidth π`（左父句是宽 `n` 的
鸽子公理）。⚠️ 没有规模后果——公理本来就宽 `n`，见 §2/§3 的退化定理。 -/
theorem php_width_ge {n : ℕ} {π : ResProof} (h : IsRefutation π (php n)) :
    n ≤ proofWidth π := by
  obtain ⟨hv, hlast⟩ := h
  cases π with
  | nil => simp [ResProof.lastOut] at hlast
  | cons s rest =>
      simp only [ValidFrom] at hv
      obtain ⟨hleg, hl, -, -⟩ := hv
      obtain ⟨p, hp⟩ := pigeon_of_pos_mem hl hleg.1
      have hw : clauseWidth s.left = n := by rw [hp]; exact pigeonClause_width n p
      calc n = clauseWidth s.left := hw.symm
        _ ≤ stepWidth s := (clauseWidth_parts_le_stepWidth s).1
        _ ≤ proofWidth (s :: rest) := stepWidth_le_proofWidth (by simp)

/-- P2 接口的 `n/2` 形状（已证但**平凡**，由 `php_width_ge` + 算术；无规模后果）。 -/
theorem php_width_half {n : ℕ} {π : ResProof} (h : IsRefutation π (php n)) :
    n / 2 ≤ proofWidth π := by
  have := php_width_ge h; omega

/-- **PHP 上 tradeoff 退化的精确命题（机检）**：`n ≥ 2` 时 `w(php n) = n`，任何
「不比公理宽」的反驳都被平凡的 `2^0 ≤ |π|+1` 蕴含——不含任何规模信息。 -/
theorem php_tradeoff_degenerates {n : ℕ} (hn : 2 ≤ n) {π : ResProof}
    (_h : IsRefutation π (php n)) (hwide : proofWidth π ≤ n) :
    2 ^ (proofWidth π - axiomWidth (php n)) ≤ proofSize π + 1 := by
  have hmax : max n 2 = n := by omega
  rw [axiomWidth_php (by omega), hmax]
  exact tradeoff_trivial_of_width_le hwide

/-- PHP 版的信息量判定：tradeoff 结论强于 1 ⟺ 证明比 `php n` 的公理更宽。 -/ theorem php_tradeoff_informative_iff {n : ℕ} (hn : 2 ≤ n) (π : ResProof) :
    1 < 2 ^ (proofWidth π - axiomWidth (php n)) ↔ n < proofWidth π := by
  have hmax : axiomWidth (php n) = n := by
    rw [axiomWidth_php (by omega)]; omega
  rw [hmax, tradeoff_informative_iff]

/-- 具体退化实例：`php 1` 的两步反驳宽度**等于**公理宽度（差为 0），
tradeoff 在它身上读作 `2^0 = 1 ≤ 7`。 -/
theorem php_one_tradeoff_constant :
    2 ^ (proofWidth phpOneProof - axiomWidth (php 1)) = 1 := by decide

/-! ## §4 Haken 的 restriction 接口

Haken 的指数下界：取部分赋值 `ρ` 同时限制公式与证明；限制后的证明仍是限制后公式的
反驳；用计数/union bound 找 `ρ` 让「很多」子句消失而 `php|ρ` 仍含小号 `php`，递归得
`s(n) ≥ 2·s(n/2)`。本仓库只落地可立刻证明的结构件。 -/

/-- 部分赋值（限制）：`none` = 该变量未定。 -/ abbrev Restriction := ℕ → Option Bool

/-- 字面量 `l` 是否被 `ρ` 满足。 -/ def satisfiedBy (ρ : Restriction) (l : Lit) : Bool := decide (ρ l.1 = some l.2)

/-- 限制一个子句：若某字面量被满足，整条子句消失（`none`）；否则删掉被证伪的字面量。 -/ def restrictClause (ρ : Restriction) (c : Clause) : Option Clause :=
  if c.any (satisfiedBy ρ) then none
  else some (c.filter (fun l => decide (ρ l.1 = none)))

/-- 限制一个 CNF：逐条限制，被满足的子句直接删除。 -/ def restrictCNF (ρ : Restriction) (φ : CNF) : CNF := φ.filterMap (restrictClause ρ)

/-- **限制只会让子句变窄**。 -/ theorem restrictClause_width_le {ρ : Restriction} {c d : Clause}
    (h : restrictClause ρ c = some d) : clauseWidth d ≤ clauseWidth c := by
  unfold restrictClause at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    exact clauseWidth_filter_le c (fun l => decide (ρ l.1 = none))

/-- 限制后的公式里每条子句宽度 ≤ 原公式的公理宽度（Haken 归纳里「宽度不涨」）。 -/ theorem restrictCNF_width_le {ρ : Restriction} {φ : CNF} {c : Clause}
    (hc : c ∈ restrictCNF ρ φ) : clauseWidth c ≤ axiomWidth φ := by
  unfold restrictCNF at hc
  obtain ⟨c₀, hc₀, hc⟩ := List.mem_filterMap.mp hc
  calc clauseWidth c ≤ clauseWidth c₀ := restrictClause_width_le hc
    _ ≤ axiomWidth φ := le_foldr_max (List.mem_map.mpr ⟨c₀, hc₀, rfl⟩)

/-- 计数估计的算术骨架（**已证**）：`2^w · 3^(v−w) ≤ 3^v`。
真正的 Haken 计数引理要把它对应到「`3^v` 个限制里不满足宽度 ≤ w 子句的个数」。 -/
theorem haken_survival_arithmetic {v w : ℕ} (hw : w ≤ v) :
    2 ^ w * 3 ^ (v - w) ≤ 3 ^ v := by
  have h23 : 2 ^ w ≤ 3 ^ w :=
    pow_le_pow_left₀ (by norm_num : (0:ℕ) ≤ 2) (by norm_num : (2:ℕ) ≤ 3) w
  calc 2 ^ w * 3 ^ (v - w) ≤ 3 ^ w * 3 ^ (v - w) := Nat.mul_le_mul_right _ h23
    _ = 3 ^ (w + (v - w)) := (pow_add 3 w (v - w)).symm
    _ = 3 ^ v := by rw [show w + (v - w) = v by omega]

/-- **接口 1（未证）：限制引理**——限制后的证明是限制后公式的反驳，规模不增。 -/ def RestrictionLemma : Prop :=
  ∀ (ρ : Restriction) (φ : CNF) (π : ResProof), IsRefutation π φ →
    ∃ π' : ResProof, IsRefutation π' (restrictCNF ρ φ) ∧ proofSize π' ≤ proofSize π

/-- **接口 2（未证，数学上容易）：限制保持不可满足**（缺语义引理 `σ ⊨ φ|ρ → ρ⊕σ ⊨ φ`）。 -/ def RestrictionPreservesUnsat : Prop :=
  ∀ (ρ : Restriction) (φ : CNF), Unsatisfiable φ → Unsatisfiable (restrictCNF ρ φ)

/-- 有限限制空间：`v` 个变量上的 0/1/未定，`3^v` 个元素。 -/ def restrictionsOn (v : ℕ) : Finset (Fin v → Option Bool) := Finset.univ

/-- 有限空间里字面量是否被满足（`l.1 ≥ v` 按「不满足」处理）。 -/ def satisfiedOn {v : ℕ} (ρ : Fin v → Option Bool) (l : Lit) : Bool :=
  if h : l.1 < v then decide (ρ ⟨l.1, h⟩ = some l.2) else false

/-- **接口 3（未证）：Haken 计数引理**——`3^v` 个限制里不满足一条宽度 ≤ w 子句的
至多 `2^w · 3^(v−w)` 个；`haken_survival_arithmetic` 是它的算术骨架。 -/
def HakenSurvivalEstimate : Prop :=
  ∀ (v w : ℕ) (c : Clause), w ≤ v → (∀ l ∈ c, l.1 < v) → clauseWidth c ≤ w →
    ((restrictionsOn v).filter (fun ρ => c.any (satisfiedOn ρ) = false)).card
      ≤ 2 ^ w * 3 ^ (v - w)

/-- **接口 4（未证）：Haken 结构引理**——存在 `ρ` 使 `php n|ρ` 仍不可满足、子句数
严格变小（真要求是包含小号 `php ⌊n/2⌋`，本仓库没有嵌入概念，只登记必要条件）。 -/
def HakenStructureLemma : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ ρ : Restriction,
    Unsatisfiable (restrictCNF ρ (php n)) ∧
    (restrictCNF ρ (php n)).length < (php n).length

/-- **Haken 下界（未证，1985）**：Resolution 反驳鸽巢原理需要指数规模。
这里只登记形状，供 P2 线引用时明确「这是目标，不是定理」。 -/
def HakenLowerBound : Prop :=
  ∀ (n : ℕ) (π : ResProof), IsRefutation π (php n) → 2 ^ (n / 20) ≤ proofSize π

/-! ## §5 缺口账

* `WidthSizeTradeoff` 未证；即使有它，在 `php n` 上要得 `2^Ω(n) ≤ |π|` 还需
  `w(π) − n ≥ Ω(n)`（`php_tradeoff_informative_iff` 说明这是充要条件），本仓库没有
  这样的下界；通常认为 `php n` 有宽度 O(n) 的窄反驳——tradeoff 路线在 PHP 上是死的。
* Haken 路线需要 `RestrictionLemma`、`RestrictionPreservesUnsat`、`HakenSurvivalEstimate`、
  `HakenStructureLemma` 四件 + union bound 归纳；本文件已落地限制定义、宽度不增、
  计数的算术骨架。 -/

/-! ## §6 `#eval` 实测 -/

-- 1) `php 2` 每条公理宽 2（3 条鸽句 + 6 条洞句）；2) 公理宽度最大值 2, 3
#eval (php 2).map clauseWidth
#eval (axiomWidth (php 2), axiomWidth (php 3))
-- 3) `php 1` 两步反驳：证明宽度 = 公理宽度（gap 0），tradeoff 只剩常数 1
#eval (proofWidth phpOneProof, axiomWidth (php 1))
#eval 2 ^ (proofWidth phpOneProof - axiomWidth (php 1))
-- 4) 一步归约结论宽度恰为 n：php 3 上消掉 `phpVar 0 0` 得宽 3 的归结句
#eval clauseWidth (ResStep.resolventLits
  { pivot := phpVar 0 0, left := pigeonClause 3 0, right := holeClause 0 1 0, out := [] })

end PvsNP.ResolutionWidth
