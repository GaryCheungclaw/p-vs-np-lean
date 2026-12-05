/-
  PvsNP/HakenIterate.lean — Haken 1985 的**迭代件**与语义桥（全部条件式）

  `HakenMeasure` 只做了「一步」（计数 ⇒ 好限制存在），`HakenSurvival` 只做了一条子句的
  存活计数，`RestrictRefutation` 只做了「限制后仍是反驳」。本文件把三块接起来：

  §1 算术件：`proofSizeW (annotate π) = proofSize π`、反驳步数 ≤ 规模、`clausesOf` 的成员。
  §2 宽度转移：π 的每条子句限制后 < W ⇒ 限制后的整条 π 宽 < W。
  §3 迭代（无条件）：`restrictAll`/`iterateW`；反驳性沿链保持、规模不增、测度链长 ≤ n+1。
  §4 `StepExists`（每状态有好限制）与 `BadBound`（坏限制 < 总数）：`BadBound ⇒ StepExists`；
     宽度下界 ⇒ `¬BadBound`（好限制不可能存在）。
  §5 主定理 `size_lower_of_iteration`：`¬BadBound` + union bound 定量形态 ⇒ `2^t ≤ proofSize π`。
  §6 PHP 代入：`t = n/4`（常数 `4·2^{5k} ≤ 3^{4k}`，`k≥2`，逐数字验）⇒ 条件式 `2^{n/4} ≤ 规模`。
  §7 `HakenSurvival` 语义桥：满足 ⇒ killed；全杀光 ⇒ 限制后空 CNF ⇒ 无反驳。
  §8 缺口清单 + `#eval`。

  诚实条款：**没有**无条件 `2^Ω(n)`，`HakenMain` 仍未证；主定理要的 `hwidth`
  （残余公式的宽度下界）就是 Haken 的 G2，仓库没有；零 `sorry`/`admit`/新 `axiom`。
-/
import PvsNP.HakenMeasure
import PvsNP.HakenSurvival
import PvsNP.RestrictRefutation

set_option linter.unusedSectionVars false

namespace PvsNP.HakenIterate

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.ResolutionWidth (clauseWidth stepWidth proofWidth foldr_max_le le_foldr_max)
open PvsNP.ResolutionRestriction
  (restrictClause restrictCNF restrictStep ClauseKilled mem_restrictCNF)
open PvsNP.HakenMeasure
open PvsNP.RestrictRefutation

/-! ## §1 基本算术件 -/

/-- `WStep` 口径的规模与 `proofSize` 逐项同口径，标注不改变规模。 -/
theorem proofSizeW_annotate (π : ResProof) : proofSizeW (annotate π) = proofSize π := by
  induction π with
  | nil => rfl
  | cons s t ih =>
      show stepSizeW s + proofSizeW (annotate t) = stepSizeW s + proofSize t
      rw [ih]

/-- 合法派生里出现的每一步都 `Legal`。 -/
theorem legal_of_mem {avail : CNF} {steps : List ResStep} {s : ResStep}
    (hv : ValidFrom avail steps) (hs : s ∈ steps) : s.Legal := by
  induction steps generalizing avail with
  | nil => simp at hs
  | cons t rest ih =>
      simp only [ValidFrom] at hv
      obtain ⟨hleg, -, -, hrest⟩ := hv
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact hleg
      · exact ih hrest hs'

/-- **反驳的步数 ≤ 规模**：每一步的左父句都含 pivot 正文字，故单步 ≥ 1 个符号。 -/
theorem length_le_proofSize {φ : CNF} {π : ResProof} (h : IsRefutation π φ) :
    π.length ≤ proofSize π := by
  have hmap : ∀ x ∈ π.map (fun s => s.left.length + s.right.length + s.out.length), 1 ≤ x := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    have hleg : s.Legal := legal_of_mem h.1 hs
    have hpos : 0 < s.left.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem hleg.1)
    omega
  have := List.length_le_sum_of_one_le _ hmap
  simpa [proofSize] using this

/-- `π` 中任一步的三个子句都在 `clausesOf π` 里。 -/
theorem mem_clausesOf : ∀ {π : ResProof} {s : ResStep}, s ∈ π →
    s.left ∈ clausesOf π ∧ s.right ∈ clausesOf π ∧ s.out ∈ clausesOf π
  | [], _, hs => by simp at hs
  | t :: rest, s, hs => by
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨by simp [clausesOf], by simp [clausesOf], by simp [clausesOf]⟩
      · obtain ⟨h1, h2, h3⟩ := mem_clausesOf hs'
        exact ⟨by simp [clausesOf, h1], by simp [clausesOf, h2], by simp [clausesOf, h3]⟩

/-! ## §2 宽度转移：逐句变窄 ⇒ 整条证明变窄

`restrictStep` 的三个子句就是三个父句/结论句加 `ρ` 过滤（`ResolutionRestriction` 的定义），
故「π 的每条子句限制后 < W」逐级升到「限制后的 π 宽 < W」。 -/

/-- **宽度转移（核心）**：π 的每条子句限制后 < W ⇒ `restrictProofW ρ (annotate π)` 的宽 < W。 -/
theorem proofWidthW_lt_of_narrow {W : ℕ} (hW : 0 < W) {ρ : Assignment} {π : ResProof}
    (hnarrow : ∀ c ∈ clausesOf π, clauseWidth (restrictClause ρ c) < W) :
    proofWidthW (restrictProofW ρ (annotate π)) < W := by
  unfold proofWidthW
  have hle : (List.map (fun w => stepWidth w.step) (restrictProofW ρ (annotate π))).foldr max 0
      ≤ W - 1 := by
    refine foldr_max_le ?_
    intro a ha
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp ha
    obtain ⟨w, hw, htry⟩ := List.mem_filterMap.mp hw'
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
    have hstep : w'.step = restrictStep ρ s := by
      by_cases hk : keepWB ρ ⟨s, WKind.res⟩ = true
      · have hsome : tryRestrictW ρ ⟨s, WKind.res⟩ = some (restrictWStep ρ ⟨s, WKind.res⟩) := by
          simp [tryRestrictW, hk]
        rw [hsome] at htry
        cases htry
        exact restrictWStep_step ρ ⟨s, WKind.res⟩
      · have hnone : tryRestrictW ρ ⟨s, WKind.res⟩ = none := by simp [tryRestrictW, hk]
        rw [hnone] at htry
        exact absurd htry (by simp)
    rw [hstep]
    obtain ⟨c1, c2, c3⟩ := mem_clausesOf hs
    have hlt : stepWidth (restrictStep ρ s) < W := by
      simp only [stepWidth, restrictStep]
      exact max_lt (hnarrow s.left c1) (max_lt (hnarrow s.right c2) (hnarrow s.out c3))
    omega
  omega

/-! ## §3 迭代本身：一串限制依次作用

这里的「迭代」是 Haken 限制树的一条链：第 `i` 步把前一步的公式和反驳同时限制。
三条无条件事实（反驳性保持、规模不增、测度每步降 1 ⇒ 链长有限）都在本节机检。 -/

/-- 依次把一串限制作用到公式上。 -/
def restrictAll : CNF → List Assignment → CNF
  | φ, [] => φ
  | φ, ρ :: rest => restrictAll (restrictCNF ρ φ) rest

/-- 依次把一串限制作用到（`W` 口径的）证明上。 -/
def iterateW : List WStep → List Assignment → List WStep
  | π, [] => π
  | π, ρ :: rest => iterateW (restrictProofW ρ π) rest

/-- **反驳性沿链保持**（空句不被杀，见 `restriction_of_refutationW`）。 -/
theorem iterateW_isRefutationW {φ : CNF} {π : List WStep} (h : IsRefutationW π φ)
    (ρs : List Assignment) :
    IsRefutationW (iterateW π ρs) (restrictAll φ ρs) := by
  induction ρs generalizing φ π with
  | nil => exact h
  | cons ρ rest ih => exact ih (restriction_of_refutationW h)

/-- **链长有限**：每步 μ 严格降 ⇒ `μ(f t) + t ≤ μ(f 0)`。 -/
theorem mu_chain_add (n : ℕ) (f : ℕ → Partial) :
    ∀ t, (∀ k < t, mu n (f (k + 1)) < mu n (f k)) → mu n (f t) + t ≤ mu n (f 0)
  | 0, _ => by simp
  | t + 1, h => by
      have ih := mu_chain_add n f t (fun k hk => h k (by omega))
      have hk := h t (by omega)
      omega

/-- 可行链长 ≤ `μ(f 0)`，特别地 ≤ `n + 1`（Haken 的迭代良基性）。 -/
theorem iteration_bounded (n : ℕ) (f : ℕ → Partial) (t : ℕ)
    (h : ∀ k < t, mu n (f (k + 1)) < mu n (f k)) : t ≤ n + 1 := by
  have h1 := mu_chain_add n f t h
  have h2 := mu_le_succ n (f 0)
  omega

/-! ## §4 两个显式条件：`StepExists` 与 `BadBound` -/

section Conditions

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **`StepExists`**（迭代性）：链上每个状态都有一条族内限制使 μ 降、且 π 每条子句变窄。
这是 Haken 归纳的「一步」，**不是**规模下界；对 `pin` 限制，「降」可精确化成「降 1」。 -/
def StepExists (n W : ℕ) (ρ : ι → Partial) : Prop :=
  ∀ (φ : CNF) (π : ResProof) (ρ₀ : Partial), IsRefutation π φ → 0 < mu n ρ₀ →
    ∃ i : ι, mu n (ρ i) < mu n ρ₀ ∧
      ∀ c ∈ clausesOf π, clauseWidth (restrictClause (ρ i) c) < W

/-- **`BadBound`**：坏限制数（μ 没降 或 有子句限制后仍宽）**严格小于**限制总数。
Haken 的 union bound 就是要证它；这里把它写成显式条件。 -/
def BadBound (n : ℕ) (ρ₀ : Partial) (W : ℕ) (π : ResProof) (ρ : ι → Partial) : Prop :=
  (badSet n ρ₀ W π ρ).card < Fintype.card ι

/-- **`BadBound` ⇒ 好限制存在**（`haken_good_restriction` 的「不估 B」版）。 -/
theorem good_of_badBound (n : ℕ) (ρ₀ : Partial) (W : ℕ) (π : ResProof)
    (ρ : ι → Partial) (hbad : BadBound n ρ₀ W π ρ) :
    ∃ i : ι, mu n (ρ i) < mu n ρ₀ ∧
      ∀ c ∈ clausesOf π, clauseWidth (restrictClause (ρ i) c) < W := by
  have hex : ∃ i : ι, isBadB n ρ₀ W π (ρ i) = false := by
    by_contra hall
    have hfull : badSet n ρ₀ W π ρ = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and]
      cases h : isBadB n ρ₀ W π (ρ i) with
      | false => exact absurd ⟨i, h⟩ hall
      | true => rfl
    unfold BadBound at hbad
    rw [hfull, Finset.card_univ] at hbad
    exact absurd hbad (lt_irrefl _)
  obtain ⟨i, hi⟩ := hex
  obtain ⟨hnd, hany⟩ := Bool.or_eq_false_iff.mp hi
  refine ⟨i, ?_, ?_⟩
  · have hdec : decide (mu n (ρ i) < mu n ρ₀) = true := by
      unfold noDropB at hnd; simpa using hnd
    exact of_decide_eq_true hdec
  · intro c hc
    have hcf : wideSurvivesB W (ρ i) c = false := by
      have h' := List.any_eq_false.mp hany c hc
      cases hh : wideSurvivesB W (ρ i) c with
      | false => rfl
      | true => exact absurd hh h'
    have hnot : ¬ W ≤ clauseWidth (restrictClause (ρ i) c) := by
      apply of_decide_eq_false; simpa [wideSurvivesB] using hcf
    omega

/-- **`BadBound`（逐状态）⇒ `StepExists`**：把上一条在链上每一点都接一遍。 -/
theorem stepExists_of_badBound (n W : ℕ) (ρ : ι → Partial)
    (hbad : ∀ (φ : CNF) (π : ResProof) (ρ₀ : Partial), IsRefutation π φ → 0 < mu n ρ₀ →
      BadBound n ρ₀ W π ρ) :
    StepExists n W ρ := by
  intro φ π ρ₀ href hμ
  obtain ⟨i, hlt, hnarrow⟩ := good_of_badBound n ρ₀ W π ρ (hbad φ π ρ₀ href hμ)
  exact ⟨i, hlt, hnarrow⟩

/-- **宽度下界（G2）反驳掉「好限制存在」** ⇒ `BadBound` 不可能成立。 -/
theorem not_badBound_of_widthLowerBound (n : ℕ) (ρ₀ : Partial) (W : ℕ) (φ : CNF)
    (π : ResProof) (ρ : ι → Partial)
    (href : IsRefutation π φ)
    (hW : 0 < W)
    (hwidth : ∀ (i : ι) (σ : List WStep),
      IsRefutationW σ (restrictCNF (ρ i) φ) → W ≤ proofWidthW σ) :
    ¬ BadBound n ρ₀ W π ρ := by
  intro hbad
  obtain ⟨i, -, hnarrow⟩ := good_of_badBound n ρ₀ W π ρ hbad
  have hlt : proofWidthW (restrictProofW (ρ i) (annotate π)) < W :=
    proofWidthW_lt_of_narrow hW hnarrow
  have href' : IsRefutationW (restrictProofW (ρ i) (annotate π)) (restrictCNF (ρ i) φ) :=
    restriction_of_refutationW (annotate_isRefutation href)
  have := hwidth i _ href'
  omega

/-- **主定理（Haken 的算术核心，条件式）**：`|ι| ≥ 4B2^t` + 全族 μ 降 + `¬BadBound`
    ⇒ `2^t ≤ proofSize π`。证明：`¬BadBound ⇒ |ι| ≤ badSet.card`，
    union bound `badSet.card ≤ noDropSet.card + 3|π|B = 3|π|B`，
    故 `4B2^t ≤ 3|π|B`，消 `B` 得 `4·2^t ≤ 3|π|`，即 `2^t ≤ |π| ≤ proofSize π`。 -/
theorem size_lower_of_iteration (n : ℕ) (ρ₀ : Partial) (W : ℕ) (φ : CNF)
    (π : ResProof) (ρ : ι → Partial) {B t : ℕ}
    (href : IsRefutation π φ)
    (hdrop : ∀ i : ι, mu n (ρ i) < mu n ρ₀)
    (hB : ∀ c ∈ clausesOf π, (wideSet W ρ c).card ≤ B)
    (hcard : 4 * B * 2 ^ t ≤ Fintype.card ι)
    (hpos : 0 < B)
    (hnotbad : ¬ BadBound n ρ₀ W π ρ) :
    2 ^ t ≤ proofSize π := by
  -- 全族 μ 都降 ⇒ `noDropSet` 为空 ⇒ 基数 0
  have h0 : (noDropSet n ρ₀ ρ).card = 0 := by
    have hsub : noDropSet n ρ₀ ρ ⊆ ∅ := by
      intro i hi
      simp only [noDropSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hlt : mu n (ρ i) < mu n ρ₀ := hdrop i
      simp [noDropB, hlt] at hi
    have := Finset.card_le_card hsub
    rw [Finset.card_empty] at this
    omega
  -- `¬BadBound` ⇒ 坏集满员
  have hfull : Fintype.card ι ≤ (badSet n ρ₀ W π ρ).card := Nat.le_of_not_lt hnotbad
  -- union bound 的定量形态
  have hcount : (badSet n ρ₀ W π ρ).card ≤ 3 * π.length * B := by
    have := haken_bad_event_bound_three n ρ₀ W π ρ hB
    omega
  have hι : 4 * B * 2 ^ t ≤ 3 * π.length * B := le_trans hcard (le_trans hfull hcount)
  have hcancel : (4 * 2 ^ t) * B ≤ (3 * π.length) * B := by
    calc (4 * 2 ^ t) * B = 4 * B * 2 ^ t := by ring
      _ ≤ 3 * π.length * B := hι
      _ = (3 * π.length) * B := by ring
  have h3 : 4 * 2 ^ t ≤ 3 * π.length := Nat.le_of_mul_le_mul_right hcancel hpos
  have h4 : 3 * π.length ≤ 3 * proofSize π :=
    Nat.mul_le_mul_left 3 (length_le_proofSize href)
  have h5 : 4 * 2 ^ t ≤ 3 * proofSize π := le_trans h3 h4
  omega

end Conditions

/-! ## §5 算术：`4·2^{5k} ≤ 3^{4k}`（`k ≥ 2`；`k=2` 是 `4096 ≤ 6561`，每步左×32、右×81） -/

/-- 逐位对账：`k+1` 步时左边 ×32、右边 ×81。 -/
theorem four_mul_two_pow_le_three_pow (k : ℕ) (hk : 2 ≤ k) :
    4 * 2 ^ (5 * k) ≤ 3 ^ (4 * k) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have h5 : 5 * (k + 1) = 5 * k + 5 := by ring
      have h4 : 4 * (k + 1) = 4 * k + 4 := by ring
      rw [h5, h4, pow_add, pow_add]
      have e1 : (2 : ℕ) ^ 5 = 32 := by norm_num
      have e2 : (3 : ℕ) ^ 4 = 81 := by norm_num
      rw [e1, e2]
      calc 4 * (2 ^ (5 * k) * 32) = 32 * (4 * 2 ^ (5 * k)) := by ring
        _ ≤ 32 * 3 ^ (4 * k) := Nat.mul_le_mul_left 32 ih
        _ ≤ 3 ^ (4 * k) * 81 := by
            rw [Nat.mul_comm 32]
            exact Nat.mul_le_mul_left _ (by norm_num)

/-! ## §6 PHP 代入：条件式 `2^{n/4}`（`ι = Fin (3^n)`、`B = 2^n` 是 Haken 计数 `2^W·3^{v-W}` 在 `v=W=n` 的值） -/

/-- **PHP 条件式指数下界**：`n = 4k`、`k ≥ 2` 时 `2^(n/4) ≤ proofSize π`（带全部假设）。 -/
theorem php_size_lower_conditional {n k : ℕ} (hk : 2 ≤ k) (hn : n = 4 * k)
    {ρ₀ : Partial} {π : ResProof} {ρ : Fin (3 ^ n) → Partial}
    (href : IsRefutation π (php n))
    (hdrop : ∀ i : Fin (3 ^ n), mu n (ρ i) < mu n ρ₀)
    (hB : ∀ c ∈ clausesOf π, (wideSet n ρ c).card ≤ 2 ^ n)
    (hwidth : ∀ (i : Fin (3 ^ n)) (σ : List WStep),
      IsRefutationW σ (restrictCNF (ρ i) (php n)) → n ≤ proofWidthW σ) :
    2 ^ (n / 4) ≤ proofSize π := by
  have hn4 : n / 4 = k := by omega
  have hcard : 4 * 2 ^ n * 2 ^ (n / 4) ≤ Fintype.card (Fin (3 ^ n)) := by
    have hc : Fintype.card (Fin (3 ^ n)) = 3 ^ n := by simp
    rw [hc, hn4, hn]
    have h2 : 2 ^ (4 * k) * 2 ^ k = 2 ^ (5 * k) := by
      rw [← pow_add]; congr 1; ring
    calc 4 * 2 ^ (4 * k) * 2 ^ k = 4 * (2 ^ (4 * k) * 2 ^ k) := by ring
      _ = 4 * 2 ^ (5 * k) := by rw [h2]
      _ ≤ 3 ^ (4 * k) := four_mul_two_pow_le_three_pow k hk
  refine size_lower_of_iteration n ρ₀ n (php n) π ρ href hdrop hB hcard (by positivity) ?_
  exact not_badBound_of_widthLowerBound n ρ₀ n (php n) π ρ href (by omega) hwidth

/-! ## §7 `HakenSurvival` 的语义桥（满足 ⇒ killed；全杀光 ⇒ 空 CNF ⇒ 无反驳） -/

/-- 三值限制转成 `Partial`（`Fin v` 外一律 `none`）。 -/
def toPartial {v : ℕ} (ρ : Fin v → PvsNP.HakenSurvival.RV) : Partial :=
  fun m => if h : m < v then ρ ⟨m, h⟩ else none

/-- 生存结构的子句翻成字面量表：第 `i` 个文字 = `(vars i, pol i)`。 -/
def hsClauseToClause {v : ℕ} (c : PvsNP.HakenSurvival.Clause v) : Clause :=
  (List.finRange c.w).map (fun i => ((c.vars i).val, c.pol i))

/-- **桥（语义）：三值「满足」⇒ 字面量表的 `ClauseKilled`。 -/
theorem satisfied_imp_killed {v : ℕ} {ρ : Fin v → PvsNP.HakenSurvival.RV}
    {c : PvsNP.HakenSurvival.Clause v}
    (h : PvsNP.HakenSurvival.satisfied ρ c) :
    ClauseKilled (toPartial ρ) (hsClauseToClause c) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨((c.vars i).val, c.pol i), ?_, ?_⟩
  · exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  · change (if h : (c.vars i).val < v then ρ ⟨(c.vars i).val, h⟩ else none) = some (c.pol i)
    split_ifs with h
    · exact hi
    · exact absurd (c.vars i).isLt h

/-- **`exists_restriction_kills` 的字面量读数**：存在一条三值限制，把整张 CNF 杀光。 -/
theorem exists_kill_all {v w : ℕ} (φ : Finset (PvsNP.HakenSurvival.Clause v))
    (hφ : ∀ c ∈ φ, w ≤ c.w)
    (hsmall : (φ.card : ℚ) * (2 / 3) ^ w < 1) :
    ∃ ρ : Fin v → PvsNP.HakenSurvival.RV,
      ∀ c ∈ φ, ClauseKilled (toPartial ρ) (hsClauseToClause c) := by
  obtain ⟨ρ, hρ⟩ := PvsNP.HakenSurvival.exists_restriction_kills φ hφ hsmall
  refine ⟨ρ, fun c hc => ?_⟩
  by_cases hs : PvsNP.HakenSurvival.satisfied ρ c
  · exact satisfied_imp_killed hs
  · exact absurd ((PvsNP.HakenSurvival.survives_iff_not_satisfied ρ c).mpr hs) (hρ c hc)

/-- 全杀光 ⇒ 限制后公式为空 CNF。 -/
theorem restrictCNF_eq_nil_of_all_killed {ρ : Assignment} {φ : CNF}
    (h : ∀ c ∈ φ, ClauseKilled ρ c) : restrictCNF ρ φ = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c' hc'
  obtain ⟨c, hc, hnk, -⟩ := (mem_restrictCNF ρ φ c').mp hc'
  exact hnk (h c hc)

/-- 空 CNF 不接受任何（W 口径的）反驳：第一步的父句必须已在 `avail = []` 里。 -/
theorem not_OK_nil (w : WStep) : ¬ w.OK ([] : CNF) := by
  obtain ⟨s, k⟩ := w
  cases k <;> simp [WStep.OK]
theorem validFromW_nil_eq_nil {π : List WStep} (h : ValidFromW ([] : CNF) π) : π = [] := by
  cases π with
  | nil => rfl
  | cons w rest => exact absurd h.1 (not_OK_nil w)
/-- **空 CNF 没有反驳（W 口径）**：`[]` 不在公理里，而空 `avail` 撑不起任何一步。 -/
theorem no_refutationW_nil (π : List WStep) : ¬ IsRefutationW π [] := by
  rintro ⟨hvalid, hlast | hempty⟩
  · have hnil : π = [] := validFromW_nil_eq_nil hvalid
    rw [hnil] at hlast
    simp [lastOutW] at hlast
  · simp at hempty

/-- **桥（收口）**：若 `ρ` 把 `φ` 的每条子句都杀光，则 `φ` **没有**反驳。
证明正好用 `restriction_of_refutationW`：反驳限制后得到空 CNF 的反驳，与上一条矛盾。 -/
theorem no_refutationW_of_all_killed {φ : CNF} {ρ : Assignment}
    (h : ∀ c ∈ φ, ClauseKilled ρ c) (π : List WStep) : ¬ IsRefutationW π φ := by
  intro href
  have h' := restriction_of_refutationW (ρ := ρ) href
  rw [restrictCNF_eq_nil_of_all_killed h] at h'
  exact no_refutationW_nil _ h'

/-! ## §8 缺口清单与 `#eval`

**还差的一块（G2）**：主定理要的 `hwidth`（`∀ i σ, IsRefutationW σ (restrictCNF (ρ i) φ) → W ≤ proofWidthW σ`）
是「残余公式的宽度下界」。仓库只有整体 `php n` 的 `n ≤ proofWidth π`（`php_width_ge`），没有
「`restrictCNF ρ (php n)` 里嵌着 `php k` 残余」与「`k ≤ proofWidth σ`」两条。补上后
`php_size_lower_conditional` 即可消 `hwidth`；`hB`（`2^n`）由 `HakenSurvival.card_surv_gen` 供给。
`StepExists`/`BadBound` 是同一计数的两面：宽度下界使 `BadBound` 不成立，`¬BadBound` + union bound 才给出 `2^t ≤ |π|`。 -/

-- 1) 测度：php 2 空限制 3，钉一只后 2（Haken 的 μ 每步降 1 的具体读数）
#eval (mu 2 (fun _ => none), mu 2 (crit 0 0))
-- 2) 算术对账：`4·32^2 = 4096 ≤ 6561 = 81^2`；`4·32^3 = 131072 ≤ 531441 = 81^3`
#eval (4 * 2 ^ (5 * 2), 3 ^ (4 * 2))
#eval (4 * 2 ^ (5 * 3), 3 ^ (4 * 3))
-- 3) php 3 上连钉两只：μ 4 → 2，可迭代步数 2 ≤ 4
#eval (mu 3 (fun _ => none), mu 3 (crit 0 0), mu 3 (pin (crit 0 0) 1 1))

end PvsNP.HakenIterate
