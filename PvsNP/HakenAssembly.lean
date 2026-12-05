/-
  PvsNP/HakenAssembly.lean — 组装件：Haken「窄 ⇒ 宽度 < k」对撞「宽度 ≥ k」

  ## 这块在 Haken 路线里的位置
  * `HakenWidthInjective` 已证：单射钉 + 只赋真 ⇒ 残余公式 `restrictCNF ρ (php n)` 的
    任何 W 反驳宽度 ≥ `k = |hs ρ n|`（`restrictCNF_width_geW_inj`）。
  * `HakenIterate` 已证：若普通 `ResProof` `π` 的每条子句限制后都窄，则
    `restrictProofW ρ (annotate π)` 整条宽度 < k（`proofWidthW_lt_of_narrow`）。
  两者拼起来 ⇒ **不存在「窄」的反驳**。它的逆否就是 Haken 计数要打掉的靶子：
  任何反驳必有一条（限制后）宽度仍 ≥ k 的子句。

  ## 本文件给出
  1. `no_narrow_injective_refutation`：W 口径，逐句窄（`stepWidth < k`）⇒ `False`。
  2. `no_narrow_injective_refutation_clauses`：窄条件改成 `clausesOfW σ` 上宽度 < k。
  3. `no_narrow_of_resproof`：`ResProof` 口径，直接吃 `proofWidthW_lt_of_narrow`。
  4. `exists_wide_clause` / `exists_wide_clause_W`：宽子句必存在（坏事件的形状）。
  5. `hwidth_of_injective_family` / `size_lower_of_injective_family`：
     把宽度下界塞进 `HakenIterate.not_badBound_of_widthLowerBound` 与
     `size_lower_of_iteration`，得到「条件式 2^t ≤ proofSize π」的组装版。

  ## 诚实条款
  * 主定理需要 `1 ≤ n`：`n = 0` 时 `php 0 = [[]]`，空证明 `[]` 就是反驳、`k = |hs ρ 0| = 0`、
    窄条件空真，故 `False` 不成立。`HakenWidthInjective` 的主定理没有此问题，因为它只
    断言 `k ≤ 宽度`（`k = 0` 时任取）。
  * 题面字面写「`∀ c ∈ clausesOf σ, clauseWidth (restrictClause ρ c) < k`」：这条不能直接
    升成逐句窄，因为 `restrictClause` 只会删文字、宽度只减不增——限制后窄并不蕴含原句窄。
    因此 (i) W 口径用等价而可用的「逐句 `stepWidth < k`」/「`clausesOfW` 上原句宽 < k」；
    (ii) 真正带 `restrictClause ρ c` 的版本落在 `ResProof` 一侧（`no_narrow_of_resproof` /
    `exists_wide_clause`），那正是 `HakenIterate` 的 `wideSet` 口径。
  * `size_lower_of_iteration` 的 `hdrop / hB / hcard / hpos` 仍是假设：还缺的是**限制族本身**
    （`|ι| ≥ 4B2^t`、全族 μ 降、`B = 2^n` 的供给，见 `HakenWideSetCount` / `HakenSpaceV3`）。
    本文件只补「宽度下界 ⇒ 坏集不满」这一块，不声称无条件 `2^{Ω(n)}`。
  * 零 `sorry` / 零 `admit` / 零新 `axiom`。
-/
import PvsNP.HakenWidthInjective
import PvsNP.HakenIterate
import PvsNP.RestrictRefutation

set_option linter.unusedSectionVars false

namespace PvsNP.HakenAssembly

open PvsNP.ProofAnalysis (ResProof IsRefutation proofSize Clause CNF)
open PvsNP.PHP (php phpVar)
open PvsNP.ResolutionWidth (clauseWidth stepWidth)
open PvsNP.ResolutionRestriction (restrictClause restrictCNF)
open PvsNP.HakenMeasure (clausesOf mu wideSet)
open PvsNP.RestrictRefutation
open PvsNP.HakenIterate
  (mem_clausesOf proofWidthW_lt_of_narrow size_lower_of_iteration
   not_badBound_of_widthLowerBound)
open PvsNP.HakenWidthInjective
  (PinInjective not_mem_empty_restrictCNF restrictCNF_width_geW_inj)
open PvsNP.PHPRestrictBridge (PinOnlyTrueOn hs)

/-! ## §1 W 口径证明的「所有子句」 -/

/-- W 证明里出现过的所有子句（每步左父句、右父句、结论句）。 -/
def clausesOfW : List WStep → CNF
  | [] => []
  | w :: rest => w.step.left :: w.step.right :: w.step.out :: clausesOfW rest

/-- 每一步的三个子句都在 `clausesOfW` 里。 -/
theorem mem_clausesOfW {σ : List WStep} {w : WStep} (hw : w ∈ σ) :
    w.step.left ∈ clausesOfW σ ∧
      w.step.right ∈ clausesOfW σ ∧ w.step.out ∈ clausesOfW σ := by
  induction σ with
  | nil => simp at hw
  | cons u rest ih =>
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact ⟨by simp [clausesOfW], by simp [clausesOfW], by simp [clausesOfW]⟩
      · obtain ⟨h1, h2, h3⟩ := ih hw'
        exact ⟨by simp [clausesOfW, h1], by simp [clausesOfW, h2], by simp [clausesOfW, h3]⟩

/-! ## §2 逐句窄 ⇒ 整条证明窄 -/

/-- `max` 折叠的严格版：每项 < k 且 0 < k ⇒ 折叠值 < k。 -/
theorem foldr_max_lt {l : List ℕ} {k : ℕ} (h : ∀ a ∈ l, a < k) (hk : 0 < k) :
    l.foldr max 0 < k := by
  induction l with
  | nil => simpa using hk
  | cons a t ih =>
      have ha : a < k := h a List.mem_cons_self
      have ht : t.foldr max 0 < k :=
        ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      simpa using max_lt ha ht

/-- `clausesOfW` 上逐句窄 ⇒ 每一步的 `stepWidth` 都窄。 -/
theorem stepWidth_lt_of_clauses_narrow {k : ℕ} {σ : List WStep}
    (hnarrow : ∀ c ∈ clausesOfW σ, clauseWidth c < k) {w : WStep} (hw : w ∈ σ) :
    stepWidth w.step < k := by
  obtain ⟨h1, h2, h3⟩ := mem_clausesOfW hw
  simp only [stepWidth]
  exact max_lt (hnarrow _ h1) (max_lt (hnarrow _ h2) (hnarrow _ h3))

/-- 每步都窄（且 `0 < k`）⇒ 整条 W 证明的宽度 < k。 -/
theorem proofWidthW_lt_of_stepWidth {k : ℕ} {σ : List WStep}
    (h : ∀ w ∈ σ, stepWidth w.step < k) (hk : 0 < k) : proofWidthW σ < k := by
  unfold proofWidthW
  refine foldr_max_lt ?_ hk
  intro a ha
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
  exact h w hw

/-! ## §3 反驳非空（空 CNF 外） -/

/-- 若 `[] ∉ φ`，则 `φ` 的 W 反驳不可能为空列表。 -/
theorem ne_nil_of_isRefutationW {φ : CNF} {σ : List WStep}
    (hσ : IsRefutationW σ φ) (hnoempty : [] ∉ φ) : σ ≠ [] := by
  intro hnil
  rw [hnil] at hσ
  rcases hσ.2 with h | h
  · simp [lastOutW] at h
  · exact hnoempty h

/-! ## §4 主定理：单射钉 + 只赋真 ⇒ 没有窄反驳（W 口径） -/

/-- **矛盾定理（W 口径，逐句窄版）**：`ρ` 单射钉、只赋真、`|hs ρ n| = k`，
    `σ` 是残余公式 `restrictCNF ρ (php n)` 的 W 反驳，且 `σ` 每一步宽 < k ⇒ `False`。 -/
theorem no_narrow_injective_refutation {ρ : PvsNP.Partial} {n k : ℕ}
    (hn : 1 ≤ n) (hpin : PinOnlyTrueOn ρ n) (hinj : PinInjective ρ n)
    (hk : (hs ρ n).length = k)
    {σ : List WStep} (hσ : IsRefutationW σ (restrictCNF ρ (php n)))
    (hnarrow : ∀ w ∈ σ, stepWidth w.step < k) : False := by
  have hnoempty : [] ∉ restrictCNF ρ (php n) := not_mem_empty_restrictCNF hn hpin hinj
  have hσne : σ ≠ [] := ne_nil_of_isRefutationW hσ hnoempty
  obtain ⟨w₀, hw₀⟩ : ∃ w, w ∈ σ := by
    cases σ with
    | nil => exact absurd rfl hσne
    | cons w t => exact ⟨w, by simp⟩
  have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (hnarrow w₀ hw₀)
  have hlt : proofWidthW σ < k := proofWidthW_lt_of_stepWidth hnarrow hkpos
  have hge : k ≤ proofWidthW σ := restrictCNF_width_geW_inj hpin hinj hk hσ
  omega

/-- **矛盾定理（W 口径，逐句原句宽版）**：窄条件落在 `clausesOfW σ` 的原句宽度上。 -/
theorem no_narrow_injective_refutation_clauses {ρ : PvsNP.Partial} {n k : ℕ}
    (hn : 1 ≤ n) (hpin : PinOnlyTrueOn ρ n) (hinj : PinInjective ρ n)
    (hk : (hs ρ n).length = k)
    {σ : List WStep} (hσ : IsRefutationW σ (restrictCNF ρ (php n)))
    (hnarrow : ∀ c ∈ clausesOfW σ, clauseWidth c < k) : False :=
  no_narrow_injective_refutation hn hpin hinj hk hσ
    (fun _ hw => stepWidth_lt_of_clauses_narrow hnarrow hw)

/-! ## §5 矛盾定理（ResProof 口径，吃 `proofWidthW_lt_of_narrow`） -/

/-- **矛盾定理（`ResProof` 口径）**：`π` 反驳 `php n`，且每条子句**限制后**都窄
    ⇒ `False`。证明链：`proofWidthW_lt_of_narrow` 把逐句窄升成整条窄；同时
    `restriction_of_refutationW` 给出 `restrictProofW ρ (annotate π)` 是残余公式的反驳，
    `restrictCNF_width_geW_inj` 又说它宽 ≥ k；两者对撞。 -/
theorem no_narrow_of_resproof {ρ : PvsNP.Partial} {n k : ℕ}
    (hpin : PinOnlyTrueOn ρ n) (hinj : PinInjective ρ n)
    (hk : (hs ρ n).length = k)
    {π : ResProof} (href : IsRefutation π (php n))
    (hnarrow : ∀ c ∈ clausesOf π, clauseWidth (restrictClause ρ c) < k) : False := by
  have hπne : π ≠ [] := by
    intro hnil
    have hlast : π.lastOut = some [] := href.2
    rw [hnil] at hlast
    simp [ResProof.lastOut] at hlast
  obtain ⟨s₀, hs₀⟩ : ∃ s, s ∈ π := by
    cases π with
    | nil => exact absurd rfl hπne
    | cons s t => exact ⟨s, by simp⟩
  have hleft : s₀.left ∈ clausesOf π := (mem_clausesOf hs₀).1
  have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (hnarrow _ hleft)
  have hlt : proofWidthW (restrictProofW ρ (annotate π)) < k :=
    proofWidthW_lt_of_narrow (W := k) hkpos hnarrow
  have hσ : IsRefutationW (restrictProofW ρ (annotate π)) (restrictCNF ρ (php n)) :=
    restriction_of_refutationW (annotate_isRefutation href)
  have hge : k ≤ proofWidthW (restrictProofW ρ (annotate π)) :=
    restrictCNF_width_geW_inj hpin hinj hk hσ
  omega

/-! ## §6 推论：宽子句必存在（Haken 计数的坏事件） -/

/-- **推论（`ResProof` 口径）**：单射钉 + 只赋真的 `ρ` 下，任何 `php n` 的反驳 `π`
    必有一条子句**限制后宽度 ≥ k**。这正是 `HakenIterate.wideSet k` 要计数的事件；
    若没有它，§5 立刻矛盾。 -/
theorem exists_wide_clause {ρ : PvsNP.Partial} {n k : ℕ}
    (hpin : PinOnlyTrueOn ρ n) (hinj : PinInjective ρ n)
    (hk : (hs ρ n).length = k)
    {π : ResProof} (href : IsRefutation π (php n)) :
    ∃ c ∈ clausesOf π, k ≤ clauseWidth (restrictClause ρ c) := by
  by_contra h
  refine no_narrow_of_resproof hpin hinj hk href ?_
  intro c hc
  by_contra hlt
  exact h ⟨c, hc, not_lt.mp hlt⟩

/-- **推论（W 口径）**：`σ` 反驳残余公式 ⇒ `σ` 有一条原句宽度 ≥ k 的子句。 -/
theorem exists_wide_clause_W {ρ : PvsNP.Partial} {n k : ℕ}
    (hn : 1 ≤ n) (hpin : PinOnlyTrueOn ρ n) (hinj : PinInjective ρ n)
    (hk : (hs ρ n).length = k)
    {σ : List WStep} (hσ : IsRefutationW σ (restrictCNF ρ (php n))) :
    ∃ c ∈ clausesOfW σ, k ≤ clauseWidth c := by
  by_contra h
  refine no_narrow_injective_refutation_clauses hn hpin hinj hk hσ ?_
  intro c hc
  by_contra hlt
  exact h ⟨c, hc, not_lt.mp hlt⟩

/-! ## §7 接进 `HakenIterate`：宽度下界 ⇒ 坏集不满 ⇒ 条件式规模下界 -/

/-- **`HakenIterate.not_badBound_of_widthLowerBound` 的 `hwidth` 供给**：
    若限制族 `ρ i` 逐个都是单射钉 + 只赋真且 `|hs (ρ i) n| = k`，则 `hwidth` 成立。 -/
theorem hwidth_of_injective_family {ι : Type} {ρ : ι → PvsNP.Partial} {n k : ℕ}
    (hpin : ∀ i, PinOnlyTrueOn (ρ i) n) (hinj : ∀ i, PinInjective (ρ i) n)
    (hk : ∀ i, (hs (ρ i) n).length = k) :
    ∀ (i : ι) (σ : List WStep),
      IsRefutationW σ (restrictCNF (ρ i) (php n)) → k ≤ proofWidthW σ :=
  fun i _ hσ => restrictCNF_width_geW_inj (hpin i) (hinj i) (hk i) hσ

/-- **组装版规模下界**：把 `hwidth` 消掉之后的 Haken 条件式。除计数假设
    （`hdrop / hB / hcard / hpos`）外全部由单射钉 + 宽度下界供给。 -/
theorem size_lower_of_injective_family {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : ι → PvsNP.Partial} {n k : ℕ} {ρ₀ : PvsNP.Partial} {π : ResProof} {B t : ℕ}
    (hpin : ∀ i, PinOnlyTrueOn (ρ i) n) (hinj : ∀ i, PinInjective (ρ i) n)
    (hk : ∀ i, (hs (ρ i) n).length = k)
    (href : IsRefutation π (php n))
    (hW : 0 < k)
    (hdrop : ∀ i : ι, mu n (ρ i) < mu n ρ₀)
    (hB : ∀ c ∈ clausesOf π, (wideSet k ρ c).card ≤ B)
    (hcard : 4 * B * 2 ^ t ≤ Fintype.card ι)
    (hpos : 0 < B) :
    2 ^ t ≤ proofSize π :=
  size_lower_of_iteration n ρ₀ k (php n) π ρ href hdrop hB hcard hpos
    (not_badBound_of_widthLowerBound n ρ₀ k (php n) π ρ href hW
      (hwidth_of_injective_family hpin hinj hk))

/-! ## §8 具体数字（`#eval` / `decide`，非证明） -/

-- n = 8、钉 1 只鸽子：k = |hs| = 7，而空证明宽 0 —— 这个 `≠` 就是主定理「窄 < k」的反面
#eval (hs PvsNP.HakenWidthInjective.ρpin8 8).length
#eval proofWidthW ([] : List WStep)

/-- 具体读数：`k = 7` 与空证明宽度 `0` 不相等（`decide` 机检）。 -/
example : (hs PvsNP.HakenWidthInjective.ρpin8 8).length ≠ proofWidthW ([] : List WStep) := by
  decide

end PvsNP.HakenAssembly
