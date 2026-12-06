/-
  PvsNP/HakenLayerBridge.lean — 跨层桥：从 `k` 层到 `k-1` 层的那一步

  ## 这一步在 Haken 归纳里的位置

  `HakenUnitStepFam` 造的是**层内**单步族 `unitFam n k`：固定 `k`，成员 `unitRho k p h0`
  在 `ρS k` 的基础上钉一只**多余鸽** `p > k`，`μ` 从 `k+2` 降到 `k+1`（恰降 1），
  残余仍逐字含 `php k`。但它**过不了层**：见本文件 §5 的否定性定理
  `unitRho_not_embeds_pred` —— 每个 `unitRho` 成员的边界洞 `k-1` 仍对留鸽 `≤ k` 未定
  （`none`），故鸽子句宽度是 `k` 而不是 `k-1`，`php (k-1)` 嵌不进去。**嵌入先破在这里。**

  跨层那一步必须换形状：本文件把限制 `layerDown k h0` 明确定出来——

  * **边界洞填假**：行 `q ≤ k-1` 的洞 `k-1` 一格 `none → false`
    （这 `k` 格正是 `php (k-1)` 鸽子句从宽度 `k` 收到宽度 `k-1` 的来源）；
  * **边界鸽钉真**：把第 `k` 只鸽子钉到洞 `h0`（`h0 < k`）上 `true`。这一步是 `μ` 恰降 1
    的**唯一**来源：`false` 不改 `pinned`（`pinned` 只认 `some true`），所以纯填假一格
    `μ` 一格不降；只有钉真才让鸽 `k` 从活变死。

  机检结论（`n ≥ k ≥ 1`）：
  * `layerDown_drop`：`μ (ρS k) = μ (layerDown k h0) + 1`，且 `layerDown_mu : μ = k`；
  * `layerDown_embeds`：`EmbedsPhp n (k-1) (layerDown k h0)`——残余**逐字**含 `php (k-1)`；
  * `layerDown_sizeNonIncreasing`：限制不增证明规模（沿用 `HakenInductionNew`，无条件）。

  ## 全链 `n → 0`

  `fullChain n t = ρS (n-t)`（与 `HakenResidualInv.rhoChain` **定义同一**，
  `fullChain_eq_rhoChain = rfl`）。`fullChain_step`：每步 `μ` 恰降 1；
  `fullChain_mu`：`μ = n+1-t`；`fullChain_embeds`：末态残余逐字含 `php (n-t)`。
  走到 `t = n`：`μ = 1`、残余嵌 `php 0 = [[]]`（`fullChain_end`）。**全链通。**
  `layerDown k h0` 与链上第 `k-1` 层同 `μ`、同嵌入目标（`layerDown_is_level`），
  即它是那条链上「用一条只改 `k` 格边界 + 钉一只鸽的显式限制走一步」的见证。

  ## 为什么必须钉「边界鸽」而不是「多余鸽」

  层内族钉的是 `p > k`（仍在 `php k` 之外），故 `php k` 的 `k+1` 只鸽一只不死，`μ` 卡在 `k+1`。
  跨层要 `μ = k`，只能钉 `php k` 里**最后那只**鸽 `k`（它正好是 `php (k-1)` 之外的那只），
  这就是「边界鸽」。钉它 `php k` 的嵌入随之失效——但 `php (k-1)` 的嵌入成立，目标自动换成下一层。
  这不是失败，是强制的换标（`unitRho` 换不了，`layerDown` 能换）。

  ## 零基础

  零 `sorry` / 零新增 `axiom`；只读 import `HakenUnitStepFam` / `HakenResidualInv` /
  `HakenInductionNew`；只写本文件。
-/
import PvsNP.HakenUnitStepFam
import PvsNP.HakenResidualInv
import PvsNP.HakenInductionNew

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000

namespace PvsNP.HakenLayerBridge

open PvsNP.ProofAnalysis (Clause CNF ResProof proofSize)
open PvsNP.PHP (php phpVar phpVar_inj pigeonClause holeClause
  pigeonClause_mem_php holeClause_mem_php)
open PvsNP.HakenMeasure (Partial mu alive mem_alive pinned)
open PvsNP.ResolutionWidth (clauseWidth mem_php_cases pigeon_of_pos_mem)
open PvsNP.ResolutionRestriction
  (ClauseKilled restrictClause restrictCNF mem_restrictCNF mem_restrictClause)
open PvsNP.HakenStructRestrict
  (ρS ρS_mem ρS_mem_ge ρS_extra_true ρS_extra_false filter_range_lt)
open PvsNP.HakenResidualInv (EmbedsPhp StructAt embeds_of_struct structAt_rhoS struct_mu
  mem_pigeonClause rhoChain chain_mu walk_mu walk_embeds)
open PvsNP.HakenUnitStepFam (unitRho unitRho_pigeon_clause unitRho_pigeon_width
  clauseWidth_pigeonClause phpVar_ne_of_fst_ne)
open PvsNP.HakenInductionNew (SizeNonIncreasing sizeNonIncreasing_all)

/-! ## §1 跨层限制 `layerDown k h0` 与它在 `phpVar` 上的读数 -/

/-- **跨层限制**：从 `ρS k` 出发，把行 `q ≤ k-1` 在边界洞 `k-1` 上的一格填 `false`
    （`php (k-1)` 鸽子句由此从宽 `k` 收到宽 `k-1`），再把边界鸽 `k` 钉到洞 `h0` 上 `true`
    （`μ` 恰降 1 的唯一来源）。`h0 < k` 保证不钉到边界洞 `k-1` 的假格上。 -/
def layerDown (k h0 : ℕ) : Partial :=
  fun v =>
    let p := (Nat.unpair v).1
    let h := (Nat.unpair v).2
    if p = k ∧ h = h0 then some true
    else if p ≤ k - 1 ∧ h = k - 1 then some false
    else ρS k v

/-- `layerDown` 在 `phpVar p h` 上的分情形读数。 -/
theorem layerDown_apply (k h0 p h : ℕ) :
    layerDown k h0 (phpVar p h)
      = if p = k ∧ h = h0 then some true
        else if p ≤ k - 1 ∧ h = k - 1 then some false
        else ρS k (phpVar p h) := by
  simp [layerDown, phpVar]

/-- 边界鸽 `k` 在洞 `h0` 上钉真。 -/
theorem layerDown_pin {k h0 : ℕ} : layerDown k h0 (phpVar k h0) = some true := by
  rw [layerDown_apply]; simp

/-- 行 `q ≤ k-1` 的边界洞 `k-1`：`none → false`。 -/
theorem layerDown_boundary {k h0 q : ℕ} (hk1 : 1 ≤ k) (hq : q ≤ k - 1) :
    layerDown k h0 (phpVar q (k - 1)) = some false := by
  have hqk : q ≠ k := by omega
  rw [layerDown_apply]
  simp [hqk, hq]

/-- 行 `q ≤ k-1`、洞 `h < k-1`：仍未定。 -/
theorem layerDown_free {k h0 q h : ℕ} (hk1 : 1 ≤ k) (hq : q ≤ k - 1) (hh : h < k - 1) :
    layerDown k h0 (phpVar q h) = none := by
  have hqk : q ≠ k := by omega
  have hhne : h ≠ k - 1 := by omega
  rw [layerDown_apply]
  have h1 : ¬ (q = k ∧ h = h0) := fun hh' => hqk hh'.1
  have h2 : ¬ (q ≤ k - 1 ∧ h = k - 1) := fun hh' => hhne hh'.2
  rw [ite_eq_right h1, ite_eq_right h2]
  exact ρS_mem (by omega) (by omega)

/-- 行 `q ≤ k-1`、洞 `h ≥ k-1`：钉假（含边界洞与洞外洞）。 -/
theorem layerDown_ge {k h0 q h : ℕ} (hk1 : 1 ≤ k) (hq : q ≤ k - 1) (hh : k - 1 ≤ h) :
    layerDown k h0 (phpVar q h) = some false := by
  have hqk : q ≠ k := by omega
  rw [layerDown_apply]
  have h1 : ¬ (q = k ∧ h = h0) := fun hh' => hqk hh'.1
  by_cases he : q ≤ k - 1 ∧ h = k - 1
  · rw [ite_eq_right h1, ite_eq_left he]
  · rw [ite_eq_right h1, ite_eq_right he]
    have hkh : k ≤ h := by omega
    exact ρS_mem_ge (by omega) hkh

/-- 多余鸽 `p > k`：专属洞 `p-1` 上仍是 `ρS k` 的钉真（`layerDown` 不碰它）。 -/
theorem layerDown_extra_true {k h0 p : ℕ} (hkp : k < p) :
    layerDown k h0 (phpVar p (p - 1)) = some true := by
  rw [layerDown_apply]
  have h1 : ¬ (p = k ∧ p - 1 = h0) := by omega
  have h2 : ¬ (p ≤ k - 1 ∧ p - 1 = k - 1) := by omega
  rw [ite_eq_right h1, ite_eq_right h2]
  exact ρS_extra_true hkp

/-- 留鸽 `p < k` 永不被 `layerDown` 钉真（它们仍是下一层的活材）。 -/
theorem layerDown_never_true {k h0 p h : ℕ} (hpk : p < k) :
    layerDown k h0 (phpVar p h) ≠ some true := by
  rw [layerDown_apply]
  have h1 : ¬ (p = k ∧ h = h0) := by omega
  by_cases h2 : p ≤ k - 1 ∧ h = k - 1
  · rw [ite_eq_right h1, ite_eq_left h2]; simp
  · rw [ite_eq_right h1, ite_eq_right h2]
    intro hv
    by_cases hh : h < k
    · rw [ρS_mem (by omega) hh] at hv; exact absurd hv (by simp)
    · rw [ρS_mem_ge (by omega) (by omega)] at hv; exact absurd hv (by simp)

/-- `layerDown` 是 `ρS k` 的**细化**：`ρS k` 已定的格，`layerDown` 一格不改。 -/
theorem layerDown_refines {k h0 p h : ℕ} (hh0 : h0 < k)
    (hv : ρS k (phpVar p h) ≠ none) :
    layerDown k h0 (phpVar p h) = ρS k (phpVar p h) := by
  rw [layerDown_apply]
  by_cases h1 : p = k ∧ h = h0
  · exfalso
    exact hv (by rw [h1.1, h1.2]; exact ρS_mem (le_refl k) hh0)
  · by_cases h2 : p ≤ k - 1 ∧ h = k - 1
    · exfalso
      obtain ⟨hpk, rfl⟩ := h2
      exact hv (by rw [ρS_mem (by omega) (by omega)])
    · rw [ite_eq_right h1, ite_eq_right h2]

/-! ## §2 测度：`μ (layerDown k h0) = k`，且 `μ` 恰降 1 -/

/-- 单步后活鸽恰是 `{0,…,k-1}`：`p = k` 被钉死，`p > k` 沿用 `ρS k` 的专属钉真，
    `p < k` 永不被钉真。 -/
theorem layerDown_alive {k h0 n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hh0 : h0 < k) :
    alive n (layerDown k h0) = Finset.range k := by
  ext p
  rw [mem_alive, Finset.mem_range]
  constructor
  · rintro ⟨hp1, hnp⟩
    by_contra hpk
    have hkp : k ≤ p := by omega
    rcases Nat.lt_or_eq_of_le hkp with hlt | heq
    · exact hnp ⟨p - 1, by omega, layerDown_extra_true hlt⟩
    · subst heq
      exact hnp ⟨h0, by omega, layerDown_pin⟩
  · intro hpk
    refine ⟨by omega, ?_⟩
    rintro ⟨h, _hh, hv⟩
    exact layerDown_never_true hpk hv

/-- **主目标①**：`μ (layerDown k h0) = k`。 -/
theorem layerDown_mu {k h0 n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hh0 : h0 < k) :
    mu n (layerDown k h0) = k := by
  unfold mu
  rw [layerDown_alive hk1 hkn hh0, Finset.card_range]

/-- **主目标①（恰降 1 形）**：`μ (ρS k) = μ (layerDown k h0) + 1`。 -/
theorem layerDown_drop {k h0 n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hh0 : h0 < k) :
    mu n (ρS k) = mu n (layerDown k h0) + 1 := by
  rw [struct_mu (structAt_rhoS n k) hkn, layerDown_mu hk1 hkn hh0]

/-- `layerDown k h0` 与 `ρS (k-1)` 同 `μ`：它是链上第 `k-1` 层的合法替身。 -/
theorem layerDown_mu_eq_pred {k h0 n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hh0 : h0 < k) :
    mu n (layerDown k h0) = mu n (ρS (k - 1)) := by
  rw [layerDown_mu hk1 hkn hh0, struct_mu (structAt_rhoS n (k - 1)) (by omega)]
  omega

/-! ## §3 残余逐字含 `php (k-1)` -/

/-- 留鸽 `q ≤ k-1` 的鸽子句限制后**逐字**是 `pigeonClause (k-1) q`（宽度 `k-1`）。 -/
theorem layerDown_pigeon_clause {k h0 n q : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hq : q ≤ k - 1) :
    restrictClause (layerDown k h0) (pigeonClause n q) = pigeonClause (k - 1) q := by
  rw [PvsNP.HakenBipolar.restrictClause_pigeonClause]
  have hpred : ((List.range n).filter (fun h => (layerDown k h0 (phpVar q h)).isNone))
      = (List.range n).filter (fun h => decide (h < k - 1)) := by
    apply List.filter_congr
    intro h hmem
    have _hn : h < n := List.mem_range.mp hmem
    by_cases hlt : h < k - 1
    · rw [layerDown_free hk1 hq hlt]; simp [hlt]
    · have hge : k - 1 ≤ h := by omega
      rw [layerDown_ge hk1 hq hge]; simp [hlt]
  rw [hpred, filter_range_lt (by omega)]
  rfl

/-- 留鸽的鸽子句没被满足。 -/
theorem layerDown_pigeon_notKilled {k h0 n q : ℕ} (hk1 : 1 ≤ k) (hq : q ≤ k - 1) :
    ¬ ClauseKilled (layerDown k h0) (pigeonClause n q) := by
  rintro ⟨l, hl, hv⟩
  obtain ⟨h, _hh, rfl⟩ := List.mem_map.mp hl
  rcases Nat.lt_or_ge h (k - 1) with hlt | hge
  · rw [layerDown_free hk1 hq hlt] at hv; simp at hv
  · rw [layerDown_ge hk1 hq hge] at hv; simp at hv

/-- 两只留鸽、留下洞的洞句逐字不变。 -/
theorem layerDown_hole_unchanged {k h0 a b h : ℕ} (hk1 : 1 ≤ k) (ha : a ≤ k - 1)
    (hb : b ≤ k - 1) (hh : h < k - 1) :
    restrictClause (layerDown k h0) (holeClause a b h) = holeClause a b h := by
  apply List.filter_eq_self.mpr
  intro l hl
  simp only [holeClause, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl
  · simp [layerDown_free hk1 ha hh]
  · simp [layerDown_free hk1 hb hh]

/-- 上述洞句没被满足。 -/
theorem layerDown_hole_notKilled {k h0 a b h : ℕ} (hk1 : 1 ≤ k) (ha : a ≤ k - 1)
    (hb : b ≤ k - 1) (hh : h < k - 1) :
    ¬ ClauseKilled (layerDown k h0) (holeClause a b h) := by
  rintro ⟨l, hl, hv⟩
  simp only [holeClause, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl
  · rw [layerDown_free hk1 ha hh] at hv; simp at hv
  · rw [layerDown_free hk1 hb hh] at hv; simp at hv

/-- **主目标②**：残余逐字嵌入 `php (k-1)`（对**任意** `h0`，不需要 `StructAt`）。 -/
theorem layerDown_embeds {k h0 n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    EmbedsPhp n (k - 1) (layerDown k h0) := by
  intro c hc
  rw [mem_restrictCNF]
  rcases mem_php_cases hc with ⟨q, hq, rfl⟩ | ⟨a, b, h, hab, _hb, _hn, rfl⟩
  · exact ⟨pigeonClause n q, pigeonClause_mem_php (by omega),
      layerDown_pigeon_notKilled hk1 (by omega),
      (layerDown_pigeon_clause hk1 hkn (by omega)).symm⟩
  · exact ⟨holeClause a b h, holeClause_mem_php (by omega) (by omega) hab (by omega),
      layerDown_hole_notKilled hk1 (by omega) (by omega) (by omega),
      (layerDown_hole_unchanged hk1 (by omega) (by omega) (by omega)).symm⟩

/-! ## §4 规模不增：限制后的 W 证明规模 ≤ 原证明规模 -/

/-- **主目标③**：`layerDown k h0` 限制不增证明规模（无条件，`HakenInductionNew` 已证）。 -/
theorem layerDown_sizeNonIncreasing (k h0 : ℕ) : SizeNonIncreasing (layerDown k h0) :=
  sizeNonIncreasing_all _

/-- 展开版：任何 `php n` 证明 `π` 被 `layerDown` 限制后规模不增。 -/
theorem layerDown_restrict_size {k h0 : ℕ} (π : ResProof) :
    PvsNP.RestrictRefutation.proofSizeW
        (PvsNP.RestrictRefutation.restrictProofW (layerDown k h0)
          (PvsNP.RestrictRefutation.annotate π)) ≤ proofSize π :=
  layerDown_sizeNonIncreasing k h0 π

/-! ## §5 否定性定理：层内单步族**过不了层**（嵌入先破在 `php (k-1)`） -/

/-- **`unitFam` 成员永不嵌 `php (k-1)`**：留鸽 `q ≤ k-1` 的边界洞 `k-1` 在 `unitRho` 下
    仍是 `none`（`unitRho_free`，因 `k-1 < k`），故其鸽子句宽度是 `k` 而不是 `k-1`，
    对 `pigeonClause (k-1) 0` 不可能逐字相等。这就是「想用层内单步族跨层」的失败点。 -/
theorem unitRho_not_embeds_pred {k p h0 n : ℕ} (hk2 : 2 ≤ k) (hkp : k < p) (hkn : k ≤ n) :
    ¬ EmbedsPhp n (k - 1) (unitRho k p h0) := by
  intro h
  have hmem : pigeonClause (k - 1) 0 ∈ php (k - 1) := pigeonClause_mem_php (by omega)
  obtain ⟨c', hc', _hnk, hres⟩ :=
    (mem_restrictCNF (unitRho k p h0) (php n) (pigeonClause (k - 1) 0)).mp (h _ hmem)
  have hpos : (phpVar 0 0, true) ∈ restrictClause (unitRho k p h0) c' := by
    rw [← hres]; exact mem_pigeonClause.mpr (by omega)
  obtain ⟨h0c, _⟩ := (mem_restrictClause (unitRho k p h0) c' (phpVar 0 0, true)).mp hpos
  obtain ⟨q, rfl⟩ := pigeon_of_pos_mem hc' h0c
  unfold pigeonClause at h0c
  obtain ⟨h', _, he⟩ := List.mem_map.mp h0c
  have hq0 : q = 0 := (phpVar_inj (by simpa using congrArg Prod.fst he)).1
  rw [hq0] at hres
  have hw := congrArg clauseWidth hres
  rw [unitRho_pigeon_clause hkp hkn (by omega), clauseWidth_pigeonClause,
     clauseWidth_pigeonClause] at hw
  omega

/-- 显式反例（`n = 8`）：`unitRho 4 5 0` 嵌不进 `php 3`，而 `layerDown 4 0` 嵌得进。 -/
example : ¬ EmbedsPhp 8 3 (unitRho 4 5 0) :=
  unitRho_not_embeds_pred (k := 4) (p := 5) (h0 := 0) (n := 8)
    (by norm_num) (by norm_num) (by norm_num)

/-! ## §6 全链 `n → 0`：`fullChain n t = ρS (n-t)`，每步 `μ` 恰降 1 -/

/-- 全链第 `t` 层：`ρS (n-t)`（与 `HakenResidualInv.rhoChain` 定义同一）。 -/
def fullChain (n t : ℕ) : Partial := ρS (n - t)

/-- 与 `HakenResidualInv.rhoChain` 逐字同一（交叉核对口径）。 -/
theorem fullChain_eq_rhoChain (n t : ℕ) : fullChain n t = rhoChain n t := rfl

/-- 全链第 `t` 层测度：`μ = n+1-t`。 -/
theorem fullChain_mu {n t : ℕ} (ht : t ≤ n) : mu n (fullChain n t) = n - t + 1 := by
  show mu n (ρS (n - t)) = n - t + 1
  exact struct_mu (structAt_rhoS n (n - t)) (by omega)

/-- **每步恰降 1**：`μ (fullChain t) = μ (fullChain (t+1)) + 1`。 -/
theorem fullChain_step {n t : ℕ} (ht : t < n) :
    mu n (fullChain n t) = mu n (fullChain n (t + 1)) + 1 := by
  rw [fullChain_mu (by omega), fullChain_mu (by omega)]
  omega

/-- 全链第 `t` 层残余逐字嵌入 `php (n-t)`。 -/
theorem fullChain_embeds {n k : ℕ} (hkn : k ≤ n) :
    EmbedsPhp n k (fullChain n (n - k)) := by
  show EmbedsPhp n k (ρS (n - (n - k)))
  rw [show n - (n - k) = k by omega]
  exact embeds_of_struct hkn (structAt_rhoS n k)

/-- **全链通到 `0`**：`t = n` 时 `μ = 1`、残余逐字嵌 `php 0 = [[]]`（含空句）。 -/
theorem fullChain_end {n : ℕ} (hn : 1 ≤ n) :
    mu n (fullChain n n) = 1 ∧ EmbedsPhp n 0 (fullChain n n) := by
  constructor
  · have h := fullChain_mu (n := n) (t := n) (le_refl n)
    rw [Nat.sub_self] at h
    simpa using h
  · have h := fullChain_embeds (n := n) (k := 0) (Nat.zero_le n)
    rwa [Nat.sub_zero] at h

/-- **跨层一步 = 链上一格**：`layerDown k h0` 与链的第 `k-1` 层同 `μ`、同嵌入目标，
    且它只由 `ρS k` 填 `k` 格边界 + 钉一只鸽得到（`layerDown_refines`）。 -/
theorem layerDown_is_level {k h0 n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hh0 : h0 < k) :
    mu n (layerDown k h0) = k ∧
    EmbedsPhp n (k - 1) (layerDown k h0) ∧
    EmbedsPhp n k (ρS k) ∧
    mu n (ρS k) = mu n (layerDown k h0) + 1 := by
  refine ⟨layerDown_mu hk1 hkn hh0, layerDown_embeds hk1 hkn,
    embeds_of_struct hkn (structAt_rhoS n k), layerDown_drop hk1 hkn hh0⟩

/-! ## §7 `n = 8` 读数：逐层子句数 / 宽度 / `μ`，与 `HakenResidualInv.rhoChain` 表对照 -/

-- 全链每层：`(k, μ, 残余子句数, 残余最大宽度, |php k|)`。
-- 预期 `μ = k+1`、残余子句数 = `|php k|`、残余最大宽度 = `k`（`k ≥ 1`）。
#eval (List.range 9).map (fun t =>
  let k := 8 - t
  let r := restrictCNF (rhoChain 8 t) (php 8)
  (k, mu 8 (rhoChain 8 t), r.length, r.map clauseWidth |>.foldr max 0, (php k).length))

-- `rhoChain` 原表对照（`HakenResidualInv` §5 同款）：`(k, |php k|, μ)`，应为 `(8-t, ·, 9-t)`。
#eval (List.range 9).map (fun t => (8 - t, (php (8 - t)).length, mu 8 (rhoChain 8 t)))

-- 跨层一步 `layerDown k 0`（`k = 8..1`）：`(k, μ, 残余嵌 php(k-1)？)`。预期 `μ = k`、全 `true`。
#eval (List.range 8).map (fun t =>
  let k := 8 - t
  (k, mu 8 (layerDown k 0), PvsNP.HakenResidualInv.embedsB 8 (k - 1) (layerDown k 0)))

-- 失败点对照（n=8）：`unitRho 4 5 0` 过不了 3 层，`layerDown 4 0` 过得去。
#eval PvsNP.HakenResidualInv.embedsB 8 3 (unitRho 4 5 0)
#eval PvsNP.HakenResidualInv.embedsB 8 3 (layerDown 4 0)

-- 交叉核对：`fullChain` 与 `rhoChain` 定义同一（`rfl`），对每层都成立。
example (t : ℕ) : fullChain 8 t = rhoChain 8 t := fullChain_eq_rhoChain 8 t

/-- `n = 8, k = 4`：`layerDown 4 0` 的 `μ = 4`，链的第 3 层（`ρS 3`）也是 `4`。 -/
example : mu 8 (layerDown 4 0) = mu 8 (rhoChain 8 5) := by
  rw [show rhoChain 8 5 = ρS 3 by rfl]
  exact layerDown_mu_eq_pred (by norm_num) (by norm_num) (by norm_num)

/-- `n = 8` 全链每步恰降 1 的链式读数（`t < 8`）。 -/
example : mu 8 (fullChain 8 0) = mu 8 (fullChain 8 8) + 8 := by
  have h0 := fullChain_mu (n := 8) (t := 0) (by norm_num)
  have h8 := fullChain_mu (n := 8) (t := 8) (by norm_num)
  rw [h0, h8]

end PvsNP.HakenLayerBridge
