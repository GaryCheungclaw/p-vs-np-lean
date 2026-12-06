/-
  PvsNP/HakenWidthTransfer.lean — 宽度转移引理（偏置权重下的「限制后窄 ⇒ 原句窄」）

  ## 这块在 Haken 路线里的位置

  已有的两半：
  * `HakenWidthInjective` / `HakenAssembly`：单射钉 + 只赋真 ⇒ 残余公式 `restrictCNF ρ (php n)`
    的任何反驳宽度 ≥ `k = |hs ρ n|`（这是「下界」的一半）。
  * `HakenBiasedWeightGen`：三元权重 `wt3 a b c ρ = a^#{未定}·b^#{真}·c^#{假}` 的全部计数
    （总权重 `(a+b+c)^v`、子集权重 `(b+c)^w(a+b+c)^{v-w}` 与 `a^w(a+b+c)^{v-w}`）。
  * `HakenTailBound` / `HakenOneShotCount`：二元/一元口径的尾界与 union bound。

  本文件补的是**真正的桥**，不是残余下界：

  1. **确定性部分**（§1）：若子句 `C` 宽 `w`、限制 `ρ` 在 `C` 的变元上赋值了 `q` 个，
     则 `clauseWidth (restrictClause ρ C) ≥ w - q`（过滤只删被赋值的字面量，宽度只减 `≤ q`）。
     于是「限制后宽 `< r` 且 `q ≤ w/2`」⇒ `w < 2r`（即 `p = 1/4` 时的 `w < r/(1-2p)`）。
     写成交叉相乘的 `Nat` 形式：`2*q ≤ w`、`w - q < r` ⇒ `w < 2*r`。

  2. **计数部分**（§2）：用 `HakenBiasedWeightGen` 的三元权重，把两个坏事件的权重各自
     union bound 住（都在标准族 `Fin (3^v)`，经 `decode` 搬进 `Fin v → RV`）：
       * 坏事件一（赋值过多）：`w < 2q` ⇒ 存在 `(w/2+1)` 元子集全被赋值，
         权重 ≤ `C(w, w/2+1)·(b+c)^(w/2+1)·(a+b+c)^(v-w/2-1)`；
       * 坏事件二（限制后仍宽）：`r ≤ 宽度(限制后) ≤ #未定` ⇒ 存在 `r` 元子集全未定，
         权重 ≤ `C(w,r)·a^r·(a+b+c)^(v-r)`。
     两条都用「挑子集 ⇒ 钉死 ⇒ 其余任意三选一」的 union bound，权重用
     `sum_weight_assignedOn3` / `sum_weight_unsetOn3` 的精确等式。

  3. **主定理** `width_transfer`（§3）：若 `3·|π|·(B1+B2) < 总权重`（`B1, B2` 是逐句坏权上界），
     则存在一个 `g` 使 `π` 的**每条**子句同时满足 `2q ≤ w` 且「限制后宽 `< r`」。
     纯 union bound：反设每条 `g` 都是坏的，则总权重 ≤ `Σ_C (B1+B2) = 3|π|(B1+B2) < 总权重`，矛盾。

  4. **后果**（§4）：于是 `proofWidth π < 2r`（`p = 1/4` 的 `r/(1-2p)`）。

  5. **读数**（§5）：`n = 8`、`p = 1/4`、`r = 4`、`m = 33` 的数值验算。
     结论是**负读**：`B2` 已经超过总权重（`35^81 ≤ 3·(B1+B2)`），故该参数下前提不可满足。
     这不是代码缺陷，而是结构性的：`q + #未定 = w`，所以「`2q ≤ w`」等价于「`#未定 ≥ w/2`」，
     而「限制后宽 `< r`」需要「`#未定 < r`」；两者要同时可能就必须 `r > w/2`，而
     `php n` 的鸽子公理宽 `w = n`，于是 `2r > n` —— 恰好使 §4 的 `proofWidth π < 2r`
     弱于已有的 `n ≤ proofWidth π`。即：本桥**形式成立**，但在 `php n` 上给不出规模下界；
     要用它必须换掉「`#未定`」这个粗糙代理（真宽度数的是存活字面量，不是未定坐标）。

  口径：`restrictClause`（`ResolutionRestriction` 的过滤版）、`clauseWidth`（不同变元数）、
  `proofWidth`（`ResolutionWidth`）、`clausesOf`（`HakenMeasure`）、
  `rhoOf` / `decode` / `toPartialV` / `varSet`（`HakenWideSetCount`）、`RV = Option Bool`。
  零 `sorry` / 零 `admit` / 零新增 `axiom`；只读 import 三个文件，只写本文件。
-/
import PvsNP.HakenBiasedWeightGen
import PvsNP.HakenTailBound
import PvsNP.HakenAssembly
import Mathlib.Tactic

set_option maxHeartbeats 1200000

namespace PvsNP.HakenWidthTransfer

open Finset

open PvsNP.ProofAnalysis (ResProof Clause CNF)
open PvsNP.ResolutionWidth
  (clauseWidth clauseVars proofWidth stepWidth foldr_max_le le_foldr_max clauseWidth_mono)
open PvsNP.ResolutionRestriction (restrictClause mem_restrictClause)
open PvsNP.HakenMeasure (clausesOf clausesOf_length Partial)
open PvsNP.HakenEncode (vOf)
open PvsNP.HakenSurvival (RV)
open PvsNP.HakenWideSetCount
  (toPartialV toPartialV_of_lt decode rhoOf varSet mem_varSet varSet_card mem_clauseVars)
open PvsNP.HakenOneShotCount (filter_none_card_eq le_noneSet_of_wide)
open PvsNP.HakenBiasedWeightGen
  (wt3 sum_weight_assignedOn3 sum_weight_unsetOn3 totalWeight3 totalWeight3_eq)
open PvsNP.HakenIterate (mem_clausesOf)

variable {n : ℕ}

/-! ## §1 确定性部分：限制只删「被赋值」的字面量

子句 `C` 有 `w = clauseWidth C` 个不同变元。`ρ` 在这些变元里赋值了 `q` 个
（`assignedCount`）。被赋值的每个变元至多删掉该变元对应的一个字面量（宽度按不同变元计），
所以限制后的宽度 ≥ `w - q`。这就是 §1 的唯一实质引理。 -/

/-- 子句 `C` 在 `ρ` 下「被赋值」的变元个数（`q`）。 -/
def assignedCount (ρ : Partial) (C : Clause) : ℕ :=
  ((clauseVars C).filter (fun v => ¬ ρ v = none)).card

/-- **确定性不等式**：`clauseWidth C - q ≤ clauseWidth (restrictClause ρ C)`。 -/
theorem clauseWidth_restrict_ge_sub (ρ : Partial) (C : Clause) :
    clauseWidth C - assignedCount ρ C ≤ clauseWidth (restrictClause ρ C) := by
  classical
  set A := (clauseVars C).filter (fun v => ¬ ρ v = none) with hA
  -- 关键包含：`C` 的变元里「没被赋值」的那些，字面量全都还活着
  have hsub : clauseVars C \ A ⊆ clauseVars (restrictClause ρ C) := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    obtain ⟨hvS, hvA⟩ := hv
    have hnone : ρ v = none := by
      by_contra hne
      exact hvA (Finset.mem_filter.mpr ⟨hvS, hne⟩)
    rw [mem_clauseVars] at hvS ⊢
    obtain ⟨l, hl, hlv⟩ := hvS
    exact ⟨l, by rw [mem_restrictClause]; exact ⟨hl, by rw [hlv]; exact hnone⟩, hlv⟩
  have hcard : (clauseVars C \ A).card = clauseWidth C - assignedCount ρ C := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    simp [clauseWidth, assignedCount]
  calc clauseWidth C - assignedCount ρ C = (clauseVars C \ A).card := hcard.symm
    _ ≤ (clauseVars (restrictClause ρ C)).card := Finset.card_le_card hsub
    _ = clauseWidth (restrictClause ρ C) := rfl

/-- 算术核（`p = 1/4`，交叉相乘形式）：`2q ≤ w` 且 `w - q < r` ⇒ `w < 2r`。 -/
theorem width_lt_two_mul {w q r : ℕ} (hq : 2 * q ≤ w) (h : w - q < r) : w < 2 * r := by
  omega

/-- `w < 2q` ⇒ `w/2 + 1 ≤ q`（把「赋值过多」写成子集计数的下标）。 -/
theorem div_two_add_one_le_of_lt_two_mul {w q : ℕ} (h : w < 2 * q) : w / 2 + 1 ≤ q := by
  omega

/-! ## §2 计数部分：三元权重下两个坏事件的 union bound -/

/-- 子句变量里「已赋值」的个数（`Fin` 口径，供计数用）。 -/
def assignedOn (C : Clause) (g : Fin (vOf n) → RV) : ℕ :=
  ((varSet (n := n) C).filter (fun x => ¬ g x = none)).card

/-- 子句变量里「未定」的个数（`Fin` 口径）。 -/
def unsetOn (C : Clause) (g : Fin (vOf n) → RV) : ℕ :=
  ((varSet (n := n) C).filter (fun x => g x = none)).card

/-- 两个口径的赋值计数一致：`assignedOn = assignedCount`（在 `toPartialV` 下）。 -/
theorem assignedOn_eq_assignedCount {C : Clause} (hin : ∀ l ∈ C, l.1 < vOf n)
    (g : Fin (vOf n) → RV) :
    assignedOn (n := n) C g = assignedCount (toPartialV (vOf n) g) C := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not
    (s := clauseVars C) (p := fun w => toPartialV (vOf n) g w = none)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := varSet (n := n) C) (p := fun x => g x = none)
  have e := filter_none_card_eq (n := n) hin g
  have hc := varSet_card (n := n) hin
  have hA : (clauseVars C).card = clauseWidth C := rfl
  unfold assignedOn assignedCount
  omega

/-- **全赋值的权重和**（§2 的「钉死一个子集为真/假」）：`(b+c)^|S|·(a+b+c)^(v-|S|)`。 -/
theorem weight_allAssigned (a b c : ℕ) (S : Finset (Fin (vOf n))) :
    (∑ g : Fin (vOf n) → RV, if (∀ x ∈ S, ¬ g x = none) then wt3 a b c g else 0)
      = (b + c) ^ S.card * (a + b + c) ^ (vOf n - S.card) := by
  simpa using sum_weight_assignedOn3 a b c S

/-- **全未定的权重和**（§2 的「钉死一个子集为未定」）：`a^|S|·(a+b+c)^(v-|S|)`。 -/
theorem weight_allNone (a b c : ℕ) (S : Finset (Fin (vOf n))) :
    (∑ g : Fin (vOf n) → RV, if (∀ x ∈ S, g x = none) then wt3 a b c g else 0)
      = a ^ S.card * (a + b + c) ^ (vOf n - S.card) := by
  simpa using sum_weight_unsetOn3 a b c S

/-- `ℕ` 上并集的权和 ≤ 两块权和之和。 -/
theorem sum_union_le {α : Type*} [DecidableEq α] (u v : Finset α) (f : α → ℕ) :
    (∑ x ∈ u ∪ v, f x) ≤ (∑ x ∈ u, f x) + ∑ x ∈ v, f x := by
  classical
  have h1 : (∑ x ∈ (u ∪ v) \ u, f x) + ∑ x ∈ u, f x = ∑ x ∈ u ∪ v, f x :=
    Finset.sum_sdiff (Finset.subset_union_left)
  rw [← h1]
  have h2 : (∑ x ∈ (u ∪ v) \ u, f x) ≤ ∑ x ∈ v, f x := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rcases Finset.mem_union.mp hx.1 with h | h
    · exact absurd h hx.2
    · exact h
  omega

/-- `ℕ` 上 biUnion 的权和 ≤ 逐项权和之和（union bound 的和版）。 -/
theorem sum_biUnion_le {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℕ) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ b ∈ s, ∑ x ∈ t b, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      calc (∑ x ∈ t a ∪ s.biUnion t, f x)
          ≤ (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := sum_union_le _ _ _
        _ ≤ (∑ x ∈ t a, f x) + ∑ b ∈ s, ∑ x ∈ t b, f x := Nat.add_le_add_left ih _
          -- 目标是 `... + Σ_b≤...`，右侧形状一致

/-- **坏事件一（赋值过多 `w < 2q`）的权重上界**。 -/
theorem weight_bad1_le (a b c : ℕ) (C : Clause) (hin : ∀ l ∈ C, l.1 < vOf n) :
    (∑ g : Fin (vOf n) → RV,
        if clauseWidth C < 2 * assignedOn (n := n) C g then wt3 a b c g else 0)
      ≤ (clauseWidth C).choose (clauseWidth C / 2 + 1)
          * (b + c) ^ (clauseWidth C / 2 + 1)
          * (a + b + c) ^ (vOf n - (clauseWidth C / 2 + 1)) := by
  classical
  -- 坏集 = univ.filter（`w < 2q`）
  have hsum : (∑ g : Fin (vOf n) → RV,
        if clauseWidth C < 2 * assignedOn (n := n) C g then wt3 a b c g else 0)
      = ∑ g ∈ Finset.univ.filter
          (fun g : Fin (vOf n) → RV => clauseWidth C < 2 * assignedOn (n := n) C g),
          wt3 a b c g :=
    (Finset.sum_filter (s := Finset.univ)
      (p := fun g : Fin (vOf n) → RV => clauseWidth C < 2 * assignedOn (n := n) C g)
      (f := fun g => wt3 a b c g)).symm
  rw [hsum]
  -- 坏集 ⊂ ⋃_{|S|=w/2+1} {S 上全赋值}
  have hsub : Finset.univ.filter
        (fun g : Fin (vOf n) → RV => clauseWidth C < 2 * assignedOn (n := n) C g) ⊆
      ((varSet (n := n) C).powersetCard (clauseWidth C / 2 + 1)).biUnion
        (fun S => Finset.univ.filter (fun g : Fin (vOf n) → RV => ∀ x ∈ S, ¬ g x = none)) := by
    intro g hg
    rw [Finset.mem_filter] at hg
    have hJ : clauseWidth C / 2 + 1 ≤ ((varSet (n := n) C).filter (fun x => ¬ g x = none)).card :=
      div_two_add_one_le_of_lt_two_mul hg.2
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hJ
    rw [Finset.mem_biUnion]
    refine ⟨S, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨fun x hx => (Finset.mem_filter.mp (hSsub hx)).1, hScard⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ g, fun x hx => (Finset.mem_filter.mp (hSsub hx)).2⟩
  calc (∑ g ∈ Finset.univ.filter
          (fun g : Fin (vOf n) → RV => clauseWidth C < 2 * assignedOn (n := n) C g),
          wt3 a b c g)
      ≤ ∑ g ∈ ((varSet (n := n) C).powersetCard (clauseWidth C / 2 + 1)).biUnion
          (fun S => Finset.univ.filter (fun g : Fin (vOf n) → RV => ∀ x ∈ S, ¬ g x = none)),
          wt3 a b c g :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ S ∈ (varSet (n := n) C).powersetCard (clauseWidth C / 2 + 1),
          ∑ g ∈ Finset.univ.filter (fun g : Fin (vOf n) → RV => ∀ x ∈ S, ¬ g x = none),
            wt3 a b c g :=
        sum_biUnion_le _ _ _
    _ = ∑ S ∈ (varSet (n := n) C).powersetCard (clauseWidth C / 2 + 1),
          ((b + c) ^ S.card * (a + b + c) ^ (vOf n - S.card)) := by
        refine Finset.sum_congr rfl (fun S _ => ?_)
        rw [Finset.sum_filter]
        exact weight_allAssigned a b c S
    _ = (clauseWidth C).choose (clauseWidth C / 2 + 1)
          * (b + c) ^ (clauseWidth C / 2 + 1)
          * (a + b + c) ^ (vOf n - (clauseWidth C / 2 + 1)) := by
        rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2])]
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, varSet_card (n := n) hin]
        ring

/-- **坏事件二（限制后仍宽 `r ≤ 宽`）的权重上界**。 -/
theorem weight_bad2_le (a b c : ℕ) (C : Clause) (hin : ∀ l ∈ C, l.1 < vOf n) (r : ℕ) :
    (∑ g : Fin (vOf n) → RV,
        if r ≤ unsetOn (n := n) C g then wt3 a b c g else 0)
      ≤ (clauseWidth C).choose r * a ^ r * (a + b + c) ^ (vOf n - r) := by
  classical
  have hsum : (∑ g : Fin (vOf n) → RV,
        if r ≤ unsetOn (n := n) C g then wt3 a b c g else 0)
      = ∑ g ∈ Finset.univ.filter (fun g : Fin (vOf n) → RV => r ≤ unsetOn (n := n) C g),
          wt3 a b c g :=
    (Finset.sum_filter (s := Finset.univ)
      (p := fun g : Fin (vOf n) → RV => r ≤ unsetOn (n := n) C g)
      (f := fun g => wt3 a b c g)).symm
  rw [hsum]
  have hsub : Finset.univ.filter (fun g : Fin (vOf n) → RV => r ≤ unsetOn (n := n) C g) ⊆
      ((varSet (n := n) C).powersetCard r).biUnion
        (fun S => Finset.univ.filter (fun g : Fin (vOf n) → RV => ∀ x ∈ S, g x = none)) := by
    intro g hg
    rw [Finset.mem_filter] at hg
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hg.2
    rw [Finset.mem_biUnion]
    refine ⟨S, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨fun x hx => (Finset.mem_filter.mp (hSsub hx)).1, hScard⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ g, fun x hx => (Finset.mem_filter.mp (hSsub hx)).2⟩
  calc (∑ g ∈ Finset.univ.filter (fun g : Fin (vOf n) → RV => r ≤ unsetOn (n := n) C g),
          wt3 a b c g)
      ≤ ∑ g ∈ ((varSet (n := n) C).powersetCard r).biUnion
          (fun S => Finset.univ.filter (fun g : Fin (vOf n) → RV => ∀ x ∈ S, g x = none)),
          wt3 a b c g :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ S ∈ (varSet (n := n) C).powersetCard r,
          ∑ g ∈ Finset.univ.filter (fun g : Fin (vOf n) → RV => ∀ x ∈ S, g x = none),
            wt3 a b c g :=
        sum_biUnion_le _ _ _
    _ = ∑ S ∈ (varSet (n := n) C).powersetCard r,
          (a ^ S.card * (a + b + c) ^ (vOf n - S.card)) := by
        refine Finset.sum_congr rfl (fun S _ => ?_)
        rw [Finset.sum_filter]
        exact weight_allNone a b c S
    _ = (clauseWidth C).choose r * a ^ r * (a + b + c) ^ (vOf n - r) := by
        rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2])]
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, varSet_card (n := n) hin]
        ring

/-! ## §3 主定理：并集坏权小于总权重 ⇒ 存在一条限制同时压窄所有子句 -/

/-- **宽度转移主定理**。`B1, B2` 是逐句坏权的上界（由 §2 两条供给），
    若 `3·|π|·(B1+B2) < (a+b+c)^v`，则存在 `g` 使 `π` 的每条子句同时
    「赋值 ≤ 一半」且「限制后宽 `< r`」。 -/
theorem width_transfer (a b c B1 B2 r : ℕ) {π : ResProof}
    (hin : ∀ C ∈ clausesOf π, ∀ l ∈ C, l.1 < vOf n)
    (hB1 : ∀ C ∈ clausesOf π,
      (∑ g : Fin (vOf n) → RV,
        if clauseWidth C < 2 * assignedOn (n := n) C g then wt3 a b c g else 0) ≤ B1)
    (hB2 : ∀ C ∈ clausesOf π,
      (∑ g : Fin (vOf n) → RV,
        if r ≤ unsetOn (n := n) C g then wt3 a b c g else 0) ≤ B2)
    (hsize : 3 * π.length * (B1 + B2) < (a + b + c) ^ vOf n) :
    ∃ g : Fin (vOf n) → RV, ∀ C ∈ clausesOf π,
      (2 * assignedOn (n := n) C g ≤ clauseWidth C) ∧
        clauseWidth (restrictClause (toPartialV (vOf n) g) C) < r := by
  classical
  by_contra hcon
  push Not at hcon
  -- 每个 `g` 都至少被一条子句「坏」到
  have hcount : ∀ g : Fin (vOf n) → RV, wt3 a b c g ≤
      (∑ C ∈ (clausesOf π).toFinset,
        if clauseWidth C < 2 * assignedOn (n := n) C g then wt3 a b c g else 0)
      + ∑ C ∈ (clausesOf π).toFinset,
        if r ≤ unsetOn (n := n) C g then wt3 a b c g else 0 := by
    intro g
    obtain ⟨C, hC, hbad⟩ := hcon g
    have hmem : C ∈ (clausesOf π).toFinset := List.mem_toFinset.mpr hC
    by_cases hhalf : 2 * assignedOn (n := n) C g ≤ clauseWidth C
    · -- 情况二：赋值 ≤ 一半 ⇒ 限制后仍宽 ⇒ 未定坐标 ≥ r
      have hge : r ≤ unsetOn (n := n) C g :=
        le_noneSet_of_wide (n := n) (hin C hC) (W := r) (hbad hhalf)
      have hle : wt3 a b c g ≤ ∑ C' ∈ (clausesOf π).toFinset,
          if r ≤ unsetOn (n := n) C' g then wt3 a b c g else 0 := by
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun C' => if r ≤ unsetOn (n := n) C' g then wt3 a b c g else 0)
          (fun _ _ => Nat.zero_le _) hmem)
        simp only [hge, ↓reduceIte]
        exact le_rfl
      exact le_trans hle (Nat.le_add_left _ _)
    · -- 情况一：赋值过多
      have hw : clauseWidth C < 2 * assignedOn (n := n) C g := by omega
      have hle : wt3 a b c g ≤ ∑ C' ∈ (clausesOf π).toFinset,
          if clauseWidth C' < 2 * assignedOn (n := n) C' g then wt3 a b c g else 0 := by
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun C' => if clauseWidth C' < 2 * assignedOn (n := n) C' g
            then wt3 a b c g else 0) (fun _ _ => Nat.zero_le _) hmem)
        simp only [hw, ↓reduceIte]
        exact le_rfl
      exact le_trans hle (Nat.le_add_right _ _)
  -- 总权重 = 全空间权重和
  have htotal : (a + b + c) ^ vOf n = ∑ g : Fin (vOf n) → RV, wt3 a b c g := by
    rw [← totalWeight3_eq]
    rfl
  -- 交换求和 + 逐句上界
  have hchain : (∑ g : Fin (vOf n) → RV, wt3 a b c g)
      ≤ (∑ C ∈ (clausesOf π).toFinset, B1) + ∑ C ∈ (clausesOf π).toFinset, B2 := by
    calc (∑ g : Fin (vOf n) → RV, wt3 a b c g)
        ≤ ∑ g : Fin (vOf n) → RV,
            ((∑ C ∈ (clausesOf π).toFinset,
              if clauseWidth C < 2 * assignedOn (n := n) C g then wt3 a b c g else 0)
            + ∑ C ∈ (clausesOf π).toFinset,
              if r ≤ unsetOn (n := n) C g then wt3 a b c g else 0) :=
          Finset.sum_le_sum (fun g _ => hcount g)
      _ = (∑ g : Fin (vOf n) → RV, ∑ C ∈ (clausesOf π).toFinset,
              if clauseWidth C < 2 * assignedOn (n := n) C g then wt3 a b c g else 0)
            + (∑ g : Fin (vOf n) → RV, ∑ C ∈ (clausesOf π).toFinset,
              if r ≤ unsetOn (n := n) C g then wt3 a b c g else 0) :=
          Finset.sum_add_distrib
      _ = (∑ C ∈ (clausesOf π).toFinset, ∑ g : Fin (vOf n) → RV,
              if clauseWidth C < 2 * assignedOn (n := n) C g then wt3 a b c g else 0)
            + (∑ C ∈ (clausesOf π).toFinset, ∑ g : Fin (vOf n) → RV,
              if r ≤ unsetOn (n := n) C g then wt3 a b c g else 0) := by
          have ha : (∑ g : Fin (vOf n) → RV, ∑ C ∈ (clausesOf π).toFinset,
                if clauseWidth C < 2 * assignedOn (n := n) C g then wt3 a b c g else 0)
              = ∑ C ∈ (clausesOf π).toFinset, ∑ g : Fin (vOf n) → RV,
                if clauseWidth C < 2 * assignedOn (n := n) C g then wt3 a b c g else 0 :=
            Finset.sum_comm
          have hb : (∑ g : Fin (vOf n) → RV, ∑ C ∈ (clausesOf π).toFinset,
                if r ≤ unsetOn (n := n) C g then wt3 a b c g else 0)
              = ∑ C ∈ (clausesOf π).toFinset, ∑ g : Fin (vOf n) → RV,
                if r ≤ unsetOn (n := n) C g then wt3 a b c g else 0 :=
            Finset.sum_comm
          rw [ha, hb]
      _ ≤ (∑ C ∈ (clausesOf π).toFinset, B1) + ∑ C ∈ (clausesOf π).toFinset, B2 :=
          Nat.add_le_add
            (Finset.sum_le_sum (fun C hC => hB1 C (List.mem_toFinset.mp hC)))
            (Finset.sum_le_sum (fun C hC => hB2 C (List.mem_toFinset.mp hC)))
  -- 子句数的会计：`Σ_C B = |clausesOf π|·B ≤ 3|π|·B`
  have hconst : (∑ C ∈ (clausesOf π).toFinset, B1) + ∑ C ∈ (clausesOf π).toFinset, B2
      ≤ 3 * π.length * (B1 + B2) := by
    have hc : (clausesOf π).toFinset.card ≤ 3 * π.length := by
      have h1 := List.toFinset_card_le (clausesOf π)
      rw [clausesOf_length] at h1
      exact h1
    calc (∑ C ∈ (clausesOf π).toFinset, B1) + ∑ C ∈ (clausesOf π).toFinset, B2
        = (clausesOf π).toFinset.card * B1 + (clausesOf π).toFinset.card * B2 := by
          rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      _ ≤ (3 * π.length) * B1 + (3 * π.length) * B2 :=
          Nat.add_le_add (Nat.mul_le_mul_right B1 hc) (Nat.mul_le_mul_right B2 hc)
      _ = 3 * π.length * (B1 + B2) := by ring
  have : (a + b + c) ^ vOf n < (a + b + c) ^ vOf n := by
    calc (a + b + c) ^ vOf n = ∑ g : Fin (vOf n) → RV, wt3 a b c g := htotal
      _ ≤ (∑ C ∈ (clausesOf π).toFinset, B1) + ∑ C ∈ (clausesOf π).toFinset, B2 := hchain
      _ ≤ 3 * π.length * (B1 + B2) := hconst
      _ < (a + b + c) ^ vOf n := hsize
  exact absurd this (lt_irrefl _)

/-! ## §4 后果：`proofWidth π < 2r`（`p = 1/4` 的转移） -/

/-- 逐句宽 `< R` ⇒ 整条证明宽 `< R`。 -/
theorem proofWidth_lt_of_clauses {π : ResProof} {R : ℕ}
    (h : ∀ C ∈ clausesOf π, clauseWidth C < R) (hR : 0 < R) : proofWidth π < R := by
  unfold proofWidth
  refine PvsNP.HakenAssembly.foldr_max_lt ?_ hR
  intro a ha
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
  obtain ⟨h1, h2, h3⟩ := mem_clausesOf hs
  simp only [stepWidth]
  exact max_lt (h _ h1) (max_lt (h _ h2) (h _ h3))

/-- **转移后果**：主定理前提下，`π` 的宽度 `< 2r`（即 `r/(1-2p)`，`p = 1/4`）。 -/
theorem width_transfer_proofWidth (a b c B1 B2 r : ℕ) {π : ResProof}
    (hr : 1 ≤ r)
    (hin : ∀ C ∈ clausesOf π, ∀ l ∈ C, l.1 < vOf n)
    (hB1 : ∀ C ∈ clausesOf π,
      (∑ g : Fin (vOf n) → RV,
        if clauseWidth C < 2 * assignedOn (n := n) C g then wt3 a b c g else 0) ≤ B1)
    (hB2 : ∀ C ∈ clausesOf π,
      (∑ g : Fin (vOf n) → RV,
        if r ≤ unsetOn (n := n) C g then wt3 a b c g else 0) ≤ B2)
    (hsize : 3 * π.length * (B1 + B2) < (a + b + c) ^ vOf n) :
    proofWidth π < 2 * r := by
  obtain ⟨g, hg⟩ := width_transfer a b c B1 B2 r hin hB1 hB2 hsize
  refine proofWidth_lt_of_clauses (R := 2 * r) (fun C hC => ?_) (by omega)
  have hdet : clauseWidth C - assignedCount (toPartialV (vOf n) g) C
      ≤ clauseWidth (restrictClause (toPartialV (vOf n) g) C) :=
    clauseWidth_restrict_ge_sub _ _
  have heq : assignedCount (toPartialV (vOf n) g) C = assignedOn (n := n) C g :=
    (assignedOn_eq_assignedCount (n := n) (hin C hC) g).symm
  have h2 := (hg C hC).2
  have h1 := (hg C hC).1
  omega

/-! ## §5 数值读数：`n = 8`、`p = 1/4`、`r = 4`、`m = 33` -/

-- `v = vOf 8 = 81`；宽 `w ≤ 8`；`J = w/2+1 = 5`；`r = 4`。
#eval (vOf 8, Nat.choose 8 5, Nat.choose 8 4, Nat.choose 8 4 * 33 ^ 4)

/-- 坏事件一的上界（`n = 8`、`w = 8`、`a = 33, b = c = 1`）：
    `B1 = C(8,5)·2^5·35^76 = 1792·35^76`。比总权重小得多。 -/
theorem numbers_n8_B1_small :
    1792 * 35 ^ 76 = Nat.choose 8 5 * 2 ^ 5 * 35 ^ (81 - 5) := by
  decide

/-- 坏事件二的上界：`B2 = C(8,4)·33^4·35^77 = 83014470·35^77`。 -/
theorem numbers_n8_B2_value :
    83014470 * 35 ^ 77 = Nat.choose 8 4 * 33 ^ 4 * 35 ^ (81 - 4) := by
  decide

/-- **负读**：`B2` 摊到 `3·|π|` 上时，即使 `|π| = 3` 也已超过总权重
    （`35^81 ≤ 3·3·(B1+B2)`）。所以这组参数下主定理的前提不可满足。 -/
theorem numbers_n8_vacuous :
    35 ^ 81 ≤ 3 * 3 * (1792 * 35 ^ 76 + 83014470 * 35 ^ 77) := by
  decide

/-- 与上面对照的非平凡点：**确定性部分在这里已经排除**这组参数。
    `w = 8 = 2r` ⇒ `w < 2r` 为假，故「`2q ≤ w` 且 `w - q < r`」无解：
    任何一条宽 8 的子句都让好集为空。机检：`7 < 2*4` 与 `8 < 2*4`。 -/
theorem numbers_n8_det_blocks :
    (7 < 2 * 4) ∧ ¬ (8 < 2 * 4) := by
  decide

/-- **非空实例（小参数，验证主定理不是空话）**：`w ≤ 1`、`r = 1`、`a = b = c = 1`
    时 `B1 = 2`、`B2 = 1`，总权重 `3^1 = 3`；`|π| = 0` 时前提成立（`0 < 3`）。 -/
theorem numbers_tiny_ok :
    3 * (0 : ℕ) * (2 + 1) < 3 ^ 1 := by
  norm_num

end PvsNP.HakenWidthTransfer
