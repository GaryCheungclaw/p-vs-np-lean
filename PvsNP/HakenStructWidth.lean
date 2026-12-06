/-
  PvsNP/HakenStructWidth.lean — 「宽或全负」形状的通用 W 宽度下界，及结构限制残余上的应用

  ## 这块在 Haken 路线里的位置
  `HakenBipolarWidth.bipolar_width_ge_k` 的宽度下界依赖**赋值侧**的计数前提
  （`NoHoleDoubleTrue` + `NoPigeonOver`）。而 `HakenStructRestrict` 给出的残余公式
  `restrictCNF (ρS k) (php n)` 有一个更直接、纯**子句形状**的性质：

  * 鸽子句残余恰是 `pigeonClause k p`，宽度**正好** `k`；
  * 洞句残余恰是 `holeClause a b h`，**全负**（两个文字都是 `false`）；
  * 其余子句被限制满足、整句丢弃，不在残余里；残余也没有空句。

  于是不需要任何赋值计数接口：只要公式每条子句「全负或宽 ≥ k」，宽度下界就直接成立。
  本文件把这条通用引理独立证出来，再落到结构残余上。

  ## 主要内容
  §1  `AllNegOrWide k φ`（每条子句全负或宽 `≥ k`），及 `AllNeg` 非空 ⇒ `HasNeg`。
  §2  **通用引理** `width_ge_of_all_wide_or_neg`：`[] ∉ φ` + `AllNegOrWide k φ` +
      `σ` 是 `φ` 的 W 反驳 ⇒ `k ≤ proofWidthW σ`。证明照搬 `HakenAssembly` 的 `Good`
      不变式（`Good k c := HasNeg c ∨ k ≤ clauseWidth c`）：残余全 `Good`，派生结论全
      `Good`，末句 `[]` 不 `Good`（无负文字、宽 0）。
  §3  应用：`residual_allNeg_or_wide`——`restrictCNF (ρS k) (php n)`（`k ≤ n`）满足
      `AllNegOrWide k`：留鸽句宽恰 `k`，留洞句全负；被杀句不在残余里。
  §4  主应用定理 `struct_width_ge_k`：`1 ≤ k ≤ n`、`σ` 反驳结构残余 ⇒ `k ≤ proofWidthW σ`。
  §5  `n = 8, k = 4` 具体读数：残余 `45` 句 = 宽 `4` 的正句 `5` 条 + 全负洞句 `40` 条，
      空句 `0` 条；并给两个不走 `decide` 的定理级机检（通用引理可直接套）。

  ## 诚实条款
  * 通用引理需要 `[] ∉ φ`：空句既是 `AllNeg`（空真）又不 `Good`（无负文字、宽 0），
    否则 `k > 0` 时结论假（空证明 `[]` 就是 `[]` 的反驳，宽度 0）。
    `k = 0` 时结论 `0 ≤ proofWidthW σ` 平凡真，证明里单独收掉。
  * 不假设 `φ` 是 `php`；不假设任何赋值结构；不声称 `IsRefutationW → ResProof`。
  * 零 `sorry` / `admit` / 新 `axiom`；只写本文件，只读 import
    `HakenStructRestrict` / `HakenBipolarWidth` / `HakenWidthUpgrade`。
-/
import PvsNP.HakenStructRestrict
import PvsNP.HakenBipolarWidth
import PvsNP.HakenWidthUpgrade

set_option linter.unusedSectionVars false

namespace PvsNP.HakenStructWidth

open PvsNP.ProofAnalysis (Clause CNF)
open PvsNP.PHP (php phpVar pigeonClause holeClause)
open PvsNP.ResolutionWidth (clauseWidth clauseVars stepWidth mem_php_cases
  pigeonClause_width le_foldr_max)
open PvsNP.ResolutionRestriction
  (restrictClause restrictCNF ClauseKilled mem_restrictCNF mem_restrictClause)
open PvsNP.RestrictRefutation (WStep IsRefutationW ValidFromW lastOutW proofWidthW)
open PvsNP.HakenWidthInjective
  (Good HasNeg AllNeg not_hasNeg_nil validFromW_good_aux)
open PvsNP.HakenStructRestrict
  (ρS restrictClause_pigeonClause_S pigeonClause_S_width holeClause_S_unchanged
   pigeonClause_S_killed holeClause_S_killed not_mem_empty_restrictCNF)

/-! ## §1 「全负或宽」谓词，与「全负非空 ⇒ 含负文字」 -/

/-- **公式的「全负或宽」形状**：每条子句要么全是负文字，要么宽度已 `≥ k`。
    这正是结构限制残余的形状：鸽子句宽恰 `k`，洞句全负。 -/
def AllNegOrWide (k : ℕ) (φ : CNF) : Prop :=
  ∀ c ∈ φ, AllNeg c ∨ k ≤ clauseWidth c

/-- **全负且非空 ⇒ 含负文字**（取第一个文字，它的布尔位是 `false`）。
    空句是 `AllNeg` 的空真实例，但**不**含负文字——这就是通用引理要单独要求
    `[] ∉ φ` 的原因。 -/
theorem hasNeg_of_allNeg {c : Clause} (h : AllNeg c) (hne : c ≠ []) : HasNeg c := by
  cases c with
  | nil => exact absurd rfl hne
  | cons l t =>
      obtain ⟨v, b⟩ := l
      have hb : b = false := h (v, b) List.mem_cons_self
      subst hb
      exact ⟨v, List.mem_cons_self⟩

/-- **把 `AllNegOrWide` 抬成逐句 `Good`**：全负子句（因 `[] ∉ φ` 而必非空）给含负文字，
    其余直接给宽度支。 -/
theorem good_of_allNeg_or_wide {k : ℕ} {φ : CNF}
    (hnoempty : [] ∉ φ) (hall : AllNegOrWide k φ) :
    ∀ c ∈ φ, Good k c := by
  intro c hc
  rcases hall c hc with hn | hw
  · exact Or.inl (hasNeg_of_allNeg hn (fun hnil => hnoempty (hnil ▸ hc)))
  · exact Or.inr hw

/-! ## §2 通用引理：全负或宽 ⇒ 反驳宽度 ≥ k（不假设 φ 是 php） -/

/-- **核心版（逐句 `Good`）**：若公式 `φ` 不含空句、每条子句都 `Good k`
    （含负文字或宽 `≥ k`），则 `φ` 的任何 W 反驳 `σ` 都有 `k ≤ proofWidthW σ`。
    证明与 `HakenBipolarWidth.bipolar_width_ge_k` 同构：`Good` 沿 `validFromW_good_aux`
    传到末句 `[]`，而 `[]` 既无负文字、宽又是 0。 -/
theorem width_ge_of_good {φ : CNF} {k : ℕ}
    (hnoempty : [] ∉ φ) (hgood : ∀ c ∈ φ, Good k c)
    {σ : List WStep} (hσ : IsRefutationW σ φ) :
    k ≤ proofWidthW σ := by
  by_cases hk0 : k = 0
  · omega
  by_contra hlt
  rw [not_le] at hlt
  -- 每一步都窄：否则整条证明宽 ≥ 该步宽 ≥ k，与 hlt 冲突
  have hw : ∀ w ∈ σ, stepWidth w.step < k := by
    intro w hwmem
    have hle : stepWidth w.step ≤ proofWidthW σ := by
      unfold proofWidthW
      exact le_foldr_max (List.mem_map.mpr ⟨w, hwmem, rfl⟩)
    omega
  -- `Good` 不变式：公式残余全 Good，派生里所有结论也 Good
  have hallgood := validFromW_good_aux k σ φ hgood hw hσ.1
  -- 末句必是空句（第二支 `[] ∈ φ` 被 hnoempty 排掉）
  have hlast : lastOutW σ = some [] := by
    rcases hσ.2 with h | h
    · exact h
    · exact absurd h hnoempty
  have hmem_map : [] ∈ σ.map (fun w => w.step.out) := by
    cases hg : σ.getLast? with
    | none => simp [lastOutW, hg] at hlast
    | some w =>
        have hout : w.step.out = [] := by
          have h2 : lastOutW σ = some w.step.out := by simp [lastOutW, hg]
          rw [h2] at hlast
          exact Option.some.inj hlast
        exact List.mem_map.mpr ⟨w, List.mem_of_getLast? hg, hout⟩
  have hgood_empty : Good k [] := hallgood [] (List.mem_append_right _ hmem_map)
  rcases hgood_empty with ⟨v, hv⟩ | hlarge
  · exact not_hasNeg_nil ⟨v, hv⟩
  · have hw0 : clauseWidth ([] : Clause) = 0 := by simp [clauseWidth, clauseVars]
    omega

/-- **通用宽度下界（W 口径）**：若公式 `φ` 不含空句、每条子句全负或宽 `≥ k`，
    则 `φ` 的任何 W 反驳 `σ` 都有 `k ≤ proofWidthW σ`。
    这是 `width_ge_of_good` 的直接落地：全负非空子句给 `HasNeg`，其余给宽度支。 -/
theorem width_ge_of_all_wide_or_neg {φ : CNF} {k : ℕ}
    (hnoempty : [] ∉ φ) (hall : AllNegOrWide k φ)
    {σ : List WStep} (hσ : IsRefutationW σ φ) :
    k ≤ proofWidthW σ :=
  width_ge_of_good hnoempty (good_of_allNeg_or_wide hnoempty hall) hσ

/-- **`AllNegOrWide` 对 `k` 单调**：`k' ≥ k` 时「宽 `≥ k'`」比「宽 `≥ k`」更强，
    故前者蕴含后者（全负那一支不受影响）。 -/
theorem allNegOrWide_mono {k k' : ℕ} {φ : CNF} (hle : k ≤ k')
    (hall : AllNegOrWide k' φ) :
    AllNegOrWide k φ := by
  intro c hc
  rcases hall c hc with hn | hw
  · exact Or.inl hn
  · exact Or.inr (le_trans hle hw)

/-! ## §3 结构残余满足「全负或宽」 -/

/-- **洞句全负**：`holeClause a b h` 的两个文字都是 `(·, false)`。 -/
theorem holeClause_allNeg (a b h : ℕ) : AllNeg (holeClause a b h) := by
  intro l hl
  simp only [holeClause, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl <;> rfl

/-- **结构残余 `restrictCNF (ρS k) (php n)` 满足 `AllNegOrWide k`**（`k ≤ n`）。
    逐类公理（用 `mem_restrictCNF` 取原句、`¬ ClauseKilled` 排掉被杀情形）：
    * 留鸽句 `p ≤ k`：残余逐字是 `pigeonClause k p`，宽 `= k` ⇒ 宽度支；
    * 多鸽句 `k < p`：已被满足、整句丢弃，不在残余里（与 `¬ ClauseKilled` 矛盾）；
    * 留洞句（`h < k`、`a,b ≤ k`）：残余逐字不变，全负 ⇒ 全负支；
    * 其余洞句：被满足、丢弃，不在残余里。 -/
theorem residual_allNeg_or_wide {n k : ℕ} (hk : k ≤ n) :
    AllNegOrWide k (restrictCNF (ρS k) (php n)) := by
  intro c hc
  obtain ⟨c₀, hc₀, hnk, rfl⟩ := (mem_restrictCNF (ρS k) (php n) c).mp hc
  rcases mem_php_cases hc₀ with ⟨p, hp, rfl⟩ | ⟨a, b, h, hab, hb, hh, rfl⟩
  · by_cases hpk : p ≤ k
    · exact Or.inr (le_of_eq (pigeonClause_S_width hpk hk).symm)
    · exact absurd (pigeonClause_S_killed (by omega) hp) hnk
  · have hcond : ¬ (k ≤ h ∨ k < a ∨ k < b) :=
      fun hc' => hnk (holeClause_S_killed hab hc')
    push Not at hcond
    obtain ⟨hhlt, hak, hbk⟩ := hcond
    exact Or.inl (by
      rw [holeClause_S_unchanged hak hbk hhlt]
      exact holeClause_allNeg a b h)

/-- **残余里的全正子句必是留鸽句，宽度恰为 `k`**（`k ≤ n`）。
    这是 §5 「宽 `4` 的正句 `5` 条」的定理级版本：
    * 原句是鸽子句：取原像后要么 `p ≤ k`（残余逐字是 `pigeonClause k p`，宽 `k`），
      要么 `k < p`（已杀，与仍在残余里矛盾）；
    * 原句是洞句：残余逐字是 `holeClause a b h`，两个文字的布尔位都是 `false`，
      与「全正」在任何非空文字上矛盾。 -/
theorem residual_allPos_width {n k : ℕ} (hk : k ≤ n) {c : Clause}
    (hc : c ∈ restrictCNF (ρS k) (php n)) (hpos : ∀ l ∈ c, l.2 = true) :
    clauseWidth c = k := by
  obtain ⟨c₀, hc₀, hnk, rfl⟩ := (mem_restrictCNF (ρS k) (php n) c).mp hc
  rcases mem_php_cases hc₀ with ⟨p, hp, rfl⟩ | ⟨a, b, h, hab, hb, hh, rfl⟩
  · by_cases hpk : p ≤ k
    · rw [restrictClause_pigeonClause_S hpk hk, pigeonClause_width]
    · exact absurd (pigeonClause_S_killed (by omega) hp) hnk
  · have hcond : ¬ (k ≤ h ∨ k < a ∨ k < b) :=
      fun hc' => hnk (holeClause_S_killed hab hc')
    push Not at hcond
    obtain ⟨hhlt, hak, hbk⟩ := hcond
    rw [holeClause_S_unchanged hak hbk hhlt] at hpos
    have hfalse : (false : Bool) = true := hpos (phpVar a h, false) (by simp [holeClause])
    exact Bool.noConfusion hfalse

/-! ## §4 主应用定理：结构残余的宽度下界 -/

/-- **结构限制下的宽度下界**：`1 ≤ k ≤ n` 时，结构残余
    `restrictCNF (ρS k) (php n)` 的任何 W 反驳 `σ` 宽度 `≥ k`。
    这是 `width_ge_of_all_wide_or_neg` 的直接落地：无空句由
    `not_mem_empty_restrictCNF` 给，形状由 `residual_allNeg_or_wide` 给。 -/
theorem struct_width_ge_k {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    {σ : List WStep}
    (hσ : IsRefutationW σ (restrictCNF (ρS k) (php n))) :
    k ≤ proofWidthW σ :=
  width_ge_of_all_wide_or_neg (not_mem_empty_restrictCNF hk1 hk)
    (residual_allNeg_or_wide hk) hσ

/-! ## §5 `n = 8, k = 4`：具体读数 -/

-- 原公式 `php 8` 的子句数：9 条鸽子句 + C(9,2)·8 = 288 条洞句 = 297。
#eval (php 8).length
-- 结构残余的子句数：5 条留鸽句 + 4·C(5,2) = 40 条留洞句 = 45。
#eval (restrictCNF (ρS 4) (php 8)).length
-- 残余里宽度恰为 `k = 4` 的子句（即留鸽句）条数：5（鸽子 0..4）。
#eval ((restrictCNF (ρS 4) (php 8)).filter (fun c => clauseWidth c = 4)).length
-- 残余里全负的子句（即留洞句）条数：40。
#eval ((restrictCNF (ρS 4) (php 8)).filter (fun c => c.all (fun l => !l.2))).length
-- 残余里全正的子句（鸽子句的另一特征）条数：同样 5。
#eval ((restrictCNF (ρS 4) (php 8)).filter (fun c => c.all (fun l => l.2))).length
-- 残余里的空句条数：0（结构限制不产生空句）。
#eval ((restrictCNF (ρS 4) (php 8)).filter (fun c => c.isEmpty)).length
-- 5 条留鸽句逐条的宽度：`[4,4,4,4,4]`（下界 `k = 4` 被鸽子句取到，是紧的）。
#eval ((List.range 5).map (fun p =>
  clauseWidth (restrictClause (ρS 4) (pigeonClause 8 p))))

/-- 机检：结构残余在 `n = 8, k = 4` 满足「全负或宽 4」（走 §3 的通用定理，不靠 `decide`）。 -/
example : AllNegOrWide 4 (restrictCNF (ρS 4) (php 8)) :=
  residual_allNeg_or_wide (by norm_num)

/-- 机检：`n = 8, k = 4` 的残余确实无空句（通用定理，`1 ≤ 4 ≤ 8`）。 -/
example : [] ∉ restrictCNF (ρS 4) (php 8) :=
  not_mem_empty_restrictCNF (n := 8) (k := 4) (by norm_num) (by norm_num)

/-- 机检：主应用定理在 `n = 8, k = 4` 的形态——任何 W 反驳宽度 `≥ 4`。 -/
example {σ : List WStep}
    (hσ : IsRefutationW σ (restrictCNF (ρS 4) (php 8))) :
    4 ≤ proofWidthW σ :=
  struct_width_ge_k (by norm_num) (by norm_num) hσ

/-- 机检：那条留鸽句的残余宽确实是 `4`（紧，不是 `8`）。 -/
example : clauseWidth (restrictClause (ρS 4) (pigeonClause 8 0)) = 4 :=
  pigeonClause_S_width (n := 8) (k := 4) (p := 0) (by norm_num) (by norm_num)

/-- 机检：留洞句全负这一支在具体行上成立（走 `holeClause_allNeg` 而非 `decide`）。 -/
example : AllNeg (restrictClause (ρS 4) (holeClause 0 1 0)) := by
  rw [holeClause_S_unchanged (by norm_num) (by norm_num) (by norm_num)]
  exact holeClause_allNeg 0 1 0

/-- 机检：`n = 8, k = 4` 时残余里全正的子句宽必为 `4`（§3 的全正子句定理的实例）。 -/
example {c : Clause} (hc : c ∈ restrictCNF (ρS 4) (php 8))
    (hpos : ∀ l ∈ c, l.2 = true) : clauseWidth c = 4 :=
  residual_allPos_width (n := 8) (k := 4) (by norm_num) hc hpos

/-- 机检：单调性把 `AllNegOrWide 4` 降到 `AllNegOrWide 2`（下界越小越好证也越好用）。 -/
example : AllNegOrWide 2 (restrictCNF (ρS 4) (php 8)) :=
  allNegOrWide_mono (by norm_num) (residual_allNeg_or_wide (n := 8) (k := 4) (by norm_num))

end PvsNP.HakenStructWidth
