/-
  PvsNP/HakenWidthInjective.lean — 修 `hwidth`：**单射钉**下宽度下界在 W 口径成立

  ## 背景
  `HakenWidthWFix.width_port_false` 给出反例：n=2、把鸽子 0 和 1 **都**钉进洞 0
  （同洞双钉），洞句 `¬(0,0)∨¬(1,0)` 两端全被赋值、过滤成空句，空句进残余，
  于是空证明 `[]` 就是 W 反驳、宽度 0 < |hs|。障碍是「同洞双钉」。

  本文件把「无同洞双钉」显式成 `PinInjective`，并证：
  **单射钉 + 只赋真 ⇒ 残余里没有空句，且任何 W 反驳宽度 ≥ |hs|。**

  ## 核心思路（一条不变式，不用模拟/消去弱步）
  取 `HasNeg c := ∃ v, (v,false) ∈ c`（子句含负文字）。关键事实：
  在「全假赋值」下，含负文字 ⇔ 被满足；空句不含负文字。
  定义 `Good k c := HasNeg c ∨ k ≤ clauseWidth c`，可证：

  * **`hφ_good`**：`restrictCNF ρ (php n)` 的每条子句都 `Good k`。
      - 有负文字 ⇒ 直接 `HasNeg`；
      - 无负文字时：若含正文字（只能是存活鸽子句的残余），由 `positive_clause_width_ge`
        得宽度 ≥ `k`；若也不含正文字则整句为空，但 `not_mem_empty_restrictCNF`
        （单射 + 只赋真）说空句不在残余里。
  * **`good_out`**：单步保持 `Good`。弱步靠「结论 ⊇ 父句」单调；归结步靠：
    左父句 `Good`——若 `HasNeg` 则其负文字（`v ≠ pivot`，`Legal` 排除 `(pivot,false)∈left`）
    存活到归结句；若「宽 ≥ k」则与「本步宽 < k」矛盾，故左父句必 `HasNeg`。
  * 于是派生里每一步的结论都 `Good`；末句若为 `[]`，则 `Good k []`，
    而 `HasNeg []` 为假、`clauseWidth [] = 0 < k`，矛盾。

  ## 诚实条款
  * 题面签名只写 `PinInjective`；但**仅靠它不够**：n=1、`(0,0)↦false` 会把鸽子句
    滤成空句（假赋值也能造空句），此时 `k = |hs| = 1`、空证明宽 0、`1 ≤ 0` 假。
    故本文件的主定理额外要求 `PinOnlyTrueOn`（只赋真、不赋假），这与「钉鸽子」的语义一致。
  * 不声称能把 `IsRefutationW` 的证明转成普通 `ResProof`（那是另一条已登记缺口）。
  * 零 `sorry` / `admit` / 新 `axiom`；只写本文件；`#eval` 只报具体数字，非证明。
-/
import PvsNP.HakenWidthWFix
import PvsNP.PHPRestrictBridge
import PvsNP.RestrictRefutation
namespace PvsNP.HakenWidthInjective

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.ResolutionWidth
  (clauseWidth clauseVars stepWidth proofWidth clauseWidth_mono clauseWidth_parts_le_stepWidth
   le_foldr_max mem_php_cases)
open PvsNP.ResolutionRestriction
  (restrictClause restrictCNF ClauseKilled mem_restrictClause mem_restrictCNF)
open PvsNP.PHPRestrictBridge
  (PinOnlyTrueOn hs ps pinned pinnedInRange occupied mem_hs mem_ps
   positive_clause_width_ge pigeon_literal_mem)
open PvsNP.RestrictRefutation
  (WStep WKind IsRefutationW ValidFromW lastOutW proofWidthW subClause)

/-! ## §1 单射钉的定义 -/

/-- **无同洞双钉**：对每个洞 `h < n`，至多一只鸽子 `p < n+1` 被真赋值到 `(p,h)`。
等价说法：若两只鸽子都被钉进同一洞，则它们是同一只。 -/
def PinInjective (ρ : PvsNP.Partial) (n : ℕ) : Prop :=
  ∀ p q h, p < n + 1 → q < n + 1 → h < n →
    ρ (phpVar p h) = some true → ρ (phpVar q h) = some true → p = q

/-! ## §2 「含负文字」谓词与单调性 -/

/-- 子句含至少一个负文字。 -/
def HasNeg (c : Clause) : Prop := ∃ v, (v, false) ∈ c

/-- 「好」：含负文字，或本身已够宽（`≥ k`）。 -/
def Good (k : ℕ) (c : Clause) : Prop := HasNeg c ∨ k ≤ clauseWidth c

/-- 空句不含负文字。 -/
theorem not_hasNeg_nil : ¬ HasNeg ([] : Clause) := by
  rintro ⟨v, hv⟩; simp at hv

/-- `x ≠ none` 且 `x ≠ some false` ⇒ `x = some true`。 -/
theorem eq_some_true_of_ne_none_of_ne_false {x : Option Bool}
    (h1 : x ≠ none) (h2 : x ≠ some false) : x = some true := by
  cases x with
  | none => exact absurd rfl h1
  | some b => cases b with
      | true => rfl
      | false => exact absurd rfl h2
/-- `x ≠ none` 且 `x ≠ some true` ⇒ `x = some false`。 -/
theorem eq_some_false_of_ne_none_of_ne_true {x : Option Bool}
    (h1 : x ≠ none) (h2 : x ≠ some true) : x = some false := by
  cases x with
  | none => exact absurd rfl h1
  | some b => cases b with
      | true => exact absurd rfl h2
      | false => rfl
/-- `Good` 对「字面量包含」单调：`c ⊆ d` 且 `Good c` ⇒ `Good d`。 -/
theorem good_mono {k : ℕ} {c d : Clause} (hsub : subClause c d) (h : Good k c) :
    Good k d := by
  rcases h with ⟨v, hv⟩ | hw
  · exact Or.inl ⟨v, hsub (v, false) hv⟩
  · exact Or.inr (le_trans hw (clauseWidth_mono hsub))

/-! ## §3 单步：`Good` 在 W 一步下的传播 -/

/-- **单步保持 `Good`**：父句都 `Good`、且本步宽度 `< k`，则结论 `Good`。
归结步里「左父句宽 ≥ k」这一支与本步宽 `< k` 直接冲突，故左父句必含负文字。 -/
theorem good_out {k : ℕ} {w : WStep} {avail : CNF}
    (hAvail : ∀ c ∈ avail, Good k c)
    (hok : w.OK avail) (hw : stepWidth w.step < k) :
    Good k w.step.out := by
  obtain ⟨s, kind⟩ := w
  have hws : stepWidth s < k := hw
  cases kind with
  | res =>
      obtain ⟨hleg, hl, hr⟩ := hok
      rcases hAvail s.left hl with ⟨v, hv⟩ | hwide
      · -- 左父句含负文字 ⇒ 该负文字（变元 ≠ pivot）存活到结论
        have hvne : v ≠ s.pivot := by
          intro e
          exact hleg.2.1 (by rw [e] at hv; exact hv)
        have hres : (v, false) ∈ s.resolventLits := by
          unfold ResStep.resolventLits
          exact List.mem_append_left _
            (List.mem_filter.mpr ⟨hv, by simp [hvne]⟩)
        exact Or.inl ⟨v, hleg.mem_out hres⟩
      · -- 左父句宽 ≥ k，但本步宽 < k：矛盾
        have hle := (clauseWidth_parts_le_stepWidth s).1
        omega
  | weakL =>
      obtain ⟨hl, hsub⟩ := hok
      exact good_mono hsub (hAvail s.left hl)
  | weakR =>
      obtain ⟨hr, hsub⟩ := hok
      exact good_mono hsub (hAvail s.right hr)

/-! ## §4 整条派生：所有出现过的结论句都 `Good` -/

/-- **不变式**：从全 `Good` 的 `avail` 出发，宽度都 `< k` 的 W 派生，
  其 `avail` 加所有结论句仍全 `Good`。 -/
theorem validFromW_good_aux (k : ℕ) :
    ∀ (σ : List WStep) (avail : CNF),
      (∀ c ∈ avail, Good k c) →
      (∀ w ∈ σ, stepWidth w.step < k) →
      ValidFromW avail σ →
      ∀ c ∈ avail ++ σ.map (fun w => w.step.out), Good k c := by
  intro σ
  induction σ with
  | nil =>
      intro avail hA _ hv c hc
      have hc' : c ∈ avail := by simpa using hc
      exact hA c hc'
  | cons w rest ih =>
      intro avail hA hw hv c hc
      obtain ⟨hok, hrest⟩ := hv
      have hA' : ∀ d ∈ avail ++ [w.step.out], Good k d := by
        intro d hd
        rcases List.mem_append.mp hd with h | h
        · exact hA d h
        · rw [List.mem_singleton] at h
          subst h
          exact good_out hA hok (hw w List.mem_cons_self)
      have hw' : ∀ u ∈ rest, stepWidth u.step < k :=
        fun u hu => hw u (List.mem_cons_of_mem _ hu)
      have hrec : ∀ c ∈ (avail ++ [w.step.out]) ++ rest.map (fun u => u.step.out),
          Good k c :=
        ih (avail ++ [w.step.out]) hA' hw' hrest
      refine hrec c ?_
      simpa [List.map_cons, List.append_assoc] using hc

/-! ## §5 [单步引理 / 兜底] 全负子句归结仍全负；全负左父句不可合法归结 -/

/-- 子句的每个文字都是负文字。 -/
def AllNeg (c : Clause) : Prop := ∀ l ∈ c, l.2 = false

/-- **全负子句归结仍全负**（不需要 Legal）：归结句是两个父句过滤后的拼接，
    而过滤只删字面量，故仍是全负。 -/
theorem resolventLits_allNeg {s : ResStep} (hl : AllNeg s.left) (hr : AllNeg s.right) :
    AllNeg s.resolventLits := by
  intro l hmem
  simp only [ResStep.resolventLits, List.mem_append, List.mem_filter] at hmem
  rcases hmem with ⟨h, -⟩ | ⟨h, -⟩
  · exact hl l h
  · exact hr l h

/-- 合法的归结步左父句必含正文字（`(pivot,true)`），故左父句不可能全负。 -/
theorem no_legal_allNeg_left {s : ResStep} (hleg : s.Legal) (hl : AllNeg s.left) : False := by
  have hm : (s.pivot, true) ∈ s.left := hleg.1
  have hc := hl (s.pivot, true) hm
  exact absurd hc (by simp)

/-! ## §6 单射 + 只赋真 ⇒ 残余里没有空句 -/

/-- **空句不在残余公式里**（`n ≥ 1`、只赋真、单射钉）。
    - 鸽子句被滤空 ⇒ 该鸽子所有洞被赋 `some false`，与 `PinOnlyTrueOn` 冲突；
    - 洞句被滤空 ⇒ 两只鸽子被钉进同一洞，与 `PinInjective` 冲突。 -/
theorem not_mem_empty_restrictCNF {ρ : PvsNP.Partial} {n : ℕ} (hn : 1 ≤ n)
    (hpin : PinOnlyTrueOn ρ n) (hinj : PinInjective ρ n) :
    [] ∉ restrictCNF ρ (php n) := by
  intro hmem
  obtain ⟨c, hc, hnk, hres⟩ := (mem_restrictCNF ρ (php n) []).mp hmem
  rcases mem_php_cases hc with ⟨p, hp, rfl⟩ | ⟨a, b, h, hab, hb, hh, rfl⟩
  · -- 鸽子句
    have h0 : 0 < n := hn
    have hlit : (phpVar p 0, true) ∈ pigeonClause n p := pigeon_literal_mem h0
    have hassigned : ρ (phpVar p 0) ≠ none := by
      intro hnone
      have : (phpVar p 0, true) ∈ restrictClause ρ (pigeonClause n p) :=
        (mem_restrictClause ρ (pigeonClause n p) (phpVar p 0, true)).mpr ⟨hlit, hnone⟩
      rw [← hres] at this
      simp at this
    have hntrue : ρ (phpVar p 0) ≠ some true := by
      intro ht; exact hnk ⟨(phpVar p 0, true), hlit, ht⟩
    have hfalse : ρ (phpVar p 0) = some false :=
      eq_some_false_of_ne_none_of_ne_true hassigned hntrue
    exact hpin p 0 hp h0 hfalse
  · -- 洞句
    have hlit_a : (phpVar a h, false) ∈ holeClause a b h := by simp [holeClause]
    have hlit_b : (phpVar b h, false) ∈ holeClause a b h := by simp [holeClause]
    have hassigned_a : ρ (phpVar a h) ≠ none := by
      intro hnone
      have : (phpVar a h, false) ∈ restrictClause ρ (holeClause a b h) :=
        (mem_restrictClause ρ (holeClause a b h) (phpVar a h, false)).mpr ⟨hlit_a, hnone⟩
      rw [← hres] at this
      simp at this
    have hnfalse_a : ρ (phpVar a h) ≠ some false := by
      intro hf; exact hnk ⟨(phpVar a h, false), hlit_a, hf⟩
    have htrue_a : ρ (phpVar a h) = some true :=
      eq_some_true_of_ne_none_of_ne_false hassigned_a hnfalse_a
    have hassigned_b : ρ (phpVar b h) ≠ none := by
      intro hnone
      have : (phpVar b h, false) ∈ restrictClause ρ (holeClause a b h) :=
        (mem_restrictClause ρ (holeClause a b h) (phpVar b h, false)).mpr ⟨hlit_b, hnone⟩
      rw [← hres] at this
      simp at this
    have hnfalse_b : ρ (phpVar b h) ≠ some false := by
      intro hf; exact hnk ⟨(phpVar b h, false), hlit_b, hf⟩
    have htrue_b : ρ (phpVar b h) = some true :=
      eq_some_true_of_ne_none_of_ne_false hassigned_b hnfalse_b
    have heq : a = b := hinj a b h (by omega) hb hh htrue_a htrue_b
    omega

/-! ## §7 主定理：单射钉下的 W 宽度下界 -/

/-- **残余公式每条子句都 `Good k`**（`k = |hs|`）。 -/
theorem restrictCNF_good {ρ : PvsNP.Partial} {n k : ℕ}
    (hn : 1 ≤ n) (hpin : PinOnlyTrueOn ρ n) (hinj : PinInjective ρ n)
    (hk : (hs ρ n).length = k) :
    ∀ c ∈ restrictCNF ρ (php n), Good k c := by
  have hnoempty : [] ∉ restrictCNF ρ (php n) := not_mem_empty_restrictCNF hn hpin hinj
  intro c hc
  by_cases hneg : HasNeg c
  · exact Or.inl hneg
  · right
    by_cases hpos : ∃ v, (v, true) ∈ c
    · have hle := positive_clause_width_ge hpin hc hpos
      omega
    · exfalso
      have hnil : c = [] := by
        cases c with
        | nil => rfl
        | cons l ls =>
            obtain ⟨v, bl⟩ := l
            cases bl with
            | false => exact absurd ⟨v, List.mem_cons_self⟩ hneg
            | true => exact absurd ⟨v, List.mem_cons_self⟩ hpos
      rw [hnil] at hc
      exact hnoempty hc

/-- **主定理（单射钉版）**：`PinOnlyTrueOn` + `PinInjective`、`|hs| = k`、`σ` 是
  `restrictCNF ρ (php n)` 的 W 反驳 ⇒ `k ≤ proofWidthW σ`。
  （对照 `HakenWidthWFix.width_port_false`：去掉「同洞双钉」后成立。） -/
theorem restrictCNF_width_geW_inj {ρ : PvsNP.Partial} {n k : ℕ}
    (hpin : PinOnlyTrueOn ρ n) (hinj : PinInjective ρ n)
    (hk : (hs ρ n).length = k)
    {σ : List WStep}
    (hσ : IsRefutationW σ (restrictCNF ρ (php n))) :
    k ≤ proofWidthW σ := by
  by_contra hlt
  rw [not_le] at hlt
  -- `k ≥ 1`，于是 `n ≥ 1`
  have hkpos : 1 ≤ k := by omega
  have hlen_le : (hs ρ n).length ≤ n := by
    have h := List.length_filter_le (fun h => !occupied ρ n h) (List.range n)
    simpa [hs, List.length_range] using h
  have hn : 1 ≤ n := by omega
  have hnoempty : [] ∉ restrictCNF ρ (php n) := not_mem_empty_restrictCNF hn hpin hinj
  -- 本步宽度都 < k
  have hw : ∀ w ∈ σ, stepWidth w.step < k := by
    intro w hwmem
    have hle : stepWidth w.step ≤ proofWidthW σ := by
      unfold proofWidthW
      exact le_foldr_max (List.mem_map.mpr ⟨w, hwmem, rfl⟩)
    omega
  -- 每条残余子句 Good；整条派生的结论都 Good
  have hφ_good : ∀ c ∈ restrictCNF ρ (php n), Good k c :=
    restrictCNF_good hn hpin hinj hk
  have hallgood := validFromW_good_aux k σ (restrictCNF ρ (php n)) hφ_good hw hσ.1
  -- 末句是 []（因 [] ∉ φ）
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
        have hwmem : w ∈ σ := List.mem_of_getLast? hg
        exact List.mem_map.mpr ⟨w, hwmem, hout⟩
  have hgood_empty : Good k [] := hallgood [] (List.mem_append_right _ hmem_map)
  rcases hgood_empty with ⟨v, hv⟩ | hlarge
  · exact not_hasNeg_nil ⟨v, hv⟩
  · have hw0 : clauseWidth ([] : Clause) = 0 := by simp [clauseWidth, clauseVars]
    omega

/-! ## §8 具体实例：n = 8，钉 1 只鸽子，k = 7，宽 ≥ 7 -/

/-- 把鸽子 0 钉进洞 0（只赋真、单注入）。 -/
def ρpin8 : PvsNP.Partial := fun v => if v = phpVar 0 0 then some true else none

theorem pinOnlyTrueOn_pin8 : PinOnlyTrueOn ρpin8 8 := by
  intro p h _ _
  by_cases hc : phpVar p h = phpVar 0 0 <;> simp [ρpin8, hc]

theorem pinInjective_pin8 : PinInjective ρpin8 8 := by
  intro p q h _ _ _ hp hq
  have hp' : phpVar p h = phpVar 0 0 := by
    by_contra hne
    simp [ρpin8, hne] at hp
  have hq' : phpVar q h = phpVar 0 0 := by
    by_contra hne
    simp [ρpin8, hne] at hq
  obtain ⟨hp1, -⟩ := phpVar_inj hp'
  obtain ⟨hq1, -⟩ := phpVar_inj hq'
  omega

/-- 剩余 7 个可用洞（洞 0 被占，剩 1..7）。 -/
theorem hs_pin8 : (hs ρpin8 8).length = 7 := by decide

/-- **n = 8 实例的宽度下界**：任何 W 反驳宽度 ≥ 7。 -/
theorem width8 {σ : List WStep}
    (h : IsRefutationW σ (restrictCNF ρpin8 (php 8))) : 7 ≤ proofWidthW σ :=
  restrictCNF_width_geW_inj pinOnlyTrueOn_pin8 pinInjective_pin8 hs_pin8 h

/-! ## §9 具体数字（`#eval`，非证明） -/

-- 可用洞表 = [1,2,3,4,5,6,7]，长度 7
#eval (hs ρpin8 8)
#eval (hs ρpin8 8).length
-- 空证明宽度 = 0（对照：主定理说真正的反驳宽度 ≥ 7）
#eval proofWidthW ([] : List WStep)

end PvsNP.HakenWidthInjective
