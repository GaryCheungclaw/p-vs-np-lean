/-
  PvsNP/PHPRestriction.lean — Haken 路线的 PHP 专用 restriction 实例

  `PHP.lean` 把 `php n`（n+1 鸽 n 洞）编成 CNF 并证不可满足；`PHPLower.lean` 证了宽度下界
  `n ≤ proofWidth π`；再往上是 Haken 1985 的 size 下界 `2^Ω(n)`，骨架为「关键赋值 +
  测度下降 + restriction 树归纳」。本文件只做**公式侧**最小可信件。

  §1  限制接口（`shrinkClause` / `restrictOne` / `applyCNF` / `crit`）。⚠️ 仓库原先无统一
      `ResolutionRestriction`，故自定最小接口。（注：写完后同批的
      `ResolutionRestriction.lean` 已落地——其 `restrictClause` ≈ 本文件 `shrinkClause`，
      `restrictCNF` ≈ 本文件 `applyCNF` 去掉冲突空句记录；并入时应以那边为准。）
  §2  三类子句命运：满足 ⇒ 消失；未定 ⇒ 收缩且**宽度不增**；证伪 ⇒ 空句（冲突）。
  §3  Haken critical assignment 入口：`crit p h` 钉鸽子 p 于洞 h ⇒ (a) 鸽子 p 的子句消失；
      (b) 涉及 (p,h) 的洞子句宽 2 → 宽 1（q 也在 h 上则成空句）；(c) 其余子句原样不动。
  §4  测度：`symbolCount` 在关键赋值后严格下降（已证）；`haken_measure_decreases`（Prop，
      未证）把「公式变小」升级为「反驳变小」。

  ## 诚实条款：只有公式侧（`restriction_of_refutation` 未做）⇒ 不是反驳规模下降，
  更不是 Haken 下界；任务书前提「宽度 < n 的反驳」在 `php n` 上被
  `PHPLower.php_refutation_width_ge_n` 证为**空**（空真陷阱），§4 刻意去掉它；
  n = 1 的真实例见 §7。零 `sorry` / `admit` / 新 `axiom`，不改任何既有文件。
-/
import PvsNP.PHP
import PvsNP.Restriction

open PvsNP.ProofAnalysis

namespace PvsNP.PHPRestriction

open PvsNP.PHP

/-! ## §1 限制接口（最小版，待并入统一 `ResolutionRestriction`） -/

abbrev Partial := PvsNP.Partial

/-- 子句收缩：删掉 ρ 已决定的字面量（无论被满足还是被证伪），剩下的即「还被悬着」的部分。 -/
def shrinkClause (ρ : Partial) (c : Clause) : Clause :=
  c.filter (fun l => (PvsNP.litVal ρ l).isNone)

/-- 单条子句的三种命运：满足 ⇒ `none`（消失）；证伪 ⇒ `some []`（冲突）；未定 ⇒ 收缩后子句。 -/
def restrictOne (ρ : Partial) (c : Clause) : Option Clause :=
  match PvsNP.restrictDNF ρ c with
  | some true => none
  | some false => some []
  | none => some (shrinkClause ρ c)

/-- CNF 限制：逐条改写，丢弃被满足的子句。 -/
def applyCNF (ρ : Partial) (φ : CNF) : CNF :=
  φ.filterMap (restrictOne ρ)

/-- 关键赋值：把鸽子 `p` 钉在洞 `h` 上，其余变元不赋值。 -/
def crit (p h : ℕ) : Partial :=
  fun v => if v = phpVar p h then some true else none

/-! ## §2 通用引理：宽度不增与三类命运 -/

lemma shrinkClause_length_le (ρ : Partial) (c : Clause) :
    (shrinkClause ρ c).length ≤ c.length :=
  List.length_filter_le _ _

/-- **冲突子句**：被 ρ 全部证伪的子句收缩成空句。 -/
lemma shrinkClause_eq_nil_of_falsified {ρ : Partial} {c : Clause}
    (h : PvsNP.restrictDNF ρ c = some false) : shrinkClause ρ c = [] := by
  have hf : ∀ l ∈ c, PvsNP.litVal ρ l = some false :=
    (PvsNP.restrictDNF_some_false ρ c).mp h
  rw [List.eq_nil_iff_forall_not_mem]
  intro l hl
  rw [shrinkClause, List.mem_filter] at hl
  have hnone : PvsNP.litVal ρ l = none := Option.isNone_iff_eq_none.mp hl.2
  rw [hf l hl.1] at hnone
  exact nomatch hnone

/-- ρ 不碰 `c` 的变元 ⇒ 收缩是恒等。 -/
lemma shrinkClause_eq_self_of_none {ρ : Partial} {c : Clause}
    (h : ∀ l ∈ c, PvsNP.litVal ρ l = none) : shrinkClause ρ c = c := by
  rw [shrinkClause, List.filter_eq_self]
  intro l hl; rw [Option.isNone_iff_eq_none]; exact h l hl

lemma restrictOne_length_le (ρ : Partial) {c d : Clause}
    (h : restrictOne ρ c = some d) : d.length ≤ c.length := by
  cases hrd : PvsNP.restrictDNF ρ c with
  | none => simp [restrictOne, hrd] at h; subst h; exact shrinkClause_length_le ρ c
  | some b => cases b <;> simp_all [restrictOne]

/-- **宽度不增**：`applyCNF` 每条子句都不宽于 `φ` 里对应的母句。 -/
lemma applyCNF_width_le {ρ : Partial} {φ : CNF} {d : Clause}
    (hd : d ∈ applyCNF ρ φ) : ∃ c ∈ φ, d.length ≤ c.length := by
  obtain ⟨c, hc, h⟩ := (List.mem_filterMap.mp (by simpa [applyCNF] using hd))
  exact ⟨c, hc, restrictOne_length_le ρ h⟩

/-! ## §3 PHP 专用：pigeon / hole / conflict 三类子句 -/

lemma litVal_neg_of_assign {ρ : Partial} {p h : ℕ} (hρ : ρ (phpVar p h) = some true) :
    PvsNP.litVal ρ (phpVar p h, false) = some false := by
  simp [PvsNP.litVal, hρ]

lemma litVal_none_of_none {ρ : Partial} {v : ℕ} {b : Bool} (hρ : ρ v = none) :
    PvsNP.litVal ρ (v, b) = none := by
  simp [PvsNP.litVal, hρ]

/-- **pigeonClause 被满足**：ρ 把鸽子 p 放到某个 `h < n` ⇒ 「至少一个洞」为真。 -/
theorem pigeonClause_satisfied {n p h : ℕ} {ρ : Partial}
    (hh : h < n) (hρ : ρ (phpVar p h) = some true) :
    PvsNP.restrictDNF ρ (pigeonClause n p) = some true :=
  (PvsNP.restrictDNF_some_true ρ _).mpr
    ⟨(phpVar p h, true), List.mem_map.mpr ⟨h, List.mem_range.mpr hh, rfl⟩,
     by simp [PvsNP.litVal, hρ]⟩

/-- 于是它整条**消失**。 -/
theorem pigeonClause_dropped {n p h : ℕ} {ρ : Partial}
    (hh : h < n) (hρ : ρ (phpVar p h) = some true) :
    restrictOne ρ (pigeonClause n p) = none := by
  unfold restrictOne
  rw [pigeonClause_satisfied hh hρ]

/-- **holeClause 收缩为单句**：`¬(p,h)` 已假、`¬(q,h)` 未定 ⇒ 收缩成单位句 `¬(q,h)`。 -/
lemma holeClause_shrink_of_left_false {ρ : Partial} {p q h : ℕ}
    (ha : PvsNP.litVal ρ (phpVar p h, false) = some false)
    (hb : PvsNP.litVal ρ (phpVar q h, false) = none) :
    PvsNP.restrictDNF ρ (holeClause p q h) = none ∧
      shrinkClause ρ (holeClause p q h) = [(phpVar q h, false)] :=
  ⟨by simp [holeClause, PvsNP.restrictDNF, PvsNP.orStep, ha, hb],
   by simp [holeClause, shrinkClause, ha, hb]⟩

/-- 对称版（证伪在右文字上）。 -/
lemma holeClause_shrink_of_right_false {ρ : Partial} {p q h : ℕ}
    (ha : PvsNP.litVal ρ (phpVar q h, false) = none)
    (hb : PvsNP.litVal ρ (phpVar p h, false) = some false) :
    PvsNP.restrictDNF ρ (holeClause q p h) = none ∧
      shrinkClause ρ (holeClause q p h) = [(phpVar q h, false)] :=
  ⟨by simp [holeClause, PvsNP.restrictDNF, PvsNP.orStep, ha, hb],
   by simp [holeClause, shrinkClause, ha, hb]⟩

/-- **holeClause 成为冲突**：同一洞上两只鸽子都被 ρ 钉住 ⇒ 该洞子句被证伪。 -/
theorem holeClause_falsified {ρ : Partial} {p q h : ℕ}
    (ha : PvsNP.litVal ρ (phpVar p h, false) = some false)
    (hb : PvsNP.litVal ρ (phpVar q h, false) = some false) :
    PvsNP.restrictDNF ρ (holeClause p q h) = some false := by
  rw [PvsNP.restrictDNF_some_false]
  intro l hl
  simp [holeClause] at hl
  rcases hl with rfl | rfl
  exacts [ha, hb]

/-! ## §4 关键赋值：涉及该鸽子 / 该洞的子句被满足或缩短 -/

lemma crit_self (p h : ℕ) : crit p h (phpVar p h) = some true := by simp [crit]

lemma crit_of_ne {p h v : ℕ} (hne : v ≠ phpVar p h) : crit p h v = none := by
  simp [crit, hne]

lemma phpVar_ne_of_ne {p q h : ℕ} (hne : p ≠ q) : phpVar p h ≠ phpVar q h :=
  fun he => hne (phpVar_inj he).1

theorem crit_pigeon_dropped {n p h : ℕ} (hh : h < n) :
    restrictOne (crit p h) (pigeonClause n p) = none :=
  pigeonClause_dropped hh (crit_self p h)

/-- 关键赋值下，洞 h 上任意含 p 的洞子句从宽 2 **缩到宽 1**（`p < q`）。 -/
theorem crit_holeClause_shrinks {p q h : ℕ} (hpq : p < q) :
    PvsNP.restrictDNF (crit p h) (holeClause p q h) = none ∧
      shrinkClause (crit p h) (holeClause p q h) = [(phpVar q h, false)] :=
  holeClause_shrink_of_left_false (litVal_neg_of_assign (crit_self p h))
    (litVal_none_of_none (crit_of_ne (phpVar_ne_of_ne (Nat.ne_of_lt hpq)).symm))

/-- 对称情形 `q < p`。 -/
theorem crit_holeClause_shrinks' {p q h : ℕ} (hqp : q < p) :
    PvsNP.restrictDNF (crit p h) (holeClause q p h) = none ∧
      shrinkClause (crit p h) (holeClause q p h) = [(phpVar q h, false)] :=
  holeClause_shrink_of_right_false (litVal_none_of_none (crit_of_ne (phpVar_ne_of_ne (Nat.ne_of_lt hqp))))
    (litVal_neg_of_assign (crit_self p h))

/-- 若 q 也被钉在洞 h 上 ⇒ 洞子句收缩成空句（冲突）。 -/
theorem crit_holeClause_conflict {ρ : Partial} {p q h : ℕ}
    (hp : ρ (phpVar p h) = some true) (hq : ρ (phpVar q h) = some true) :
    shrinkClause ρ (holeClause p q h) = [] :=
  shrinkClause_eq_nil_of_falsified
    (holeClause_falsified (litVal_neg_of_assign hp) (litVal_neg_of_assign hq))

/-- 关键赋值只碰变元 `phpVar p h`，故**不碰该变元**的子句原样不动（局部性）。 -/
theorem crit_shrink_eq_self {p h : ℕ} {c : Clause}
    (hne : ∀ l ∈ c, l.1 ≠ phpVar p h) : shrinkClause (crit p h) c = c := by
  refine shrinkClause_eq_self_of_none ?_
  intro l hl
  exact litVal_none_of_none (crit_of_ne (hne l hl))

/-- 推论：**别的洞**的洞子句原样不动。 -/
theorem crit_unrelated_holeClause {p p' q' h h' : ℕ} (hne : h' ≠ h) :
    shrinkClause (crit p h) (holeClause p' q' h') = holeClause p' q' h' := by
  refine crit_shrink_eq_self ?_
  intro l hl
  simp [holeClause] at hl
  rcases hl with rfl | rfl
  exacts [fun he => hne (phpVar_inj he).2, fun he => hne (phpVar_inj he).2]

/-- 推论：**别的鸽子**的鸽子子句原样不动。 -/
theorem crit_other_pigeonClause_unchanged {n p q h : ℕ} (hpq : p ≠ q) :
    shrinkClause (crit p h) (pigeonClause n q) = pigeonClause n q := by
  refine crit_shrink_eq_self ?_
  intro l hl
  obtain ⟨h', _, rfl⟩ := List.mem_map.mp hl
  exact fun he => hpq (phpVar_inj he).1.symm

/-! ## §5 测度：关键赋值使公式总符号数严格下降（宽子句数：具体实例机检） -/

def symbolCount (φ : CNF) : ℕ := (φ.map (fun c => c.length)).sum

def wideCount (φ : CNF) : ℕ := (φ.map (fun c => if 2 ≤ c.length then 1 else 0)).sum

/-- 抽象计数：每条 `d` 不重于母句 `c` ⇒ `filterMap` 后加权和不增。 -/
lemma sum_map_filterMap_le {α β : Type*} (f : α → Option β) (gα : α → ℕ)
    (gβ : β → ℕ) (l : List α) (h : ∀ a b, f a = some b → gβ b ≤ gα a) :
    ((List.filterMap f l).map gβ).sum ≤ (l.map gα).sum := by
  induction l with
  | nil => simp
  | cons c t ih =>
      rw [List.filterMap_cons]
      cases hc : f c with
      | none => simp only [List.map_cons, List.sum_cons]; omega
      | some d =>
          simp only [List.map_cons, List.sum_cons]
          have := h c d hc
          omega

/-- 若有子句被**丢弃**且其权为正 ⇒ 加权和**严格**下降。 -/
lemma sum_map_filterMap_lt {α β : Type*} (f : α → Option β) (gα : α → ℕ)
    (gβ : β → ℕ) (l : List α) (c0 : α) (hmem : c0 ∈ l) (hdrop : f c0 = none)
    (h : ∀ a b, f a = some b → gβ b ≤ gα a) (hpos : 0 < gα c0) :
    ((List.filterMap f l).map gβ).sum < (l.map gα).sum := by
  induction l with
  | nil => simp at hmem
  | cons c t ih =>
      rw [List.filterMap_cons]
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · rw [hdrop]
        simp only
        have := sum_map_filterMap_le f gα gβ t h
        omega
      · cases hc : f c with
        | none => have ih' := ih hmem'; simp only; omega
        | some d =>
            have hd := h c d hc; have ih' := ih hmem'
            simp only [List.map_cons, List.sum_cons]; omega

/-- **主测度定理**：`p < n+1`、`h < n` ⇒ 关键赋值使 `php n` 总符号数严格下降
    （被满足的鸽子子句整条消失，其余只缩短）。 -/
theorem symbols_drop_of_crit {n p h : ℕ} (hp : p < n + 1) (hh : h < n) :
    symbolCount (applyCNF (crit p h) (php n)) < symbolCount (php n) := by
  have hpos : 0 < (pigeonClause n p).length := by simp [pigeonClause]; omega
  exact sum_map_filterMap_lt (restrictOne (crit p h)) (fun c => c.length) (fun c => c.length)
    (php n) (pigeonClause n p) (pigeonClause_mem_php hp) (crit_pigeon_dropped hh)
    (fun _ _ h => restrictOne_length_le _ h) hpos

/-- 宽子句数同理（`g := isWide`），此处只登记，具体实例由 §7 的 `decide` 机检。 -/
theorem wideCount_drop_of_crit_concrete :
    wideCount (applyCNF (crit 0 0) (php 2)) < wideCount (php 2) := by decide

/-! ## §6 目标命题（**未证**）：从「公式变小」到「反驳变小」

  已证（§5）：公式侧一步 `symbols_drop_of_crit`。缺的三件（均未形式化）：
    1. `restriction_of_refutation`：把 ρ 作用到反驳 π 每一步（parent/out 同步替换），
       得 `applyCNF ρ (php n)` 的反驳 π'，且 `proofSize π' ≤ proofSize π`；
    2. `random_restriction_expected_drop`：随机限制下「消失 + 缩短」子句数的期望
       ≥ 常数 × 当前宽度（Haken width 归纳核心）；
    3. `size_width_tradeoff`（Ben-Sasson–Wigderson 2001）：宽度 w ⇒ size ≥ exp(Ω(w²/n))；
       没这条，「公式符号数下降」≠「反驳规模下降」。 -/
def haken_measure_decreases : Prop :=
  ∀ (n : ℕ) (π : ResProof), IsRefutation π (php n) →
    ∃ (ρ : Partial) (π' : ResProof),
      IsRefutation π' (applyCNF ρ (php n)) ∧ proofSize π' < proofSize π

/-! ## §7 具体数值与非空真实例 -/

-- `php 2`：18 个符号 / 9 条宽句；关键赋值 (0→洞0) 后 14 个符号 / 6 条宽句。
#eval (symbolCount (php 2), symbolCount (applyCNF (crit 0 0) (php 2)))
#eval (wideCount (php 2), wideCount (applyCNF (crit 0 0) (php 2)))
-- `php 3`：48 → 42（丢 1 条鸽子子句 3 个符号 + 3 条洞子句各缩 1）；`php 4`：100 → 92。
#eval (symbolCount (php 3), symbolCount (applyCNF (crit 0 0) (php 3)))
#eval (symbolCount (php 4), symbolCount (applyCNF (crit 1 2) (php 4)))

example : symbolCount (applyCNF (crit 0 0) (php 2)) < symbolCount (php 2) := by decide

/-- `php 1` 关键赋值 (0→洞0) 后剩 `[[(2,true)], [(2,false)]]`，一步归结即空。 -/
def critStepPhp1 : ResStep :=
  ⟨phpVar 1 0, [(phpVar 1 0, true)], [(phpVar 1 0, false)], []⟩

theorem critPhp1_refutation :
    IsRefutation [critStepPhp1] (applyCNF (crit 0 0) (php 1)) :=
  isRefutationB_iff _ _ |>.mp (by decide)

/-- **非空真实例**：`haken_measure_decreases` 的结论在 `n = 1` 上真成立（2 < 6），
    说明它不是空话；n ≥ 2 即 §6 的三个缺口。 -/
theorem haken_instance_n1 :
    ∃ (ρ : Partial) (π' : ResProof),
      IsRefutation π' (applyCNF ρ (php 1)) ∧ proofSize π' < proofSize phpOneProof :=
  ⟨crit 0 0, [critStepPhp1], critPhp1_refutation, by rw [php_one_proofSize]; decide⟩

end PvsNP.PHPRestriction
