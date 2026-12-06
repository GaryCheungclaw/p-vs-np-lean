/-
  PvsNP/HakenGoodRestrict.lean — 修「好限制」的空真根因：μ 恰降 1 + 残余仍含 php 结构

  ## 背景

  `HakenConditionalSize.lean` 机检出一条空真：旧口径下「好限制」只要求 `μ` **严格下降**
  （`noDropB`）。全赋值把 `μ` 从 `n+1` 一次打到 `0`，于是「合格」，而残差成了空句堆、
  `php k` 结构荡然无存。本文件把好限制收紧成 `GoodStep`：
    * `mu n ρ = n`       —— `μ` 从 `n+1` **恰降 1**；
    * `noDoubleTrue n ρ` —— 同一洞上不会有两只不同鸽子同时被钉成 `true`；
    * `PhpEmbeds n ρ`    —— 残差仍**逐字嵌入** `php (n-1)`（`HakenStructRestrict` 口径）。

  ## 交付
  §1 谓词与 `GoodStep`；§2 非空真（显式 `goodRho`，`n=8` 有 `#eval` 读数）；
  §3 排除旧漏洞（`fullAssign` 满足旧弱口径却不满足 `GoodStep`）；
  §4 单调性（每步恰降 1，`μ` 从 `n+1` 到 `k` 恰 `n+1-k` 步）。
  零 `sorry` / 零新增 `axiom`；只读 import 三个既有模块；只写本文件。
-/
import PvsNP.HakenConditionalSize
import PvsNP.HakenStructRestrict
import PvsNP.HakenNoDropCount

set_option linter.unusedVariables false

namespace PvsNP.HakenGoodRestrict

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.HakenMeasure (mu pinned pinnedB alive mem_alive mu_le_succ)
open PvsNP.ResolutionRestriction (ClauseKilled restrictClause restrictCNF mem_restrictCNF)
open PvsNP.ResolutionWidth (clauseWidth mem_php_cases pigeonClause_width)

/-! ## §1 三个谓词与「好步」 -/

/-- **无同洞双真**：同一洞上不会有两只不同的鸽子同时被钉成 `true`。
    这是「结构一致」的弱必要条件：一个洞装不下两只鸽子。 -/
def noDoubleTrue (n : ℕ) (ρ : Partial) : Prop :=
  ∀ h, h < n → ∀ p q, p < n + 1 → q < n + 1 →
    ρ (phpVar p h) = some true → ρ (phpVar q h) = some true → p = q

/-- **残差仍含 php 结构**：`php (n-1)` 的每条公理都逐字出现在 `restrictCNF ρ (php n)` 里
    （沿用 `HakenStructRestrict.php_k_embeds` 的「逐字嵌入」口径，取 `k = n-1`）。 -/
def PhpEmbeds (n : ℕ) (ρ : Partial) : Prop :=
  ∀ c ∈ php (n - 1), c ∈ restrictCNF ρ (php n)

/-- **好步**：`μ` 恰降 1（`n+1 → n`）、无同洞双真、残差仍嵌入 `php (n-1)`。
    这是把旧口径「`μ` 任意下降」收紧后的版本——全赋值不再合格（见 §3）。 -/
def GoodStep (n : ℕ) (ρ : Partial) : Prop :=
  mu n ρ = n ∧ noDoubleTrue n ρ ∧ PhpEmbeds n ρ

/-! ## §2 非空真：显式限制 `goodRho n` 是一个好步 -/

/-- 显式限制：
    * 最后一只鸽子 `p = n`：钉到最后一个洞 `n-1` 为 `true`（其余洞 `false`）；
    * 其余鸽子 `p ≠ n`：洞 `n-1` 钉 `false`，洞 `< n-1` 不赋值。
    于是只剩最后一只鸽子被钉死（`μ = n`），`php (n-1)` 的鸽子/洞公理都还留在洞 `0..n-2` 上。 -/
def goodRho (n : ℕ) : Partial :=
  fun v =>
    let p := (Nat.unpair v).1
    let h := (Nat.unpair v).2
    if p = n then (if h = n - 1 then some true else some false)
    else (if h = n - 1 then some false else none)

/-- `goodRho` 在 `phpVar p h` 上的展开式。 -/
lemma goodRho_apply {n p h : ℕ} :
    goodRho n (phpVar p h) =
      (if p = n then (if h = n - 1 then some true else some false)
       else (if h = n - 1 then some false else none)) := by
  simp only [goodRho, phpVar, Nat.unpair_pair]

/-- `goodRho` 取 `some true` 当且仅当是「最后一只鸽子钉最后一洞」。 -/
theorem goodRho_true_iff {n p h : ℕ} (hn : 1 ≤ n) :
    goodRho n (phpVar p h) = some true ↔ p = n ∧ h = n - 1 := by
  rw [goodRho_apply]
  by_cases hp : p = n <;> by_cases hh : h = n - 1 <;> simp [hp, hh]

/-- 最后一只鸽子在最后一洞被钉 `true`（不需要 `n ≥ 1`）。 -/
theorem goodRho_pin_last {n : ℕ} : goodRho n (phpVar n (n - 1)) = some true := by
  rw [goodRho_apply]; simp

/-- 非最后一只鸽子在最后一洞被钉 `false`。 -/
theorem goodRho_false_last {n p : ℕ} (hp : p ≠ n) :
    goodRho n (phpVar p (n - 1)) = some false := by
  rw [goodRho_apply]; simp [hp]

/-- 非最后一只鸽子在「非最后一洞」上不赋值。 -/
theorem goodRho_none {n p h : ℕ} (hp : p ≠ n) (hh : h ≠ n - 1) :
    goodRho n (phpVar p h) = none := by
  rw [goodRho_apply]; simp [hp, hh]

/-- 非最后一只鸽子处的「是否未赋值」读数（供 `filter` 用）。 -/
theorem goodRho_isNone {n p h : ℕ} (hp : p ≠ n) :
    (goodRho n (phpVar p h)).isNone = decide (h ≠ n - 1) := by
  by_cases hh : h = n - 1
  · subst hh; rw [goodRho_false_last hp]; simp
  · rw [goodRho_none hp hh]; simp [hh]

/-- `n ≥ 1` 时，`range n` 去掉最后一个洞 `n-1` 就是 `range (n-1)`。 -/
theorem filter_range_ne_last {n : ℕ} (hn : 1 ≤ n) :
    (List.range n).filter (fun h => decide (h ≠ n - 1)) = List.range (n - 1) := by
  have h : List.range n = List.range (n - 1) ++ [n - 1] := by
    have hs := List.range_succ (n := n - 1)
    rw [Nat.succ_eq_add_one, show n - 1 + 1 = n by omega] at hs
    exact hs
  rw [h, List.filter_append]
  have h1 : (List.range (n - 1)).filter (fun h => decide (h ≠ n - 1)) = List.range (n - 1) := by
    apply List.filter_eq_self.mpr
    intro a ha
    rw [List.mem_range] at ha
    exact decide_eq_true (by omega)
  rw [h1]; simp

/-- **留鸽句逐字不变**：`p ≠ n` 时 `restrictClause (goodRho n) (pigeonClause n p)
    = pigeonClause (n-1) p`。 -/
theorem restrictClause_pigeon_goodRho {n p : ℕ} (hn : 1 ≤ n) (hp : p ≠ n) :
    restrictClause (goodRho n) (pigeonClause n p) = pigeonClause (n - 1) p := by
  rw [PvsNP.HakenBipolar.restrictClause_pigeonClause]
  have hpred : ((List.range n).filter (fun h => (goodRho n (phpVar p h)).isNone))
      = (List.range n).filter (fun h => decide (h ≠ n - 1)) := by
    apply List.filter_congr
    intro h _
    exact goodRho_isNone hp
  rw [hpred, filter_range_ne_last hn]
  simp [pigeonClause]

/-- **留鸽句（原公式里的那条）没有被满足**（每个文字要么未赋值、要么被证伪）。 -/
theorem pigeon_goodRho_notKilled {n p : ℕ} (hn : 2 ≤ n) (hp : p ≠ n) :
    ¬ ClauseKilled (goodRho n) (pigeonClause n p) := by
  rintro ⟨l, hl, hv⟩
  simp only [pigeonClause, List.mem_map] at hl
  obtain ⟨i, hi, rfl⟩ := hl
  exact hp ((goodRho_true_iff (n := n) (p := p) (h := i) (by omega)).mp hv).1

/-- **洞句逐字不变**：两只鸽子都非最后一只、且洞不是最后一洞时，洞句原封不动。 -/
theorem restrictClause_hole_goodRho {n a b h : ℕ}
    (ha : a ≠ n) (hb : b ≠ n) (hh : h ≠ n - 1) :
    restrictClause (goodRho n) (holeClause a b h) = holeClause a b h := by
  apply List.filter_eq_self.mpr
  intro l hl
  simp only [holeClause, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl
  · rw [goodRho_none ha hh]; rfl
  · rw [goodRho_none hb hh]; rfl

/-- **洞句没有被满足**（两只鸽子都非最后一只、洞不是最后一洞）。 -/
theorem hole_goodRho_notKilled {n a b h : ℕ}
    (ha : a ≠ n) (hb : b ≠ n) (hh : h ≠ n - 1) :
    ¬ ClauseKilled (goodRho n) (holeClause a b h) := by
  rintro ⟨l, hl, hv⟩
  simp only [holeClause, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl
  · rw [goodRho_none ha hh] at hv; simp at hv
  · rw [goodRho_none hb hh] at hv; simp at hv

/-- **残差嵌入 `php (n-1)`**：`goodRho n` 是一个结构限制。 -/
theorem goodRho_phpEmbeds {n : ℕ} (hn : 2 ≤ n) : PhpEmbeds n (goodRho n) := by
  intro c hc
  rw [mem_restrictCNF]
  rcases mem_php_cases hc with ⟨p, hp, rfl⟩ | ⟨a, b, h, hab, hb, hh, rfl⟩
  · have hpn : p ≠ n := by omega
    exact ⟨pigeonClause n p, pigeonClause_mem_php (by omega),
      pigeon_goodRho_notKilled hn hpn,
      (restrictClause_pigeon_goodRho (by omega) hpn).symm⟩
  · have han : a ≠ n := by omega
    have hbn : b ≠ n := by omega
    have hhn : h ≠ n - 1 := by omega
    exact ⟨holeClause a b h, holeClause_mem_php (by omega) (by omega) hab (by omega),
      hole_goodRho_notKilled han hbn hhn,
      (restrictClause_hole_goodRho han hbn hhn).symm⟩

/-- `goodRho n` 的存活鸽子恰为「除最后一只外的全部」。 -/
theorem goodRho_alive {n : ℕ} (hn : 1 ≤ n) :
    alive n (goodRho n) = (Finset.range (n + 1)).erase n := by
  ext p
  rw [mem_alive, Finset.mem_erase, Finset.mem_range]
  constructor
  · rintro ⟨hp, hnp⟩
    refine ⟨?_, hp⟩
    intro hpn
    rw [hpn] at hnp
    exact hnp ⟨n - 1, by omega, goodRho_pin_last⟩
  · rintro ⟨hne, hp⟩
    refine ⟨hp, ?_⟩
    rintro ⟨hhole, hhlt, hv⟩
    exact hne ((goodRho_true_iff (hn := by omega)).mp hv).1

/-- **`μ (goodRho n) = n`**：只钉死最后一只鸽子，恰降 1。 -/
theorem goodRho_mu {n : ℕ} (hn : 1 ≤ n) : mu n (goodRho n) = n := by
  unfold mu
  rw [goodRho_alive hn,
    Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
  omega

/-- **`goodRho n` 无同洞双真**（只有最后一只鸽子在任何洞上取 `true`）。 -/
theorem goodRho_noDouble {n : ℕ} (hn : 1 ≤ n) : noDoubleTrue n (goodRho n) := by
  intro h _ p q _ _ hv1 hv2
  rw [((goodRho_true_iff (n := n) (p := p) (h := h) hn).mp hv1).1,
      ((goodRho_true_iff (n := n) (p := q) (h := h) hn).mp hv2).1]

/-- **非空真主结论**：`n ≥ 2` 时 `goodRho n` 是一个「好步」。 -/
theorem goodRho_isGood {n : ℕ} (hn : 2 ≤ n) : GoodStep n (goodRho n) :=
  ⟨goodRho_mu (by omega), goodRho_noDouble (by omega), goodRho_phpEmbeds hn⟩

/-! ### §2.1 可计算的嵌入检查（`#eval` 用） -/

/-- 子句在子句表里的可计算成员判定。 -/
def memClauseB (c : Clause) (l : List Clause) : Bool :=
  l.any (fun d => decide (c = d))

theorem memClauseB_iff {c : Clause} {l : List Clause} : memClauseB c l = true ↔ c ∈ l := by
  unfold memClauseB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨d, hd, he⟩
    rw [decide_eq_true_eq] at he
    rw [← he] at hd
    exact hd
  · intro h; exact ⟨c, h, by simp⟩

/-- 可计算的「`php (n-1)` 嵌进残差」检查（把残差先算出来，再逐句查）。 -/
def embedsB (n : ℕ) (ρ : Partial) : Bool :=
  let r := restrictCNF ρ (php n)
  (php (n - 1)).all (fun c => memClauseB c r)

theorem embedsB_iff {n : ℕ} {ρ : Partial} : embedsB n ρ = true ↔ PhpEmbeds n ρ := by
  unfold embedsB PhpEmbeds
  dsimp only
  rw [List.all_eq_true]
  exact ⟨fun h c hc => memClauseB_iff.mp (h c hc),
         fun h c hc => memClauseB_iff.mpr (h c hc)⟩

/-! ## §3 排除旧漏洞：全赋值不是好步 -/

/-- 全赋值限制：每个变元都取 `some true`。 -/
def fullAssign : Partial := fun _ => some true

/-- 全赋值下每只鸽子都被（洞 `0` 处）钉死，故没有存活鸽子。 -/
theorem alive_fullAssign {n : ℕ} (hn : 1 ≤ n) : alive n fullAssign = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_alive] at hp
  exact hp.2 ⟨0, hn, rfl⟩

/-- **全赋值 `μ = 0`**：一次降到底。 -/
theorem mu_fullAssign {n : ℕ} (hn : 1 ≤ n) : mu n fullAssign = 0 := by
  unfold mu
  rw [alive_fullAssign hn]
  exact Finset.card_empty

/-- 旧的弱「好限制」（`HakenMeasure`/`HakenConditionalSize` 口径）：只要求 `μ` 严格下降。 -/
def WeakGood (n : ℕ) (ρ : Partial) : Prop := mu n ρ < n + 1

/-- **旧口径接受全赋值**：`μ` 从 `n+1` 掉到 `0`，严格下降成立。 -/
theorem weakGood_fullAssign {n : ℕ} (hn : 1 ≤ n) : WeakGood n fullAssign := by
  unfold WeakGood
  rw [mu_fullAssign hn]; omega

/-- **新口径拒绝全赋值**：`μ = 0 ≠ n`（`n ≥ 2`），故不是好步。 -/
theorem not_goodStep_fullAssign {n : ℕ} (hn : 2 ≤ n) : ¬ GoodStep n fullAssign := by
  intro h
  have := h.1
  rw [mu_fullAssign (by omega)] at this
  omega

/-- **任何 `μ = 0` 的限制都不是好步**（更强的排除：不止全赋值，一切「一次降到底」都排除）。 -/
theorem not_goodStep_of_mu_zero {n : ℕ} (hn : 1 ≤ n) {ρ : Partial} (h : mu n ρ = 0) :
    ¬ GoodStep n ρ := by
  intro hg
  have := hg.1
  rw [h] at this
  omega

/-- **新定义严格强于旧定义**：`GoodStep ⇒ WeakGood`。 -/
theorem goodStep_weakGood {n : ℕ} {ρ : Partial} (h : GoodStep n ρ) : WeakGood n ρ := by
  unfold WeakGood
  rw [h.1]; omega

/-- **两口径不等价**：存在 `WeakGood` 却不是 `GoodStep` 的限制（`fullAssign` 即见证），
    这说明把定义收紧真的排除了旧漏洞。 -/
theorem weakGood_strictly_weaker {n : ℕ} (hn : 2 ≤ n) :
    ¬ (∀ ρ, WeakGood n ρ → GoodStep n ρ) := by
  intro h
  exact not_goodStep_fullAssign hn (h fullAssign (weakGood_fullAssign (by omega)))

/-! ## §4 单调性与步数：从 `n+1` 降到 `k` 恰 `n+1-k` 步 -/

/-- 单个好步确实把 `μ` 从 `n+1` 降到 `n`（恰降 1）。 -/
theorem goodStep_drop_one {n : ℕ} {ρ : Partial} (h : GoodStep n ρ) :
    mu n ρ + 1 = n + 1 := by
  rw [h.1]

/-- **一批「恰降 1」的步**：从 `μ = n+1` 出发、每步 `μ` 恰降 1，则第 `t` 步后 `μ + t = n+1`。 -/
theorem mu_walk {n : ℕ} (ρ : ℕ → Partial)
    (hstep : ∀ t, mu n (ρ (t + 1)) + 1 = mu n (ρ t)) :
    ∀ t, mu n (ρ t) + t = mu n (ρ 0) := by
  intro t
  induction t with
  | zero => simp
  | succ k ih =>
      have hs := hstep k
      have hthis : mu n (ρ (k + 1)) + (k + 1) = mu n (ρ 0) := by omega
      simpa [Nat.succ_eq_add_one] using hthis

/-- **好走步**：从空限制（`μ = n+1`）出发、每步恰降 1、始终保持「无同洞双真」，
    且首步残差已嵌入 `php (n-1)`。首步因此正是一个 `GoodStep`。 -/
def GoodWalk (n : ℕ) (ρ : ℕ → Partial) : Prop :=
  mu n (ρ 0) = n + 1 ∧
  (∀ t, mu n (ρ (t + 1)) + 1 = mu n (ρ t)) ∧
  (∀ t, noDoubleTrue n (ρ t)) ∧
  PhpEmbeds n (ρ 1)

/-- **`GoodWalk` 的首步是 `GoodStep`**：这正是「`GoodStep` 序列」的起点。 -/
theorem goodWalk_first {n : ℕ} {ρ : ℕ → Partial} (hw : GoodWalk n ρ) :
    GoodStep n (ρ 1) := by
  obtain ⟨h0, hstep, hnd, hemb⟩ := hw
  have hs : mu n (ρ 1) + 1 = mu n (ρ 0) := hstep 0
  refine ⟨?_, hnd 1, hemb⟩
  omega

/-- **步数定理**：`GoodWalk` 下 `μ` 从 `n+1` 降到 `k` 时，经历的步数恰好 `n+1-k`。 -/
theorem goodWalk_steps {n k t : ℕ} {ρ : ℕ → Partial} (hw : GoodWalk n ρ)
    (ht : mu n (ρ t) = k) : t = n + 1 - k := by
  obtain ⟨h0, hstep, _, _⟩ := hw
  have hw' := mu_walk ρ hstep t
  omega

/-! ## §5 `n = 8`：具体读数（`#eval`，编译期求值） -/

-- `php 8` 的变元/公理规模。
#eval (php 8).length
-- `goodRho 8` 的 `μ`：应为 `8`（恰降 1）。
#eval mu 8 (goodRho 8)
-- 残差条数（钉掉 1 只鸽子会丢弃它的鸽子句与相关洞句）。
#eval (restrictCNF (goodRho 8) (php 8)).length
-- `php 7` 的条数。
#eval (php 7).length
-- 可计算嵌入检查：`php 7` 是否全在残差里（应为 `true`）。
#eval embedsB 8 (goodRho 8)
-- 对照：全赋值的 `μ` 应为 `0`，且嵌入检查为 `false`。
#eval mu 8 fullAssign
#eval embedsB 8 fullAssign

/-- `n = 8`：`goodRho 8` 是一个 `GoodStep`（非空真见证，走通用定理 `goodRho_isGood`；
     `#eval` 给出一致读数：`μ = 8`、`embedsB = true`）。 -/
example : GoodStep 8 (goodRho 8) := goodRho_isGood (by norm_num)

/-- `n = 8`：全赋值不是 `GoodStep`（旧漏洞已被排除；`#eval` 给出 `μ = 0`、`embedsB = false`）。 -/
example : ¬ GoodStep 8 fullAssign := not_goodStep_fullAssign (by norm_num)

end PvsNP.HakenGoodRestrict
