/-
  PvsNP/HakenStep.lean — Haken 路线的一步：把「好限制存在」从计数变成公式侧事实

  ## 0. 这一步在 Haken 归纳里的位置

  `HakenMeasure.lean` 已有测度 `μ(ρ)`（存活鸽子数）与抽象并集计数 `haken_good_restriction`；
  `HakenSurvival.lean` 已把「随机三值限制下宽子句存活概率 ≤ (2/3)^w」机检成有限计数；
  `PHPRestrictEmbed.lean` 已证（抽象的）残余 `php k` 的宽度下界 `k`。
  本文件补的是**两者之间那一步**：对 `php n` 显式给出一个限制 `ρ`，并说清它做了什么。

  ## 1. 两个动作分开写

  Haken 的关键赋值其实同时做两件事，本文件把它们拆成两个独立命题：

  * **钉一只鸽子**（`pin pigeon`）：`ρ = crit p h` 把 `phpVar p h` 赋真。
    结果：鸽子 `p` 的「至少一个洞」子句 `pigeonClause n p` 被满足而**消失**
    （`killed_pigeonClause`），存活鸽子数 `μ` 从 `n+1` 严格降到 `n`（`mu_crit`）。
  * **占一个洞**（`occupy hole`）：同一个赋值把洞 `h` 上的「至多一只鸽子」子句
    `holeClause p q h` 从宽 2 **收缩到宽 1**（`restrict_holeClause_crit`），
    但**不杀**它（`ClauseKilled` 永不为真，因为 `ρ` 只赋 `true`，从不赋 `false`）。

  两个动作合起来的净效果（`killed_of_mem_php` + `restrictClause_crit_eq_self`）：

  * `php n` 中**唯一**被杀的子句就是 `pigeonClause n p`；
  * 不碰变元 `phpVar p h` 的「残余子句」一条都没被杀、且逐字不变；
  * 因此限制后的公式**不含空句**（`empty_not_mem_restrictCNF_crit`）——它不是被杀光的
    平凡基例，而是一个真正的残余实例。

  ## 2. 主结果（都是存在式 / 条件式，不写无条件 size 下界）

  * `hakenStep_base`：`php 0` 本身含空句，任何限制都保留它 ⇒ `[] ∈ restrictCNF ρ (php 0)`。
    这是 size 归纳的**基例**（公式已被直接杀掉）。
  * `hakenStep_good`：`n ≥ 1` 时存在 `ρ`，使 `μ(ρ) = n`（至少降 1）、公式未被杀、
    唯一被杀子句是 `pigeonClause n 0`、且所有不碰 `phpVar 0 0` 的子句逐字不动
    （即「残余子句一条都没被杀」）。
  * `hakenStep`：对任意 `n`，要么存在「公式被杀」的限制，要么存在上述「好限制」。
  * `haken_counting_kills`：把 `HakenSurvival.exists_restriction_kills` 收成显式常数形式
    `|φ|·(2/3)^w < 1 ⇒ ∃ 限制杀死 φ 里所有宽 ≥ w 子句`；§5 用 n = 2/3/4 的**具体数字**检验
    这条常数界（`3·(2/3)^2 = 4/3 > 1`、`4·(2/3)^3 = 32/27 > 1`、`5·(2/3)^4 = 80/81 < 1`）。
  * `cellFamily_all_good`：把「钉哪只鸽子 × 占哪个洞」的 `(n+1)·n` 个格子逐一数出来，
    每一格都是好限制（μ = n）。

  ## 3. 诚实条款（离 `HakenIterate` 还差什么）

  本文件**不是** size 下界。要把 §2 的一步接成 `2^Ω(n)` 还差两块，已在 §6 写清：

  * **G-enc**：把 `php n`（或反驳 π）的宽子句显式编码成 `HakenSurvival.Clause v` 的有限集，
    使 `card` 恰为宽子句数、宽度 ≥ w。没有它，§5 的 `haken_counting_kills` 只能用于抽象 φ。
  * **G-trans**：把 `Fin v → RV` 的限制翻译回 `Partial = ℕ → Option Bool` 并证明两边
    「存活 / 被杀」一致。本文件的 §2 走的是**确定性**关键赋值（只钉一格），不依赖随机限制。
  * **G-iter**：残余 `php k` 与 `restrictCNF ρ (php n)` 的逐字对接（`PHPRestrictEmbed` 已证
    抽象残余的宽度下界，但没证 `restrictCNF = residualCNF`），以及 n 轮常数对齐。

  零 `sorry` / 零 `admit` / 零新增 `axiom`；只 import，不改既有文件。
-/

import PvsNP.HakenMeasure
import PvsNP.HakenSurvival
import PvsNP.PHPRestrictEmbed
import PvsNP.PHPRestriction

namespace PvsNP.HakenStep

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.ResolutionRestriction (restrictClause restrictCNF ClauseKilled mem_restrictClause mem_restrictCNF)

/-! ## §1 关键赋值的两个基本事实 -/

/-- `crit p h` 在 `phpVar p h` 上取真。 -/
lemma crit_apply_self (p h : ℕ) :
    PvsNP.HakenMeasure.crit p h (phpVar p h) = some true := by
  simp [PvsNP.HakenMeasure.crit, PvsNP.HakenMeasure.pin]

/-- `crit p h` 在其它变元上保持未定。 -/
lemma crit_apply_ne {p h v : ℕ} (hv : v ≠ phpVar p h) :
    PvsNP.HakenMeasure.crit p h v = none := by
  simp [PvsNP.HakenMeasure.crit, PvsNP.HakenMeasure.pin, hv]

/-- 关键赋值只赋 `true`，从不赋 `false`。 -/
lemma crit_ne_some_false (p h v : ℕ) :
    PvsNP.HakenMeasure.crit p h v ≠ some false := by
  unfold PvsNP.HakenMeasure.crit PvsNP.HakenMeasure.pin
  by_cases hv : v = phpVar p h <;> simp [hv]

/-- `crit p h v = some true` 当且仅当 `v = phpVar p h`。 -/
lemma crit_eq_some_true_iff {p h v : ℕ} :
    PvsNP.HakenMeasure.crit p h v = some true ↔ v = phpVar p h := by
  constructor
  · intro hv
    by_contra hne
    rw [crit_apply_ne hne] at hv
    exact absurd hv (by simp)
  · intro hv; subst hv; exact crit_apply_self p h

/-- 取值非 `none` ⇒ 必为 `some true`（关键赋值只有两态）。 -/
lemma crit_eq_true_of_ne_none {p h v : ℕ}
    (hne : PvsNP.HakenMeasure.crit p h v ≠ none) :
    PvsNP.HakenMeasure.crit p h v = some true := by
  cases hv : PvsNP.HakenMeasure.crit p h v with
  | none => exact absurd hv hne
  | some b => cases b with
    | true => rfl
    | false => exact absurd hv (crit_ne_some_false p h v)

/-! ## §2 「被杀」的精确刻画：只有正文字、只有被钉的那一格 -/

/-- **被杀字符刻画**：`crit p h` 杀子句 `c` ⇔ `c` 含正文字 `(phpVar p h, true)`。
    因为 `crit` 只赋 `true`，负文字永远不可能满足 `ρ l.1 = some l.2`。 -/
lemma killed_crit_iff {p h : ℕ} {c : Clause} :
    ClauseKilled (PvsNP.HakenMeasure.crit p h) c ↔
      ∃ l ∈ c, l.1 = phpVar p h ∧ l.2 = true := by
  constructor
  · rintro ⟨l, hl, hv⟩
    obtain ⟨v, b⟩ := l
    simp only at hv
    have hbt : b = true := by
      by_contra hb
      have hbf : b = false := by cases b <;> simp_all
      rw [hbf] at hv
      exact crit_ne_some_false p h v hv
    subst hbt
    exact ⟨(v, true), hl, crit_eq_some_true_iff.mp hv, rfl⟩
  · rintro ⟨l, hl, h1, h2⟩
    obtain ⟨v, b⟩ := l
    simp only at h1 h2
    subst h1
    subst h2
    exact ⟨(phpVar p h, true), hl, crit_apply_self p h⟩

/-- 鸽子 `p` 的鸽子子句被关键赋值杀掉（Haken 的「钉一只鸽子」）。 -/
lemma killed_pigeonClause {n p h : ℕ} (hh : h < n) :
    ClauseKilled (PvsNP.HakenMeasure.crit p h) (pigeonClause n p) :=
  ⟨(phpVar p h, true),
   List.mem_map.mpr ⟨h, List.mem_range.mpr hh, rfl⟩,
   crit_apply_self p h⟩

/-- **唯一性**：`php n` 里被 `crit p h` 杀掉的子句只能是 `pigeonClause n p`。 -/
lemma killed_of_mem_php {n p h : ℕ} {c : Clause} (hc : c ∈ php n)
    (hk : ClauseKilled (PvsNP.HakenMeasure.crit p h) c) : c = pigeonClause n p := by
  rcases PvsNP.ResolutionWidth.mem_php_cases hc with
    ⟨p', _hp', rfl⟩ | ⟨a, b, h', _hab, _hb, _hh', rfl⟩
  · obtain ⟨l, hl, h1, h2⟩ := killed_crit_iff.mp hk
    obtain ⟨v, bl⟩ := l
    simp only at h1 h2
    obtain ⟨h2', _hmem, hl'⟩ := List.mem_map.mp hl
    simp only [Prod.mk.injEq] at hl'
    obtain ⟨hv, -⟩ := hl'
    rw [← hv] at h1
    obtain ⟨rfl, -⟩ := phpVar_inj h1
    rfl
  · obtain ⟨l, hl, _h1, h2⟩ := killed_crit_iff.mp hk
    have hfalse : l.2 = false := by
      simp [holeClause] at hl
      rcases hl with rfl | rfl <;> rfl
    rw [h2] at hfalse
    exact absurd hfalse (by simp)

/-- **残余子句不动**：不碰变元 `phpVar p h` 的子句限制后逐字不变。 -/
lemma restrictClause_crit_eq_self {p h : ℕ} {c : Clause}
    (hne : ∀ l ∈ c, l.1 ≠ phpVar p h) :
    restrictClause (PvsNP.HakenMeasure.crit p h) c = c := by
  apply List.filter_eq_self.mpr
  intro l hl
  show (PvsNP.HakenMeasure.crit p h l.1).isNone = true
  rw [crit_apply_ne (hne l hl)]
  rfl

/-- **占一个洞**：洞 `h` 上含 `p` 的洞子句从宽 2 收缩成单位句 `¬(q,h)`。 -/
lemma restrict_holeClause_crit {p b h : ℕ} (hbp : b ≠ p) :
    restrictClause (PvsNP.HakenMeasure.crit p h) (holeClause p b h)
      = [(phpVar b h, false)] := by
  have hb : PvsNP.HakenMeasure.crit p h (phpVar b h) = none :=
    crit_apply_ne (fun he => hbp (phpVar_inj he).1)
  simp [holeClause, PvsNP.ResolutionRestriction.restrictClause,
    crit_apply_self p h, hb]

/-- 收缩后宽度确实从 2 降到 1。 -/
lemma width_restrict_holeClause_crit {p b h : ℕ} (hbp : b ≠ p) :
    PvsNP.ResolutionWidth.clauseWidth
      (restrictClause (PvsNP.HakenMeasure.crit p h) (holeClause p b h)) = 1 := by
  rw [restrict_holeClause_crit hbp]
  simp [PvsNP.ResolutionWidth.clauseWidth, PvsNP.ResolutionWidth.clauseVars]

/-! ## §3 公式不被杀：`[] ∉ restrictCNF ρ (php n)` -/

/-- 若 `c ∈ php n`、`n ≥ 1`，且 `c` 在关键赋值下被整条删空（`restrictClause = []`），
    则 `c` 一定被杀了。理由：删空意味着**每个文字**的变元都被赋值；关键赋值只赋一个变元，
    鸽子子句删空 ⇒ 那一格就是 `(p,h)` ⇒ 正文字被满足 ⇒ 被杀；洞子句两个变元互异，
    不可能同时被这唯一的一格赋值。 -/
lemma restrictClause_crit_nil_imp_killed {n p h : ℕ} (hn : 0 < n) {c : Clause}
    (hc : c ∈ php n)
    (hres : restrictClause (PvsNP.HakenMeasure.crit p h) c = []) :
    ClauseKilled (PvsNP.HakenMeasure.crit p h) c := by
  have hall : ∀ l ∈ c, PvsNP.HakenMeasure.crit p h l.1 ≠ none := by
    intro l hl hnone
    have hmem : l ∈ restrictClause (PvsNP.HakenMeasure.crit p h) c :=
      (mem_restrictClause _ _ _).mpr ⟨hl, hnone⟩
    rw [hres] at hmem
    exact List.not_mem_nil hmem
  rcases PvsNP.ResolutionWidth.mem_php_cases hc with
    ⟨p', _hp', rfl⟩ | ⟨a, b, h', hab, _hb, _hh', rfl⟩
  · have hl0 : (phpVar p' 0, true) ∈ pigeonClause n p' :=
      List.mem_map.mpr ⟨0, List.mem_range.mpr hn, rfl⟩
    have hval := crit_eq_true_of_ne_none (hall _ hl0)
    exact ⟨(phpVar p' 0, true), hl0, hval⟩
  · have hl1 : (phpVar a h', false) ∈ holeClause a b h' := by simp [holeClause]
    have hl2 : (phpVar b h', false) ∈ holeClause a b h' := by simp [holeClause]
    have hval1 := crit_eq_true_of_ne_none (hall _ hl1)
    have hval2 := crit_eq_true_of_ne_none (hall _ hl2)
    obtain ⟨rfl, -⟩ := phpVar_inj (crit_eq_some_true_iff.mp hval1)
    obtain ⟨rfl, -⟩ := phpVar_inj (crit_eq_some_true_iff.mp hval2)
    omega

/-- **公式没有被杀光**：`n ≥ 1` 时关键赋值后 `php n` 不含空句。 -/
lemma empty_not_mem_restrictCNF_crit {n p h : ℕ} (hn : 0 < n) :
    [] ∉ restrictCNF (PvsNP.HakenMeasure.crit p h) (php n) := by
  intro hmem
  obtain ⟨c, hc, hnk, heq⟩ := (mem_restrictCNF _ _ _).mp hmem
  exact hnk (restrictClause_crit_nil_imp_killed hn hc heq.symm)

/-! ## §4 测度下降：`μ(crit p h) = n` -/

/-- 关键赋值使存活鸽子数严格降 1：`n+1 → n`。 -/
theorem mu_crit_eq {n p h : ℕ} (hp : p < n + 1) (hh : h < n) :
    PvsNP.HakenMeasure.mu n (PvsNP.HakenMeasure.crit p h) = n :=
  PvsNP.HakenMeasure.mu_crit hp hh

/-! ## §5 主结果：好限制存在 / 基例被杀 -/

/-- 「好限制」的完整刻画：μ 降、公式未杀、唯一被杀子句是 `pigeonClause n 0`、
    且不碰被钉变元的残余子句逐字不动。 -/
def GoodStep (n : ℕ) (ρ : PvsNP.HakenMeasure.Partial) : Prop :=
  PvsNP.HakenMeasure.mu n ρ ≤ n ∧
  [] ∉ restrictCNF ρ (php n) ∧
  (∀ c ∈ php n, ClauseKilled ρ c → c = pigeonClause n 0) ∧
  (∀ c ∈ php n, (∀ l ∈ c, l.1 ≠ phpVar 0 0) → restrictClause ρ c = c)

/-- **好限制存在**（`n ≥ 1`）：取 `ρ = crit 0 0`（钉第 0 只鸽子到第 0 个洞）。 -/
theorem hakenStep_good {n : ℕ} (hn : 0 < n) :
    ∃ ρ : PvsNP.HakenMeasure.Partial, GoodStep n ρ := by
  refine ⟨PvsNP.HakenMeasure.crit 0 0, ?_, ?_, ?_, ?_⟩
  · show PvsNP.HakenMeasure.mu n (PvsNP.HakenMeasure.crit 0 0) ≤ n
    rw [mu_crit_eq (by omega) hn]
  · exact empty_not_mem_restrictCNF_crit hn
  · intro c hc hk
    exact killed_of_mem_php hc hk
  · intro c _ hne
    exact restrictClause_crit_eq_self hne

/-- **基例：`php 0` 被直接杀掉**。`php 0` 只有一条空句，任何限制都保留它。 -/
theorem hakenStep_base :
    [] ∈ restrictCNF (fun _ => (none : Option Bool)) (php 0) := by
  have hmem : [] ∈ php 0 := by decide
  refine (mem_restrictCNF _ _ _).mpr ⟨[], hmem, ?_, ?_⟩
  · rintro ⟨l, hl, -⟩; exact List.not_mem_nil hl
  · rfl

/-- **一步的二分**：对任意 `n`，要么存在限制把 `php n` 直接杀出空句（基例），
    要么存在好限制（μ 至少降 1、残余子句一条都没被杀）。 -/
theorem hakenStep (n : ℕ) :
    (∃ ρ : PvsNP.HakenMeasure.Partial, [] ∈ restrictCNF ρ (php n)) ∨
    (∃ ρ : PvsNP.HakenMeasure.Partial, GoodStep n ρ) := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    exact Or.inl ⟨_, hakenStep_base⟩
  · exact Or.inr (hakenStep_good hpos)

/-! ## §6 计数件：`HakenSurvival` 的「杀光宽子句」收成显式常数形式 -/

/-- **计数 ⇒ 存在杀光宽子句的限制**（`HakenSurvival.exists_restriction_kills` 的常数版）。
    若有限族 `φ` 每条子句宽 ≥ `w`，且 `|φ|·(2/3)^w < 1`，则存在三值限制把 `φ` 全部打死。 -/
theorem haken_counting_kills {v w : ℕ} (φ : Finset (PvsNP.HakenSurvival.Clause v))
    (hφ : ∀ c ∈ φ, w ≤ c.w) (hsmall : (φ.card : ℚ) * (2 / 3) ^ w < 1) :
    ∃ ρ : Fin v → PvsNP.HakenSurvival.RV,
      ∀ c ∈ φ, ¬ PvsNP.HakenSurvival.survives ρ c :=
  PvsNP.HakenSurvival.exists_restriction_kills φ hφ hsmall

/-- 常数检验（「钉一只鸽子」一侧）：`m = n+1` 条宽 `n` 子句时，
    `n = 2` 的界 `3·(2/3)^2 = 4/3 > 1` **不成立**，计数定理给不出限制。 -/
lemma threshold_two :
    (3 : ℚ) * (2 / 3) ^ 2 = 4 / 3 ∧ (1 : ℚ) < (3 : ℚ) * (2 / 3) ^ 2 := by
  norm_num

/-- `n = 3` 同样不够：`4·(2/3)^3 = 32/27 > 1`。 -/
lemma threshold_three :
    (4 : ℚ) * (2 / 3) ^ 3 = 32 / 27 ∧ (1 : ℚ) < (4 : ℚ) * (2 / 3) ^ 3 := by
  norm_num

/-- `n = 4` 首次跨过阈值：`5·(2/3)^4 = 80/81 < 1`。 -/
lemma threshold_four :
    (5 : ℚ) * (2 / 3) ^ 4 = 80 / 81 ∧ (5 : ℚ) * (2 / 3) ^ 4 < 1 := by
  norm_num

/-- 「占一个洞」一侧的格子计数：`(n+1)` 只鸽子 × `n` 个洞共 `(n+1)·n` 个格子。 -/
def cellFamily (n : ℕ) : Finset (ℕ × ℕ) := Finset.range (n + 1) ×ˢ Finset.range n

theorem card_cellFamily (n : ℕ) : (cellFamily n).card = (n + 1) * n := by
  simp [cellFamily, Finset.card_product]

/-- **每一格都是好限制**：任取 `(p,h) ∈ cellFamily`，`μ(crit p h) = n`（严格降 1）。 -/
theorem cellFamily_all_good (n : ℕ) :
    ∀ c ∈ cellFamily n, PvsNP.HakenMeasure.mu n (PvsNP.HakenMeasure.crit c.1 c.2) = n := by
  rintro ⟨p, h⟩ hc
  simp only [cellFamily, Finset.mem_product, Finset.mem_range] at hc
  exact mu_crit_eq hc.1 hc.2

/-- 具体数字：`n = 2` 有 `6` 个格子，`n = 3` 有 `12` 个。 -/
example : (cellFamily 2).card = 6 := by decide
example : (cellFamily 3).card = 12 := by decide

/-! ## §7 非空实例：小 n 上把结论真跑一遍 -/

-- `php 2`：3 只鸽子 2 个洞；钉 0→0 后 μ 从 3 降到 2，唯一被杀的是 `pigeonClause 2 0`。
example : PvsNP.HakenMeasure.mu 2 (fun _ => none) = 3 := PvsNP.HakenMeasure.mu_empty 2
example : PvsNP.HakenMeasure.mu 2 (PvsNP.HakenMeasure.crit 0 0) = 2 :=
  mu_crit_eq (by norm_num) (by norm_num)

-- `php 3`：4 只鸽子 3 个洞；钉 0→0 后 4 → 3。
example : PvsNP.HakenMeasure.mu 3 (PvsNP.HakenMeasure.crit 0 0) = 3 :=
  mu_crit_eq (by norm_num) (by norm_num)

-- 好限制的四个结论在 `n = 2` 上都成立。
example : GoodStep 2 (PvsNP.HakenMeasure.crit 0 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mu_crit_eq (n := 2) (p := 0) (h := 0) (by norm_num) (by norm_num)]
  · exact empty_not_mem_restrictCNF_crit (n := 2) (p := 0) (h := 0) (by norm_num)
  · intro c hc hk; exact killed_of_mem_php hc hk
  · intro c _ hne; exact restrictClause_crit_eq_self hne

-- `php 2` 的 `pigeonClause 2 0` 确实被杀；洞子句 `holeClause 0 1 0` 收缩成单句。
example : ClauseKilled (PvsNP.HakenMeasure.crit 0 0) (pigeonClause 2 0) :=
  killed_pigeonClause (by norm_num)
example : restrictClause (PvsNP.HakenMeasure.crit 0 0) (holeClause 0 1 0)
    = [(phpVar 1 0, false)] :=
  restrict_holeClause_crit (by norm_num)

/-! ## §8 计数定理的一个具体非空调用（抽象 `Clause v` 侧） -/

/-- 一条宽 2、两文字都为正的子句（`v = 2`）。 -/
def twoVarClause : PvsNP.HakenSurvival.Clause 2 :=
  { w := 2, vars := (fun i : Fin 2 => i), inj := (fun _ _ h => h), pol := (fun _ => true) }

/-- `|{twoVarClause}|·(2/3)^2 = 4/9 < 1` ⇒ 存在限制不满足它（非空调用）。 -/
example : ∃ ρ : Fin 2 → PvsNP.HakenSurvival.RV,
    ¬ PvsNP.HakenSurvival.survives ρ twoVarClause := by
  have h := haken_counting_kills (v := 2) (w := 2) {twoVarClause}
    (by
      intro c hc
      simp only [Finset.mem_singleton] at hc
      subst hc
      simp [twoVarClause])
    (by norm_num)
  obtain ⟨ρ, hρ⟩ := h
  exact ⟨ρ, hρ _ (Finset.mem_singleton_self _)⟩

/-! ## §9 `#eval` 实测 -/

-- 单格计数：php 2 / php 3 的格子数 6 / 12；μ 从 3 → 2、4 → 3。
#eval ((cellFamily 2).card, (cellFamily 3).card)
#eval (PvsNP.HakenMeasure.mu 2 (PvsNP.HakenMeasure.crit 0 0),
       PvsNP.HakenMeasure.mu 3 (PvsNP.HakenMeasure.crit 0 0))
-- 常数侧：n = 2/3/4 的 `(n+1)·(2/3)^n` 分别为 4/3、32/27、80/81（前两个 > 1）。
#eval ((3 : Rat) * (2/3)^2, (4 : Rat) * (2/3)^3, (5 : Rat) * (2/3)^4)

/-! ## §10 与 `HakenIterate` 的接口（缺口清单，不证）

* **G-enc**：`haken_counting_kills` 的输入是 `Finset (HakenSurvival.Clause v)`；
  要把它用到 `php n` / 反驳 `π` 上，需要显式编码
  `enc : Clause → HakenSurvival.Clause v` 并证 `card` = 宽子句数、宽度保持。
  本文件只给常数界，没有这个编码。
* **G-trans**：`haken_counting_kills` 返回 `Fin v → RV`；翻译成
  `Partial = ℕ → Option Bool`（并证存活/被杀一致）未做。
* **G-iter**：`hakenStep_good` 保证每轮 μ 至少降 1（本文件）；
  `PHPRestrictEmbed.residual_width_lower` 保证抽象残余宽度 ≥ k；
  缺的是 `restrictCNF ρ (php n)` 与 `residualCNF ps hs` 的逐字对接（G2）以及
  n 轮常数对齐后 `2^(n/20) ≤ proofSize π` 的算术收口。
-/

end PvsNP.HakenStep
