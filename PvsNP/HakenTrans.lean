/-
  PvsNP/HakenTrans.lean — Haken 路线的 G-trans：三值限制翻回 `Partial`，并证「存活」一致

  ## 0. 缺口是什么

  `HakenSurvival` / `HakenStep` / `HakenEncode` 一路都活在**有限三值空间**
  `Fin v → RV`（`RV = Option Bool`）里：`exists_restriction_kills` 与
  `haken_kills_wide` 给出的存在性限制只在这个口径下说话。而 `PHPRestriction` /
  `ResolutionRestriction` 的「杀掉一条子句」（`ClauseKilled`）与
  `restrictCNF` 都活在 `Partial = ℕ → Option Bool` 上。两者之间的翻译
  （`HakenStep` §6 登记的 G-trans）此前只有单向的 `satisfied ⇒ killed`
  （`HakenIterate.satisfied_imp_killed`），没有精确的双向陈述，也没有把
  `haken_kills_wide` 的 ρ 真的落到 `php n` 的宽子句上。

  本文件补这三件：
  * `toPartial`（`v` 外一律 `none`）+ `hsClauseToClause`（生存结构 → 字面量表）；
  * **精确一致**：`survives ρ c ↔ ¬ ClauseKilled (toPartial ρ) (hsClauseToClause c)`
    （`survives_iff_not_killed`，两个方向都证）；
  * **编码/解码接通**：`hsClauseToClause (encPigeon n p hp) = pigeonClause n p`
    （`hsClauseToClause_encPigeon`，`finRange`/`range` 与 `Clause.w` 全对上）；
  * **推论**：`haken_kills_wide_card` 给的 ρ 翻成 `Partial` 后杀掉 `php n` 的
    每条宽子句（`exists_partial_kills_php_wide`）；`n = 4` 处 `5·(2/3)^4 = 80/81 < 1`
    真给出限制（`exists_partial_kills_php4`），并另给一个显式 `Partial` 见证，
    用 `decide` 机检 `php 4` 的五条鸽子子句全被杀（`rho4_kills_php4`）。

  没做的：G-iter（`restrictCNF ρ (php n)` 的残余与 `php k` 逐字对接、n 轮常数对齐）。
  零 `sorry` / 零 `admit` / 零新增 `axiom`；只 import，不改既有文件。
-/

import PvsNP.HakenEncode
import PvsNP.HakenSurvival
import PvsNP.PHPRestriction

set_option linter.unusedVariables false

namespace PvsNP.HakenTrans

open PvsNP.ProofAnalysis
open PvsNP.PHP

/-! ## §1 翻译：三值限制 → `Partial`，生存结构 → 字面量表 -/

/-- 三值限制 `Fin v → Option Bool` 翻成 `Partial = ℕ → Option Bool`：
    `v` 以外的变量一律 `none`。 -/
def toPartial {v : ℕ} (ρ : Fin v → PvsNP.HakenSurvival.RV) : PvsNP.Partial :=
  fun m => if h : m < v then ρ ⟨m, h⟩ else none

/-- 生存结构里的子句翻成字面量表：第 `i` 个文字 = `(vars i, pol i)`。 -/
def hsClauseToClause {v : ℕ} (c : PvsNP.HakenSurvival.Clause v) : Clause :=
  (List.finRange c.w).map (fun i => ((c.vars i).val, c.pol i))

/-- `toPartial` 在子句变量处与原来的三值赋值完全一致。 -/
lemma toPartial_var {v : ℕ} (ρ : Fin v → PvsNP.HakenSurvival.RV)
    (c : PvsNP.HakenSurvival.Clause v) (i : Fin c.w) :
    toPartial ρ (c.vars i).val = ρ (c.vars i) := by
  simp [toPartial, (c.vars i).isLt]

/-- 字面量表的成员刻画：`l ∈ hsClauseToClause c ↔ l = (vars i, pol i)`。 -/
lemma mem_hsClauseToClause {v : ℕ} (c : PvsNP.HakenSurvival.Clause v) (l : Lit) :
    l ∈ hsClauseToClause c ↔ ∃ i : Fin c.w, l = ((c.vars i).val, c.pol i) := by
  unfold hsClauseToClause
  rw [List.mem_map]
  constructor
  · rintro ⟨i, -, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, List.mem_finRange i, rfl⟩

/-! ## §2 主桥：`survives` 与 `¬ ClauseKilled` 精确一致 -/

/-- **G-trans 的语义核心**：一条生存结构子句「存活」（没有文字被满足）
    ⇔ 它翻译成字面量表后**不被** `toPartial ρ` 杀掉。 -/
theorem survives_iff_not_killed {v : ℕ} (ρ : Fin v → PvsNP.HakenSurvival.RV)
    (c : PvsNP.HakenSurvival.Clause v) :
    PvsNP.HakenSurvival.survives ρ c ↔
      ¬ PvsNP.ResolutionRestriction.ClauseKilled (toPartial ρ) (hsClauseToClause c) := by
  constructor
  · -- 存活 ⇒ 不被杀
    intro hsurv ⟨l, hl, hval⟩
    obtain ⟨i, rfl⟩ := (mem_hsClauseToClause c l).mp hl
    exact hsurv i (by rw [← toPartial_var ρ c i]; exact hval)
  · -- 不被杀 ⇒ 存活
    intro hkilled i hi
    exact hkilled ⟨_, (mem_hsClauseToClause c _).mpr ⟨i, rfl⟩,
      by rw [toPartial_var ρ c i]; exact hi⟩

/-- 正向的读数（与 `HakenSurvival.satisfied` 对偶）：满足 ⇒ 被杀。 -/
theorem satisfied_imp_killed {v : ℕ} (ρ : Fin v → PvsNP.HakenSurvival.RV)
    (c : PvsNP.HakenSurvival.Clause v) (h : PvsNP.HakenSurvival.satisfied ρ c) :
    PvsNP.ResolutionRestriction.ClauseKilled (toPartial ρ) (hsClauseToClause c) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨_, (mem_hsClauseToClause c _).mpr ⟨i, rfl⟩, by rw [toPartial_var ρ c i]; exact hi⟩

/-- 由「存活」得到「不杀」的直接形式（杀手一侧最常用）。 -/
theorem not_killed_of_survives {v : ℕ} (ρ : Fin v → PvsNP.HakenSurvival.RV)
    (c : PvsNP.HakenSurvival.Clause v)
    (h : ¬ PvsNP.HakenSurvival.survives ρ c) :
    PvsNP.ResolutionRestriction.ClauseKilled (toPartial ρ) (hsClauseToClause c) := by
  by_contra hk
  exact h ((survives_iff_not_killed ρ c).mpr hk)

/-! ## §3 编码 / 解码接通：`encPigeon` 翻回就是 `pigeonClause` -/

/-- `ofFn` 与 `range + map` 的转换件：`Fin n` 上按值取函数 = `range n` 上取函数。 -/
lemma ofFn_val_range {α : Type*} (n : ℕ) :
    ∀ (g : ℕ → α), List.ofFn (fun i : Fin n => g i.val) = (List.range n).map g := by
  induction n with
  | zero => intro g; rfl
  | succ n ih =>
      intro g
      rw [List.ofFn_succ, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      show List.ofFn (fun i : Fin n => g (i.val + 1)) =
        (List.range n).map (fun h => g (h + 1))
      exact ih (fun h => g (h + 1))

/-- **编码/解码接通（核心等式）**：把 `HakenEncode.encPigeon n p hp`
    翻回字面量表，恰好是 `php n` 里的鸽子子句 `pigeonClause n p`。
    三处对齐：`Clause.w = n`（按定义）、`finRange ↦ range`（`ofFn_val_range`）、`pol ≡ true`。 -/
theorem hsClauseToClause_encPigeon (n p : ℕ) (hp : p ≤ n) :
    hsClauseToClause (PvsNP.HakenEncode.encPigeon n p hp) = pigeonClause n p := by
  unfold hsClauseToClause pigeonClause
  simp only [PvsNP.HakenEncode.encPigeon]
  rw [← List.ofFn_eq_map]
  exact ofFn_val_range n (fun h => (phpVar p h, true))

/-- `encPigeon` 属于编码集 `wideClauses n`。 -/
lemma mem_wideClauses_encPigeon {n p : ℕ} (hp : p ≤ n) :
    PvsNP.HakenEncode.encPigeon n p hp ∈ PvsNP.HakenEncode.wideClauses n := by
  classical
  unfold PvsNP.HakenEncode.wideClauses
  refine Finset.mem_image.mpr ⟨⟨p, Nat.lt_succ_iff.mpr hp⟩, Finset.mem_univ _, ?_⟩
  rfl

/-! ## §4 推论：`haken_kills_wide` 的 ρ 在 `Partial` 口径下杀光 `php n` 的宽子句 -/

/-- **G-trans 的收口（鸽子子句版）**：若 `W ≤ n` 且 `(n+1)·(2/3)^W < 1`，
    则存在一个 `Partial` 限制，把 `php n` 的**每条鸽子子句**都杀掉。
    证法：`haken_kills_wide_card` 给三值 ρ ⇒ `toPartial` ⇒ §2 的桥 + §3 的编码等式。 -/
theorem exists_partial_kills_pigeon {n W : ℕ} (hW : W ≤ n)
    (hsmall : ((n : ℚ) + 1) * (2 / 3) ^ W < 1) :
    ∃ ρ : PvsNP.Partial, ∀ p, p < n + 1 →
      PvsNP.ResolutionRestriction.ClauseKilled ρ (pigeonClause n p) := by
  obtain ⟨ρ₀, hρ₀⟩ :=
    PvsNP.HakenEncode.haken_kills_wide_card (n := n) (W := W) hW hsmall
  refine ⟨toPartial ρ₀, fun p hp => ?_⟩
  have hmem := mem_wideClauses_encPigeon (n := n) (p := p) (Nat.lt_succ_iff.mp hp)
  have hnot : ¬ PvsNP.HakenSurvival.survives ρ₀
      (PvsNP.HakenEncode.encPigeon n p (Nat.lt_succ_iff.mp hp)) := hρ₀ _ hmem
  rw [← hsClauseToClause_encPigeon n p (Nat.lt_succ_iff.mp hp)]
  exact not_killed_of_survives ρ₀ _ hnot

/-- **G-trans 的收口（`php n` 全部宽子句版）**：`3 ≤ W ≤ n` 时，被杀光的是
    `php n` 里**所有**宽度 ≥ `W` 的子句（洞子句宽 2 被 `3 ≤ W` 排除）。 -/
theorem exists_partial_kills_php_wide {n W : ℕ} (hW3 : 3 ≤ W) (hWn : W ≤ n)
    (hsmall : ((n : ℚ) + 1) * (2 / 3) ^ W < 1) :
    ∃ ρ : PvsNP.Partial, ∀ c ∈ php n,
      W ≤ PvsNP.ResolutionWidth.clauseWidth c →
      PvsNP.ResolutionRestriction.ClauseKilled ρ c := by
  obtain ⟨ρ, hρ⟩ := exists_partial_kills_pigeon (W := W) hWn hsmall
  refine ⟨ρ, fun c hc hw => ?_⟩
  obtain ⟨p, hp, rfl⟩ :=
    (PvsNP.HakenEncode.mem_php_wide_iff hW3 hWn).mp ⟨hc, hw⟩
  exact hρ p hp

/-! ## §5 非空实例：`n = 4`（`5·(2/3)^4 = 80/81 < 1`），以及 `n = 3` 的诚实边界 -/

/-- **`n = 4` 真实例**：存在 `Partial` 限制杀掉 `php 4` 的每条宽（≥ 4）子句。 -/
theorem exists_partial_kills_php4 :
    ∃ ρ : PvsNP.Partial, ∀ c ∈ php 4,
      4 ≤ PvsNP.ResolutionWidth.clauseWidth c →
      PvsNP.ResolutionRestriction.ClauseKilled ρ c :=
  exists_partial_kills_php_wide (by norm_num) (by norm_num) (by norm_num)

/-- `n = 3`：`4·(2/3)^3 = 32/27 > 1`，同一条计数界**不适用**（诚实边界）。 -/
lemma threshold_three_not_small : ¬ (((3 : ℚ) + 1) * (2 / 3) ^ 3 < 1) := by
  norm_num

/-- 显式见证（`n = 4`）：把五只鸽子分别钉在洞 `0` 上（不要求一致性）——
    `Partial` 口径下 `ClauseKilled` 只看单个文字是否被满足，故足够。 -/
def rho4 : PvsNP.Partial :=
  fun v => if v = phpVar 0 0 ∨ v = phpVar 1 0 ∨ v = phpVar 2 0 ∨
      v = phpVar 3 0 ∨ v = phpVar 4 0 then some true else none

/-- **机检**：`rho4` 杀掉 `php 4` 的全部五条鸽子子句（`decide` 逐条验完）。 -/
theorem rho4_kills_php4 : ∀ p : Fin 5,
    PvsNP.ResolutionRestriction.ClauseKilled rho4 (pigeonClause 4 p.val) := by
  intro p
  fin_cases p
  all_goals exact (PvsNP.ResolutionRestriction.killedB_iff rho4 _).mp (by decide)

/-- 具体数字：`php 4` 共 `45` 条子句（`5` 条宽 4 的鸽子子句 + `40` 条宽 2 的洞子句）。 -/
theorem php4_length : (php 4).length = 45 := by decide

/-! ## §6 `#eval` 实测 -/

-- 编码数：`vOf 4 = 25`；阈值 `5·(2/3)^4 = 80/81 < 1`（与 `HakenEncode` §9 同一读数）。
#eval PvsNP.HakenEncode.vOf 4
#eval ((5 : Rat) * (2 / 3) ^ 4)
-- `php 4` 的子句数（45），与 `php4_length` 的 `≠` 数字一致。
#eval (php 4).length
-- `n = 3` 的阈值（> 1，说明 `n ≥ 4` 才是计数件的有效区间）。
#eval ((4 : Rat) * (2 / 3) ^ 3)

end PvsNP.HakenTrans
