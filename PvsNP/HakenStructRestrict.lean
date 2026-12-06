/-
  PvsNP/HakenStructRestrict.lean — Haken 真正的**结构限制**：留下 k+1 只鸽子、k 个洞，
  其余全部钉掉，并证明残余公式逐字包含 `php k`、且不含空句。

  ## 与 `PHPRestriction` / `HakenBipolar` 的关系

  `PHPRestriction` 做的是「单个关键赋值」的公式侧；`HakenBipolar` 做的是「双极逐句宽度」。
  两者都不是 Haken 归纳里真正用的那种限制：随机/结构地把整只鸽子、整个洞钉掉，
  让残余公式**就是** `php k`。本文件补这一块。

  ## 结构数据（选谁留下、怎么钉）

  * 留下 `P = {0,1,…,k}`（`k+1` 只鸽子 —— `php k` 正好有 `k+1` 只鸽子、`k` 个洞），
    `H = {0,1,…,k-1}`（`k` 个洞）。二者即 `Pset k` / `Hset k`。
    ⚠️ 任务书写「选 `k` 只鸽子、`k` 个洞」；但 `php k` 有 `k+1` 只鸽子，若只留 `k` 只，
    残余里凑不出 `php k` 的 `k+1` 条鸽子公理。故这里按数学上正确的 `k+1` 只鸽子落地，
    并在 `php_k_embeds_structural` 的 `P.card = k+1` 上写明。
  * 对留下的鸽子 `p ≤ k`：`h < k` 不赋值、`h ≥ k` 钉 `false`（「不在这个洞」）。
  * 对**多余**的鸽子 `p > k`（`php n` 有 `n+1` 只，故还有 `n-k` 只）：不能全钉 `false`
    —— 否则它的「至少一个洞」子句被证伪、残余里会冒出空句 `[]`。改为把第 `p` 只鸽子
    钉到洞 `p-1`（`p-1 ≥ k`，正是 `H` 外面的洞）为 `true`，其余 `false`。
    多余鸽子恰 `n-k` 只、`H` 外的洞恰 `n-k` 个（`{k,…,n-1}`），一一对应，故不会两只
    多余鸽子撞在同一洞而把某条洞句整条证伪。这是「残余无空句」的关键，也是相对
    任务书「`x(p,0):=true`、其余 false」的必要修正（那种写法在 ≥2 只多余鸽子时必产生空句）。

  ## 主要内容

  §1  `Pset` / `Hset` / `StructData` / `ρS`，以及 `ρS` 在 `phpVar p h` 上的四个读数。
  §2  鸽子句：`p ≤ k` 时限制后**逐字**等于 `pigeonClause k p`（宽度 `k`）；
      `p > k` 时被 `ClauseKilled`（整句丢弃）。
  §3  洞句：`h < k` 且两只鸽子都在 `P` 内时逐字不变、宽度 `2`；
      其余情形（`h ≥ k`，或某只鸽子在 `P` 外）一律 `ClauseKilled`。
  §4  残余公式 `restrictCNF ρS (php n)` **没有空句** `[]`（`1 ≤ k ≤ n`）。
  §5  **主定理** `php_k_embeds`：`php k` 的每条公理都逐字出现在残余公式里；
      `php_k_embeds_structural` 把 `P`/`H` 作为 Finset 显式给出。
  §6  `n = 8, k = 4` 具体 `#eval`：宽 `k` 的鸽子句 `5` 条、空句 `0` 条。

  口径：`Lit`/`Clause`/`CNF`/`php` 沿用 `PHP.lean`；`restrictClause`/`restrictCNF`/
  `ClauseKilled`/`mem_restrictCNF` 沿用 `ResolutionRestriction.lean`；
  `restrictClause_pigeonClause` 沿用 `HakenBipolar.lean`。
  零 `sorry` / 零 `admit` / 零新增 `axiom`；只写本文件。
-/
import PvsNP.HakenBipolar
import PvsNP.PHPRestriction

set_option linter.unusedSectionVars false

namespace PvsNP.HakenStructRestrict

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.ResolutionRestriction
  (ClauseKilled restrictClause restrictCNF mem_restrictCNF)
open PvsNP.ResolutionWidth (clauseWidth clauseVars pigeonClause_width mem_php_cases)

/-! ## §1 结构数据：留下的鸽子 / 洞，与结构限制赋值 `ρS` -/

/-- 留下的鸽子集合 `{0,1,…,k}`：共 `k+1` 只（对齐 `php k` 的 `k+1` 条鸽子公理）。 -/
def Pset (k : ℕ) : Finset ℕ := Finset.range (k + 1)

/-- 留下的洞集合 `{0,1,…,k-1}`：共 `k` 个。 -/
def Hset (k : ℕ) : Finset ℕ := Finset.range k

/-- 结构限制的合法性数据（任务书 §1 的 `|P|`、`|H|`、包含关系）。
    `P` 用 `k+1` 而非 `k`：`php k` 有 `k+1` 只鸽子，见文件头说明。 -/
def StructData (n k : ℕ) (P H : Finset ℕ) : Prop :=
  P.card = k + 1 ∧ H.card = k ∧ P ⊆ Finset.range (n + 1) ∧ H ⊆ Finset.range n

/-- `p ∈ Pset k ↔ p ≤ k`。 -/
@[simp] lemma mem_Pset {p k : ℕ} : p ∈ Pset k ↔ p ≤ k := by simp [Pset]

/-- `h ∈ Hset k ↔ h < k`。 -/
@[simp] lemma mem_Hset {h k : ℕ} : h ∈ Hset k ↔ h < k := by simp [Hset]

/-- 结构限制赋值：
    * 留下的鸽子 `p ∈ Pset k`：洞 `h ∈ Hset k` 不赋值，洞 `h ∉ Hset k` 钉 `false`；
    * 多余的鸽子 `p ∉ Pset k`：钉到洞 `p-1` 为 `true`（`p-1 ∉ Hset k`），其余 `false`。
    三种情形（不赋值 / `false` / `true`）都只依赖 `Nat.unpair v`，可判定。 -/
def ρS (k : ℕ) : PvsNP.Partial :=
  fun v =>
    let p := (Nat.unpair v).1
    let h := (Nat.unpair v).2
    if p ∈ Pset k then
      (if h ∈ Hset k then none else some false)
    else if h = p - 1 then some true else some false

/-- 留下的鸽子、留下的洞：不赋值（保持未定）。 -/
lemma ρS_mem {k p h : ℕ} (hp : p ≤ k) (hh : h < k) : ρS k (phpVar p h) = none := by
  simp [ρS, phpVar, mem_Pset.mpr hp, mem_Hset.mpr hh]

/-- 留下的鸽子、`H` 外的洞：钉 `false`。 -/
lemma ρS_mem_ge {k p h : ℕ} (hp : p ≤ k) (hh : k ≤ h) :
    ρS k (phpVar p h) = some false := by
  simp [ρS, phpVar, mem_Pset.mpr hp, mem_Hset, hh]

/-- 多余的鸽子 `p > k`：在专属洞 `p-1` 上钉 `true`。 -/
lemma ρS_extra_true {k p : ℕ} (hp : k < p) : ρS k (phpVar p (p - 1)) = some true := by
  have h1 : ¬ p ≤ k := by omega
  simp [ρS, phpVar, mem_Pset, h1]

/-- 多余的鸽子 `p > k`：在别的洞上钉 `false`。 -/
lemma ρS_extra_false {k p h : ℕ} (hp : k < p) (hne : h ≠ p - 1) :
    ρS k (phpVar p h) = some false := by
  have h1 : ¬ p ≤ k := by omega
  simp [ρS, phpVar, mem_Pset, h1, hne]

/-- 留下的鸽子：`(ρS k (phpVar p h)).isNone ↔ h < k`（供 filter 用）。 -/
lemma ρS_isNone_eq {k p h : ℕ} (hp : p ≤ k) :
    (ρS k (phpVar p h)).isNone = decide (h < k) := by
  by_cases hlt : h < k
  · simp [hlt, ρS_mem hp hlt]
  · have hge : k ≤ h := by omega
    simp [hlt, ρS_mem_ge hp hge]

/-! ## §2 鸽子句：留下的逐字不变、多余的被丢弃 -/

/-- `k ≤ n` 时，`(range n).filter (· < k) = range k`（滤掉 `[k, n)`）。 -/
lemma filter_range_lt : ∀ {n k : ℕ}, k ≤ n →
    (List.range n).filter (fun h => decide (h < k)) = List.range k := by
  intro n
  induction n with
  | zero => intro k hk; interval_cases k; simp
  | succ n ih =>
      intro k hk
      rcases Nat.lt_or_ge k (n + 1) with hlt | hge
      · have hkn : k ≤ n := by omega
        rw [List.range_succ, List.filter_append, ih hkn]
        have : ¬ ((n : ℕ) < k) := by omega
        simp [this]
      · have hk' : k = n + 1 := by omega
        subst hk'
        simp

/-- **留下的鸽子句逐字不变**：`p ≤ k ≤ n` 时，
    `restrictClause ρS (pigeonClause n p) = pigeonClause k p`。
    洞 `0..k-1` 不赋值、`k..n-1` 钉 `false`，故剩下的正是前 `k` 个洞。 -/
theorem restrictClause_pigeonClause_S {n k p : ℕ} (hp : p ≤ k) (hk : k ≤ n) :
    restrictClause (ρS k) (pigeonClause n p) = pigeonClause k p := by
  rw [PvsNP.HakenBipolar.restrictClause_pigeonClause]
  have hpred : ((List.range n).filter (fun h => (ρS k (phpVar p h)).isNone))
      = (List.range n).filter (fun h => decide (h < k)) := by
    apply List.filter_congr
    intro h _
    exact ρS_isNone_eq hp
  rw [hpred, filter_range_lt hk]
  rfl

/-- **留下的鸽子句宽度恰为 `k`**。 -/
theorem pigeonClause_S_width {n k p : ℕ} (hp : p ≤ k) (hk : k ≤ n) :
    clauseWidth (restrictClause (ρS k) (pigeonClause n p)) = k := by
  rw [restrictClause_pigeonClause_S hp hk, pigeonClause_width]

/-- 留下的鸽子句**没有被满足**（每个文字要么未赋值、要么被证伪，绝不为真）。 -/
theorem pigeonClause_S_notKilled {n k p : ℕ} (hp : p ≤ k) :
    ¬ ClauseKilled (ρS k) (pigeonClause n p) := by
  rintro ⟨l, hl, hv⟩
  obtain ⟨h, _, rfl⟩ := List.mem_map.mp hl
  rcases Nat.lt_or_ge h k with hlt | hge
  · rw [ρS_mem hp hlt] at hv; simp at hv
  · rw [ρS_mem_ge hp hge] at hv; simp at hv

/-- **多余的鸽子句被满足**（`k < p < n+1`）：它在专属洞 `p-1` 上钉了 `true`。 -/
theorem pigeonClause_S_killed {n k p : ℕ} (hkp : k < p) (hp : p < n + 1) :
    ClauseKilled (ρS k) (pigeonClause n p) := by
  have hmem : (phpVar p (p - 1), true) ∈ pigeonClause n p :=
    List.mem_map.mpr ⟨p - 1, List.mem_range.mpr (by omega), rfl⟩
  exact ⟨_, hmem, ρS_extra_true hkp⟩

/-- 鸽子句子句长度 = `n`。 -/
@[simp] lemma pigeonClause_length (n p : ℕ) : (pigeonClause n p).length = n := by
  simp [pigeonClause]

/-! ## §3 洞句：`H` 内两只留鸽逐字不变、其余被满足 -/

/-- 洞句子句长度 = `2`。 -/
@[simp] lemma holeClause_length (a b h : ℕ) : (holeClause a b h).length = 2 := by
  simp [holeClause]

/-- `a ≠ b` 时洞句宽度恰为 `2`（两个不同变元 `phpVar a h ≠ phpVar b h`）。 -/
theorem holeClause_width_two {a b h : ℕ} (hab : a ≠ b) :
    clauseWidth (holeClause a b h) = 2 := by
  have hne : phpVar a h ≠ phpVar b h := fun he => hab (phpVar_inj he).1
  unfold clauseWidth clauseVars holeClause
  simp [hne]

/-- **`H` 外（或涉及多余鸽子）的洞句被满足**。
    条件 `k ≤ h ∨ k < a ∨ k < b` 覆盖了「不是『两只鸽子都在 `P` 内、且 `h < k`』」的一切情形：
    必有一个负文字 `¬(p,·)` 的变元被钉成 `false`，该文字即为真，整句被满足。 -/
theorem holeClause_S_killed {k a b h : ℕ} (hab : a < b)
    (hcond : k ≤ h ∨ k < a ∨ k < b) :
    ClauseKilled (ρS k) (holeClause a b h) := by
  rcases hcond with hh | ha | hb
  · -- `k ≤ h`：留下鸽子里只要有一只就在 `h` 上钉 `false`；两只都多余时用专属洞区分
    by_cases ha' : a ≤ k
    · exact ⟨(phpVar a h, false), by simp [holeClause], ρS_mem_ge ha' hh⟩
    · by_cases heq : h = a - 1
      · refine ⟨(phpVar b h, false), by simp [holeClause], ?_⟩
        exact ρS_extra_false (by omega) (by omega)
      · exact ⟨(phpVar a h, false), by simp [holeClause],
          ρS_extra_false (by omega) heq⟩
  · -- `k < a`
    by_cases heq : h = a - 1
    · refine ⟨(phpVar b h, false), by simp [holeClause], ?_⟩
      exact ρS_extra_false (by omega) (by omega)
    · exact ⟨(phpVar a h, false), by simp [holeClause], ρS_extra_false ha heq⟩
  · -- `k < b`
    by_cases heq : h = b - 1
    · -- `b` 在专属洞上被钉 `true`（不是出口）；改用 `a`：它在留鸽内则钉 `false`，
      -- 否则也多余，且 `h = b-1 ≠ a-1`（因 `a < b`），同样钉 `false`。
      by_cases ha' : a ≤ k
      · exact ⟨(phpVar a h, false), by simp [holeClause], ρS_mem_ge ha' (by omega)⟩
      · exact ⟨(phpVar a h, false), by simp [holeClause], ρS_extra_false (by omega) (by omega)⟩
    · exact ⟨(phpVar b h, false), by simp [holeClause], ρS_extra_false hb heq⟩

/-- **`H` 内两只留鸽的洞句逐字不变**（`a, b ≤ k`、`h < k` 都未赋值）。 -/
theorem holeClause_S_unchanged {k a b h : ℕ} (ha : a ≤ k) (hb : b ≤ k) (hh : h < k) :
    restrictClause (ρS k) (holeClause a b h) = holeClause a b h := by
  apply List.filter_eq_self.mpr
  intro l hl
  simp only [holeClause, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl
  · simp [ρS_mem ha hh]
  · simp [ρS_mem hb hh]

/-- **`H` 内两只留鸽的洞句宽度为 `2`**（`k ≥ 2` 时洞句真实存在，见 §6）。 -/
theorem holeClause_S_width {k a b h : ℕ} (hab : a ≠ b) (ha : a ≤ k) (hb : b ≤ k)
    (hh : h < k) :
    clauseWidth (restrictClause (ρS k) (holeClause a b h)) = 2 := by
  rw [holeClause_S_unchanged ha hb hh]
  exact holeClause_width_two hab

/-- 洞句在「两只鸽子都在 `P` 内、`h < k`」时**没有被满足**。 -/
theorem holeClause_S_notKilled {k a b h : ℕ} (ha : a ≤ k) (hb : b ≤ k) (hh : h < k) :
    ¬ ClauseKilled (ρS k) (holeClause a b h) := by
  rintro ⟨l, hl, hv⟩
  simp only [holeClause, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl
  · rw [ρS_mem ha hh] at hv; simp at hv
  · rw [ρS_mem hb hh] at hv; simp at hv

/-! ## §4 残余公式没有空句 -/

/-- **残余公式 `restrictCNF ρS (php n)` 不含空句 `[]`**（`1 ≤ k ≤ n`）。
    逐类公理：
    * 留下的鸽子句限制后是 `pigeonClause k p`，长度 `k ≥ 1`，非空；
    * 多余的鸽子句被 `ClauseKilled`，整句丢弃；
    * `H` 内两只留鸽的洞句限制后仍宽 `2`，非空；
    * 其余洞句被 `ClauseKilled`，整句丢弃。
    故任何保留下来的残余子句都不会是空句。 -/
theorem not_mem_empty_restrictCNF {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    [] ∉ restrictCNF (ρS k) (php n) := by
  intro hmem
  obtain ⟨c, hc, hnk, hres⟩ := (mem_restrictCNF (ρS k) (php n) []).mp hmem
  rcases mem_php_cases hc with ⟨p, hp, rfl⟩ | ⟨a, b, h, hab, hb, hh, rfl⟩
  · by_cases hpk : p ≤ k
    · -- 留下的鸽子句：长度 ≥ 1，不可能是空句
      rw [restrictClause_pigeonClause_S hpk hk] at hres
      have hlen := congrArg List.length hres
      simp [pigeonClause] at hlen
      omega
    · -- 多余的鸽子句：被丢弃，与「保留」矛盾
      exact hnk (pigeonClause_S_killed (by omega) hp)
  · by_cases hhk : h < k
    · by_cases hak : a ≤ k
      · by_cases hbk : b ≤ k
        · -- `H` 内两只留鸽：逐字不变，长 2，不可能是空句
          rw [holeClause_S_unchanged hak hbk hhk] at hres
          have hlen := congrArg List.length hres
          simp [holeClause] at hlen
        · exact hnk (holeClause_S_killed hab (Or.inr (Or.inr (by omega))))
      · exact hnk (holeClause_S_killed hab (Or.inr (Or.inl (by omega))))
    · exact hnk (holeClause_S_killed hab (Or.inl (by omega)))

/-! ## §5 主定理：残余公式逐字包含 `php k` -/

/-- **`php k` 嵌入残余公式**：`php k` 的每条公理都**逐字**是残余公式
    `restrictCNF ρS (php n)` 的一条子句（`2 ≤ k ≤ n`）。
    * 鸽子公理 `pigeonClause k p`（`p ≤ k`）来自 `pigeonClause n p`；
    * 洞公理 `holeClause a b h`（`a<b≤k`、`h<k`）来自原封不动的 `holeClause a b h`。 -/
theorem php_k_embeds {n k : ℕ} (_hk1 : 2 ≤ k) (hk : k ≤ n) :
    ∀ c ∈ php k, c ∈ restrictCNF (ρS k) (php n) := by
  intro c hc
  rcases mem_php_cases hc with ⟨p, hp, rfl⟩ | ⟨a, b, h, hab, hb, hh, rfl⟩
  · rw [mem_restrictCNF]
    refine ⟨pigeonClause n p, pigeonClause_mem_php (by omega), ?_, ?_⟩
    · exact pigeonClause_S_notKilled (by omega)
    · exact (restrictClause_pigeonClause_S (by omega) hk).symm
  · rw [mem_restrictCNF]
    refine ⟨holeClause a b h,
      holeClause_mem_php (by omega) (by omega) hab (by omega), ?_, ?_⟩
    · exact holeClause_S_notKilled (by omega) (by omega) (by omega)
    · exact (holeClause_S_unchanged (by omega) (by omega) (by omega)).symm

/-- **主定理（结构版）**：存在 `k+1` 只鸽子、`k` 个洞的结构限制，使 `php k` 的每条公理
    都逐字出现在残余公式里。`P = Pset k`、`H = Hset k` 为显式见证。 -/
theorem php_k_embeds_structural {n k : ℕ} (hk1 : 2 ≤ k) (hk : k ≤ n) :
    ∃ P H : Finset ℕ,
      StructData n k P H ∧ (∀ c ∈ php k, c ∈ restrictCNF (ρS k) (php n)) := by
  refine ⟨Pset k, Hset k, ?_, php_k_embeds hk1 hk⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Pset]
  · simp [Hset]
  · intro p hp
    simp only [Pset, Finset.mem_range] at hp ⊢
    omega
  · intro h hh
    simp only [Hset, Finset.mem_range] at hh ⊢
    omega

/-! ## §6 `n = 8, k = 4`：具体读数 -/

-- 原始 `php 8`：9 只鸽子、8 个洞，公理条数
#eval (php 8).length
-- 结构限制后残余公式条数（多余 4 只鸽子各丢 1 条鸽子句 + 若干洞句）
#eval (restrictCNF (ρS 4) (php 8)).length
-- 残余公式里的**空句条数**：0（本文件主结果是这条 `= 0`）
#eval ((restrictCNF (ρS 4) (php 8)).filter (fun c => c.isEmpty)).length
-- 残余公式里长度为 `k = 4` 的子句（即留下来的鸽子句）条数：5（鸽子 0..4）
#eval ((restrictCNF (ρS 4) (php 8)).filter (fun c => c.length = 4)).length
-- 留下的 5 条鸽子句逐条的**长度**：`[4,4,4,4,4]`（宽 `k = 4`）
#eval ((List.range 5).map (fun p => (restrictClause (ρS 4) (pigeonClause 8 p)).length))
-- 同上换成**宽度**：`[4,4,4,4,4]`
#eval ((List.range 5).map (fun p => clauseWidth (restrictClause (ρS 4) (pigeonClause 8 p))))

/-- `n = 8, k = 4`：残余公式确实无空句（走通用定理，不依赖 `decide` 计算）。 -/
example : [] ∉ restrictCNF (ρS 4) (php 8) :=
  not_mem_empty_restrictCNF (n := 8) (k := 4) (by norm_num) (by norm_num)

/-- `n = 8, k = 4`：主定理的具体形态——`php 4` 的每条公理都在残余里。 -/
example : ∀ c ∈ php 4, c ∈ restrictCNF (ρS 4) (php 8) :=
  php_k_embeds (by norm_num) (by norm_num)

/-- `n = 8, k = 4`：结构数据成立且嵌入成立（把两个主结论落到同一个具体实例上）。 -/
example : ∃ P H : Finset ℕ,
    StructData 8 4 P H ∧ (∀ c ∈ php 4, c ∈ restrictCNF (ρS 4) (php 8)) :=
  php_k_embeds_structural (by norm_num) (by norm_num)

end PvsNP.HakenStructRestrict
