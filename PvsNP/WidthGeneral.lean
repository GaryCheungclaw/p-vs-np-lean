/-
  PvsNP/WidthGeneral.lean

  ## 宽度下界：从 `php 2` 推到一般 `n`

  `PvsNP/WidthSize.lean` 证了 `php2_needs_width`：3 鸽 2 洞的**具体编码** `php2` 的
  任何反驳宽度 ≥ 2（且锋利）。本文件把它推到标准鸽巢公式族 `PHP.php n`（`n ≥ 2` 任意）：

  * §1 工具：`clauseWidth ≤ 子句长度`；含两个不同变元 ⇒ 宽度 ≥ 2；
  * §2 **诚实的反例**：任务书设想的「公理宽度 ≥ 2 且无互补单元句对 ⇒ 不存在宽度 1 的反驳」
    这条**一般**命题是**假的**（下面给出可机检的 3 步反例，宽度全 1）。原因：宽度 1 的
    子句不一定是单元句，`[(v,T),(v,F)]` 宽度也是 1；而 weakening 允许 `out` 比归结句大；
    另外两条宽度 2 的公理也可以一步归结出真正的单元句；
  * §3 **真正的中间引理** `php_axiom_step_width`：`n ≥ 2` 时，`php n` 的任意**两条公理**
    上的合法归结步结论宽度 ≥ 2（鸽句全正、洞句全负，pivot 钉住「鸽子 p、洞 h」；去掉
    pivot 后是 n−1 个正文字 + 另一只鸽子在同一洞的 1 个负文字，变元两两不同 ⇒ 宽度 = n）；
  * §4 **主定理** `php_needs_width_general`：`2 ≤ n → IsRefutation π (php n) → 2 ≤ proofWidth π`。
    证明只用**第一步**（它的两个父句一定是公理），因此不需要「宽度沿证明递增」之类的
    链式论证，也不受 weakening 影响；
  * §5 锋利性：`PHP.php 2` 有一条显式 11 步反驳，宽度恰为 2；
  * §6 **诚实边界**：下界对任何 n 都**停在 2**。代入 BW 权衡（公理宽度 ≤ n）只得
    `2^(2−n)`，n ≥ 3 时被 ℕ 截断为 0，**零信息**；真正的规模下界需要宽度随 n 增长
    （文献 `w(PHP_n) = n` 经 BW 得 Haken `2^Ω(n)`），本文件不证、也未接近。

  零 `sorry` / 零 `admit` / 零新增 `axiom`。
-/
import PvsNP.WidthSize
import PvsNP.PHP

namespace PvsNP.WidthGeneral

open PvsNP.ProofAnalysis
open PvsNP.WidthSize
open PvsNP.PHP

/-! ## §1 子句宽度的两个基本工具 -/

/-- 宽度不超过子句长度（变元集合是文字列表的像）。 -/
theorem clauseWidth_le_length (c : Clause) : clauseWidth c ≤ c.length := by
  unfold clauseWidth
  simpa using List.toFinset_card_le (l := c.map (fun l => l.1))

/-- 一个子句若含两个**不同变元**上的文字，则宽度 ≥ 2。 -/
theorem two_le_clauseWidth_of_two_vars {c : Clause} {v w : ℕ} {b b' : Bool}
    (hv : (v, b) ∈ c) (hw : (w, b') ∈ c) (hne : v ≠ w) : 2 ≤ clauseWidth c := by
  unfold clauseWidth
  have hsub : ({v, w} : Finset ℕ) ⊆ (c.map (fun l => l.1)).toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx1 | hx2
    · rw [hx1]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v, b), hv, rfl⟩)
    · rw [hx2]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(w, b'), hw, rfl⟩)
  calc 2 = ({v, w} : Finset ℕ).card := (Finset.card_pair hne).symm
    _ ≤ (c.map (fun l => l.1)).toFinset.card := Finset.card_le_card hsub

/-- 正文字 ≠ 负文字 / 负文字 ≠ 正文字。 -/
theorem pos_ne_neg (v w : ℕ) : ((v, true) : Lit) ≠ (w, false) := by
  intro h
  exact Bool.false_ne_true (congrArg Prod.snd h).symm

theorem neg_ne_pos (v w : ℕ) : ((v, false) : Lit) ≠ (w, true) := by
  intro h
  exact Bool.false_ne_true (congrArg Prod.snd h)

/-! ## §2 「公理宽 ≥ 2、无互补单元句 ⇒ 无宽度 1 反驳」是**假的**

反例（4 条公理，全部宽度 2、没有单元句）：

  c0 = (x₀ ∨ x₁),  c1 = (¬x₀ ∨ x₁),  c2 = (x₂ ∨ ¬x₁),  c3 = (¬x₂ ∨ ¬x₁)

3 步反驳，每步结论宽度都是 1：`c0+c1`（pivot 0）→ `(x₁)`，`c2+c3`（pivot 2）→ `(¬x₁)`，
`(x₁)+(¬x₁)` → `()`。所以「宽度 1 的反驳不存在」不能由「公理宽度 ≥ 2 + 无互补单元句对」
推出；真正能救回来的是 `php n` 的编码结构（§3）：鸽句全正、洞句全负，且两条公理去掉
pivot 后的变元集合不相交。 -/

/-- 反例的 4 条公理（变元 0,1,2）。 -/
def ceClause : Fin 4 → Clause
  | ⟨0, _⟩ => [(0, true), (1, true)]
  | ⟨1, _⟩ => [(0, false), (1, true)]
  | ⟨2, _⟩ => [(2, true), (1, false)]
  | ⟨3, _⟩ => [(2, false), (1, false)]
  | ⟨_, _⟩ => []

/-- 反例 CNF。 -/
def ceCNF : CNF := List.ofFn ceClause

theorem ce_all_width : ∀ c ∈ ceCNF, 2 ≤ clauseWidth c := by
  intro c hc
  have h := List.all_eq_true.mp
    (show ceCNF.all (fun c => decide (2 ≤ clauseWidth c)) = true from by decide) c hc
  simpa using h

theorem ce_all_len_two : ∀ c ∈ ceCNF, c.length = 2 := by
  intro c hc
  have h := List.all_eq_true.mp
    (show ceCNF.all (fun c => decide (c.length = 2)) = true from by decide) c hc
  simpa using h

/-- 反例没有单元句（因此更没有互补单元句对）。 -/
theorem ce_no_compl_units :
    ¬ ∃ c ∈ ceCNF, ∃ d ∈ ceCNF, ∃ v : ℕ,
      c = [(v, true)] ∧ d = [(v, false)] := by
  rintro ⟨c, hc, d, hd, v, hcv, -⟩
  have hlen := ce_all_len_two c hc
  rw [hcv] at hlen
  simp only [List.length_cons, List.length_nil] at hlen
  omega

/-- 3 步反驳：每步结论宽度均为 1，末句为空。 -/
def ceProof : ResProof :=
  [ ⟨0, [(0, true), (1, true)], [(0, false), (1, true)], [(1, true)]⟩,
    ⟨2, [(2, true), (1, false)], [(2, false), (1, false)], [(1, false)]⟩,
    ⟨1, [(1, true)], [(1, false)], []⟩ ]

theorem ceProof_isRefutation : IsRefutation ceProof ceCNF := by
  refine ⟨(validFromB_iff ceProof ceCNF).mp (by decide),
          (lastOutB_iff ceProof).mp (by decide)⟩

theorem ceProof_width : proofWidth ceProof = 1 := by
  decide
/-- **任务书 §1 的一般形式为假**（可机检反例）：公理宽度全 ≥ 2、无互补单元句对，
却存在宽度 1 的反驳。所以「无宽度 1 反驳」必须依赖 `php` 的具体编码结构。 -/
theorem naive_general_lemma_false :
    ∃ (φ : CNF) (π : ResProof),
      (∀ c ∈ φ, 2 ≤ clauseWidth c) ∧
      (¬ ∃ c ∈ φ, ∃ d ∈ φ, ∃ v : ℕ,
        c = [(v, true)] ∧ d = [(v, false)]) ∧
      IsRefutation π φ ∧ proofWidth π < 2 :=
  ⟨ceCNF, ceProof, ce_all_width, ce_no_compl_units, ceProof_isRefutation, by
    rw [ceProof_width]; decide⟩

/-! ## §3 `php n` 的公理对：结论宽度 ≥ 2

先把「`php n` 的子句形状」拆出来。 -/

/-- 鸽句子句里的文字都在变元 `phpVar p h`（`h < n`）上，且为正文字。 -/
theorem mem_pigeonClause {n p : ℕ} {l : Lit} (hl : l ∈ pigeonClause n p) :
    ∃ h, h < n ∧ l = (phpVar p h, true) := by
  unfold pigeonClause at hl
  obtain ⟨h, hh, he⟩ := List.mem_map.mp hl
  exact ⟨h, List.mem_range.mp hh, he.symm⟩

/-- 洞冲突句只有两个负文字。 -/
theorem mem_holeClause {p q h : ℕ} {l : Lit} (hl : l ∈ holeClause p q h) :
    l = (phpVar p h, false) ∨ l = (phpVar q h, false) := by
  simp only [holeClause, List.mem_cons, List.mem_nil_iff, or_false] at hl
  exact hl

/-- **核心一步**：左父句是鸽句 `p`、pivot 是 `phpVar p h0`，右父句里有一个
`(phpVar q h, false)` 且 `q ≠ p`，则这一合法步的结论宽度 ≥ 2。
（`h'` 取任一 `h' < n`、`h' ≠ h0`，需要 `n ≥ 2`。） -/
theorem step_width_of_pigeon_hole {n p q h h0 : ℕ} {s : ResStep}
    (hleg : s.Legal) (hleft : s.left = pigeonClause n p)
    (hpiv : s.pivot = phpVar p h0) (_hh0 : h0 < n) (hn : 2 ≤ n)
    (hq : (phpVar q h, false) ∈ s.right) (hpq : p ≠ q) :
    2 ≤ clauseWidth s.out := by
  obtain ⟨h', hh', hne⟩ : ∃ h', h' < n ∧ h' ≠ h0 := by
    by_cases hz : h0 = 0
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, by omega, by omega⟩
  have hleftmem : (phpVar p h', true) ∈ s.resolventLits := by
    unfold ResStep.resolventLits
    refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, ?_⟩)
    · rw [hleft]
      exact List.mem_map.mpr ⟨h', List.mem_range.mpr hh', rfl⟩
    · have hvar : phpVar p h' ≠ s.pivot := by
        rw [hpiv]
        intro e
        exact hne (phpVar_inj e).2
      simp [hvar]
  have hrightmem : (phpVar q h, false) ∈ s.resolventLits := by
    unfold ResStep.resolventLits
    refine List.mem_append_right _ (List.mem_filter.mpr ⟨hq, ?_⟩)
    · have hvar : phpVar q h ≠ s.pivot := by
        rw [hpiv]
        intro e
        exact hpq (phpVar_inj e).1.symm
      simp [hvar]
  exact two_le_clauseWidth_of_two_vars (hleg.mem_out hleftmem)
    (hleg.mem_out hrightmem) (by intro e; exact hpq (phpVar_inj e).1)

/-- **中间引理（真正的版本）**：`n ≥ 2` 时，`php n` 的任意两条**公理**上的合法一步，
结论宽度 ≥ 2。 -/
theorem php_axiom_step_width {n : ℕ} (hn : 2 ≤ n) {s : ResStep}
    (hleg : s.Legal) (hl : s.left ∈ php n) (hr : s.right ∈ php n) :
    2 ≤ clauseWidth s.out := by
  have hpos : (s.pivot, true) ∈ s.left := hleg.1
  have hnegpiv : (s.pivot, false) ∈ s.right := hleg.2.2.1
  -- 左父句必须是鸽句（洞句全为负文字，装不下正文字 pivot）
  obtain ⟨p, hp⟩ : ∃ p, s.left = pigeonClause n p := by
    rcases List.mem_append.mp hl with hA | hB
    · obtain ⟨p, -, hpc⟩ := List.mem_map.mp hA
      exact ⟨p, hpc.symm⟩
    · obtain ⟨h, -, h1⟩ := List.mem_flatMap.mp hB
      obtain ⟨p, -, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨q, -, hqc⟩ := List.mem_map.mp h2
      rcases mem_holeClause (hqc.symm ▸ hpos) with he | he
      · exact absurd he (pos_ne_neg _ _)
      · exact absurd he (pos_ne_neg _ _)
  -- 右父句必须是洞冲突句（鸽句全为正文字，装不下负文字 pivot）
  obtain ⟨a, b, h, hab, hr_eq⟩ : ∃ a b h, a < b ∧ s.right = holeClause a b h := by
    rcases List.mem_append.mp hr with hA | hB
    · obtain ⟨p', -, hpc⟩ := List.mem_map.mp hA
      have hm : (s.pivot, false) ∈ pigeonClause n p' := hpc.symm ▸ hnegpiv
      obtain ⟨h0, -, he⟩ := mem_pigeonClause hm
      exact absurd he (neg_ne_pos _ _)
    · obtain ⟨h, -, h1⟩ := List.mem_flatMap.mp hB
      obtain ⟨a, -, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨b, hb, hbc⟩ := List.mem_map.mp h2
      have hab : a < b := by simpa using (List.mem_filter.mp hb).2
      exact ⟨a, b, h, hab, hbc.symm⟩
  -- pivot 同时钉住「鸽子 p、洞 h0」
  obtain ⟨h0, hh0, hpiv_eq⟩ := mem_pigeonClause (hp ▸ hpos)
  have hpivot : s.pivot = phpVar p h0 := by
    have := congrArg Prod.fst hpiv_eq
    simpa using this
  have hnegmem : (s.pivot, false) ∈ holeClause a b h := hr_eq ▸ hnegpiv
  rcases mem_holeClause hnegmem with hpa | hpb
  · -- pivot = phpVar a h ⇒ p = a，另一个鸽子是 b
    have hpivA : s.pivot = phpVar a h := by
      have := congrArg Prod.fst hpa
      simpa using this
    obtain ⟨hpa', -⟩ := phpVar_inj (hpivot.symm.trans hpivA)
    have hqb : (phpVar b h, false) ∈ s.right := by
      rw [hr_eq]; simp [holeClause]
    exact step_width_of_pigeon_hole hleg hp hpivot hh0 hn hqb (by omega)
  · -- pivot = phpVar b h ⇒ p = b，另一个鸽子是 a
    have hpivB : s.pivot = phpVar b h := by
      have := congrArg Prod.fst hpb
      simpa using this
    obtain ⟨hpb', -⟩ := phpVar_inj (hpivot.symm.trans hpivB)
    have hqa : (phpVar a h, false) ∈ s.right := by
      rw [hr_eq]; simp [holeClause]
    exact step_width_of_pigeon_hole hleg hp hpivot hh0 hn hqa (by omega)

/-! ## §4 主定理：一般 `n` 的宽度下界 -/

/-- **主定理**：`2 ≤ n` 时，`php n` 的任何反驳宽度都 ≥ 2。
只看第一步：它的两个父句一定是公理（`avail = php n`），由 §3 结论宽度 ≥ 2。 -/
theorem php_needs_width_general {n : ℕ} (hn : 2 ≤ n) {π : ResProof}
    (h : IsRefutation π (php n)) : 2 ≤ proofWidth π := by
  obtain ⟨hv, hlast⟩ := h
  cases π with
  | nil => simp [ResProof.lastOut] at hlast
  | cons s rest =>
      simp only [ValidFrom] at hv
      obtain ⟨hleg, hl, hr, -⟩ := hv
      exact Nat.le_trans (php_axiom_step_width hn hleg hl hr)
        (le_proofWidth (π := s :: rest) (by simp))

/-! ## §5 锋利性：`php 2` 有一条宽度恰为 2 的显式反驳

把 `WidthSize.php2Refutation` 的 11 步逐字翻译到 `PHP.php 2` 的变元编号
（`phpVar p h = Nat.pair p h`）。 -/

/-- `php 2` 上的 11 步反驳（与 `WidthSize.php2Refutation` 同构）。 -/
def php2GenRefutation : ResProof :=
  [ ⟨phpVar 1 0, [(phpVar 1 0, true), (phpVar 1 1, true)],
      [(phpVar 0 0, false), (phpVar 1 0, false)],
      [(phpVar 1 1, true), (phpVar 0 0, false)]⟩,
    ⟨phpVar 1 1, [(phpVar 1 1, true), (phpVar 0 0, false)],
      [(phpVar 1 1, false), (phpVar 2 1, false)],
      [(phpVar 0 0, false), (phpVar 2 1, false)]⟩,
    ⟨phpVar 2 1, [(phpVar 2 0, true), (phpVar 2 1, true)],
      [(phpVar 0 0, false), (phpVar 2 1, false)],
      [(phpVar 2 0, true), (phpVar 0 0, false)]⟩,
    ⟨phpVar 2 0, [(phpVar 2 0, true), (phpVar 0 0, false)],
      [(phpVar 0 0, false), (phpVar 2 0, false)],
      [(phpVar 0 0, false)]⟩,
    ⟨phpVar 0 0, [(phpVar 0 0, true), (phpVar 0 1, true)],
      [(phpVar 0 0, false)], [(phpVar 0 1, true)]⟩,
    ⟨phpVar 0 1, [(phpVar 0 1, true)],
      [(phpVar 0 1, false), (phpVar 1 1, false)],
      [(phpVar 1 1, false)]⟩,
    ⟨phpVar 1 1, [(phpVar 1 0, true), (phpVar 1 1, true)],
      [(phpVar 1 1, false)], [(phpVar 1 0, true)]⟩,
    ⟨phpVar 1 0, [(phpVar 1 0, true)],
      [(phpVar 1 0, false), (phpVar 2 0, false)],
      [(phpVar 2 0, false)]⟩,
    ⟨phpVar 2 0, [(phpVar 2 0, true), (phpVar 2 1, true)],
      [(phpVar 2 0, false)], [(phpVar 2 1, true)]⟩,
    ⟨phpVar 2 1, [(phpVar 2 1, true)],
      [(phpVar 0 1, false), (phpVar 2 1, false)],
      [(phpVar 0 1, false)]⟩,
    ⟨phpVar 0 1, [(phpVar 0 1, true)], [(phpVar 0 1, false)], []⟩ ]

theorem php2Gen_isRefutation : IsRefutation php2GenRefutation (php 2) := by
  refine ⟨(validFromB_iff php2GenRefutation (php 2)).mp (by decide),
          (lastOutB_iff php2GenRefutation).mp (by decide)⟩

/-- 宽度恰为 2，与主定理的下界吻合 ⇒ 常数 2 在 `n = 2` 处是锋利的。 -/
theorem php2Gen_width : proofWidth php2GenRefutation = 2 := by
  decide

/-- 打包：任意 `n ≥ 2` 宽度 ≥ 2，且 `n = 2` 时能取到 2。 -/
theorem width_lower_bound_sharp :
    (∀ (n : ℕ) (π : ResProof), 2 ≤ n → IsRefutation π (php n) → 2 ≤ proofWidth π) ∧
    (∃ π : ResProof, IsRefutation π (php 2) ∧ proofWidth π = 2) :=
  ⟨fun _ _ hn h => php_needs_width_general hn h,
   ⟨php2GenRefutation, php2Gen_isRefutation, php2Gen_width⟩⟩

/-! ## §6 诚实边界：这个界对任何 `n` 都停在 2

`php n` 的公理宽度 ≤ n（鸽句长度 n、洞句长度 2 ≤ n）。把本文件的 `proofWidth ≥ 2`
代入 BW 权衡 `|π| + 1 ≥ 2^(width(π) − n)`，指数是 `2 − n`：`n ≥ 3` 时在 ℕ 中截断为 0，
得到 `1 ≤ |π| + 1`，**对规模零信息**。要得到 Haken 式 `2^Ω(n)`，必须先证宽度随 n 增长
（文献结论 `w(PHP_n) = n`），那不是本文件的定理。 -/
/-- 本文件的下界与 n 无关：同一个常数 2。 -/
theorem width_bound_does_not_grow (n : ℕ) (hn : 2 ≤ n) :
    ∀ π : ResProof, IsRefutation π (php n) → 2 ≤ proofWidth π :=
  fun _ h => php_needs_width_general hn h

/-- 把「宽度 ≥ 2」代入 BW 形状（公理宽度 ≤ n）后只剩下 `2^(2−n)`；
`n ≥ 3` 时它被 ℕ 截断为 0，界变成平凡真。**推不出任何规模下界。** -/
theorem bw_with_constant_width_is_vacuous (n : ℕ) (hn : 3 ≤ n) (π : ResProof) :
    2 ^ (2 - n) ≤ proofSize π + 1 := by
  have h : 2 - n = 0 := by omega
  simp [h]
/-! ## §7 可执行检查 -/

-- `php 2` 每条公理的宽度：全部为 2
#eval (php 2).map clauseWidth

-- 宽度分布（`php 2`）：`[(2, 9)]`
#eval ((php 2).map clauseWidth).dedup.map (fun w => (w, ((php 2).map clauseWidth).count w))

-- `php 3` 每条公理的宽度：4 条 3（鸽句）+ 18 条 2（洞句）
#eval (php 3).map clauseWidth

-- 宽度分布（`php 3`）：`[(3, 4), (2, 18)]`
#eval ((php 3).map clauseWidth).dedup.map (fun w => (w, ((php 3).map clauseWidth).count w))

-- 锋利性：11 步反驳合法、宽度恰为 2；反例：宽度 1 的「反驳」确实存在
#eval isRefutationB php2GenRefutation (php 2)
#eval proofWidth php2GenRefutation
#eval isRefutationB ceProof ceCNF
#eval proofWidth ceProof
end PvsNP.WidthGeneral
