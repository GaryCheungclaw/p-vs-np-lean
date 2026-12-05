/-
  PvsNP/HakenOneShotJoint.lean — 单发版的「联合事件」：压窄 (a) + 残余存活 (b)，以及它的判词

  ## 0. 任务与结论（先说结论）

  任务书要的是：在**全限制空间** `v = vOf n = (n+1)^2` 上，从 `proofSize π < 2^(n/8)` 出发，
  找到一条 ρ 使

    (a) `∀ c ∈ clausesOf π, clauseWidth (restrictClause ρ c) < n/4`（所有子句压窄），
    (b) 至少 `n/4` 个洞、`n/4 + 1` 只鸽子存活（残余含 `php_{n/4}`），

  再接 `HakenAssembly` 的宽度下界得 `False`。

  本文件机检的结论是三条，**与任务书的预期不同**，但每条都有证明（零 sorry）：

  1. **(a) 只能按更小的阈值证**（§2）。`HakenOneShotCount.exists_all_narrow_choose` 在
     `W = n/4` 处要求 `3·|π|·C(n,n/4) < 3^(n/4)`，等价于
     `|π| < 3^(n/4)/(3·C(n,n/4))`。`n ≥ 4` 时该上界 < 1（§6 `#eval`：`n=4` 是 1/4，
     `n=8` 是 3/28，`n=12` 是 9/220，`n=16` 是 27/1820）。所以 `|π| < 2^(n/8)` **不蕴含** (a)：
     `2^(n/8)≥2`，而阈值 < 1。§3 用 `decide` 机检了 `n = 8,12,16` 三个反例
     （`eighth_insufficient_n8/n12/n16`），并给出 `n=8` 处「反驳至少 3 步」与阈值直接
     冲突的定理（`W4_hypothesis_impossible_n8`）。真正的缺口是**单句尾界**：
     现在用的是 `C(w,W)·3^(v-W)`（`HakenOneShotCount` §3），要提到 `2^(n/8)` 量级需要
     Chernoff 型尾界 `Σ_{j≥W}C(w,j)2^(w-j)` 再加上**非均匀**限制族；本文件不做这个新计数。

  2. **(b) 的计数是「长度账」，而且它把 (b) 变成一条恒等式**（§4）。在「钉鸽子」口径
     （`PinOnlyTrueOn`：盒内只赋 `none`/`some true`）下：
       * `hs.length + #occupied = n`（`hs_length_add_occupied`），
       * `ps.length + #pinned = n+1`（`ps_length_add_pinned`），
       * `PinInjective ⇒ #pinned ≤ #occupied`（`card_pinned_le_card_occupied`，用
         `Finset.card_le_card_of_injOn` 把每只被钉鸽子送到它占的洞），
     于是 `hs.length ≤ n - #pinned`、`n/4 ≤ hs.length ⇒ #pinned ≤ n - n/4`
     （`joint_pinned_ledger`），在 `n = 4k` 时进一步 `n/4+1 ≤ ps.length`
     （`joint_ps_of_hs`）。这部分是任务书 (b) 想要的那本账（显式常数，`n=4` 机检见 §5）。

  3. **但 (a) 与 (b) 互斥，(b) 不是缺计数而是被 (a) 打死的**（§5，本文件的主定理）。
     每条反驳 `π` 的 `clausesOf π` 里都有一条**宽度恰为 `n` 的鸽子公理**
     （`exists_pigeonClause_mem_clausesOf`：`ValidFrom` 的第一步左父句 ∈ `php n`，且带
     正 pivot，故按 `mem_php_cases` 必是鸽子子句）。而

       `clauseWidth (restrictClause ρ (pigeonClause n p))`
         `= #{h < n | ρ (phpVar p h) = none}`（`restrictClause_pigeon`，精确等式）,

     对 `PinOnlyTrueOn` 的 ρ，`ρ (phpVar p h) ≠ none` 只能是 `some true`，那个洞就被 `p`
     占掉、不进 `hs`。于是「这条鸽子子句压窄到 `< W`」蕴含 `hs.length < W`
     （`hs_length_lt_of_narrow_pigeon`，`W` 任意）。取 `W = n/4` 就与 (b) 的
     `n/4 ≤ hs.length` 直接冲突：`no_joint_of_refutation`。

     因此任务书设想的「先证存在、再用宽度下界撞出 False」在这一口径下**不可能**：
     存在性本身与「π 是反驳」不相容。（同一结论也由 `HakenAssembly.no_narrow_of_resproof`
     给出：`no_joint_of_refutation_assembly`，两条独立的路。）

  ## 1. 这不是「Haken 证完了」

  * 本文件**没有** size 下界。§2 的 (a) 是条件式，条件是比 `2^(n/8)` 小得多的阈值；
    §4 的计数只是在同一个 ρ 上算 `hs`/`ps` 的长度；§5 是**否定**结果（联合事件为空），
    它说明单发版这条路（全空间 + 均匀计数 + 宽度阈值 `n/4`）走不通，而不是把 Haken 补完了。
  * 真正的出路（本文件不声称）是把 (a) 的口径从「π 的每条子句」换成「**残余公式**的
    每条子句」：Haken 原论证先把整只鸽子钉掉（它的子句消失），再对残余 `php_{n'}` 说宽度；
    本仓库的 `restrictClause ρ c < W` 没有「子句已消失」这一态，故把宽度 `n` 的鸽子公理
    也算进来，才出现 §5 的互斥。需要的新件是 (i) 「被杀子句不计宽度」的宽度口径
    （`HakenWidthWFix` / `clausesOfW` 那条线），(ii) Chernoff 型单句尾界，(iii) 非均匀族
    （按 `HakenIterate` 的 `μ` 下降选族）——三者缺一不可。
  * 零 `sorry` / 零 `admit` / 零新增 `axiom`。只读 import：任务书点名的
    `HakenOneShotCount` / `HakenTrans` / `HakenMeasure` / `PHPRestrictEmbed`，外加
    `HakenAssembly`（第 3 步点名要接的宽度下界就在那里），只写本文件。
-/
import PvsNP.HakenOneShotCount
import PvsNP.HakenTrans
import PvsNP.HakenMeasure
import PvsNP.PHPRestrictEmbed
import PvsNP.HakenAssembly

set_option linter.unusedVariables false

namespace PvsNP.HakenOneShotJoint

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.ResolutionWidth (clauseWidth stepWidth)
open PvsNP.ResolutionRestriction (restrictClause)
open PvsNP.PHPRestrictBridge
  (hs ps occupied pinnedInRange pinned_eq_true mem_hs mem_ps PinOnlyTrueOn
   hs_nodup ps_nodup)
open PvsNP.HakenMeasure (clausesOf)

variable {n : ℕ}

/-! ## §1 窗口：`n/4 ≤ vOf n` -/

/-- `vOf n = (n+1)^2 ≥ n`（`(n+1)^2` 至少是 `n+1 ≥ n`）。 -/
theorem le_vOf (n : ℕ) : n ≤ PvsNP.HakenEncode.vOf n := by
  have h1 : n ≤ n + 1 := Nat.le_succ n
  have h2 : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) (n + 1)
  exact le_trans h1 h2

/-- (a) 的阈值 `W = n/4` 落在窗口内。 -/
theorem W4_le_vOf (n : ℕ) : n / 4 ≤ PvsNP.HakenEncode.vOf n :=
  le_trans (Nat.div_le_self n 4) (le_vOf n)

/-! ## §2 (a)：一次限制把所有子句压窄（阈值 `3·|π|·C(n,n/4) < 3^(n/4)`）

  这一节只是把 `HakenOneShotCount.exists_all_narrow_choose` 在 `W = n/4` 处实例化。
  它给的是**正确阈值**下的结论；`2^(n/8)` 不够，见 §3。 -/

/-- **(a) 的机检版**：若 `3·|π|·C(n,n/4) < 3^(n/4)`，则全空间里存在一条 ρ 使
    `π` 的每条子句限制后宽 `< n/4`。 -/
theorem exists_narrow_W4 {π : ResProof}
    (hin : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < PvsNP.HakenEncode.vOf n)
    (hkn : ∀ c ∈ clausesOf π, clauseWidth c ≤ n)
    (hsize : 3 * π.length * Nat.choose n (n / 4) < 3 ^ (n / 4)) :
    ∃ i : Fin (3 ^ PvsNP.HakenEncode.vOf n), ∀ c ∈ clausesOf π,
      clauseWidth (restrictClause (PvsNP.HakenWideSetCount.rhoOf n i) c) < n / 4 :=
  PvsNP.HakenOneShotCount.exists_all_narrow_choose (n := n) (W := n / 4)
    (W4_le_vOf n) hin hkn hsize

/-- 同一件事的「子句数」口径：`#clausesOf π · C(n,n/4) · 3^(v - n/4) < 3^v`。 -/
theorem exists_narrow_W4_clauses {π : ResProof}
    (hin : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < PvsNP.HakenEncode.vOf n)
    (hkn : ∀ c ∈ clausesOf π, clauseWidth c ≤ n)
    (hsize : (clausesOf π).length * (Nat.choose n (n / 4)
      * 3 ^ (PvsNP.HakenEncode.vOf n - n / 4)) < 3 ^ (PvsNP.HakenEncode.vOf n)) :
    ∃ i : Fin (3 ^ PvsNP.HakenEncode.vOf n), ∀ c ∈ clausesOf π,
      clauseWidth (restrictClause (PvsNP.HakenWideSetCount.rhoOf n i) c) < n / 4 :=
  PvsNP.HakenOneShotCount.exists_all_narrow_clauses (n := n) (W := n / 4) hin hkn hsize

/-! ## §3 `2^(n/8)` 不够（机检反例）

  `n = 8, 12, 16` 处 `3·2^(n/8)·C(n,n/4) ≥ 3^(n/4)`，故 §2 的阈值与 `2^(n/8)` 不衔接：
  `n=8` 时阈值允许 `|π| < 3/28 < 1`，而 `2^(n/8) = 2`。 -/

/-- `n = 8`：`3·2·C(8,2) = 168 ≥ 9 = 3^2`，`|π| < 2` 不足以触发 (a)。 -/
theorem eighth_insufficient_n8 :
    ¬ (3 * 2 ^ (8 / 8) * Nat.choose 8 (8 / 4) < 3 ^ (8 / 4)) := by decide

/-- `n = 12`：`3·2·C(12,3) = 1320 ≥ 27 = 3^3`。 -/
theorem eighth_insufficient_n12 :
    ¬ (3 * 2 ^ (12 / 8) * Nat.choose 12 (12 / 4) < 3 ^ (12 / 4)) := by decide

/-- `n = 16`：`3·4·C(16,4) = 21840 ≥ 81 = 3^4`。 -/
theorem eighth_insufficient_n16 :
    ¬ (3 * 2 ^ (16 / 8) * Nat.choose 16 (16 / 4) < 3 ^ (16 / 4)) := by decide

/-- `n = 8` 处真阈值连 `|π| = 1` 都不许（`3·1·28 = 84 > 9`）。 -/
theorem no_positive_size_n8 : ¬ (3 * 1 * Nat.choose 8 2 < 3 ^ 2) := by decide

/-- `n = 12` 处同理（`3·1·220 = 660 > 27`）。 -/
theorem no_positive_size_n12 : ¬ (3 * 1 * Nat.choose 12 3 < 3 ^ 3) := by decide

/-- **与「反驳至少 3 步」直接冲突**：`php 8` 的任何反驳都满足不了 §2 的阈值假设。 -/
theorem W4_hypothesis_impossible_n8 {π : ResProof} (h : IsRefutation π (php 8)) :
    ¬ (3 * π.length * Nat.choose 8 (8 / 4) < 3 ^ (8 / 4)) := by
  intro hlt
  have h3 := php_refutation_length_ge_three (n := 8) (by norm_num) h
  have hm := Nat.mul_le_mul_right (Nat.choose 8 2) (Nat.mul_le_mul_left 3 h3)
  have hmm : 3 * 3 * Nat.choose 8 2 ≤ 3 * π.length * Nat.choose 8 2 := by
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hm
  have hc : Nat.choose 8 2 = 28 := by decide
  rw [hc] at hlt hmm
  have hbase : (3 : ℕ) ^ 2 < 3 * 3 * 28 := by norm_num
  omega

/-! ## §4 (b)：残余存活的长度账（`hs` / `ps` / 被钉 / 被占）

  这一节是任务书 (b) 的「每只鸽子被钉 / 每个洞被占」计数，写成三条精确的账
  + 一条单射比较。全部对任意 `Partial` 成立（只要盒内只赋真、洞注入）。 -/

/-- 过滤长度互补：`#q + #(!q) = n`。 -/
theorem filter_len_add (l : List ℕ) (q : ℕ → Bool) :
    (l.filter q).length + (l.filter (fun x => !q x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      cases hq : q a with
      | true => simp [hq] at *; omega
      | false => simp [hq] at *; omega

/-- **(b) 第一条账**：`#可用洞 + #被占洞 = n`（`hs` 是 `range n` 里没被占的）。 -/
theorem hs_length_add_occupied (ρ : PvsNP.Partial) (n : ℕ) :
    (hs ρ n).length
      + ((List.range n).filter (fun h => occupied ρ n h = true)).length = n := by
  have := filter_len_add (List.range n) (fun h => occupied ρ n h)
  simpa [hs, Nat.add_comm] using this

/-- **(b) 第二条账**：`#存活鸽子 + #被钉鸽子 = n+1`。 -/
theorem ps_length_add_pinned (ρ : PvsNP.Partial) (n : ℕ) :
    (ps ρ n).length
      + ((List.range (n + 1)).filter (fun p => pinnedInRange ρ n p = true)).length
        = n + 1 := by
  have := filter_len_add (List.range (n + 1)) (fun p => pinnedInRange ρ n p)
  simpa [ps, Nat.add_comm] using this

/-- **(b) 的单射比较**：`PinInjective` ⇒ `#被钉 ≤ #被占`
    （把每只被钉鸽子送到它占的那个洞；两条钉子同洞会撞上单射性）。 -/
theorem card_pinned_le_card_occupied {ρ : PvsNP.Partial}
    (hpin : PinOnlyTrueOn ρ n) (hinj : PvsNP.HakenWidthInjective.PinInjective ρ n) :
    ((List.range (n + 1)).filter (fun p => pinnedInRange ρ n p = true)).length
      ≤ ((List.range n).filter (fun h => occupied ρ n h = true)).length := by
  classical
  set P := (List.range (n + 1)).filter (fun p => pinnedInRange ρ n p = true) with hP
  set Q := (List.range n).filter (fun h => occupied ρ n h = true) with hQ
  have hex : ∀ p ∈ P, ∃ h, h < n ∧ ρ (phpVar p h) = some true := by
    intro p hp
    obtain ⟨-, hpin'⟩ := List.mem_filter.mp hp
    obtain ⟨h, hh, hpt⟩ := List.any_eq_true.mp hpin'
    exact ⟨h, List.mem_range.mp hh, pinned_eq_true.mp hpt⟩
  let F : ℕ → ℕ := fun p => if hp : p ∈ P then Classical.choose (hex p hp) else 0
  have hF : ∀ p (hp : p ∈ P), F p = Classical.choose (hex p hp) := by
    intro p hp; simp [F, hp]
  have hFmem : ∀ p (hp : p ∈ P), ρ (phpVar p (F p)) = some true ∧ F p < n := by
    intro p hp
    rw [hF p hp]
    exact ⟨(Classical.choose_spec (hex p hp)).2, (Classical.choose_spec (hex p hp)).1⟩
  have hmaps : Set.MapsTo F ↑P.toFinset ↑Q.toFinset := by
    intro p hp
    rw [Finset.mem_coe, List.mem_toFinset] at hp ⊢
    have hp1 : p < n + 1 := List.mem_range.mp (List.mem_filter.mp hp).1
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (hFmem p hp).2,
      List.any_eq_true.mpr ⟨p, List.mem_range.mpr hp1, pinned_eq_true.mpr (hFmem p hp).1⟩⟩
  have hinjF : Set.InjOn F ↑P.toFinset := by
    intro p hp q hq he
    rw [Finset.mem_coe, List.mem_toFinset] at hp hq
    have hp1 : p < n + 1 := List.mem_range.mp (List.mem_filter.mp hp).1
    have hq1 : q < n + 1 := List.mem_range.mp (List.mem_filter.mp hq).1
    have h1 := (hFmem p hp).1
    have h2 := (hFmem p hp).2
    have h3 := (hFmem q hq).1
    rw [← he] at h3
    exact hinj p q (F p) hp1 hq1 h2 h1 h3
  have hcard := Finset.card_le_card_of_injOn F hmaps hinjF
  rwa [List.toFinset_card_of_nodup (List.nodup_range.filter _),
       List.toFinset_card_of_nodup (List.nodup_range.filter _)] at hcard

/-- (b) 加上两条账的合并版：`#可用洞 ≤ n - #被钉`。 -/
theorem hs_length_le_n_sub_pinned {ρ : PvsNP.Partial}
    (hpin : PinOnlyTrueOn ρ n) (hinj : PvsNP.HakenWidthInjective.PinInjective ρ n) :
    (hs ρ n).length
      ≤ n - ((List.range (n + 1)).filter (fun p => pinnedInRange ρ n p = true)).length := by
  have h1 := card_pinned_le_card_occupied hpin hinj
  have h2 := hs_length_add_occupied ρ n
  omega

/-- **(b) 的推论**：若 `n/4 ≤ #可用洞`，则 `#被钉 ≤ n - n/4`（`n = 4k` 时是 `3n/4`）。 -/
theorem joint_pinned_ledger {π : ResProof} {ρ : PvsNP.Partial}
    (hpin : PinOnlyTrueOn ρ n) (hinj : PvsNP.HakenWidthInjective.PinInjective ρ n)
    (hhs : n / 4 ≤ (hs ρ n).length) :
    ((List.range (n + 1)).filter (fun p => pinnedInRange ρ n p = true)).length
      ≤ n - n / 4 := by
  have h1 := card_pinned_le_card_occupied hpin hinj
  have h2 := hs_length_add_occupied ρ n
  omega

/-- **(b) 的两个分量在 `n = 4k` 时等价**：`n/4 ≤ #可用洞 ⇒ n/4+1 ≤ #存活鸽子`。 -/
theorem joint_ps_of_hs {k : ℕ} (hn : n = 4 * k) {ρ : PvsNP.Partial}
    (hpin : PinOnlyTrueOn ρ n) (hinj : PvsNP.HakenWidthInjective.PinInjective ρ n)
    (hhs : n / 4 ≤ (hs ρ n).length) : n / 4 + 1 ≤ (ps ρ n).length := by
  have h1 := card_pinned_le_card_occupied hpin hinj
  have h2 := hs_length_add_occupied ρ n
  have h3 := ps_length_add_pinned ρ n
  omega

/-! ## §5 主定理：(a) 与 (b) 互斥

  一条反驳必含宽度 `n` 的鸽子公理；压窄它需要把该鸽子的 `> 3n/4` 个洞赋 `some true`，
  这些洞随即被占，`hs` 就掉到 `n/4` 以下。于是 (a)+(b) 对反驳**不可能**同时成立。 -/

/-- **每条反驳都有鸽子公理在 `clausesOf` 里**：
    `ValidFrom` 的第一步左父句是 `php n` 的公理且含正 pivot，故是鸽子子句。 -/
theorem exists_pigeonClause_mem_clausesOf {π : ResProof}
    (href : IsRefutation π (php n)) :
    ∃ p, p < n + 1 ∧ pigeonClause n p ∈ clausesOf π := by
  obtain ⟨hv, hlast⟩ := href
  cases π with
  | nil => simp [ResProof.lastOut] at hlast
  | cons s rest =>
      simp only [ValidFrom] at hv
      obtain ⟨hleg, hl, -, -⟩ := hv
      have hmem : s.left ∈ clausesOf (s :: rest) :=
        (PvsNP.HakenIterate.mem_clausesOf (s := s) (π := s :: rest) (by simp)).1
      rcases PvsNP.ResolutionWidth.mem_php_cases hl with ⟨p, hp, hpc⟩ | ⟨a, b, h, -, -, -, hcl⟩
      · exact ⟨p, hp, hpc ▸ hmem⟩
      · exfalso
        have hpiv : (s.pivot, true) ∈ s.left := hleg.1
        rw [hcl] at hpiv
        simp [holeClause] at hpiv

/-- `(l.map f).filter q = (l.filter (q ∘ f)).map f`。 -/
theorem map_filter_map_eq {α β : Type*} (l : List α) (f : α → β) (q : β → Bool) :
    (l.map f).filter q = (l.filter (fun x => q (f x))).map f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      by_cases h : q (f a) = true
      · simp [h, ih]
      · simp [h, ih]

/-- `isNone` 过滤与 `= none` 过滤一致。 -/
theorem filter_isNone_eq (ρ : PvsNP.Partial) (n p : ℕ) :
    ((List.range n).filter (fun h => (ρ (phpVar p h)).isNone))
      = (List.range n).filter (fun h => ρ (phpVar p h) = none) := by
  apply List.filter_congr
  intro h _
  cases hv : ρ (phpVar p h) <;> rfl

/-- **限制鸽子子句后的精确形状**：只留 `ρ = none` 的那些洞。 -/
theorem restrictClause_pigeon (ρ : PvsNP.Partial) (n p : ℕ) :
    restrictClause ρ (pigeonClause n p)
      = ((List.range n).filter (fun h => ρ (phpVar p h) = none)).map
          (fun h => (phpVar p h, true)) := by
  show ((List.range n).map (fun h => (phpVar p h, true))).filter
      (fun l => (ρ l.1).isNone) = _
  rw [map_filter_map_eq, filter_isNone_eq]

/-- **(a) 打死 (b) 的单点引理**：若一条鸽子子句限制后宽 `< W`，则 `#可用洞 < W`。

    证明：压窄这只鸽子意味着它的 `n` 个洞里「`ρ = none`」的至多 `W-1` 个；其余每个洞
    在 `PinOnlyTrueOn` 下只能读 `some true`，即该洞被这只鸽子占掉、不进 `hs`。 -/
theorem hs_length_lt_of_narrow_pigeon {ρ : PvsNP.Partial} {p W : ℕ}
    (hpin : PinOnlyTrueOn ρ n) (hp : p < n + 1)
    (hnarrow : clauseWidth (restrictClause ρ (pigeonClause n p)) < W) :
    (hs ρ n).length < W := by
  classical
  have hwidth : clauseWidth (restrictClause ρ (pigeonClause n p))
      = ((List.range n).filter (fun h => ρ (phpVar p h) = none)).length := by
    rw [restrictClause_pigeon]
    exact PvsNP.PHPRestrictBridge.clauseWidth_posMap _
      (List.nodup_range.filter _) p
  have hsub : (hs ρ n) ⊆ (List.range n).filter (fun h => ρ (phpVar p h) = none) := by
    intro h hh
    obtain ⟨hlt, hocc⟩ := mem_hs.mp hh
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hlt, ?_⟩
    by_contra hne
    have htrue : ρ (phpVar p h) = some true := by
      cases hv : ρ (phpVar p h) with
      | none => exact absurd (by simp [hv]) hne
      | some b => cases b with
        | true => rfl
        | false => exact absurd hv (hpin p h hp hlt)
    have hoccup : occupied ρ n h = true :=
      List.any_eq_true.mpr ⟨p, List.mem_range.mpr hp, pinned_eq_true.mpr htrue⟩
    rw [hocc] at hoccup
    exact Bool.noConfusion hoccup
  have hlen : (hs ρ n).length
      ≤ ((List.range n).filter (fun h => ρ (phpVar p h) = none)).length := by
    have h1 := Finset.card_le_card (s := (hs ρ n).toFinset)
      (t := ((List.range n).filter (fun h => ρ (phpVar p h) = none)).toFinset)
      (fun x hx => by
        rw [List.mem_toFinset] at hx ⊢
        exact hsub hx)
    rwa [List.toFinset_card_of_nodup (hs_nodup ρ n),
         List.toFinset_card_of_nodup (List.nodup_range.filter _)] at h1
  omega

/-- **联合事件**（任务书 (a)+(b) 的形式化）：全窄 + `hs` 至少 `n/4` + `ps` 至少 `n/4+1`。 -/
def Joint (n : ℕ) (π : ResProof) (ρ : PvsNP.Partial) : Prop :=
  (∀ c ∈ clausesOf π, clauseWidth (restrictClause ρ c) < n / 4) ∧
    n / 4 ≤ (hs ρ n).length ∧ n / 4 + 1 ≤ (ps ρ n).length

/-- **主定理（自足版）**：`π` 是 `php n` 的反驳、`ρ` 盒内只赋真、且联合事件成立 ⇒ `False`。
    证法：反驳里必有一条鸽子公理被 `ρ` 压窄到 `< n/4`，于是 `hs < n/4`，与 (b) 冲突。 -/
theorem no_joint_of_refutation {π : ResProof} {ρ : PvsNP.Partial}
    (hpin : PinOnlyTrueOn ρ n) (href : IsRefutation π (php n))
    (hjoint : Joint n π ρ) : False := by
  obtain ⟨hnarrow, hhs, -⟩ := hjoint
  obtain ⟨p, hp, hpc⟩ := exists_pigeonClause_mem_clausesOf href
  have := hs_length_lt_of_narrow_pigeon (n := n) (W := n / 4) hpin hp (hnarrow _ hpc)
  omega

/-- **主定理（装配版）**：同一件事接 `HakenAssembly.no_narrow_of_resproof`
    （残余公式宽 `≥ k = |hs|`，与逐句窄 `< k` 对撞）。独立于上面那条的证法。 -/
theorem no_joint_of_refutation_assembly {π : ResProof} {ρ : PvsNP.Partial}
    (hpin : PinOnlyTrueOn ρ n) (hinj : PvsNP.HakenWidthInjective.PinInjective ρ n)
    (hk : (hs ρ n).length = n / 4) (href : IsRefutation π (php n))
    (hnarrow : ∀ c ∈ clausesOf π, clauseWidth (restrictClause ρ c) < n / 4) : False :=
  PvsNP.HakenAssembly.no_narrow_of_resproof (n := n) (k := n / 4) hpin hinj hk href hnarrow

/-! ## §6 非空真：界面有实例，但只能是「非反驳」

  `n = 4`、`π = []`、`ρ4` 把鸽子 `i` 钉在洞 `i`（`i = 0,1,2`）：`hs = [3]`、`ps = [3,4]`，
  即 `n/4 = 1` 个洞、`n/4+1 = 2` 只鸽子存活 —— 联合事件对**空证明**成立。
  再由主定理立刻得到「空证明不是 `php 4` 的反驳」，两条定理互相咬合。 -/

/-- 见证限制：三只鸽子钉在三个不同的洞上。 -/
def ρ4 : PvsNP.Partial := fun v =>
  if v = phpVar 0 0 ∨ v = phpVar 1 1 ∨ v = phpVar 2 2 then some true else none

theorem ρ4_true {v : ℕ} (h : ρ4 v = some true) :
    v = phpVar 0 0 ∨ v = phpVar 1 1 ∨ v = phpVar 2 2 := by
  unfold ρ4 at h
  by_cases c : v = phpVar 0 0 ∨ v = phpVar 1 1 ∨ v = phpVar 2 2
  · exact c
  · simp [c] at h

theorem ρ4_pin : PinOnlyTrueOn ρ4 4 := by
  intro p h hp hh
  unfold ρ4
  split <;> simp

theorem ρ4_inj : PvsNP.HakenWidthInjective.PinInjective ρ4 4 := by
  intro p q h hp hq hh h1 h2
  rcases ρ4_true h1 with e1 | e1 | e1 <;> rcases ρ4_true h2 with e2 | e2 | e2
  · exact (phpVar_inj (e1.trans e2.symm)).1
  · exfalso; have a := (phpVar_inj e1).2; have b := (phpVar_inj e2).2; omega
  · exfalso; have a := (phpVar_inj e1).2; have b := (phpVar_inj e2).2; omega
  · exfalso; have a := (phpVar_inj e1).2; have b := (phpVar_inj e2).2; omega
  · exact (phpVar_inj (e1.trans e2.symm)).1
  · exfalso; have a := (phpVar_inj e1).2; have b := (phpVar_inj e2).2; omega
  · exfalso; have a := (phpVar_inj e1).2; have b := (phpVar_inj e2).2; omega
  · exfalso; have a := (phpVar_inj e1).2; have b := (phpVar_inj e2).2; omega
  · exact (phpVar_inj (e1.trans e2.symm)).1

/-- `n = 4` 的读数：1 个可用洞、2 只存活鸽子（`n/4 = 1`）。 -/
theorem ρ4_hs : (hs ρ4 4).length = 1 := by decide
theorem ρ4_ps : (ps ρ4 4).length = 2 := by decide

/-- **联合事件的非空实例**（`π = []`，故 (a) 空真）。 -/
theorem joint_empty_witness : Joint 4 [] ρ4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    simp [clausesOf] at hc
  · decide
  · decide

/-- **咬合检**：同一个 `ρ4` 配 `π = []` 满足联合事件，故 `[]` 不是 `php 4` 的反驳。 -/
theorem empty_not_refutation_php4 : ¬ IsRefutation [] (php 4) :=
  fun href => no_joint_of_refutation (n := 4) ρ4_pin href joint_empty_witness

/-! ## §7 `#eval` 实测（阈值表） -/

-- (n, n/4, 3^(n/4), 3·C(n,n/4))：只要 `3·|π|·C < 3^(n/4)`，即 `2^W` 一侧远小于 `C` 一侧。
#eval List.map (fun n => (n, n / 4, 3 ^ (n / 4), 3 * Nat.choose n (n / 4)))
  [4, 8, 12, 16, 20]

-- 允许的 |π| 上界（有理数）：n=4 是 1/4，n=8 是 3/28，n=12 是 9/220，n=16 是 27/1820。
#eval List.map (fun n => ((3 ^ (n / 4) : ℚ) / (3 * Nat.choose n (n / 4)))) [4, 8, 12, 16]

-- 与 `2^(n/8)` 的比值：n≥8 时都 > 1（阈值比 `2^(n/8)` 严得多，且随 n 指数下降）。
#eval List.map (fun n =>
    (2 ^ (n / 8) : ℚ) / ((3 ^ (n / 4) : ℚ) / (3 * Nat.choose n (n / 4)))) [8, 12, 16, 20]

-- 见证的读数：`hs = 1 = 4/4`，`ps = 2 = 4/4 + 1`。
#eval ((hs ρ4 4).length, (ps ρ4 4).length, 4 / 4)

end PvsNP.HakenOneShotJoint
