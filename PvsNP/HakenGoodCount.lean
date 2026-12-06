/-
  PvsNP/HakenGoodCount.lean — 修正定义后的「好限制」计数：下界、坏集上界、union bound 阈值

  `HakenGoodRestrict` 把「好限制」收紧成 `GoodStep n ρ`（`mu n ρ = n` ∧ `noDoubleTrue` ∧
  `PhpEmbeds`，即残差逐字嵌入 `php (n-1)`），但只证了一条显式见证 `goodRho n`。
  本文件补三件事：

  1. **#good 下界（显式单射）**：参数族 `mkRho n g`（`g : Fin n → Option Bool` 为最后一只
     鸽子在各洞上的取值，`∃ h, g h = some true`）逐条是 `GoodStep`，且 `mkRho n` 单射。
     故 #good ≥ `3^n - 2^n`（`n = 8` → 6305，`n = 12` → 527345）。

  2. **坏集（好族内部）**：宽 `w` 的子句 `C` 上
       * `bad1`：赋值 `q > w/2 = 2·(1/4)·w`（`p = 1/4` 口径）；
       * `bad2`：限制后宽 `≥ r`。
     我们取的好族 `mkRho` 在 `p < n` 的鸽子上把洞 `n-1` 钉假、其余不赋（`PhpEmbeds`
     要的正是这种残差），故这些鸽子句限制后宽恒为 `n-1`；于是 `r ≤ n-1` 时 `bad2` 是
     **整个好族**：`|bad2| = #good`。

  3. **union bound / 阈值**：`3·|π|·(B1+B2) < #good` ⇒ 存在好限制同时 `2q ≤ w` 且
     限制后宽 `< r`。但 `B2 ≥ #good`，故阈值 `#good/(3(B1+B2)) ≤ 1/3`：**这条也不够**。
     `n = 8`：`3·1·(B1+B2) ≥ 18915 > 6305`；`n = 12`：`≥ 1582035 > 527345`。
     仅 `bad1`（最后一只鸽子自句，宽 `n`）的 `#eval` 读数也够：`n = 8` 是 4771
     （`3·4771 = 14313 > 6305`），`n = 12` 是 435406（`3·435406 = 1306218 > 527345`）。

  ## 诚实条款
  * 没有 Haken size 下界；也没有把不可满足的 union bound 前提包装成定理——
    `threshold_lt_one` 写的是「前件不成立」。
  * 「#good 下界」形状是 `3^n - 2^n`（`c^n`，`c` 趋近 3），**不是** `c^(n+1)`：不凑指数。
  * `bad1` 对一般子句只给普适上界 `|bad1| ≤ #good`；对 `p < n` 的鸽子句 `bad1` 为空
    （宽 `n`、只赋 1 个变元）；自句的精确计数只作 `#eval` 读数（不引入 native 公理）。
  * 阈值结论依赖「证明用到一条 `p < n` 的鸽子句」（`hmem`），对 `php n` 的可反驳性
    本身未作形式化。零 `sorry` / 零新增 `axiom`；只读 import 两个既有模块。
-/
import PvsNP.HakenGoodRestrict
import PvsNP.HakenTailBound
import Mathlib.Tactic

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

namespace PvsNP.HakenGoodCount

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.HakenMeasure (mu pinned alive mem_alive Partial clausesOf clausesOf_length)
open PvsNP.ResolutionRestriction (ClauseKilled restrictClause mem_restrictCNF)
open PvsNP.ResolutionWidth (clauseWidth clauseVars mem_php_cases pigeonClause_width)
open PvsNP.HakenGoodRestrict
  (GoodStep PhpEmbeds noDoubleTrue goodRho goodRho_true_iff goodRho_none)

variable {n : ℕ}

/-! ## §1 参数化好限制 `mkRho`：与 `goodRho` 只在最后一只鸽子上不同 -/

/-- 参数化限制：
    * 最后一只鸽子 `p = n`：洞 `h < n` 上取 `g ⟨h⟩`（可以真/假/未定），`h ≥ n` 不赋；
    * 其余鸽子 `p ≠ n`：与 `goodRho n` 完全一致（洞 `n-1` 钉假，其余不赋）。
    于是 `g` 只改变「最后一只鸽子」，前 `n` 只鸽子的残差结构一字不动。 -/
def mkRho (n : ℕ) (g : Fin n → Option Bool) : Partial :=
  fun v =>
    let p := (Nat.unpair v).1
    let h := (Nat.unpair v).2
    if p = n then (if hh : h < n then g ⟨h, hh⟩ else none)
    else goodRho n v

theorem mkRho_eq_goodRho (g : Fin n → Option Bool) {p h : ℕ} (hp : p ≠ n) :
    mkRho n g (phpVar p h) = goodRho n (phpVar p h) := by
  simp only [mkRho, phpVar, Nat.unpair_pair]
  simp [hp]

theorem mkRho_last (g : Fin n → Option Bool) {h : ℕ} (hh : h < n) :
    mkRho n g (phpVar n h) = g ⟨h, hh⟩ := by
  simp only [mkRho, phpVar, Nat.unpair_pair]
  simp [hh]

theorem mkRho_last_none (g : Fin n → Option Bool) {h : ℕ} (hh : n ≤ h) :
    mkRho n g (phpVar n h) = none := by
  simp only [mkRho, phpVar, Nat.unpair_pair]
  simp [not_lt.mpr hh]

/-- `mkRho` 取 `some true` 的必要条件：鸽子必须是最后一只。 -/
theorem mkRho_true_iff (g : Fin n → Option Bool) (hn : 1 ≤ n) {p h : ℕ} :
    mkRho n g (phpVar p h) = some true ↔ p = n ∧ ∃ hh : h < n, g ⟨h, hh⟩ = some true := by
  by_cases hp : p = n
  · rw [hp]
    by_cases hh : h < n
    · rw [mkRho_last g hh]; simp [hh]
    · rw [mkRho_last_none g (Nat.le_of_not_lt hh)]; simp [hh]
  · rw [mkRho_eq_goodRho g hp, goodRho_true_iff hn]; simp [hp]

theorem mkRho_pinned_iff (g : Fin n → Option Bool) (hn : 1 ≤ n) (p : ℕ) :
    pinned n (mkRho n g) p ↔ p = n ∧ ∃ h : Fin n, g h = some true := by
  constructor
  · rintro ⟨h, hh, hv⟩
    obtain ⟨rfl, hlt, hg⟩ := (mkRho_true_iff g hn).mp hv
    exact ⟨rfl, ⟨⟨h, hlt⟩, hg⟩⟩
  · rintro ⟨rfl, ⟨h, hg⟩⟩
    exact ⟨h.1, h.2, (mkRho_true_iff g hn).mpr ⟨rfl, h.2, hg⟩⟩

/-- 存活鸽子 = 除最后一只外的全部（当 `g` 至少钉真一个洞）。 -/
theorem mkRho_alive (g : Fin n → Option Bool) (hn : 1 ≤ n)
    (hg : ∃ h : Fin n, g h = some true) :
    alive n (mkRho n g) = (Finset.range (n + 1)).erase n := by
  ext p
  rw [mem_alive, Finset.mem_erase, Finset.mem_range]
  constructor
  · rintro ⟨hp, hnp⟩
    refine ⟨?_, hp⟩
    intro hpn
    rw [hpn] at hnp
    exact hnp ((mkRho_pinned_iff g hn n).mpr ⟨rfl, hg⟩)
  · rintro ⟨hne, hp⟩
    refine ⟨hp, ?_⟩
    intro hpin
    exact hne ((mkRho_pinned_iff g hn p).mp hpin).1

theorem mkRho_mu (g : Fin n → Option Bool) (hn : 1 ≤ n)
    (hg : ∃ h : Fin n, g h = some true) : mu n (mkRho n g) = n := by
  unfold mu
  rw [mkRho_alive g hn hg,
    Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
  omega

theorem mkRho_noDouble (g : Fin n → Option Bool) (hn : 1 ≤ n) :
    noDoubleTrue n (mkRho n g) := by
  intro h _ p q _ _ hv1 hv2
  rw [(mkRho_true_iff g hn).mp hv1 |>.1, (mkRho_true_iff g hn).mp hv2 |>.1]

/-! ### §1.1 `restrictClause` 只在子句变元的取值上依赖限制 -/

theorem restrictClause_congr {ρ ρ' : Partial} {c : Clause}
    (h : ∀ l ∈ c, ρ l.1 = ρ' l.1) : restrictClause ρ c = restrictClause ρ' c := by
  unfold restrictClause
  apply List.filter_congr
  intro l hl
  rw [h l hl]

theorem restrictClause_pigeon_mkRho (g : Fin n → Option Bool) {p : ℕ} (hp : p ≠ n) :
    restrictClause (mkRho n g) (pigeonClause n p)
      = restrictClause (goodRho n) (pigeonClause n p) := by
  apply restrictClause_congr
  intro l hl
  simp only [pigeonClause, List.mem_map] at hl
  obtain ⟨i, hi, rfl⟩ := hl
  exact mkRho_eq_goodRho g hp

/-- **留鸽句逐字不变**：`p ≠ n` 时 `mkRho` 把它压成 `pigeonClause (n-1) p`。 -/
theorem restrictClause_pigeon_mkRho' (g : Fin n → Option Bool) (hn : 1 ≤ n)
    {p : ℕ} (hp : p ≠ n) :
    restrictClause (mkRho n g) (pigeonClause n p) = pigeonClause (n - 1) p :=
  (restrictClause_pigeon_mkRho g hp).trans
    (PvsNP.HakenGoodRestrict.restrictClause_pigeon_goodRho hn hp)

theorem restrictClause_hole_mkRho (g : Fin n → Option Bool) {a b h : ℕ}
    (ha : a ≠ n) (hb : b ≠ n) :
    restrictClause (mkRho n g) (holeClause a b h)
      = restrictClause (goodRho n) (holeClause a b h) := by
  apply restrictClause_congr
  intro l hl
  simp only [holeClause, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl
  · exact mkRho_eq_goodRho g ha
  · exact mkRho_eq_goodRho g hb

theorem restrictClause_hole_mkRho' (g : Fin n → Option Bool) {a b h : ℕ}
    (ha : a ≠ n) (hb : b ≠ n) (hh : h ≠ n - 1) :
    restrictClause (mkRho n g) (holeClause a b h) = holeClause a b h :=
  (restrictClause_hole_mkRho g ha hb).trans
    (PvsNP.HakenGoodRestrict.restrictClause_hole_goodRho ha hb hh)

theorem pigeon_mkRho_notKilled (g : Fin n → Option Bool) (hn : 2 ≤ n) {p : ℕ}
    (hp : p ≠ n) : ¬ ClauseKilled (mkRho n g) (pigeonClause n p) := by
  rintro ⟨l, hl, hv⟩
  simp only [pigeonClause, List.mem_map] at hl
  obtain ⟨i, hi, rfl⟩ := hl
  exact hp ((mkRho_true_iff g (by omega)).mp hv).1

theorem hole_mkRho_notKilled (g : Fin n → Option Bool) {a b h : ℕ}
    (ha : a ≠ n) (hb : b ≠ n) (hh : h ≠ n - 1) :
    ¬ ClauseKilled (mkRho n g) (holeClause a b h) := by
  rintro ⟨l, hl, hv⟩
  simp only [holeClause, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl
  · rw [mkRho_eq_goodRho g ha, goodRho_none ha hh] at hv
    exact absurd hv (by simp)
  · rw [mkRho_eq_goodRho g hb, goodRho_none hb hh] at hv
    exact absurd hv (by simp)

/-- **残差嵌入 `php (n-1)`**：`mkRho n g` 是结构限制。 -/
theorem mkRho_phpEmbeds (g : Fin n → Option Bool) (hn : 2 ≤ n) : PhpEmbeds n (mkRho n g) := by
  intro c hc
  rw [mem_restrictCNF]
  rcases mem_php_cases hc with ⟨p, hp, rfl⟩ | ⟨a, b, h, hab, hb, hh, rfl⟩
  · have hpn : p ≠ n := by omega
    exact ⟨pigeonClause n p, pigeonClause_mem_php (by omega),
      pigeon_mkRho_notKilled g hn hpn, (restrictClause_pigeon_mkRho' g (by omega) hpn).symm⟩
  · have han : a ≠ n := by omega
    have hbn : b ≠ n := by omega
    have hhn : h ≠ n - 1 := by omega
    exact ⟨holeClause a b h, holeClause_mem_php (by omega) (by omega) hab (by omega),
      hole_mkRho_notKilled g han hbn hhn, (restrictClause_hole_mkRho' g han hbn hhn).symm⟩

theorem mkRho_isGood (g : Fin n → Option Bool) (hn : 2 ≤ n)
    (hg : ∃ h : Fin n, g h = some true) : GoodStep n (mkRho n g) :=
  ⟨mkRho_mu g (by omega) hg, mkRho_noDouble g (by omega), mkRho_phpEmbeds g hn⟩

/-! ## §2 好族与 #good 下界 -/

/-- 参数族：`g : Fin n → Option Bool`，至少一个洞被钉真。 -/
def Fam (n : ℕ) : Finset (Fin n → Option Bool) :=
  Finset.univ.filter (fun g => ∃ h, g h = some true)

/-- 全不钉真的函数（每坐标 `none` 或 `false`）有 `2^n` 个。 -/
theorem card_noTrue (n : ℕ) :
    Fintype.card {g : Fin n → Option Bool // ∀ h, g h ≠ some true} = 2 ^ n := by
  have e : {g : Fin n → Option Bool // ∀ h, g h ≠ some true} ≃
      (Fin n → {v : Option Bool // v ≠ some true}) :=
    { toFun := fun g h => ⟨g.1 h, g.2 h⟩
      invFun := fun p => ⟨fun h => (p h).1, fun h => (p h).2⟩
      left_inv := fun g => by
        apply Subtype.ext
        funext h
        rfl
      right_inv := fun p => by
        funext h
        apply Subtype.ext
        rfl }
  rw [Fintype.card_congr e, Fintype.card_fun]
  have h2 : Fintype.card {v : Option Bool // v ≠ some true} = 2 := by
    rw [Fintype.card_subtype]
    decide
  simp [h2]

/-- 至少钉真一个洞的函数有 `3^n - 2^n` 个（全空间 `3^n` 去掉无真者 `2^n`）。 -/
theorem card_hasTrue (n : ℕ) :
    Fintype.card {g : Fin n → Option Bool // ∃ h, g h = some true} = 3 ^ n - 2 ^ n := by
  have h3 : Fintype.card (Fin n → Option Bool) = 3 ^ n := by
    rw [Fintype.card_fun]
    simp [Fintype.card_option]
  have hcompl := Fintype.card_subtype_compl
    (p := fun g : Fin n → Option Bool => ∀ h, g h ≠ some true)
  rw [h3, card_noTrue] at hcompl
  rw [← hcompl]
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight (fun g => by simp [not_forall])

theorem card_fam (n : ℕ) : (Fam n).card = 3 ^ n - 2 ^ n := by
  rw [Fam]
  rw [← Fintype.card_subtype (fun g : Fin n → Option Bool => ∃ h, g h = some true)]
  exact card_hasTrue n

theorem card_fam_pos {n : ℕ} (hn : 1 ≤ n) : 0 < (Fam n).card := by
  rw [card_fam]
  have h : 2 ^ n < 3 ^ n := Nat.pow_lt_pow_left (by norm_num) (by omega)
  omega

/-- `mkRho n` 单射：在 `phpVar n x` 上取值即可恢复 `g x`。 -/
theorem mkRho_injective (n : ℕ) : Function.Injective (mkRho n) := by
  intro g1 g2 h
  funext x
  have hx := congrFun h (phpVar n x.1)
  rwa [mkRho_last g1 x.2, mkRho_last g2 x.2] at hx

theorem Fam_good {n : ℕ} (hn : 2 ≤ n) : ∀ g ∈ Fam n, GoodStep n (mkRho n g) := by
  intro g hg
  exact mkRho_isGood g hn (Finset.mem_filter.mp hg).2

/-- **#good 下界**：存在 `3^n - 2^n` 个两两不同的参数 `g`，对应的 `mkRho n g`
    全部满足 `GoodStep`；又 `mkRho n` 单射，故这给出同样多的互异好限制。
    （`Partial` 上没有 `DecidableEq`，所以族留在参数域 `Fin n → Option Bool` 上计数。） -/
theorem goodCount_lower {n : ℕ} (hn : 2 ≤ n) :
    ∃ G : Finset (Fin n → Option Bool),
      (∀ g ∈ G, GoodStep n (mkRho n g)) ∧ G.card = 3 ^ n - 2 ^ n :=
  ⟨Fam n, Fam_good hn, card_fam n⟩

/-! ## §3 坏集：两条坏事件在好族内部的计数与上界 -/

/-- 子句 `C` 中被限制赋值的**变元**个数（`q`；`p = 1/4` 时「赋值超过 `2pw`」即 `w < 2q`）。 -/
def assignCount (n : ℕ) (g : Fin n → Option Bool) (C : Clause) : ℕ :=
  ((clauseVars C).filter (fun v => mkRho n g v ≠ none)).card

/-- **坏事件一**（赋值过多）：`w < 2q`，即 `q > w/2 = 2·(1/4)·w`。 -/
def bad1 (n : ℕ) (C : Clause) : Finset (Fin n → Option Bool) :=
  (Fam n).filter (fun g => clauseWidth C < 2 * assignCount n g C)

/-- **坏事件二**（限制后仍宽）：`r ≤ 宽度(限制后的 C)`。 -/
def bad2 (n : ℕ) (C : Clause) (r : ℕ) : Finset (Fin n → Option Bool) :=
  (Fam n).filter (fun g => r ≤ clauseWidth (restrictClause (mkRho n g) C))

/-- 坏集一是好族的子集（故 `|bad1| ≤ #good` 是普适上界）。 -/
theorem bad1_le_fam (n : ℕ) (C : Clause) : (bad1 n C).card ≤ (Fam n).card :=
  Finset.card_filter_le _ _

/-- **非最后一鸽的鸽子句：坏集二是整个好族**（只要 `r ≤ n-1`）。
    原因：这类子句只碰 `p < n` 的变元，`mkRho` 在那些变元上恒把洞 `n-1` 钉假、
    其余不赋，限制后宽度恰为 `n-1`，与 `g` 无关。 -/
theorem bad2_all {n p r : ℕ} (hn : 2 ≤ n) (hp : p < n) (hr : r ≤ n - 1) :
    bad2 n (pigeonClause n p) r = Fam n := by
  apply Finset.filter_true_of_mem
  intro g _
  have hw : clauseWidth (restrictClause (mkRho n g) (pigeonClause n p)) = n - 1 := by
    rw [restrictClause_pigeon_mkRho' g (by omega) (by omega), pigeonClause_width]
  omega

/-- **union bound（有限计数版）**：若 `3·|π|·(B1+B2) < #good`，则存在一条好限制
    使 `π` 的每条子句同时「赋值不超过一半」且「限制后宽 `< r`」。
    纯并集计数，没有任何概率/权重。 -/
theorem union_bound {n : ℕ} (_hn : 2 ≤ n) {π : ResProof} (r B1 B2 : ℕ)
    (hB1 : ∀ C ∈ clausesOf π, (bad1 n C).card ≤ B1)
    (hB2 : ∀ C ∈ clausesOf π, (bad2 n C r).card ≤ B2)
    (hsize : 3 * π.length * (B1 + B2) < (Fam n).card) :
    ∃ g ∈ Fam n, GoodStep n (mkRho n g) ∧ ∀ C ∈ clausesOf π,
      (2 * assignCount n g C ≤ clauseWidth C) ∧
        clauseWidth (restrictClause (mkRho n g) C) < r := by
  classical
  by_contra hcon
  have hbad : ∀ g ∈ Fam n, ∃ C ∈ clausesOf π,
      clauseWidth C < 2 * assignCount n g C ∨
        r ≤ clauseWidth (restrictClause (mkRho n g) C) := by
    intro g hg
    by_contra h
    push Not at h
    exact hcon ⟨g, hg, Fam_good ‹2 ≤ n› g hg, fun C hC => h C hC⟩
  have hcover : Fam n ⊆ (clausesOf π).toFinset.biUnion (fun C => bad1 n C ∪ bad2 n C r) := by
    intro g hg
    obtain ⟨C, hC, hbadC⟩ := hbad g hg
    rw [Finset.mem_biUnion]
    refine ⟨C, List.mem_toFinset.mpr hC, ?_⟩
    rw [Finset.mem_union]
    rcases hbadC with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hg, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hg, h2⟩)
  have hcard : (Fam n).card ≤
      ∑ C ∈ (clausesOf π).toFinset, ((bad1 n C).card + (bad2 n C r).card) := by
    refine le_trans (Finset.card_le_card hcover) ?_
    refine le_trans (Finset.card_biUnion_le (s := (clausesOf π).toFinset)
      (t := fun C => bad1 n C ∪ bad2 n C r)) ?_
    exact Finset.sum_le_sum (fun C _ => Finset.card_union_le _ _)
  have hsum : ∑ C ∈ (clausesOf π).toFinset, ((bad1 n C).card + (bad2 n C r).card)
      ≤ (clausesOf π).toFinset.card * (B1 + B2) := by
    calc ∑ C ∈ (clausesOf π).toFinset, ((bad1 n C).card + (bad2 n C r).card)
        ≤ ∑ C ∈ (clausesOf π).toFinset, (B1 + B2) := by
          apply Finset.sum_le_sum
          intro C hC
          have h1 := hB1 C (List.mem_toFinset.mp hC)
          have h2 := hB2 C (List.mem_toFinset.mp hC)
          omega
      _ = (clausesOf π).toFinset.card * (B1 + B2) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hlen : (clausesOf π).toFinset.card ≤ 3 * π.length := by
    have h1 := List.toFinset_card_le (clausesOf π)
    rw [clausesOf_length] at h1
    exact h1
  have hle : (Fam n).card ≤ 3 * π.length * (B1 + B2) := by
    calc (Fam n).card ≤ (clausesOf π).toFinset.card * (B1 + B2) := le_trans hcard hsum
      _ ≤ 3 * π.length * (B1 + B2) := Nat.mul_le_mul_right (B1 + B2) hlen
  exact absurd hsize (not_lt_of_ge hle)

/-! ## §4 阈值与诚实判定 -/

/-- **阈值定理（负读）**：只要 `π` 非空、且用到一条 `p < n` 的鸽子句、且 `r ≤ n-1`，
    则任何合法的坏集上界 `B1, B2` 都使 union bound 前提**不成立**：
    `#good < 3·|π|·(B1+B2)`。等价地，允许的 `|π|` 上界 `#good / (3(B1+B2)) < 1`。 -/
theorem threshold_lt_one {n p r : ℕ} (hn : 2 ≤ n) (hp : p < n) (hr : r ≤ n - 1)
    {π : ResProof} (hlen : 1 ≤ π.length) (hmem : pigeonClause n p ∈ clausesOf π)
    (B1 B2 : ℕ) (hB1 : ∀ C ∈ clausesOf π, (bad1 n C).card ≤ B1)
    (hB2 : ∀ C ∈ clausesOf π, (bad2 n C r).card ≤ B2) :
    (Fam n).card < 3 * π.length * (B1 + B2) := by
  have hB2' : (Fam n).card ≤ B2 := by
    calc (Fam n).card = (bad2 n (pigeonClause n p) r).card := by rw [bad2_all hn hp hr]
      _ ≤ B2 := hB2 _ hmem
  have hX : (Fam n).card ≤ B1 + B2 := by omega
  have hpos : 0 < (Fam n).card := card_fam_pos (by omega)
  have h3 : (Fam n).card < 3 * (B1 + B2) := by omega
  have hle2 : 3 * 1 * (B1 + B2) ≤ 3 * π.length * (B1 + B2) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hlen)
  have heq : 3 * (B1 + B2) = 3 * 1 * (B1 + B2) := by ring
  exact lt_of_lt_of_le h3 (heq ▸ hle2)

/-! ### §4.1 具体数值（n = 8 / 12） -/

theorem card_fam_eight : (Fam 8).card = 6305 := by
  rw [card_fam]; norm_num

theorem card_fam_twelve : (Fam 12).card = 527345 := by
  rw [card_fam]; norm_num

/-- `n = 8`：坏集二是整族，故 `B2 ≥ 6305 = #good`，阈值 `6305/(3(B1+B2)) ≤ 1/3 < 1`。
    具体地 `3·1·(B1+B2) ≥ 3·6305 = 18915 > 6305`，所以连 `|π| = 1` 都不行。 -/
theorem verdict_n8 {π : ResProof} (hlen : 1 ≤ π.length)
    (hmem : pigeonClause 8 0 ∈ clausesOf π) (B1 B2 : ℕ)
    (hB1 : ∀ C ∈ clausesOf π, (bad1 8 C).card ≤ B1)
    (hB2 : ∀ C ∈ clausesOf π, (bad2 8 C 4).card ≤ B2) :
    ¬ (3 * π.length * (B1 + B2) < 6305) := by
  have h := threshold_lt_one (n := 8) (p := 0) (r := 4) (by norm_num) (by norm_num)
    (by norm_num) hlen hmem B1 B2 hB1 hB2
  rw [card_fam_eight] at h
  exact fun hh => lt_asymm h hh

/-- `n = 12`：同理 `B2 ≥ 527345 = #good`，阈值 `≤ 1/3 < 1`；
    `3·1·(B1+B2) ≥ 1582035 > 527345`。 -/
theorem verdict_n12 {π : ResProof} (hlen : 1 ≤ π.length)
    (hmem : pigeonClause 12 0 ∈ clausesOf π) (B1 B2 : ℕ)
    (hB1 : ∀ C ∈ clausesOf π, (bad1 12 C).card ≤ B1)
    (hB2 : ∀ C ∈ clausesOf π, (bad2 12 C 6).card ≤ B2) :
    ¬ (3 * π.length * (B1 + B2) < 527345) := by
  have h := threshold_lt_one (n := 12) (p := 0) (r := 6) (by norm_num) (by norm_num)
    (by norm_num) hlen hmem B1 B2 hB1 hB2
  rw [card_fam_twelve] at h
  exact fun hh => lt_asymm h hh

/-! ### §4.2 `#eval` 读数（编译期计算，不是定理） -/

#eval (Fam 8).card
#eval (Fam 12).card
-- 最后一只鸽子自句（宽 8）的 `bad1` 计数：`n < 2q` 的 `g`（含「全不钉真」者）。
#eval (bad1 8 (pigeonClause 8 8)).card
-- 非最后鸽子句（宽 8）的 `bad2` 计数（`r = 4`）：整族。
#eval (bad2 8 (pigeonClause 8 0) 4).card
-- n = 12 的最后一只鸽子自句 `bad1` 计数（`n < 2q`）：435406。
-- 对照 #good = 527345：`3·435406 = 1306218 > 527345`，bad1 一项也足以让阈值 `< 1`。
#eval (bad1 12 (pigeonClause 12 12)).card

end PvsNP.HakenGoodCount
