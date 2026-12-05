/-
  PvsNP/HakenWideSetCount.lean — 标准全限制族上 `wideSet` 的精确基数：`3^(v-n)`

  ## 做什么

  Haken 的 union bound 需要一个「窄子句在多少条限制下仍然宽 ≥ W」的计数。
  `HakenMeasure.haken_bad_event_bound` 把它留成假设
  `hB : ∀ c ∈ clausesOf π, |wideSet W ρ c| ≤ B`。本文件在**标准全限制族**上
  给出 `B` 的精确值并机检：

  * `v = vOf n = (n+1)^2` 是全限制族的坐标数。**不是** `n(n+1)`：
    `phpVar = Nat.pair` 二次增长，`phpVar 2 1 = 7 > 6`（`HakenEncode.pair_two_one`），
    `HakenEncode.phpVar_lt_vOf` 保证 `p < n+1`、`h < n` 的 php 变元都落在窗口内；
  * 全限制族 `ι = Fin (3^v)`，每个坐标三值等可能
    （`none` / `some false` / `some true`），经 `decode : Fin (3^v) ≃ (Fin v → RV)`
    铺成 `Partial := ℕ → Option Bool`（窗口外一律 `none`）；
  * `W = n`。对一条变量全在窗口内、宽度 `≤ n` 的子句 `c`：
      - 若 `clauseWidth c < n`：没有任何限制能让它保持宽 `n`，`wideSet = ∅`；
      - 若 `clauseWidth c = n`：恰恰是「`c` 的 `n` 个变元全部未赋值」的限制，
        其余 `v - n` 个坐标任意三选一，故 `|wideSet| = 3^(v-n)`。
  * 收口 `hB_wideSet`：`B = 3^(v-n)`，可直接喂
    `HakenWidthWFix.size_lower_of_iteration_noDrop`。

  ## 口径

  与 `HakenMeasure` 一致：`Partial = ℕ → Option Bool`；子句是字面量表；
  `restrictClause ρ c = c.filter (fun l => (ρ l.1).isNone)`；
  `wideSurvivesB W ρi c = decide (W ≤ clauseWidth (restrictClause ρi c))`。

  诚实条款：对**任意**子句 `c`（允许出现 `≥ v` 的越界变元）命题为假 ——
  越界变元在 `toPartialV` 下恒为 `none`，永远存活，会把宽度撑起来。故各定理都带
  `hin : ∀ l ∈ c, l.1 < vOf n`；真正的 php 子句由 `phpVar_lt_vOf` 自动满足
  （见 `lt_vOf_of_phpVar` / `hB_phpVars`）。

  零 `sorry` / 零 `admit` / 零新增 `axiom`；只读 import 既有文件，只写本文件。
-/
import PvsNP.HakenMeasure
import PvsNP.HakenEncode
import PvsNP.HakenWidthWFix

namespace PvsNP.HakenWideSetCount

open PvsNP.ProofAnalysis
open PvsNP.PHP
open PvsNP.HakenMeasure
open PvsNP.HakenEncode (vOf phpVar_lt_vOf phpVar_lt_sq pair_two_one)
open PvsNP.HakenSurvival (RV)
open PvsNP.ResolutionWidth (clauseWidth clauseVars clauseWidth_mono)
open PvsNP.ResolutionRestriction (restrictClause mem_restrictClause)

variable {n : ℕ}

/-! ## §1 窗口内的三值函数 → `Partial` -/

/-- `Fin v → RV` 铺成 `Partial`：`w < v` 上读 `g ⟨w, _⟩`，窗口外一律 `none`。
    这正是「第 `w` 个变元取三值之一」的语义，且不需要选择公理。 -/
def toPartialV (v : ℕ) (g : Fin v → RV) : Partial :=
  fun w => if h : w < v then g ⟨w, h⟩ else none

/-- 窗口内的读数。 -/
theorem toPartialV_of_lt {v : ℕ} (g : Fin v → RV) {w : ℕ} (h : w < v) :
    toPartialV v g w = g ⟨w, h⟩ := by
  unfold toPartialV
  rw [dif_pos h]

/-- 窗口外的读数恒为 `none`。 -/
theorem toPartialV_of_not_lt {v : ℕ} (g : Fin v → RV) {w : ℕ} (h : ¬ w < v) :
    toPartialV v g w = none := by
  unfold toPartialV
  rw [dif_neg h]

/-- 全限制族与三值函数空间的双射（两边都是 `3^v` 个元素）。 -/
noncomputable def decode (v : ℕ) : Fin (3 ^ v) ≃ (Fin v → RV) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_pi_const]
    simp)

/-- 标准限制族：第 `i` 个三值串铺成的 `Partial`（坐标数 `v = vOf n`）。 -/
noncomputable def rhoOf (n : ℕ) : Fin (3 ^ vOf n) → Partial :=
  fun i => toPartialV (vOf n) (decode (vOf n) i)

/-! ## §2 子句的变元集 -/

/-- 子句的变元集成员判定。 -/
theorem mem_clauseVars {c : Clause} {w : ℕ} :
    w ∈ clauseVars c ↔ ∃ l ∈ c, l.1 = w := by
  simp [clauseVars, List.mem_toFinset, List.mem_map]

/-- 限制后的变元集是原变元集的子集（过滤只删字面量）。 -/
theorem clauseVars_restrict_subset (ρ : Partial) (c : Clause) :
    clauseVars (restrictClause ρ c) ⊆ clauseVars c := by
  intro w hw
  rw [mem_clauseVars] at hw ⊢
  obtain ⟨l, hl, hlw⟩ := hw
  exact ⟨l, ((mem_restrictClause ρ c l).mp hl).1, hlw⟩

/-- 过滤不会增加宽度。 -/
theorem clauseWidth_restrict_le (ρ : Partial) (c : Clause) :
    clauseWidth (restrictClause ρ c) ≤ clauseWidth c := by
  unfold clauseWidth
  exact Finset.card_le_card (clauseVars_restrict_subset ρ c)

/-- **宽度持平的读数**：限制后变元数与原来一样多 ⇒ 子句的每个变元都没被赋值。 -/
theorem allSurvive_of_width_eq {c : Clause} (g : Fin (vOf n) → RV)
    (heq : clauseWidth (restrictClause (toPartialV (vOf n) g) c) = clauseWidth c) :
    ∀ x : Fin (vOf n), x.val ∈ clauseVars c → g x = none := by
  intro x hx
  have hsub := clauseVars_restrict_subset (toPartialV (vOf n) g) c
  have hEq : clauseVars (restrictClause (toPartialV (vOf n) g) c) = clauseVars c :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq heq.symm)
  have hmem : x.val ∈ clauseVars (restrictClause (toPartialV (vOf n) g) c) := by
    rw [hEq]; exact hx
  rw [mem_clauseVars] at hmem
  obtain ⟨l, hl, hlv⟩ := hmem
  have hl2 := (mem_restrictClause (toPartialV (vOf n) g) c l).mp hl
  have hxnone : toPartialV (vOf n) g x.val = none := by
    rw [← hlv]; exact hl2.2
  rw [toPartialV_of_lt g x.isLt] at hxnone
  simpa using hxnone

/-! ## §3 宽 ≥ n 的充要条件 -/

/-- **核心等价**：在「变量全在窗口内」且 `clauseWidth c ≤ n` 时，
    限制后仍宽 ≥ `n` 当且仅当 `clauseWidth c = n` 并且 `c` 的全部变元都未赋值
    （都读作 `none`）。 -/
theorem width_ge_iff {c : Clause} (hin : ∀ l ∈ c, l.1 < vOf n)
    (hk : clauseWidth c ≤ n) (g : Fin (vOf n) → RV) :
    n ≤ clauseWidth (restrictClause (toPartialV (vOf n) g) c) ↔
      clauseWidth c = n ∧
        ∀ x : Fin (vOf n), x.val ∈ clauseVars c → g x = none := by
  constructor
  · intro hge
    have hle := clauseWidth_restrict_le (toPartialV (vOf n) g) c
    have hkn : clauseWidth c = n := by omega
    exact ⟨hkn, allSurvive_of_width_eq (n := n) g (by omega)⟩
  · rintro ⟨hkn, hsurv⟩
    have hall : ∀ l ∈ c, l ∈ restrictClause (toPartialV (vOf n) g) c := by
      intro l hl
      rw [mem_restrictClause]
      refine ⟨hl, ?_⟩
      have hmem : l.1 ∈ clauseVars c := mem_clauseVars.mpr ⟨l, hl, rfl⟩
      have hlt : l.1 < vOf n := hin l hl
      have hxnone : toPartialV (vOf n) g l.1 = none := by
        rw [toPartialV_of_lt g hlt]
        exact hsurv ⟨l.1, hlt⟩ hmem
      exact hxnone
    have := clauseWidth_mono hall
    omega

/-! ## §4 变元的 `Fin v` 编号与自由坐标 -/

/-- 子句变元在 `Fin (vOf n)` 里的编号集。 -/
def varSet (c : Clause) : Finset (Fin (vOf n)) :=
  Finset.univ.filter (fun x => x.val ∈ clauseVars c)

theorem mem_varSet {c : Clause} {x : Fin (vOf n)} :
    x ∈ varSet (n := n) c ↔ x.val ∈ clauseVars c := by
  simp [varSet]

/-- 变量全在窗口内时，`Fin v` 编号集的基数恰是子句宽度。 -/
theorem varSet_card {c : Clause} (hin : ∀ l ∈ c, l.1 < vOf n) :
    (varSet (n := n) c).card = clauseWidth c := by
  unfold clauseWidth
  refine Finset.card_bij (fun x (_ : x ∈ varSet (n := n) c) => x.val) ?_ ?_ ?_
  · intro x hx
    exact mem_varSet.mp hx
  · intro x1 _ x2 _ h
    exact Fin.ext h
  · intro d hd
    rw [mem_clauseVars] at hd
    obtain ⟨l, hl, rfl⟩ := hd
    exact ⟨⟨l.1, hin l hl⟩, mem_varSet.mpr (mem_clauseVars.mpr ⟨l, hl, rfl⟩), rfl⟩

/-- 约束在 `S` 上的赋值个数：`S` 上的坐标必须是 `none`，其余坐标三选一。 -/
def freeEquiv (S : Finset (Fin (vOf n))) :
    {g : Fin (vOf n) → RV // ∀ x ∈ S, g x = none} ≃
      ({x : Fin (vOf n) // x ∉ S} → RV) where
  toFun g x := g.1 x.1
  invFun h := ⟨fun x => if hx : x ∈ S then none else h ⟨x, hx⟩, by
    intro x hx
    simp [hx]⟩
  left_inv g := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ S
    · simp [hx, g.2 x hx]
    · simp [hx]
  right_inv h := by
    funext x
    change (if hx : x.1 ∈ S then none else h ⟨x.1, hx⟩) = h x
    rw [dif_neg x.2]

/-- **自由坐标计数**：`|{g | S 上全 none}| = 3^(v - |S|)`。 -/
theorem card_free (S : Finset (Fin (vOf n))) :
    Nat.card {g : Fin (vOf n) → RV // ∀ x ∈ S, g x = none}
      = 3 ^ (vOf n - S.card) := by
  classical
  rw [Nat.card_congr (freeEquiv (n := n) S)]
  rw [Nat.card_fun]
  have hRV : Nat.card RV = 3 := by
    rw [Nat.card_eq_fintype_card]
    simp [RV]
  have hcard : Nat.card {x : Fin (vOf n) // x ∉ S} = vOf n - S.card := by
    rw [Nat.subtype_card (Finset.univ \ S) (fun x => by simp)]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    simp
  rw [hRV, hcard]

/-! ## §5 `wideSet` 的精确基数 -/

/-- **主计数**：变量全在窗口内、宽度 `≤ n` 的子句，
    `wideSet` 恰为「宽度 = n」时的 `3^(v-n)` 条限制，否则为空。 -/
theorem card_wideSet (c : Clause) (hin : ∀ l ∈ c, l.1 < vOf n)
    (hk : clauseWidth c ≤ n) :
    (wideSet n (rhoOf n) c).card
      = if clauseWidth c = n then 3 ^ (vOf n - n) else 0 := by
  classical
  let P : Fin (3 ^ vOf n) → Prop :=
    fun i => n ≤ clauseWidth (restrictClause (rhoOf n i) c)
  let cond : (Fin (vOf n) → RV) → Prop := fun g =>
    clauseWidth c = n ∧ ∀ x : Fin (vOf n), x.val ∈ clauseVars c → g x = none
  have hPeq : ∀ i, P i ↔ cond ((decode (vOf n)) i) := by
    intro i
    exact width_ge_iff (n := n) hin hk (decode (vOf n) i)
  have hwide : wideSet n (rhoOf n) c = Finset.univ.filter P := by
    ext i
    simp [wideSet, wideSurvivesB, P]
  rw [hwide]
  by_cases hkn : clauseWidth c = n
  · rw [if_pos hkn]
    have hsp : Nat.card {i : Fin (3 ^ vOf n) // P i}
        = (Finset.univ.filter P).card :=
      Nat.subtype_card (Finset.univ.filter P) (fun i => by simp)
    rw [← hsp]
    rw [Nat.card_congr ((decode (vOf n)).subtypeEquiv hPeq)]
    have hcond : ∀ g : Fin (vOf n) → RV,
        cond g ↔ (∀ x ∈ varSet (n := n) c, g x = none) := by
      intro g
      constructor
      · rintro ⟨-, hs⟩ x hx
        exact hs x (mem_varSet.mp hx)
      · intro hs
        exact ⟨hkn, fun x hx => hs x (mem_varSet.mpr hx)⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight hcond)]
    rw [card_free (n := n) (varSet (n := n) c), varSet_card (n := n) hin, hkn]
  · rw [if_neg hkn]
    have hemp : Finset.univ.filter P = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hPi
      exact hkn ((hPeq i).mp hPi).1
    rw [hemp]
    simp

/-- **不等式（hB 供给）**：`|wideSet| ≤ 3^(v-n)`。 -/
theorem card_wideSet_le (c : Clause) (hin : ∀ l ∈ c, l.1 < vOf n)
    (hk : clauseWidth c ≤ n) :
    (wideSet n (rhoOf n) c).card ≤ 3 ^ (vOf n - n) := by
  rw [card_wideSet (n := n) c hin hk]
  by_cases h : clauseWidth c = n
  · rw [if_pos h]
  · rw [if_neg h]
    exact Nat.zero_le _

/-- **等号**：宽度恰为 `n` 时取满 `3^(v-n)`。 -/
theorem card_wideSet_eq (c : Clause) (hin : ∀ l ∈ c, l.1 < vOf n)
    (hk : clauseWidth c = n) :
    (wideSet n (rhoOf n) c).card = 3 ^ (vOf n - n) := by
  rw [card_wideSet (n := n) c hin (le_of_eq hk), if_pos hk]

/-- **更窄则为空**：宽度 `< n` 时一条限制都留不住。 -/
theorem card_wideSet_zero (c : Clause) (hin : ∀ l ∈ c, l.1 < vOf n)
    (hk : clauseWidth c < n) :
    (wideSet n (rhoOf n) c).card = 0 := by
  rw [card_wideSet (n := n) c hin (le_of_lt hk), if_neg (by omega)]

/-! ## §6 php 子句自动落在窗口内 -/

/-- php 变元（`p < n+1`、`h < n`）都在 `(n+1)^2` 窗口内。 -/
theorem lt_vOf_of_phpVar {c : Clause}
    (h : ∀ l ∈ c, ∃ p h', p < n + 1 ∧ h' < n ∧ l.1 = phpVar p h') :
    ∀ l ∈ c, l.1 < vOf n := by
  intro l hl
  obtain ⟨p, h', hp, hh, he⟩ := h l hl
  rw [he]
  exact phpVar_lt_vOf hp hh

/-! ## §7 hB 最终形态（喂 `size_lower_of_iteration_noDrop`） -/

/-- **hB（逐子句）**：`B = 3^(v-n)`。 -/
theorem hB_wideSet (c : Clause) (hin : ∀ l ∈ c, l.1 < vOf n)
    (hk : clauseWidth c ≤ n) :
    (wideSet n (rhoOf n) c).card ≤ 3 ^ (vOf n - n) :=
  card_wideSet_le (n := n) c hin hk

/-- **hB（整条证明）**：直接把 `hB` 交成 `clausesOf π` 上的全称命题，
    形状与 `HakenWidthWFix.size_lower_of_iteration_noDrop` 的参数完全一致。 -/
theorem hB_of_clauses {π : ResProof}
    (hin : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < vOf n)
    (hk : ∀ c ∈ clausesOf π, clauseWidth c ≤ n) :
    ∀ c ∈ clausesOf π, (wideSet n (rhoOf n) c).card ≤ 3 ^ (vOf n - n) :=
  fun c hc => hB_wideSet (n := n) c (hin c hc) (hk c hc)

/-- **php 变元版本**：子句里全是 php 变元时 `hin` 自动成立。 -/
theorem hB_phpVars {π : ResProof}
    (hin : ∀ c ∈ clausesOf π, ∀ l ∈ c,
      ∃ p h', p < n + 1 ∧ h' < n ∧ l.1 = phpVar p h')
    (hk : ∀ c ∈ clausesOf π, clauseWidth c ≤ n) :
    ∀ c ∈ clausesOf π, (wideSet n (rhoOf n) c).card ≤ 3 ^ (vOf n - n) :=
  hB_of_clauses (n := n)
    (fun c hc => lt_vOf_of_phpVar (n := n) (hin c hc)) hk

/-- **接上主定理**：`hB` 代进去后，只需再给 `hno`（不由本文件提供）与坏界，
    即得 `2^t ≤ proofSize π`。 -/
theorem size_lower_of_iteration_noDrop_wide {n t : ℕ} {φ : CNF} {π : ResProof}
    (href : IsRefutation π φ)
    (hin : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < vOf n)
    (hk : ∀ c ∈ clausesOf π, clauseWidth c ≤ n)
    (hcard : 4 * 3 ^ (vOf n - n) * 2 ^ t ≤ Fintype.card (Fin (3 ^ vOf n)))
    (hno : 4 * (noDropSet n (fun _ => (none : Option Bool)) (rhoOf n)).card
      ≤ Fintype.card (Fin (3 ^ vOf n)))
    (hnotbad : ¬ PvsNP.HakenIterate.BadBound n
      (fun _ => (none : Option Bool)) n π (rhoOf n)) :
    2 ^ t ≤ proofSize π :=
  PvsNP.HakenWidthWFix.size_lower_of_iteration_noDrop n
    (fun _ => (none : Option Bool)) n φ π (rhoOf n)
    href (hB_of_clauses (n := n) hin hk) hcard (by positivity) hno hnotbad

/-! ## §8 具体数字（`#eval`，非证明） -/

-- n = 2：v = (2+1)^2 = 9；宽 2 子句的宽集 = 3^(9-2) = 2187。
#eval (vOf 2, 3 ^ (vOf 2 - 2))

-- 两条具体子句的宽度：前者宽 2（= n），后者宽 1（< n，宽集为空）。
#eval (clauseWidth ([(phpVar 0 0, true), (phpVar 1 0, false)] : Clause),
       clauseWidth ([(phpVar 0 0, true)] : Clause))

end PvsNP.HakenWideSetCount
