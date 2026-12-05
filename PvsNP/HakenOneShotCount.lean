/-
  PvsNP/HakenOneShotCount.lean — 单发版第一半：一条限制把所有子句都压窄（纯计数）

  ## 做什么

  Haken 1985 的 size 下界有「两半」。本文件只做**纯计数那一半**：
  在标准全限制族 `ρ : Fin (3^v)`（`v = vOf n = (n+1)^2`，每坐标三值等可能，
  `none` = 未定）上，把阈值从 `HakenWideSetCount` 的 `W = n` 降到一般
  `W ≤ n`，给出每条子句的坏限制计数，再用 union bound 得到

    **存在** `ρ` 使 `π` 的每条子句限制后宽度 `< W`。

  这是 Haken 归纳的**一步**（一次「清洗」），**不是** size 下界。

  ## 公式（本文件机检的版本）

  设 `c` 是子句，变元全在窗口 `[0, v)` 内，宽 `w = clauseWidth c`。

  1. **单句上界（§3，`card_wideSet_le_choose`）**
     ```
     |{ρ : Fin (3^v) | W ≤ clauseWidth (restrictClause ρ c)}| ≤ C(w, W) · 3^(v - W)
     ```
     理由：「限制后宽 ≥ W」⇒ `c` 的 `w` 个变元里至少 `W` 个未赋值；挑一个
     `W` 元子集 `S` 全部钉 `none`（≤ `C(w,W)` 种选法），钉死 `W` 个坐标后其余
     `v - W` 个坐标任意三选一 ⇒ `3^(v-W)`。机检版本是把坏集嵌进
     `⋃_{S ∈ powersetCard W (varSet c)} {ρ | S 上全 none}` 再逐项用
     `card_allNone`（§2，精确等式 `3^(v-|S|)`）。

     对照任务书的朴素写法「`3^(v-W) · (w 个变元的赋值数) = 3^(v-W)·3^w`」：
     我们把 `3^w` 换成了 `C(w,W)`，是指数级的改进（例如 `W = w/2` 时
     `C(w,w/2) ≈ 2^w/√w` 对 `3^w`）。

  2. **union bound（§4，`exists_all_narrow`）**
     ```
     3 · π.length · B < 3^v   （B = C(n,W)·3^(v-W)；#clausesOf π = 3·π.length）
     ⇒ ∃ i : Fin (3^v), ∀ c ∈ clausesOf π, clauseWidth (restrictClause (rhoOf n i) c) < W
     ```
     （`hk : ∀ c ∈ clausesOf π, clauseWidth c ≤ n` 用来把每句的 `C(w,W)` 换成
     `C(n,W)`；`hin` 是「变元都在窗口内」。）

  3. **常数账（§5）**：阈值相除后是
     ```
     3 · |π| · C(n, W) < 3^W,   即   |π| < 3^W / (3·C(n, W))      （|π| = π.length）
     ```
     `W = n/2`（取 `floor`，`n = 4k` 时无歧义）、`n = 4k` 时约
     `≈ 0.866^n · √(πn/2) / 3`（`n=8,12` 机检见 §5：
     分别要求 `|π| < 27/70` 与 `|π| < 81/308`）。
     故 `|π| < 2^(n/8)` **不够**（`2^(n/8) = 2^(0.125 n) ≫ 0.866^n√n`）；
     需要 `|π| < ~2^(-0.21 n)` 量级。

  ## 诚实条款

  * 本文件**没有** size 下界。它只断言「存在一条限制把子句全压窄」。
  * 还差的另一半：(i) 更好的单句尾界 `Σ_{j≥W} C(w,j)·2^(w-j) ≤ 3^w·e^(-w/18)`
    （Chernoff 型；换成它可把阈值从 `0.866^n` 提到 `e^(W/18)` 增长）；
    (ii) μ 下降迭代 + 与宽度下界的冲突（`HakenIterate`/`HakenWidthWFix` 那条线）。
  * 零 `sorry` / 零 `admit` / 零新增 `axiom`；只读 import，只写本文件。
-/
import PvsNP.HakenMeasure
import PvsNP.HakenSurvival
import PvsNP.HakenWideSetCount

namespace PvsNP.HakenOneShotCount

open PvsNP.ProofAnalysis
open PvsNP.HakenMeasure
open PvsNP.HakenEncode (vOf phpVar_lt_vOf)
open PvsNP.HakenSurvival (RV)
open PvsNP.ResolutionWidth (clauseWidth clauseVars clauseWidth_mono)
open PvsNP.ResolutionRestriction (restrictClause mem_restrictClause)
open PvsNP.HakenWideSetCount
  (toPartialV toPartialV_of_lt decode rhoOf varSet mem_varSet varSet_card
   card_free mem_clauseVars)

variable {n : ℕ}

/-! ## §1 窗口内的子句变元 -/

/-- `clauseVars` 里的变元都在窗口 `[0, vOf n)` 内（子句变元全 `< vOf n` 时）。 -/
theorem lt_vOf_of_mem_clauseVars {c : Clause} (hin : ∀ l ∈ c, l.1 < vOf n) {w : ℕ}
    (hw : w ∈ clauseVars c) : w < vOf n := by
  rw [mem_clauseVars] at hw
  obtain ⟨l, hl, hlv⟩ := hw
  rw [← hlv]
  exact hin l hl

/-- 限制后的变元集落在「原变元集 ∩ 读作 `none` 的坐标」里。 -/
theorem clauseVars_restrict_subset_filter (ρ : Partial) (c : Clause) :
    clauseVars (restrictClause ρ c) ⊆ (clauseVars c).filter (fun w => ρ w = none) := by
  intro w hw
  rw [mem_clauseVars] at hw
  obtain ⟨l, hl, hlv⟩ := hw
  obtain ⟨hlc, hlnone⟩ := (mem_restrictClause ρ c l).mp hl
  rw [Finset.mem_filter]
  exact ⟨mem_clauseVars.mpr ⟨l, hlc, hlv⟩, by rw [← hlv]; exact hlnone⟩

/-- 限制只会删字面量：宽度不超过「原变元集里读作 `none` 的那些」的个数。 -/
theorem clauseWidth_restrict_le_noneSet (ρ : Partial) (c : Clause) :
    clauseWidth (restrictClause ρ c) ≤ ((clauseVars c).filter (fun w => ρ w = none)).card := by
  unfold clauseWidth
  exact Finset.card_le_card (clauseVars_restrict_subset_filter ρ c)

/-- `ℕ` 上的「读作 `none`」过滤 与 `Fin v` 上的变元集过滤，基数相同。 -/
theorem filter_none_card_eq {c : Clause} (hin : ∀ l ∈ c, l.1 < vOf n)
    (g : Fin (vOf n) → RV) :
    ((clauseVars c).filter (fun w => toPartialV (vOf n) g w = none)).card
      = ((varSet (n := n) c).filter (fun x => g x = none)).card := by
  classical
  refine Finset.card_bij
    (fun w hw => (⟨w, lt_vOf_of_mem_clauseVars (n := n) hin (Finset.mem_filter.mp hw).1⟩
      : Fin (vOf n))) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter]
    refine ⟨mem_varSet.mpr (Finset.mem_filter.mp hw).1, ?_⟩
    have hlt : w < vOf n :=
      lt_vOf_of_mem_clauseVars (n := n) hin (Finset.mem_filter.mp hw).1
    have hw2 : toPartialV (vOf n) g w = none := (Finset.mem_filter.mp hw).2
    rw [toPartialV_of_lt g hlt] at hw2
    exact hw2
  · intro w1 _ w2 _ h
    exact Fin.ext_iff.mp h
  · intro x hx
    rw [Finset.mem_filter] at hx
    refine ⟨x.val, ?_, Fin.ext rfl⟩
    rw [Finset.mem_filter]
    exact ⟨mem_varSet.mp hx.1, by rw [toPartialV_of_lt g x.isLt]; exact hx.2⟩

/-- **核心一步**：限制后宽 ≥ `W` ⇒ 子句变元里至少有 `W` 个读作 `none`。 -/
theorem le_noneSet_of_wide {c : Clause} (hin : ∀ l ∈ c, l.1 < vOf n)
    {g : Fin (vOf n) → RV} {W : ℕ}
    (h : W ≤ clauseWidth (restrictClause (toPartialV (vOf n) g) c)) :
    W ≤ ((varSet (n := n) c).filter (fun x => g x = none)).card := by
  have h1 := clauseWidth_restrict_le_noneSet (toPartialV (vOf n) g) c
  have h2 := filter_none_card_eq (n := n) hin g
  omega

/-! ## §2 「`S` 上全 `none`」的限制数（精确等式） -/

/-- **计数**：`S ⊆ Fin v` 上全部未赋值的限制恰有 `3^(v - |S|)` 条。 -/
theorem card_allNone (S : Finset (Fin (vOf n))) :
    (Finset.univ.filter (fun i : Fin (3 ^ vOf n) =>
      ∀ x ∈ S, toPartialV (vOf n) (decode (vOf n) i) x = none)).card
      = 3 ^ (vOf n - S.card) := by
  classical
  let P : Fin (3 ^ vOf n) → Prop :=
    fun i => ∀ x ∈ S, toPartialV (vOf n) (decode (vOf n) i) x = none
  have hsp : Nat.card {i : Fin (3 ^ vOf n) // P i} = (Finset.univ.filter P).card :=
    Nat.subtype_card (Finset.univ.filter P) (fun i => by simp)
  rw [← hsp]
  have hcond : ∀ g : Fin (vOf n) → RV,
      ((∀ x ∈ S, toPartialV (vOf n) g x = none) ↔ (∀ x ∈ S, g x = none)) := by
    intro g
    constructor
    · intro h x hx
      have := h x hx
      rwa [toPartialV_of_lt g x.isLt] at this
    · intro h x hx
      rw [toPartialV_of_lt g x.isLt]
      exact h x hx
  have h1 : Nat.card {i : Fin (3 ^ vOf n) // P i}
      = Nat.card {g : Fin (vOf n) → RV // ∀ x ∈ S, g x = none} :=
    Nat.card_congr ((decode (vOf n)).subtypeEquiv (fun i => hcond (decode (vOf n) i)))
  rw [h1, card_free (n := n) S]

/-! ## §3 单条子句的坏限制上界 -/

/-- **单句上界**：宽 `w` 的子句「限制后宽 ≥ W」的限制数 ≤ `C(w,W)·3^(v-W)`。 -/
theorem card_wideSet_le_choose (c : Clause) (hin : ∀ l ∈ c, l.1 < vOf n) (W : ℕ) :
    (wideSet W (rhoOf n) c).card ≤ (clauseWidth c).choose W * 3 ^ (vOf n - W) := by
  classical
  let P : Fin (3 ^ vOf n) → Prop :=
    fun i => W ≤ clauseWidth (restrictClause (rhoOf n i) c)
  have hwide : wideSet W (rhoOf n) c = Finset.univ.filter P := by
    ext i
    simp [wideSet, wideSurvivesB, P]
  rw [hwide]
  -- 坏集 ⊂ ⋃_{S ∈ powersetCard W (varSet c)} {S 上全 none}
  have hsub : Finset.univ.filter P ⊆
      ((varSet (n := n) c).powersetCard W).biUnion
        (fun S => Finset.univ.filter
          (fun i => ∀ x ∈ S, toPartialV (vOf n) (decode (vOf n) i) x = none)) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    have hW : W ≤ ((varSet (n := n) c).filter (fun x => decode (vOf n) i x = none)).card :=
      le_noneSet_of_wide (n := n) hin hi.2
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hW
    rw [Finset.mem_biUnion]
    refine ⟨S, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨fun x hx => (Finset.mem_filter.mp (hSsub hx)).1, hScard⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ i, fun x hx => ?_⟩
      have hx' := Finset.mem_filter.mp (hSsub hx)
      rw [toPartialV_of_lt (decode (vOf n) i) x.isLt]
      exact hx'.2
  calc (Finset.univ.filter P).card
      ≤ (((varSet (n := n) c).powersetCard W).biUnion
          (fun S => Finset.univ.filter
            (fun i => ∀ x ∈ S, toPartialV (vOf n) (decode (vOf n) i) x = none))).card :=
        Finset.card_le_card hsub
    _ ≤ ((varSet (n := n) c).powersetCard W).card * 3 ^ (vOf n - W) := by
        refine Finset.card_biUnion_le_card_mul _ _ _ ?_
        intro S hS
        rw [Finset.mem_powersetCard] at hS
        rw [card_allNone (n := n) S, hS.2]
    _ = (clauseWidth c).choose W * 3 ^ (vOf n - W) := by
        rw [Finset.card_powersetCard, varSet_card (n := n) hin]

/-- 把 `w` 换成上界 `n`：`C(w,W) ≤ C(n,W)`（`w ≤ n` 时）。 -/
theorem card_wideSet_le_uniform {c : Clause} (hin : ∀ l ∈ c, l.1 < vOf n)
    (hkn : clauseWidth c ≤ n) (W : ℕ) :
    (wideSet W (rhoOf n) c).card ≤ n.choose W * 3 ^ (vOf n - W) := by
  refine le_trans (card_wideSet_le_choose (n := n) c hin W) ?_
  exact Nat.mul_le_mul_right _ (Nat.choose_le_choose W hkn)

/-- **上界是紧的（不空真）**：`W = n` 且子句宽恰为 `n` 时，坏限制恰有 `3^(v-n)` 条，
    与 `C(n,n)·3^(v-n)` 相等。故 §3 的上界在小 `W` 端取到，不是松空话。 -/
theorem card_wideSet_le_choose_tight {c : Clause} (hin : ∀ l ∈ c, l.1 < vOf n)
    (hkn : clauseWidth c = n) :
    (wideSet n (rhoOf n) c).card = n.choose n * 3 ^ (vOf n - n) := by
  rw [Nat.choose_self, one_mul]
  exact PvsNP.HakenWideSetCount.card_wideSet_eq (n := n) c hin hkn

/-! ## §4 union bound：存在一条限制把所有子句压窄 -/

/-- **单发存在性（计数半件的终点）**：
    `3·π.length·B < 3^v`（`B = C(n,W)·3^(v-W)`；`clausesOf π` 有 `3·π.length` 条，
    即 `#clausesOf π · B < 3^v`）⇒ 存在一条限制使所有子句窄于 `W`。 -/
theorem exists_all_narrow {π : ResProof} {W : ℕ}
    (hin : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < vOf n)
    (hkn : ∀ c ∈ clausesOf π, clauseWidth c ≤ n)
    (hsize : 3 * π.length * (n.choose W * 3 ^ (vOf n - W))
      < 3 ^ (vOf n)) :
    ∃ i : Fin (3 ^ vOf n), ∀ c ∈ clausesOf π,
      clauseWidth (restrictClause (rhoOf n i) c) < W := by
  classical
  let P : Fin (3 ^ vOf n) → Prop :=
    fun i => ∃ c ∈ clausesOf π, W ≤ clauseWidth (restrictClause (rhoOf n i) c)
  have hsub : Finset.univ.filter P ⊆ wideUnion W (rhoOf n) (clausesOf π) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨c, hc, hW⟩ := hi.2
    exact mem_wideUnion hc (by simp [wideSet, wideSurvivesB, hW])
  have hper : ∀ c ∈ clausesOf π, (wideSet W (rhoOf n) c).card
      ≤ n.choose W * 3 ^ (vOf n - W) :=
    fun c hc => card_wideSet_le_uniform (n := n) (hin c hc) (hkn c hc) W
  have hbad : (Finset.univ.filter P).card
      ≤ (clausesOf π).length * (n.choose W * 3 ^ (vOf n - W)) :=
    le_trans (Finset.card_le_card hsub)
      (card_wideUnion_le (W := W) (ρ := rhoOf n) (l := clausesOf π) hper)
  have hlt : (clausesOf π).length * (n.choose W * 3 ^ (vOf n - W)) < 3 ^ (vOf n) := by
    rw [clausesOf_length]
    exact hsize
  have hnotsub : ¬ (Finset.univ ⊆ Finset.univ.filter P) := by
    intro hss
    have h1 := Finset.card_le_card hss
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨i, -, hi⟩ := Finset.not_subset.mp hnotsub
  have hPi : ¬ P i := by simpa using hi
  refine ⟨i, fun c hc => ?_⟩
  rcases Nat.lt_or_ge (clauseWidth (restrictClause (rhoOf n i) c)) W with h | h
  · exact h
  · exact absurd ⟨c, hc, h⟩ hPi

/-- 换个口径：`#clausesOf π · B < 3^v`（等价，因为 `#clausesOf π = 3·π.length`）。 -/
theorem exists_all_narrow_clauses {π : ResProof} {W : ℕ}
    (hin : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < vOf n)
    (hkn : ∀ c ∈ clausesOf π, clauseWidth c ≤ n)
    (hsize : (clausesOf π).length * (n.choose W * 3 ^ (vOf n - W)) < 3 ^ (vOf n)) :
    ∃ i : Fin (3 ^ vOf n), ∀ c ∈ clausesOf π,
      clauseWidth (restrictClause (rhoOf n i) c) < W := by
  refine exists_all_narrow (n := n) hin hkn ?_
  simpa [clausesOf_length] using hsize

/-- 同一件事，用「相除后」的阈值：`3·|π|·C(n,W) < 3^W`。 -/
theorem exists_all_narrow_choose {π : ResProof} {W : ℕ} (hW : W ≤ vOf n)
    (hin : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < vOf n)
    (hkn : ∀ c ∈ clausesOf π, clauseWidth c ≤ n)
    (hsize : 3 * π.length * n.choose W < 3 ^ W) :
    ∃ i : Fin (3 ^ vOf n), ∀ c ∈ clausesOf π,
      clauseWidth (restrictClause (rhoOf n i) c) < W := by
  refine exists_all_narrow (n := n) hin hkn ?_
  have hv : (3 : ℕ) ^ vOf n = 3 ^ W * 3 ^ (vOf n - W) := by
    rw [← pow_add, Nat.add_sub_cancel' hW]
  rw [hv]
  have hkey : 3 * π.length * (n.choose W * 3 ^ (vOf n - W))
      = (3 * π.length * n.choose W) * 3 ^ (vOf n - W) := by ring
  rw [hkey, Nat.mul_lt_mul_right (by positivity : 0 < 3 ^ (vOf n - W))]
  exact hsize

/-! ## §5 常数账（`W = n/2`，`n = 4k`） -/

/-- 阈值化简（双向）：`3·m·B < 3^v` ⇔ `3·m·C(n,W) < 3^W`。 -/
theorem threshold_iff (m W : ℕ) (hW : W ≤ vOf n) :
    3 * m * (n.choose W * 3 ^ (vOf n - W)) < 3 ^ (vOf n)
      ↔ 3 * m * n.choose W < 3 ^ W := by
  have hv : (3 : ℕ) ^ vOf n = 3 ^ W * 3 ^ (vOf n - W) := by
    rw [← pow_add, Nat.add_sub_cancel' hW]
  rw [hv]
  have hkey : 3 * m * (n.choose W * 3 ^ (vOf n - W))
      = (3 * m * n.choose W) * 3 ^ (vOf n - W) := by ring
  rw [hkey, Nat.mul_lt_mul_right (by positivity : 0 < 3 ^ (vOf n - W))]

-- n = 8：v = 81，W = 4；要求 `3·|π|·C(8,4) = 210·|π| < 81` ⇒ 只允许 `|π| = 0`。
#eval (vOf 8, 8 / 2, Nat.choose 8 4)

-- n = 12：v = 169，W = 6；要求 `2772·|π| < 729` ⇒ 只允许 `|π| = 0`。
#eval (vOf 12, 12 / 2, Nat.choose 12 6)

-- 小表（n, 3^W, 3·C(n,W)）：比值 `3^W / (3C)` 就是允许的 |π| 上界。
#eval List.map (fun n => (n, 3 ^ (n / 2), 3 * Nat.choose n (n / 2))) [4, 8, 12, 16, 20]

-- 允许的 |π| 上界（有理数）：n=8 是 27/70 ≈ 0.386，n=12 是 81/308 ≈ 0.263。
#eval ((3 ^ (8 / 2) : ℚ) / (3 * Nat.choose 8 (8 / 2)))
#eval ((3 ^ (12 / 2) : ℚ) / (3 * Nat.choose 12 (12 / 2)))

/-- `n = 8`：`|π| < 2^(n/8) = 2` 不够 —— 阈值要求其实是 `3·|π|·70 < 81`。 -/
theorem n8_two_pow_not_enough :
    ¬ (3 * 2 ^ (8 / 8) * Nat.choose 8 (8 / 2) < 3 ^ (8 / 2)) := by decide

/-- **前提可满足（不空真）**：`n = 4`、`W = 4`、`|π| = 3`（一步证明）时
    `3·|π|·(C(4,4)·3^(25-4)) = 9·3^21 = 3^23 < 3^25 = 3^v`，故 `exists_all_narrow` 前提有实例。 -/
theorem hypothesis_satisfiable_n4 :
    3 * 3 * (Nat.choose 4 4 * 3 ^ (vOf 4 - 4)) < 3 ^ (vOf 4) := by decide

/-- `n = 12`：`|π| < 2^(n/8) = 2` 仍不够 —— 阈值是 `3·|π|·924 < 729`。 -/
theorem n12_two_pow_not_enough :
    ¬ (3 * 2 ^ (12 / 8) * Nat.choose 12 (12 / 2) < 3 ^ (12 / 2)) := by decide

/-- 收口（`W = n/2` 版）：需要多小 = `3·|π|·C(n,n/2) < 3^(n/2)`，
    即 `|π| < 3^(n/2) / (3·C(n,n/2))`（`n=8` 时 ≈ 0.386，`n=12` 时 ≈ 0.263）。 -/
theorem narrow_of_size_below (hW : n / 2 ≤ vOf n) {π : ResProof}
    (hin : ∀ c ∈ clausesOf π, ∀ l ∈ c, l.1 < vOf n)
    (hkn : ∀ c ∈ clausesOf π, clauseWidth c ≤ n)
    (hsize : 3 * π.length * Nat.choose n (n / 2) < 3 ^ (n / 2)) :
    ∃ i : Fin (3 ^ vOf n), ∀ c ∈ clausesOf π,
      clauseWidth (restrictClause (rhoOf n i) c) < n / 2 :=
  exists_all_narrow_choose (n := n) hW hin hkn hsize

end PvsNP.HakenOneShotCount
