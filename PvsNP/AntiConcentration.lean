/-
  PvsNP/AntiConcentration.lean — R7：单调测度反集中的**有限组合核**

  背景：单调电路下界（Razborov）的叙述里常出现一条组合事实：随机取大小 `k` 的子集 `S`，
  固定子句 `c` 被 `S` 满足的概率有正的下界。本文件只做其中**能干净机检的有限组合核**，
  并且**明确不把它叫做下界**（见 §4 的诚实条款）。

  全部机检，零 sorry / 零 admit / 零新增 axiom。**不用概率测度**：所有计数都是 `Finset` 的
  `card`（自然数），比值用 `ℚ` 的除法（纯代数，不涉及测度空间）。

  内容：
  1. §1 `satCount`（分子：满足 `c` 的 `k`-子集个数）、`satProb`（分子/`C(n,k)`，`ℚ` 值）。
  2. §2 `sat_count_ge`：`satCount ≥ C(n,k) - C(n-|c|,k)`。要点：不满足 `c` 的 `k`-子集
     必须**完全避开** `c` 的 `|c|` 个变量，故落在 `(univ \ c)` 的 `k`-子集里。
  3. §3 `sat_ratio_ge`：`satProb ≥ 1 - C(n-w,k)/C(n,k)`（`w = |c|`，`k ≤ n`），
     并给三个具体数值（w=1 / w=2 / w=3 的 (n,k)=(10,5)）。
  4. §4 诚实条款 `anticoncentration_vacuous_note` + `choose_sub_one`：这条下界
     **方向是 k ≪ n 时趋于 0**（空泛），只有在 k 接近 n 时才强；它**不是** Razborov
     证明里真正要用的那条（那条要靠对称化 / 期望）。任务书「k 接近 n 时趋于 0」方向写反了，
     这里按正确方向写并机检了 w=1 的精确差额 `C(n,k)-C(n-1,k) = C(n-1,k-1)`。
-/
import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP
namespace AntiConcentration

open Finset

/-! ## §1 定义：分子计数与有理比值（不引入概率测度） -/

/-- `Fin n` 的全部 `k`-子集。 -/
def allK (n k : Nat) : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard k

/-- **满足**子句 `c` 的 `k`-子集：与 `c` 相交（存在变量同时属于 `S` 与 `c`）。 -/
def satK (n k : Nat) (c : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (allK n k).filter (fun S => (S ∩ c).Nonempty)

/-- **不满足** `c` 的 `k`-子集：完全避开 `c`（与 `c` 不交）。
    谓词直接写成 `satK` 谓词的**否定**，这样互补过滤引理可以定义性地套用。 -/
def badK (n k : Nat) (c : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (allK n k).filter (fun S => ¬ (S ∩ c).Nonempty)

/-- 分母 / 任务书说的「概率的分子」：满足 `c` 的 `k`-子集**个数**。 -/
def satCount (n k : Nat) (c : Finset (Fin n)) : Nat := (satK n k c).card

/-- 不满足 `c` 的 `k`-子集个数。 -/
def badCount (n k : Nat) (c : Finset (Fin n)) : Nat := (badK n k c).card

/-- 有理比值（「概率」的初等替身：`ℚ` 除法，**不是**测度）。 -/
def satProb (n k : Nat) (c : Finset (Fin n)) : ℚ :=
  (satCount n k c : ℚ) / (n.choose k : ℚ)

/-! ## §2 主定理：`satCount ≥ C(n,k) - C(n-|c|,k)` -/

theorem mem_allK {n k : Nat} {S : Finset (Fin n)} : S ∈ allK n k ↔ S.card = k := by
  simp [allK]

theorem allK_card (n k : Nat) : (allK n k).card = n.choose k := by
  simp [allK]

/-- 关键包含：不满足 `c` 的 `k`-子集，必是 `univ \ c` 的 `k`-子集。 -/
theorem badK_subset (n k : Nat) (c : Finset (Fin n)) :
    badK n k c ⊆ (univ \ c).powersetCard k := by
  intro S hS
  simp only [badK, mem_filter, mem_allK] at hS
  obtain ⟨hcard, hinter⟩ := hS
  rw [mem_powersetCard]
  refine ⟨?_, hcard⟩
  intro x hx
  rw [mem_sdiff]
  refine ⟨mem_univ x, ?_⟩
  intro hxc
  exact hinter ⟨x, mem_inter.mpr ⟨hx, hxc⟩⟩

theorem badK_card_le (n k : Nat) (c : Finset (Fin n)) :
    (badK n k c).card ≤ (n - c.card).choose k := by
  calc (badK n k c).card
      ≤ ((univ \ c).powersetCard k).card := card_le_card (badK_subset n k c)
    _ = (univ \ c).card.choose k := card_powersetCard k _
    _ = (n - c.card).choose k := by
        rw [card_sdiff_of_subset (subset_univ c), card_univ, Fintype.card_fin]

/-- 精确版：不满足 `c` 的 `k`-子集**恰好**是 `univ \ c` 的 `k`-子集（`c ⊆ univ` 时）。 -/
theorem badK_eq (n k : Nat) (c : Finset (Fin n)) :
    badK n k c = (univ \ c).powersetCard k := by
  ext S
  simp only [badK, mem_filter, mem_allK, mem_powersetCard]
  constructor
  · rintro ⟨hcard, hne⟩
    refine ⟨?_, hcard⟩
    intro x hx
    rw [mem_sdiff]
    exact ⟨mem_univ x, fun hxc => hne ⟨x, mem_inter.mpr ⟨hx, hxc⟩⟩⟩
  · rintro ⟨hsub, hcard⟩
    refine ⟨hcard, ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨hxS, hxc⟩ := mem_inter.mp hx
    have hx' := hsub hxS
    rw [mem_sdiff] at hx'
    exact hx'.2 hxc

/-- 不满足数的**精确值**：`C(n - |c|, k)`。 -/
theorem badCount_eq (n k : Nat) (c : Finset (Fin n)) :
    badCount n k c = (n - c.card).choose k := by
  unfold badCount
  rw [badK_eq, card_powersetCard, card_sdiff_of_subset (subset_univ c), card_univ,
    Fintype.card_fin]

/-- 满足 / 不满足两类 `k`-子集数目之和等于 `C(n,k)`（互补过滤）。 -/
theorem satK_card_add_badK_card (n k : Nat) (c : Finset (Fin n)) :
    (satK n k c).card + (badK n k c).card = (allK n k).card := by
  unfold satK badK
  exact card_filter_add_card_filter_not _

/-- **主定理的等式版**：`satCount` 恰好等于下界（不是只 ≥）。 -/
theorem satCount_eq (n k : Nat) (c : Finset (Fin n)) :
    satCount n k c = n.choose k - (n - c.card).choose k := by
  have hsum : satCount n k c + badCount n k c = n.choose k := by
    show (satK n k c).card + (badK n k c).card = n.choose k
    rw [satK_card_add_badK_card, allK_card]
  have hbad : badCount n k c = (n - c.card).choose k := badCount_eq n k c
  omega

/-- **主定理（R7 组合核）**：满足 `c` 的 `k`-子集不少于 `C(n,k) - C(n-|c|,k)`。 -/
theorem sat_count_ge (n k : Nat) (c : Finset (Fin n)) :
    satCount n k c ≥ n.choose k - (n - c.card).choose k := by
  have hsum : satCount n k c + badCount n k c = n.choose k := by
    show (satK n k c).card + (badK n k c).card = n.choose k
    rw [satK_card_add_badK_card, allK_card]
  have hbad : badCount n k c ≤ (n - c.card).choose k := badK_card_le n k c
  omega

/-! ## §3 比值下界（`ℚ`，初等除法） -/

theorem sat_ratio_ge (n k : Nat) (c : Finset (Fin n)) (hk : k ≤ n) :
    1 - (((n - c.card).choose k : ℚ) / (n.choose k : ℚ)) ≤ satProb n k c := by
  have hC : (0 : ℚ) < (n.choose k : ℚ) := by
    exact_mod_cast Nat.choose_pos hk
  have hle : (n - c.card).choose k ≤ n.choose k :=
    Nat.choose_le_choose k (Nat.sub_le n c.card)
  have hcast : (((n.choose k - (n - c.card).choose k : Nat)) : ℚ)
      = (n.choose k : ℚ) - ((n - c.card).choose k : ℚ) :=
    Nat.cast_sub hle
  have hmain : (n.choose k : ℚ) - ((n - c.card).choose k : ℚ) ≤ (satCount n k c : ℚ) := by
    rw [← hcast]
    exact_mod_cast sat_count_ge n k c
  have hdiv : ((n.choose k : ℚ) - ((n - c.card).choose k : ℚ)) / (n.choose k : ℚ)
      ≤ (satCount n k c : ℚ) / (n.choose k : ℚ) :=
    div_le_div_of_nonneg_right hmain (le_of_lt hC)
  have heq : ((n.choose k : ℚ) - ((n - c.card).choose k : ℚ)) / (n.choose k : ℚ)
      = 1 - ((n - c.card).choose k : ℚ) / (n.choose k : ℚ) := by
    rw [sub_div, div_self (ne_of_gt hC)]
  unfold satProb
  linarith [hdiv, heq]

/-! ### §3.1 三个具体数值（(n,k) = (10,5)；w = 1 / 2 / 3） -/

/-- 单变量子句。 -/
def c1 : Finset (Fin 10) := {0}
/-- 二变量子句。 -/
def c2 : Finset (Fin 10) := {0, 1}
/-- 三变量子句。 -/
def c3 : Finset (Fin 10) := {0, 1, 2}

theorem c1_card : c1.card = 1 := by decide
theorem c2_card : c2.card = 2 := by decide
theorem c3_card : c3.card = 3 := by decide

/-- w = 1：`satCount ≥ 252 - C(9,5) = 126`，比值 `126/252 = 1/2`。 -/
theorem lower_10_5_w1 : satCount 10 5 c1 ≥ 126 := by
  have h := sat_count_ge 10 5 c1
  rw [c1_card] at h
  have harith : Nat.choose 10 5 - (10 - 1).choose 5 = 126 := by decide
  omega

/-- w = 2：`satCount ≥ 252 - C(8,5) = 252 - 56 = 196`，比值 `196/252 = 7/9`。 -/
theorem lower_10_5_w2 : satCount 10 5 c2 ≥ 196 := by
  have h := sat_count_ge 10 5 c2
  rw [c2_card] at h
  have harith : Nat.choose 10 5 - (10 - 2).choose 5 = 196 := by decide
  omega

/-- w = 3：`satCount ≥ 252 - C(7,5) = 252 - 21 = 231`，比值 `231/252 = 11/12`。 -/
theorem lower_10_5_w3 : satCount 10 5 c3 ≥ 231 := by
  have h := sat_count_ge 10 5 c3
  rw [c3_card] at h
  have harith : Nat.choose 10 5 - (10 - 3).choose 5 = 231 := by decide
  omega

/-- 具体值（精确）：这三个子句的满足数**恰好**等于下界（`c ⊆ univ`，避开 `c` 的
    `k`-子集正好是 `C(n-w,k)` 个）。 -/
theorem satCount_10_5_w1 : satCount 10 5 c1 = 126 := by
  have h := satCount_eq 10 5 c1
  rw [c1_card] at h
  have harith : Nat.choose 10 5 - (10 - 1).choose 5 = 126 := by decide
  omega

theorem satCount_10_5_w2 : satCount 10 5 c2 = 196 := by
  have h := satCount_eq 10 5 c2
  rw [c2_card] at h
  have harith : Nat.choose 10 5 - (10 - 2).choose 5 = 196 := by decide
  omega

theorem satCount_10_5_w3 : satCount 10 5 c3 = 231 := by
  have h := satCount_eq 10 5 c3
  rw [c3_card] at h
  have harith : Nat.choose 10 5 - (10 - 3).choose 5 = 231 := by decide
  omega

theorem ratio_10_5_w1 : (126 : ℚ) / 252 = 1 / 2 := by norm_num
theorem ratio_10_5_w2 : (196 : ℚ) / 252 = 7 / 9 := by norm_num
theorem ratio_10_5_w3 : (231 : ℚ) / 252 = 11 / 12 := by norm_num

/-- 三个比值都写成 `satProb` 的显式下界（由 §3 的一般定理 + §3.1 的具体值）。 -/
theorem satProb_10_5_w1 : (1 : ℚ) / 2 ≤ satProb 10 5 c1 := by
  have h := sat_ratio_ge 10 5 c1 (by decide)
  rw [c1_card] at h
  have h1 : ((10 - 1).choose 5 : ℚ) = 126 := by
    have : (10 - 1).choose 5 = 126 := by decide
    rw [this]; norm_num
  have h2 : ((10 : Nat).choose 5 : ℚ) = 252 := by
    have : (10 : Nat).choose 5 = 252 := by decide
    rw [this]; norm_num
  rw [h1, h2] at h
  norm_num at h
  exact h

theorem satProb_10_5_w3 : (11 : ℚ) / 12 ≤ satProb 10 5 c3 := by
  have h := sat_ratio_ge 10 5 c3 (by decide)
  rw [c3_card] at h
  have h1 : ((10 - 3).choose 5 : ℚ) = 21 := by
    have : (10 - 3).choose 5 = 21 := by decide
    rw [this]; norm_num
  have h2 : ((10 : Nat).choose 5 : ℚ) = 252 := by
    have : (10 : Nat).choose 5 = 252 := by decide
    rw [this]; norm_num
  rw [h1, h2] at h
  norm_num at h
  exact h

/-! ## §4 诚实条款：这不是 Razborov 要用的那条「反集中下界」 -/

/-- w = 1 时下界的**精确差额**：`C(n,k) - C(n-1,k) = C(n-1,k-1)`（Pascal）。
    这说明 w = 1 的下界 = `C(n-1,k-1)/C(n,k) ≈ k/n`，**当 k ≪ n 时趋于 0**。 -/
theorem choose_sub_one (n k : Nat) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    n.choose k - (n - 1).choose k = (n - 1).choose (k - 1) := by
  have h := Nat.choose_succ_succ (n - 1) (k - 1)
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel hn,
    Nat.sub_add_cancel hk] at h
  omega

/-- 极端例：n = 100, k = 1, w = 1 时下界只有 `1/100`（空泛）。 -/
theorem vacuity_w1_n100 : (1 : ℚ) - (((100 - 1).choose 1 : ℚ) / ((100 : Nat).choose 1 : ℚ))
    = 1 / 100 := by
  have h1 : (100 - 1).choose 1 = 99 := by decide
  have h2 : (100 : Nat).choose 1 = 100 := by decide
  rw [h1, h2]
  norm_num

/-- 空集边界：`k = 0` 时下界恰为 `0`（`C(n,0) = C(n-w,0) = 1`），即什么都没说。 -/
theorem vacuity_k_zero (n : Nat) (c : Finset (Fin n)) :
    n.choose 0 - (n - c.card).choose 0 = 0 := by
  simp

/-- **诚实条款**（机器检查的陈述，不只是注释）：
    1. 这条界是**纯组合计数**，与单调性、与电路的任何结构都无关；
    2. 它随 `k` 相对 `n` 变小而**退化到 0**（w = 1 时精确是 `C(n-1,k-1)/C(n,k)`，见
       `choose_sub_one`；n=100,k=1 时只有 `1/100`，见 `vacuity_w1_n100`）；
    3. 所以它**不是** Razborov 证明里真正要用的那条反集中下界 —— 那条要用对称化 / 期望
       论证，能给出与 `k/n` 无关的常数下界。本文件只交付「组合核」，不交付下界。 -/
theorem anticoncentration_vacuous_note :
    (∀ n k : Nat, ∀ c : Finset (Fin n),
        satCount n k c ≥ n.choose k - (n - c.card).choose k)
    ∧ (∀ n : Nat, 1 ≤ n → n.choose 1 - (n - 1).choose 1 = 1)
    ∧ (∀ n : Nat, ∀ c : Finset (Fin n), n.choose 0 - (n - c.card).choose 0 = 0) := by
  refine ⟨sat_count_ge, ?_, vacuity_k_zero⟩
  intro n hn
  have := choose_sub_one n 1 hn le_rfl
  simpa using this

/-! ## §5 `#eval`：分子、分母、比值（(n,k,w) = (10,5,3)） -/

#eval satCount 10 5 c3        -- 231
#eval (10 : Nat).choose 5     -- 252
#eval ((231 : ℚ) / 252)       -- 11/12
#eval satCount 10 5 c1        -- 126 (w = 1)
#eval satCount 10 5 c2        -- 196 (w = 2)

end AntiConcentration
end PvsNP
