/-
  PvsNP/HakenTwoXBarrier.lean

  「2 倍壁垒」：把宽度转移（`HakenWidthTransfer.width_transfer`）在一步限制下
  能给出的数值上界写成一条干净的定理，并说明它为什么**永远**给不出与
  `n ≤ w` 的矛盾。

  口径（只读 import 三个文件，不改任何旧定义）：

  * `Step n k`：一条「原始鸽句」`C`（宽 `n`）+ 单步限制 `ρ`，限制后该句仍存活、
    宽度恰为 `k`（即残余里嵌入了 `php k` 的那条鸽句）。`k ≤ n` 自动成立。
  * `q = assignedCount ρ C`：`C` 中被 `ρ` 赋值掉的变元个数。

  §1 确定性：`w - q ≤ k`（宽只会被删短），于是 `q ≥ n - k`。
  §2 赋值下界：若 `q ≤ 2pw`（`w = n`），则 `p ≥ (n-k)/(2n) = pLower n k`。
  §3 转移：`q ≤ 2pw` 且 `w - q ≤ k` 且 `2p < 1` ⇒ `w < (k+1)/(1-2p)`（`r = k+1`）。
      把它和 `p ≥ pLower` 合起来：`1-2p ≤ k/n`，于是 `(k+1)/(1-2p) ≥ n(k+1)/k = transferBound n k`。
      注意方向——转移上界只会**不小于** `n(k+1)/k`，即上界随 `p` 变大而更宽；
      最紧时刻是 `p = pLower`，仍为 `n(k+1)/k`。这正是壁垒所在。
  §4 主定理：`k ≥ n/2` 时 `transferBound n k > n`，所以转移上界 `(k+1)/(1-2p)`
      （`≥ transferBound`）永远在 `n` 之上，与 `n ≤ w` **不矛盾**——这就是 2 倍壁垒：
      最紧上界约 `n + n/k ≤ 2n`，够不到 `n`。`k < n/2` 的对比：照样不矛盾
      （上界更大），但所需赋值分数 `p` 已超过 `1/4`。
  §5 数值读数：`n = 8, k = 4` —— `pLower = 1/4`，`transferBound = 10 > 8`。
      另构造一个具体 `Step 8 4` 证明接口非空（非平凡实例）。

  零 `sorry` / 零 `admit` / 零新增 `axiom`；只 commit 本文件。
-/
import PvsNP.HakenStructWidth
import PvsNP.HakenWidthTransfer
import PvsNP.HakenGoodCount
import Mathlib.Tactic

set_option maxHeartbeats 800000

namespace PvsNP.HakenTwoXBarrier

open PvsNP.ProofAnalysis (Clause)
open PvsNP.ResolutionWidth (clauseWidth)
open PvsNP.HakenMeasure (Partial)
open PvsNP.ResolutionRestriction (restrictClause)
open PvsNP.HakenWidthTransfer (assignedCount clauseWidth_restrict_ge_sub)

/-! ## §0 抽象设定：一条鸽句 + 一步限制 -/

/-- 一条「原始鸽句」在最粗粒度的数据：原始宽 `n`、限制后宽 `k`、`k ≤ n`。
    真实模型里 `C` 是 `php n` 的某条 `pigeonClause n p`，`ρ` 是单步限制，
    `width_res` 就是残余嵌入 `php k` 的那条鸽句宽度。 -/
structure Step (n k : ℕ) where
  C : Clause
  ρ : Partial
  width_orig : clauseWidth C = n
  width_res : clauseWidth (restrictClause ρ C) = k
  k_le_n : k ≤ n

/-! ## §1 确定性：赋值个数 ≥ `n - k` -/

/-- 限制只会删字面量，故 `clauseWidth C - assignedCount ρ C ≤ clauseWidth (restrictClause ρ C)`。
    代入 `width_orig`、`width_res` 得到赋值个数的下界 `n - k ≤ q`。 -/
theorem assigned_ge_sub {n k : ℕ} (S : Step n k) :
    n - k ≤ assignedCount S.ρ S.C := by
  have h := clauseWidth_restrict_ge_sub S.ρ S.C
  rw [S.width_orig, S.width_res] at h
  omega

/-- `n - q ≤ k` 的 `ℚ` 版本（供 §3 的转移引理直接使用）。 -/
theorem hwq_of_step {n k : ℕ} (S : Step n k) :
    (n : ℚ) - (assignedCount S.ρ S.C : ℚ) ≤ (k : ℚ) := by
  have hge := assigned_ge_sub S
  have hcast : ((n - k : ℕ) : ℚ) ≤ (assignedCount S.ρ S.C : ℚ) := by
    exact_mod_cast hge
  have hsub : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := by
    rw [Nat.cast_sub S.k_le_n]
  linarith [hcast, hsub]

/-! ## §2 赋值分数下界 `p ≥ (n-k)/(2n)` -/

/-- 赋值分数下界 `(n-k)/(2n)`。 -/
def pLower (n k : ℕ) : ℚ := ((n : ℚ) - (k : ℚ)) / (2 * (n : ℚ))

/-- **赋值下界**：`q ≤ 2pw`（`w = n`）且 `q ≥ n-k` ⇒ `p ≥ (n-k)/(2n)`。 -/
theorem p_lower {n k : ℕ} (S : Step n k) {p : ℚ} (hn : 0 < n)
    (hq : (assignedCount S.ρ S.C : ℚ) ≤ 2 * p * (n : ℚ)) :
    pLower n k ≤ p := by
  unfold pLower
  have hcast : ((n - k : ℕ) : ℚ) ≤ (assignedCount S.ρ S.C : ℚ) := by
    exact_mod_cast assigned_ge_sub S
  have hsub : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := by
    rw [Nat.cast_sub S.k_le_n]
  rw [hsub] at hcast
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2 * (n : ℚ))]
  nlinarith [hcast, hq]

/-! ## §3 转移上界 `w < (k+1)/(1-2p) ≤ n(k+1)/k` -/

/-- **转移核心（通用形式）**：`q ≤ 2pw`、`w - q ≤ k`、`2p < 1` ⇒ `w < (k+1)/(1-2p)`。 -/
theorem transfer_bound {w kk p q : ℚ} (hq : q ≤ 2 * p * w) (hwq : w - q ≤ kk)
    (hp : 2 * p < 1) : w < (kk + 1) / (1 - 2 * p) := by
  have hpos : 0 < 1 - 2 * p := by linarith
  rw [lt_div_iff₀ hpos]
  nlinarith [hq, hwq]

/-- 转移上界 `n(k+1)/k`（把 `p ≥ (n-k)/(2n)` 代入 `(k+1)/(1-2p)`）。 -/
def transferBound (n k : ℕ) : ℚ := ((n : ℚ) * ((k : ℚ) + 1)) / (k : ℚ)

/-- `1 - 2·pLower = k/n`（`n > 0`）。 -/
theorem one_sub_two_pLower {n k : ℕ} (hn : 0 < n) :
    1 - 2 * pLower n k = (k : ℚ) / (n : ℚ) := by
  unfold pLower
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  field_simp
  ring

/-- 转移上界在最小可允许 `p = pLower` 处恰为 `n(k+1)/k`。 -/
theorem transferBound_eq {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    ((k : ℚ) + 1) / (1 - 2 * pLower n k) = transferBound n k := by
  rw [one_sub_two_pLower hn]
  unfold transferBound
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hkq : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  field_simp

/-- **放大引理（正确方向）**：`p ≥ pLower` ⇒ `transferBound n k ≤ (k+1)/(1-2p)`。
    即转移上界随 `p` 变大只会更宽；最紧时刻是 `p = pLower`，仍为 `n(k+1)/k`。 -/
theorem transferBound_le_bound {n k : ℕ} {p : ℚ} (hn : 0 < n) (hk : 0 < k)
    (hp : 2 * p < 1) (hplow : pLower n k ≤ p) :
    transferBound n k ≤ ((k : ℚ) + 1) / (1 - 2 * p) := by
  have hpos : 0 < 1 - 2 * p := by linarith
  have hp2 : 1 - 2 * p ≤ (k : ℚ) / (n : ℚ) := by
    have h' : 1 - 2 * p ≤ 1 - 2 * pLower n k := by linarith
    rwa [one_sub_two_pLower hn] at h'
  rw [← transferBound_eq hn hk, one_sub_two_pLower hn]
  have hb : (0 : ℚ) < (k : ℚ) / (n : ℚ) := by positivity
  rw [div_le_div_iff₀ hb hpos]
  exact mul_le_mul_of_nonneg_left hp2 (by positivity)

/-! ## §4 2 倍壁垒：转移永远够不到 `n` -/

/-- `k > 0` 时 `transferBound n k > n`（因为 `(k+1)/k > 1`）。 -/
theorem transferBound_gt_n {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    (n : ℚ) < transferBound n k := by
  unfold transferBound
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hkq : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  rw [lt_div_iff₀ hkq]
  nlinarith [hnq]

/-- **转移链（`r = k+1`，`w = n`）**：`S : Step n k` 且 `q ≤ 2pn`、`2p<1`
    ⇒ 转移上界 `(k+1)/(1-2p)` 严格大于 `n`——即转移结论与 `n ≤ w` 不冲突。 -/
theorem transfer_bound_exceeds_n {n k : ℕ} (S : Step n k) {p : ℚ} (hn : 0 < n)
    (hk : 0 < k) (hq : (assignedCount S.ρ S.C : ℚ) ≤ 2 * p * (n : ℚ))
    (hp : 2 * p < 1) :
    (n : ℚ) < ((k : ℚ) + 1) / (1 - 2 * p) := by
  have hplow := p_lower S hn hq
  have hgt := transferBound_gt_n hn hk
  have hge := transferBound_le_bound (n := n) (k := k) hn hk hp hplow
  linarith [hgt, hge]

/-- **2 倍的来源**：`k ≥ 1` 时 `transferBound n k ≤ 2n`（`= n(1+1/k) ≤ 2n`）。 -/
theorem transferBound_le_two_mul {n k : ℕ} (hk : 0 < k) :
    transferBound n k ≤ 2 * (n : ℚ) := by
  unfold transferBound
  have hkq : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  rw [div_le_iff₀ hkq]
  have hk1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hn0 : (0 : ℚ) ≤ (n : ℚ) := by positivity
  have hnk : (n : ℚ) * 1 ≤ (n : ℚ) * (k : ℚ) := mul_le_mul_of_nonneg_left hk1 hn0
  nlinarith [hnk]

/-- `k ≥ n/2` ⇔ `pLower ≤ 1/4`：所需赋值分数还没超出 Haken 的 `p = 1/4` 体制。 -/
theorem pLower_le_quarter {n k : ℕ} (hn : 0 < n) (hkn : n ≤ 2 * k) :
    pLower n k ≤ 1 / 4 := by
  unfold pLower
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2 * (n : ℚ))]
  have hkq : (n : ℚ) ≤ 2 * (k : ℚ) := by exact_mod_cast hkn
  nlinarith [hkq]

/-- `k < n/2` ⇔ `pLower > 1/4`：所需赋值分数已超出 `p = 1/4`。 -/
theorem quarter_lt_pLower {n k : ℕ} (hn : 0 < n) (hkn : 2 * k < n) :
    (1 / 4 : ℚ) < pLower n k := by
  unfold pLower
  rw [lt_div_iff₀ (by positivity : (0 : ℚ) < 2 * (n : ℚ))]
  have hkq : 2 * (k : ℚ) < (n : ℚ) := by exact_mod_cast hkn
  nlinarith [hkq]

/-- **主定理（2 倍壁垒）**：`k ≥ n/2` 时，转移上界（其最小可能值 `n(k+1)/k`）仍 `> n`，
    所以转移结论与 `n ≤ w` **不矛盾**——单步限制这条路线给不出宽度下界。 -/
theorem no_single_step_contradiction {n k : ℕ} (hn : 0 < n) (hkn : n ≤ 2 * k) :
    ¬ (transferBound n k < (n : ℚ)) := by
  have hk : 0 < k := by omega
  have h := transferBound_gt_n hn hk
  intro hc
  linarith

/-- **`k < n/2` 的对比**：照样不矛盾（上界更大），但所需赋值分数 `p` 已超过 `1/4`。
    即两条路线都堵死：小的 `k` 让 `p` 跑出权重体制，大的 `k` 让上界停在 `n+2` 附近。 -/
theorem small_k_comparison {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkn : 2 * k < n) :
    ¬ (transferBound n k < (n : ℚ)) ∧ (1 / 4 : ℚ) < pLower n k := by
  refine ⟨?_, quarter_lt_pLower hn hkn⟩
  have h := transferBound_gt_n hn hk
  intro hc
  linarith

/-! ## §5 数值读数与具体实例：`n = 8, k = 4` -/

/-- `n = 8, k = 4` 的赋值下界恰为 `1/4`。 -/
example : pLower 8 4 = (1 / 4 : ℚ) := by norm_num [pLower]

/-- `n = 8, k = 4` 的转移上界为 `8·5/4 = 10`，严格大于 `8`。 -/
example : transferBound 8 4 = (10 : ℚ) := by norm_num [transferBound]

/-- 读数对比：`10 > 8`，故转移结论与 `8 ≤ w` 不冲突。 -/
example : (8 : ℚ) < transferBound 8 4 := by norm_num [transferBound]

-- 机检读数：`(pLower 8 4, transferBound 8 4) = (1/4, 10)`。
#eval (pLower 8 4, transferBound 8 4)

/-- 具体非平凡实例的一条 8 字面量子句（变元 `0..7`，全正）。 -/
def demoClause : Clause := (List.range 8).map (fun i => (i, true))

/-- 把前 4 个变元赋值成真，其余不动。 -/
def demoRho : Partial := fun v => if v < 4 then some true else none

theorem demoClause_width : clauseWidth demoClause = 8 := by
  decide

theorem demoRho_width : clauseWidth (restrictClause demoRho demoClause) = 4 := by
  decide

/-- **非空性**：`Step 8 4` 至少有一个具体实例（接口不是空话）。 -/
def demoStep : Step 8 4 where
  C := demoClause
  ρ := demoRho
  width_orig := demoClause_width
  width_res := demoRho_width
  k_le_n := by norm_num

/-- 对具体实例，§1 给出 `q ≥ 8 - 4 = 4`。 -/
example : 8 - 4 ≤ assignedCount demoStep.ρ demoStep.C := assigned_ge_sub demoStep

/-- 具体实例上 §3 的赋值下界：`p ≥ 1/4`（取 `p = 1/4` 时 `2pn = 4 = q`，恰好压线）。 -/
example : pLower 8 4 ≤ (1 / 4 : ℚ) := by norm_num [pLower]

end PvsNP.HakenTwoXBarrier
