/-
# A8 · oracle 的「有界呈现」：给 oracle 加一个界，`P^PSPACE ⊆ PSPACE` 回来没

**只新建，不改任何已有文件。** 零 `sorry` / `admit` / 新 `axiom`。

## 口径（必须原样转述）

本卡若成功，结论是**换模型后的定理**，**不是**原命题：

* 原文 `OraclePInPSPACE : OracleP upspaceOracle ⊆ PSPACE` **仍然不成立/未证**；
  `bounded_not_free` 机检的就是这一点：`enumSpaceDecider` 满射到**所有**指数档
  （`Classical.choose` 的任意枚举），不存在 `D` 卡住所有 `d_i`。
* 加界后能拿到的只是：**一个不同的 oracle** `capOracle D`（tag 指数 ≤ `D`）
  上，A7 的爆项（单次成本 `n^{d_i}+d_i`，`d_i` 无界）降到 `≤ n^D + D`；
  但包含式**仍 ⟺ 解释器义务** `OraclePSimObligationHalted`，本库没有这台机器。
* 所以：**成本障碍消失，解释器义务还在**。不是「第三道屏障有救了」，
  更不是 `P^PSPACE ⊆ PSPACE` 被无条件证明。要不要换模型由 Gary 拍板。
-/

import PvsNP.OraclePInSpace

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

open Polynomial

/-! ## §1 「有界呈现」的两种写法

A7 查明爆的是**单次**：询问 `tagEncode i x` 要按 `n^{d_i}+d_i` 格去答，
而 `d_i` 无界。所谓「有界呈现」就是把这个指数档收住。两种写法：

* `BoundedPresentation D`：询问族本身只有 ≤ `D` 的指数档（对整个枚举）；
* `CapBounded A D`：oracle `A` 只对指数 ≤ `D` 的 tag 答 true（对单个 oracle）。
-/

/-- 询问族（原生 `enumSpaceDecider`）的指数被 `D` 卡住。 -/
def BoundedPresentation (D : ℕ) : Prop := ∀ i : ℕ, (enumSpaceDecider i).d ≤ D

/-- **验收 2 的反面**：原生枚举**没有**有界呈现——对每个 `D`，取
    `degreeDecider (D+1)`（由满射性有下标 `i`），它的 `d_i = D+1 > D`。
    所以「加界」不是白拿的，必须换一个 oracle 族。 -/
theorem bounded_not_free : ∀ D : ℕ, ¬ BoundedPresentation D := by
  intro D h
  obtain ⟨i, hi⟩ := enumSpaceDecider_surjective (degreeDecider (D + 1))
  have hd : (enumSpaceDecider i).d = D + 1 := by rw [hi]; rfl
  have hle := h i
  omega

/-- oracle 侧的有界呈现：`A` 只对 tag 指数 ≤ `D` 的询问答 true。 -/
def CapBounded (A : List Bool → Bool) (D : ℕ) : Prop :=
  ∀ (i : ℕ) (x : List Bool), A (tagEncode i x) = true → (enumSpaceDecider i).d ≤ D

/-- 带界呈现的 oracle：与 `upspaceOracle` 同形，但只认 `d_i ≤ D` 的 tag。
    这就是「多了一个可枚举/可查的结构」——界写进了呈现本身。 -/
noncomputable def capOracle (D : ℕ) : List Bool → Bool := fun w =>
  @decide (∃ (i : ℕ) (x : List Bool), w = tagEncode i x ∧
      (enumSpaceDecider i).d ≤ D ∧
      acceptsInSpace (enumSpaceDecider i).M x
        (x.length ^ (enumSpaceDecider i).d + (enumSpaceDecider i).d) = true)
    (Classical.propDecidable _)

/-- `capOracle` 在 tag 上的精确语义（与 `upspaceOracle_tag_iff` 同形，多一个界）。 -/
theorem capOracle_tag_iff (D i : ℕ) (x : List Bool) :
    capOracle D (tagEncode i x) = true ↔
      ((enumSpaceDecider i).d ≤ D ∧
        acceptsInSpace (enumSpaceDecider i).M x
          (x.length ^ (enumSpaceDecider i).d + (enumSpaceDecider i).d) = true) := by
  classical
  constructor
  · intro h
    have hex : ∃ (i' : ℕ) (x' : List Bool), tagEncode i x = tagEncode i' x' ∧
        (enumSpaceDecider i').d ≤ D ∧
        acceptsInSpace (enumSpaceDecider i').M x'
          (x'.length ^ (enumSpaceDecider i').d + (enumSpaceDecider i').d) = true :=
      of_decide_eq_true (by simpa [capOracle] using h)
    obtain ⟨i', x', heq, hd, hacc⟩ := hex
    obtain ⟨rfl, rfl⟩ := tagEncode_injective heq
    exact ⟨hd, hacc⟩
  · rintro ⟨hd, hacc⟩
    exact decide_eq_true ⟨i, x, rfl, hd, hacc⟩

/-- **验收 1 的正向**：`capOracle D` 确实具有有界呈现。 -/
theorem capOracle_bounded (D : ℕ) : CapBounded (capOracle D) D := by
  intro i x h
  exact ((capOracle_tag_iff D i x).1 h).1

/-! ## §2 成本账：加界后单次成本落回多项式

A7 的量级是 `n^{d_i}+d_i`（`d_i` 无界，对每个 `C` 有询问 `> |w|^C`）。
加界 `d_i ≤ D` 后，`n ≥ 1` 时 `n^{d_i} ≤ n^D`，单次成本整段落进 `n^D + D`。 -/

/-- 指数档 `d ≤ D` ⇒ 单次成本 `n^d+d ≤ n^D+D`（`n ≥ 1`）。 -/
theorem queryAnswerCost_mono_degree {d D n : ℕ} (h : d ≤ D) (hn : 1 ≤ n) :
    queryAnswerCost d n ≤ queryAnswerCost D n := by
  unfold queryAnswerCost
  have hpow : n ^ d ≤ n ^ D := Nat.pow_le_pow_right hn h
  omega

/-- 落到真 oracle 上：`capOracle` 能答的每一条询问，单次成本 `≤ n^D + D`。 -/
theorem capped_oracle_cost_le (D i n : ℕ)
    (hD : (enumSpaceDecider i).d ≤ D) (hn : 1 ≤ n) :
    oracleAnswerCostAt i n ≤ n ^ D + D := by
  unfold oracleAnswerCostAt
  have hpow : n ^ (enumSpaceDecider i).d ≤ n ^ D := Nat.pow_le_pow_right hn hD
  omega

/-- 数字对照：无界 `d=17,n=2` 要 `2^17+17=131089` 格；有界 `D=3,n=4` 只到 `4^3+3=67`。 -/
theorem cost_unbounded_d17 : queryAnswerCost 17 2 = 131089 := by decide

theorem cost_bounded_D3 : queryAnswerCost 3 4 = 67 := by decide

/-- **`≠`**：`131089 ≠ 67`。 -/
theorem cost_gap_ne : queryAnswerCost 17 2 ≠ queryAnswerCost 3 4 := by decide

/-- **`≠`（同 `n`）**：`n=2` 上 `d=17` 的 `131089` 与 `d=3` 的 `11`。 -/
theorem cost_gap_same_n_ne : queryAnswerCost 17 2 ≠ queryAnswerCost 3 2 := by decide

theorem cost_d3_at2 : queryAnswerCost 3 2 = 11 := by decide

/-! ## §3 主定理：换模型后的精确条件

`OraclePSimObligationHalted A` 是「每台停机的 poly-time oracle 机都有一台显式
`SpaceDecider` 模拟」。先把它与集合形 `OracleP A ⊆ PSPACE` 的等价对**任意** `A` 证一遍
（A7 只对 `upspaceOracle` 证过，这里把 `A` 放开，供 `capOracle` 用）。 -/

/-- `OracleP A ⊆ PSPACE ⟺ 带停机承诺的机器形义务`（对任意 oracle `A`）。 -/
theorem oracleP_subset_pspace_iff_simHalted (A : List Bool → Bool) :
    OracleP A ⊆ PSPACE ↔ OraclePSimObligationHalted A := by
  constructor
  · intro hp k m V p hhalt
    let L : Language :=
      {x | (V.orun A (p.eval x.length) (V.oinit x)).cfg.state = V.accept}
    have hL : L ∈ OracleP A :=
      ⟨k, m, V, p, fun x => ⟨hhalt x, by simp [L]⟩⟩
    obtain ⟨s, hs⟩ := hp hL
    exact ⟨s, fun x => by simpa [L] using hs x⟩
  · intro h L hL
    obtain ⟨k, m, V, p, hdec⟩ := hL
    have hhalt : ∀ x : List Bool,
        V.toTM.halted (V.orun A (p.eval x.length) (V.oinit x)).cfg :=
      fun x => (hdec x).1
    obtain ⟨s, hs⟩ := h k m V p hhalt
    refine ⟨s, fun x => ?_⟩
    exact ((hdec x).2).symm.trans (hs x)

/-- 机器形义务 ⇒ 集合形（对任意 `A`）。 -/
theorem oracleP_subset_pspace_of_simHalted {A : List Bool → Bool}
    (h : OraclePSimObligationHalted A) : OracleP A ⊆ PSPACE :=
  (oracleP_subset_pspace_iff_simHalted A).2 h

/-- **A8 主交付（换模型后的定理，精确条件）**：
    在 `capOracle D` 上——有界呈现 `capOracle_bounded` 成立、单次成本
    `≤ n^D + D`（`capped_oracle_cost_le`）——包含式**仍然**要那台解释器：
    `OraclePSimObligationHalted (capOracle D)`。给了它，包含式就回来；
    不给，加界只拿掉了成本障碍。 -/
theorem oraclePInPSPACE_bounded (D : ℕ)
    (h : OraclePSimObligationHalted (capOracle D)) :
    OracleP (capOracle D) ⊆ PSPACE :=
  oracleP_subset_pspace_of_simHalted h

/-- 同一句话的 `⟺` 形：包含式与解释器义务**同真同假**。 -/
theorem oraclePInPSPACE_bounded_iff (D : ℕ) :
    OracleP (capOracle D) ⊆ PSPACE ↔ OraclePSimObligationHalted (capOracle D) :=
  oracleP_subset_pspace_iff_simHalted (capOracle D)

/-- 收尾：正向成本界 `n^D+D` 与「原 oracle 无有界呈现」并列（`bounded_not_free`）。 -/
theorem capped_cost_poly_and_free_not (D i n : ℕ)
    (hD : (enumSpaceDecider i).d ≤ D) (hn : 1 ≤ n) :
    oracleAnswerCostAt i n ≤ n ^ D + D ∧ ¬ BoundedPresentation D :=
  ⟨capped_oracle_cost_le D i n hD hn, bounded_not_free D⟩

/-! ## §4 数字（`#eval`） -/

#eval queryAnswerCost 17 2   -- 131089 = 2^17 + 17（无界档）
#eval queryAnswerCost 3 4    -- 67 = 4^3 + 3（有界档 D = 3）
#eval queryAnswerCost 3 2    -- 11 = 2^3 + 3

/-! ## §5 结论（口径，逐字对外）

* 有界呈现**能定义**，但对原生 `upspaceOracle` **不成立**（`bounded_not_free`）：
  必须换成 `capOracle D` 这样一个**不同的 oracle**。
* 换模型之后：成本障碍被拿掉（`≤ n^D + D`），但包含式**没有**因此回来——
  它仍 `⟺ OraclePSimObligationHalted`（`oraclePInPSPACE_bounded_iff`），
  缺的还是那台解释器。本卡不声称 `P^PSPACE ⊆ PSPACE` 已证。
* 「第三道屏障有救了」是**错误**读法；本卡只交出「必须有额外界定」+ 换模型后的条件定理。
-/

#print axioms bounded_not_free
#print axioms capOracle_tag_iff
#print axioms capOracle_bounded
#print axioms queryAnswerCost_mono_degree
#print axioms capped_oracle_cost_le
#print axioms cost_gap_ne
#print axioms cost_gap_same_n_ne
#print axioms oracleP_subset_pspace_iff_simHalted
#print axioms oraclePInPSPACE_bounded
#print axioms oraclePInPSPACE_bounded_iff
#print axioms capped_cost_poly_and_free_not

end PvsNP
