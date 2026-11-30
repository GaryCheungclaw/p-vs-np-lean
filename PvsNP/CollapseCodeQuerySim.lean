import PvsNP.OracleInPSPACE
import PvsNP.AskLoop

/-!
# L258 · 通用空间有界模拟机的**组装面**：`InlineSimSpec ⇒ CodeQuerySim`

本文件**不建那台机器**（`Fin k` 状态的真通用图灵机仍未形式化，见
`UniversalSim.UniversalSpaceSimFin` / `NOTES_L49_SYM5.md`）。本文件把
**「那台机器」应当满足的规格**写成**一条** `Prop`（`InlineSimSpec`），
并**证明它足以推出 `OracleInPSPACE.CodeQuerySim`** —— 也就是两半（`A ∈ PSPACE`
与 `NP^A ⊆ PSPACE`）共用的那个 `Prop`。

这样做的价值：`CodeQuerySim` 的形式是 `acceptsInSpace` 版（空间 + `configCount` 步），
而真实机器只能一步一个地跑，所以能写的只能是**运行级**规格（跑多少步、每步占几格）。
本文件把「运行级规格 ⟹ `acceptsInSpace` 语义」这段**翻译**证掉，下一棒只需交 `InlineSimSpec`
的实例，两半就同时接通。

## 交付

| 定理 | 内容 |
|---|---|
| `runInSpace_some_run` | `runInSpace` 返回 `some d` ⇒ `d` 就是某一步 `k ≤ t` 的配置，且前 `k` 步都在 `S` 内 |
| `acceptsInSpaceBound_true_imp` | `acceptsInSpaceBound = true` ⇒ 存在 `t ≤ tmax` 第 `t` 步状态 `accept` |
| `le_configCount_self` | `S ≤ configCount k m S`（`k,m > 0`）|
| **`InlineSimSpec`** | 运行级规格：忠实复现 + `O(|w|^d)` 步、`O(|w|^d)` 格 |
| **`codeQuerySim_of_inline`** | `InlineSimSpec ⟹ CodeQuerySim`（本文件主定理）|
| `codeOracle2_in_PSPACE_of_inline` | 直接接上 `OracleInPSPACE.codeOracle2_in_PSPACE_of_sim` |
| `simSpace_le_of_budget` | 空间闭式：预算 `S ≤ n` ⇒ `a + c·S ≤ (a+c)(n+1)` |

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/

namespace PvsNP

open PvsNP.AskLoop

/-! ## §1 `runInSpace` 的运行级刻画 -/

/-- **`runInSpace` 返回 `some` ⇒ 是轨迹上某一步的配置**，且前那些步都在 `S` 格以内。
（这就是「有界模拟」能把「空间版判定」翻回「真的跑了几步」的那把钥匙。） -/
theorem runInSpace_some_run {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (S : ℕ) :
    ∀ (t : ℕ) (c d : Cfg Q Γ), M.runInSpace S t c = some d →
      ∃ k ≤ t, d = M.run k c ∧ ∀ i ≤ k, (M.run i c).space ≤ S := by
  intro t
  induction t with
  | zero =>
    intro c d h
    simp only [TM.runInSpace] at h
    by_cases hsp : c.space ≤ S
    · rw [if_pos hsp] at h
      obtain rfl := Option.some.inj h
      exact ⟨0, le_rfl, rfl, fun i hi => by
        have : i = 0 := by omega
        subst this
        show c.space ≤ S
        exact hsp⟩
    · rw [if_neg hsp] at h
      exact absurd h (by simp)
  | succ t ih =>
    intro c d h
    simp only [TM.runInSpace] at h
    by_cases hsp : c.space ≤ S
    · rw [if_pos hsp] at h
      by_cases hh : M.halted c
      · rw [if_pos hh] at h
        obtain rfl := Option.some.inj h
        exact ⟨0, Nat.zero_le _, rfl, fun i hi => by
          have : i = 0 := by omega
          subst this
          show c.space ≤ S
          exact hsp⟩
      · rw [if_neg hh] at h
        obtain ⟨j, hj, hd, hsp'⟩ := ih (M.step c) d h
        refine ⟨j + 1, by omega, ?_, ?_⟩
        · show d = M.run (j + 1) c
          rw [show M.run (j + 1) c = M.run j (M.step c) from rfl, hd]
        · intro i hi
          match i with
          | 0 => show c.space ≤ S; exact hsp
          | (j' + 1) =>
            have hjj : j' ≤ j := by omega
            show (M.run (j' + 1) c).space ≤ S
            rw [show M.run (j' + 1) c = M.run j' (M.step c) from rfl]
            exact hsp' j' hjj
    · rw [if_neg hsp] at h
      exact absurd h (by simp)

/-- **`acceptsInSpaceBound = true` ⇒ 某一步（`≤ tmax`）到了接受态。** -/
theorem acceptsInSpaceBound_true_imp {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (x : List Bool) (S tmax : ℕ) (h : M.acceptsInSpaceBound x S tmax = true) :
    ∃ t ≤ tmax, (M.run t (M.init x)).state = M.accept := by
  unfold TM.acceptsInSpaceBound at h
  rcases hr : M.runInSpace S tmax (M.init x) with _ | d
  · rw [hr] at h
    exact absurd h (by simp)
  · rw [hr] at h
    have hacc : d.state = M.accept := of_decide_eq_true h
    obtain ⟨k, hk, hd, -⟩ := runInSpace_some_run M S tmax (M.init x) d hr
    exact ⟨k, hk, by rw [← hd]; exact hacc⟩

/-- `S ≤ configCount k m S`（`k,m` 非零 —— 由 `TM (Fin k) (Fin m)` 的 `start`/`blank` 保证）。 -/
theorem le_configCount_self {k m S : ℕ} (hk : 0 < k) (hm : 0 < m) :
    S ≤ configCount k m S := by
  unfold configCount
  have h1 : 1 ≤ k := hk
  have h2 : 1 ≤ (m + 1) ^ S := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hstep : (S + 1) ≤ k * (S + 1) * (m + 1) ^ S := by
    have := Nat.mul_le_mul (Nat.mul_le_mul h1 (le_refl (S + 1))) h2
    simpa using this
  omega

/-! ## §2 那台机器的规格（运行级，唯一要交的东西） -/

/-- **`InlineSimSpec`**：通用空间有界模拟机 `U` 的**运行级**规格（预算 `|w|^d + d`）。

* 第 1 条：解码出的那台机**接受** ⇒ `U` 在 `|w|^d + d` 步内到 `accept`，且全程不超 `|w|^d + d` 格；
* 第 2 条：解码出的那台机**拒绝** ⇒ `U` 在所有 `configCount` 步内都不到 `accept`；
* 第 3 条：**非像串**（不是任何 `codeQuery`）⇒ `U` 不到 `accept`（判 `false`）。

三条都是**真的**机器能做到的事（解码 + 按预算跑 + 记录「不在像里」），
只是「做到它」需要一台真通用机（`UniversalSpaceSimFin`），本文件不声称拥有。 -/
def InlineSimSpec (k m : ℕ) (U : TM (Fin k) (Fin m)) (d : ℕ) : Prop :=
  (∀ (s : SpaceDecider) (z : List Bool) (S : ℕ),
      acceptsInSpace s.M z S = true →
      ∃ t ≤ (codeQuery s z S).length ^ d + d,
        (U.run t (U.init (codeQuery s z S))).state = U.accept ∧
        ∀ i ≤ t, (U.run i (U.init (codeQuery s z S))).space
          ≤ (codeQuery s z S).length ^ d + d)
  ∧ (∀ (s : SpaceDecider) (z : List Bool) (S : ℕ),
      acceptsInSpace s.M z S = false →
      ∀ t ≤ configCount k m ((codeQuery s z S).length ^ d + d),
        (U.run t (U.init (codeQuery s z S))).state ≠ U.accept)
  ∧ (∀ w : List Bool,
      (∀ (s : SpaceDecider) (z : List Bool) (S : ℕ), w ≠ codeQuery s z S) →
      ∀ t ≤ configCount k m (w.length ^ d + d),
        (U.run t (U.init w)).state ≠ U.accept)

/-! ## §3 主定理：运行级规格 ⟹ `CodeQuerySim` -/

/-- **`codeQuerySim_of_inline`**：给一台满足 `InlineSimSpec` 的机 ⇒ `CodeQuerySim`
（两半共用的那个 `Prop`，逐字）。翻译用的是 `acceptsInSpaceBound_of_run`
（跑到接受 + 空间够 ⇒ `acceptsInSpaceBound = true`）与 `acceptsInSpaceBound_true_imp`（反向）。 -/
theorem codeQuerySim_of_inline {k m : ℕ} {U : TM (Fin k) (Fin m)} {d : ℕ}
    (h : InlineSimSpec k m U d) : CodeQuerySim := by
  obtain ⟨hIn, hYes, hNo⟩ := h
  have hk : 0 < k := by have := U.start.isLt; omega
  have hm : 0 < m := by have := U.blank.isLt; omega
  refine ⟨k, m, U, d, ?_, ?_⟩
  · intro s z S
    have hB : (codeQuery s z S).length ^ d + d
        ≤ configCount k m ((codeQuery s z S).length ^ d + d) :=
      le_configCount_self hk hm
    constructor
    · -- `U` 接受 ⇒ 被模拟机接受
      intro hU
      obtain ⟨t, ht, hacc⟩ :=
        acceptsInSpaceBound_true_imp U (codeQuery s z S) _
          (configCount k m ((codeQuery s z S).length ^ d + d))
          (show U.acceptsInSpaceBound (codeQuery s z S)
              ((codeQuery s z S).length ^ d + d)
              (configCount k m ((codeQuery s z S).length ^ d + d)) = true from hU)
      cases hb : acceptsInSpace s.M z S with
      | true => rfl
      | false => exact absurd hacc (hYes s z S hb t ht)
    · -- 被模拟机接受 ⇒ `U` 接受
      intro hs
      obtain ⟨t, ht, hacc, hsp⟩ := hIn s z S hs
      exact acceptsInSpaceBound_of_run U (codeQuery s z S)
        ((codeQuery s z S).length ^ d + d) t
        (configCount k m ((codeQuery s z S).length ^ d + d))
        (le_trans ht hB) hacc hsp
  · -- 非像串 ⇒ `false`
    intro w hw
    cases hb : acceptsInSpace U w (w.length ^ d + d) with
    | false => rfl
    | true =>
      obtain ⟨t, ht, hacc⟩ :=
        acceptsInSpaceBound_true_imp U w _
          (configCount k m (w.length ^ d + d))
          (show U.acceptsInSpaceBound w (w.length ^ d + d)
              (configCount k m (w.length ^ d + d)) = true from hb)
      exact absurd hacc (hNo w hw t ht)

/-- **直接接上 PSPACE 成员资格**：`InlineSimSpec ⇒ codeOracle2Lang ∈ PSPACE`
（复用 `OracleInPSPACE.codeOracle2_in_PSPACE_of_sim`，零新机器）。 -/
theorem codeOracle2_in_PSPACE_of_inline {k m : ℕ} {U : TM (Fin k) (Fin m)} {d : ℕ}
    (h : InlineSimSpec k m U d) : codeOracle2Lang ∈ PSPACE :=
  codeOracle2_in_PSPACE_of_sim (codeQuerySim_of_inline h)

/-! ## §4 空间闭式（两半都要用的那一行）

模拟的每一步占格 `≤ a + c · S`（`a` 常数开销、`c` 每格成本、`S` 是查询里解码出的预算）。
`codeQuery_budget_lt_length` 保证 `S < |w|`，于是总空间是 `|w|` 的多项式。 -/

/-- **`simSpace_le_of_budget`**：`S ≤ n` ⇒ `a + c·S ≤ (a+c)·(n+1)`。
即「每步 `a + c·预算` 格」的一台模拟机，在查询长 `n` 下用 `(a+c)(n+1)` 格 —— 多项式。 -/
theorem simSpace_le_of_budget {a c S n : ℕ} (hS : S ≤ n) :
    a + c * S ≤ (a + c) * (n + 1) := by
  have h1 : c * S ≤ c * n := Nat.mul_le_mul_left c hS
  nlinarith [h1, Nat.zero_le a, Nat.zero_le c, Nat.zero_le n]

/-- 把 `codeQuery_budget_lt_length` 喂进空间闭式：预算 `S` 满足 `S ≤ |codeQuery s z S|`。 -/
theorem budget_le_query_length (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    S ≤ (codeQuery s z S).length :=
  le_of_lt (codeQuery_budget_lt_length s z S)

/-- **模拟的精确空间账**：预算 `S` 下、每步 `a + c·S` 格的模拟，在查询串长
`n = |codeQuery s z S|` 上只需 `(a+c)(n+1)` 格 —— 且 `S ≤ n` —— 两个界一起给。 -/
theorem sim_space_bound (s : SpaceDecider) (z : List Bool) (S a c : ℕ) :
    S ≤ (codeQuery s z S).length ∧
      a + c * S ≤ (a + c) * ((codeQuery s z S).length + 1) :=
  ⟨budget_le_query_length s z S, simSpace_le_of_budget (budget_le_query_length s z S)⟩

end PvsNP

#print axioms PvsNP.runInSpace_some_run
#print axioms PvsNP.acceptsInSpaceBound_true_imp
#print axioms PvsNP.le_configCount_self
#print axioms PvsNP.codeQuerySim_of_inline
#print axioms PvsNP.codeOracle2_in_PSPACE_of_inline
#print axioms PvsNP.simSpace_le_of_budget
#print axioms PvsNP.sim_space_bound
