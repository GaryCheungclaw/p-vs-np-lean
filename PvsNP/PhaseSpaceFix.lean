import PvsNP.PhaseSpace

/-!
# S2-N76 · 修账：`max` 改加法记账（`enumPeakAdd`）+ 复用不变式否证

背景：`PvsNP/PhaseSpace.lean` 的 `twoPhase_space_max_fails` 已经把「两相取 `max`」
证伪了：`Cfg.space` 沿运行单调不降、写下的格子不回收，所以两相峰值是**加法**账而不是 `max`。

本文件（不改任何既有文件）：

* §1 `enumPeakAdd`：加法峰值 = 计数器相 + 验证相。关键恒等 `enumPeakAdd = certPeak + 1`
  —— 加法记账本身**不引入乘法级膨胀**，只多常数 1；折进 `n^D + D` 形状时 `D` 正好 **+1**（§3）。
* §2 `space_le_enumPeakAdd` / `peak_le_enumPeakAdd`：由 `run` 导出的机器峰值界。
* §3 `enumPeakAdd_bound`：`∃ D, ∀ n, enumPeakAdd q K n ≤ n^D + D`。
* §4 路线 B 的复用不变量：对真实两相结构**不成立**（见 `reuse_invariant_fails_of_capacity` / `reuse_invariant_fails_real`），给出否证与「哪一步越界」。

判据：零 sorry / 零 admit；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP
namespace PhaseSpaceFix

open PvsNP

/-! ## §1 加法记账

`b = q.eval n`，`u = b^K + K`。原 `enumPeak` 取两相 `max`，加法版直接相加。 -/

/-- **加法峰值**：两相空间相加（保守但**有依据**，见 `PhaseSpace.twoPhase_space_add`）。 -/
noncomputable def enumPeakAdd (q : Polynomial ℕ) (K n : ℕ) : ℕ :=
  (q.eval n + 2) + (2 * (q.eval n ^ K + K) + 2 + 8 * (q.eval n ^ K + K + 2) ^ 2)

/-- 加法峰值 ≥ 原 `max` 峰值（加法只会更保守，不会更松）。 -/
theorem enumPeak_le_enumPeakAdd (q : Polynomial ℕ) (K n : ℕ) :
    CertEnumTM.enumPeak q K n ≤ enumPeakAdd q K n := by
  simp only [CertEnumTM.enumPeak, enumPeakAdd]
  exact Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩

/-- 计数器相装进加法峰值。 -/
theorem enumCounter_le_enumPeakAdd (q : Polynomial ℕ) (K n : ℕ) :
    q.eval n + 2 ≤ enumPeakAdd q K n :=
  Nat.le_add_right _ _

/-- 验证相装进加法峰值。 -/
theorem enumWork_le_enumPeakAdd (q : Polynomial ℕ) (K n : ℕ) :
    2 * (q.eval n ^ K + K) + 2 + 8 * (q.eval n ^ K + K + 2) ^ 2 ≤ enumPeakAdd q K n :=
  Nat.le_add_left _ _

/-- **关键恒等**：加法峰值 = `certPeak + 1`。
所以加法记账本身只多常数 1（不引入乘法级膨胀）；折成 `n^D + D` 形状时 `D` 抬 1（§3）。 -/
theorem enumPeakAdd_eq_certPeak_succ (q : Polynomial ℕ) (K n : ℕ) :
    enumPeakAdd q K n = PvsNP.certPeak q K n + 1 := by
  simp only [enumPeakAdd, PvsNP.certPeak]
  ring

/-! ## §2 从 `run` 导出机器峰值界

`h1`：第一相出口装进计数器预算；`h2`：第二相**从第一相出口续跑**新写的格数
（`extendCount`）装进验证预算。两者相加 = `enumPeakAdd`。 -/

/-- **§2 交付（卡片形状）**：`(k₁+k₂)` 步后空间 ≤ 加法峰值。

注意 `h2` 的口径是 `extendCount`（续跑新写的格数），**不是**「隔离跑峰值」——
`PhaseSpace.twoPhase_space_max_fails` 已说明后者不合法。 -/
theorem space_le_enumPeakAdd {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (k1 k2 : ℕ)
    (cfg : Cfg Q Γ) (q : Polynomial ℕ) (K n : ℕ)
    (h1 : (M.run k1 cfg).space ≤ q.eval n + 2)
    (h2 : PhaseSpace.extendCount M k2 (M.run k1 cfg)
            ≤ 2 * (q.eval n ^ K + K) + 2 + 8 * (q.eval n ^ K + K + 2) ^ 2) :
    (M.run (k1 + k2) cfg).space ≤ enumPeakAdd q K n := by
  have hadd := PhaseSpace.twoPhase_space_add M k1 k2 cfg
  simp only [enumPeakAdd]
  omega

/-- **§2 机器峰值（全程）**：同一组假设下，`0..k₁+k₂` **每一步**都装进加法峰值。
（`Cfg.space` 单调 ⇒ 终点装得下就全程装得下，`run_space_le_of_final`。） -/
theorem peak_le_enumPeakAdd {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (k1 k2 : ℕ)
    (cfg : Cfg Q Γ) (q : Polynomial ℕ) (K n : ℕ)
    (h1 : (M.run k1 cfg).space ≤ q.eval n + 2)
    (h2 : PhaseSpace.extendCount M k2 (M.run k1 cfg)
            ≤ 2 * (q.eval n ^ K + K) + 2 + 8 * (q.eval n ^ K + K + 2) ^ 2) :
    ∀ t ≤ k1 + k2, (M.run t cfg).space ≤ enumPeakAdd q K n :=
  run_space_le_of_final M cfg (space_le_enumPeakAdd M k1 k2 cfg q K n h1 h2)

/-- 初态是 `TM.init x` 的版本（`hspace` 的实际使用形状）。 -/
theorem init_peak_le_enumPeakAdd {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (x : List Bool)
    (k1 k2 : ℕ) (q : Polynomial ℕ) (K n : ℕ)
    (h1 : (M.run k1 (M.init x)).space ≤ q.eval n + 2)
    (h2 : PhaseSpace.extendCount M k2 (M.run k1 (M.init x))
            ≤ 2 * (q.eval n ^ K + K) + 2 + 8 * (q.eval n ^ K + K + 2) ^ 2) :
    ∀ t ≤ k1 + k2, (M.run t (M.init x)).space ≤ enumPeakAdd q K n :=
  run_space_le_of_final M (M.init x)
    (space_le_enumPeakAdd M k1 k2 (M.init x) q K n h1 h2)

/-! ## §3 多项式形状：`∃ D, ∀ n, enumPeakAdd ≤ n^D + D`

用 §1 的恒等 `enumPeakAdd = certPeak + 1` 接 `certPeak_le_pow`，只需把 `+1` 吸收进
`n^D + D`（`n ≥ 2` 时把 `D` 抬一战；`n ≤ 1` 时分派给常数）。 -/

/-- **§3 主定理**：加法峰值仍被**单一**指数 `n^D + D` 压住，`D` 只依赖 `q, K`。 -/
theorem enumPeakAdd_bound (q : Polynomial ℕ) (K : ℕ) :
    ∃ D : ℕ, ∀ n : ℕ, enumPeakAdd q K n ≤ n ^ D + D := by
  classical
  obtain ⟨D0, hD0⟩ := PvsNP.certPeak_le_pow q K
  -- 小输入常数（与 `certPeak_le_pow` 同款）
  set A : ℕ := q.eval 1 + q.natDegree
  set C₀ : ℕ := A + 1
  set U₀ : ℕ := C₀ ^ K + K
  set P₀ : ℕ := (C₀ + 1) + (U₀ + 1) + (U₀ + 1) + 8 * (U₀ + 2) ^ 2
  refine ⟨max (D0 + 1) (P₀ + 1), fun n => ?_⟩
  have hbA : q.eval n ≤ n ^ A + A := PvsNP.Growth.eval_le_pow_add q n
  by_cases hsmall : n ≤ 1
  · -- `n ≤ 1`：`enumPeakAdd ≤ P₀ + 1 ≤ D`，右边 `n^D + D ≥ D` 自动成立
    have hpow1 : n ^ A ≤ 1 := by
      have hcases : n = 0 ∨ n = 1 := by omega
      rcases hcases with h0 | h1
      · subst h0; cases A <;> simp
      · subst h1; simp
    have hbC : q.eval n ≤ C₀ := by simp only [C₀]; omega
    have huU : q.eval n ^ K + K ≤ U₀ := by
      simp only [U₀]
      exact Nat.add_le_add_right (Nat.pow_le_pow_left hbC K) K
    have hpeak : PvsNP.certPeak q K n ≤ P₀ := PvsNP.certPeak_le_of_small hbC huU
    have hadd : enumPeakAdd q K n ≤ P₀ + 1 := by
      rw [enumPeakAdd_eq_certPeak_succ]; omega
    have hDle : P₀ + 1 ≤ max (D0 + 1) (P₀ + 1) := Nat.le_max_right _ _
    omega
  · -- `n ≥ 2`：`certPeak + 1 ≤ n^D + D`，`D = max (D0+1) (P₀+1)`
    have hn : 2 ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    have hcert : PvsNP.certPeak q K n ≤ n ^ D0 + D0 := hD0 n
    have hstep1 : n ^ D0 ≤ n ^ (D0 + 1) := Nat.pow_le_pow_right hn1 (Nat.le_succ D0)
    have hstep2 : n ^ (D0 + 1) ≤ n ^ max (D0 + 1) (P₀ + 1) :=
      Nat.pow_le_pow_right hn1 (Nat.le_max_left _ _)
    have hDle : D0 + 1 ≤ max (D0 + 1) (P₀ + 1) := Nat.le_max_left _ _
    have hadd : enumPeakAdd q K n = PvsNP.certPeak q K n + 1 :=
      enumPeakAdd_eq_certPeak_succ q K n
    omega

/-- **§3 接账**：加法峰值接进 `certPeak` 的同一台「费用单」（`SliceGapCert` §3 的入口形状）。 -/
theorem enumPeakAdd_le_certPeak_succ (q : Polynomial ℕ) (K n : ℕ) :
    enumPeakAdd q K n ≤ PvsNP.certPeak q K n + 1 :=
  le_of_eq (enumPeakAdd_eq_certPeak_succ q K n)

/-! ## §4 路线 B：复用不变式

**结论：对真实参数不成立。** 原因是结构性的：`Cfg.space` 单调不降，第二相（验证机）
必须自己写下 `u + 2 = b^K + K + 2` 格，而第一相（计数器）出口只有 `b + 2` 格。

对真实参数 `b ≥ 2`、`K ≥ 1`：`u = b^K + K > b`，所以第二相出口
`u + 2 ≥ space(第一相出口)` **必然**在某一刻被突破 —— 越界发生在**第二相写下验证机
带子的那次延长**，不是末态。

下面把这件事证成两条：一条一般的「容量冲突 ⇒ 不变量假」，一条把 `b < b^K + K` 算清。 -/

/-- 路线 B 的目标形状（第二阶段全程不越出第一阶段出口 extent）。 -/
def ReuseInvariant {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (cfg : Cfg Q Γ)
    (k1 k2 : ℕ) : Prop :=
  ∀ t ≤ k2, (M.run t (M.run k1 cfg)).space ≤ (M.run k1 cfg).space

/-- **§4 否证（一般形状）**：第二相出口至少要 `u+2` 格、第一相出口最多 `b+2` 格，
且 `b < u` ⇒ 复用不变式做不到。 -/
theorem reuse_invariant_fails_of_capacity {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (cfg : Cfg Q Γ) {k1 k2 b u : ℕ}
    (h1 : (M.run k1 cfg).space ≤ b + 2)
    (h2 : u + 2 ≤ (M.run k2 (M.run k1 cfg)).space)
    (hbu : b < u) :
    ¬ ReuseInvariant M cfg k1 k2 := by
  intro hinv
  have hk : (M.run k2 (M.run k1 cfg)).space ≤ (M.run k1 cfg).space := hinv k2 le_rfl
  omega

/-- 真实参数下 `b < b^K + K`（`b ≥ 2`、`K ≥ 1`）：验证相带子比计数器出口长。 -/
theorem real_u_gt_b {b K : ℕ} (hb : 2 ≤ b) (hK : 1 ≤ K) : b < b ^ K + K := by
  have h1 : b ^ 1 ≤ b ^ K := Nat.pow_le_pow_right (by omega) hK
  rw [pow_one] at h1
  omega

/-- **§4 落地**：把 `u = b^K + K` 代进去 —— 真实两相结构的复用不变式**不成立**。 -/
theorem reuse_invariant_fails_real {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (cfg : Cfg Q Γ) {k1 k2 b K : ℕ} (hb : 2 ≤ b) (hK : 1 ≤ K)
    (h1 : (M.run k1 cfg).space ≤ b + 2)
    (h2 : b ^ K + K + 2 ≤ (M.run k2 (M.run k1 cfg)).space) :
    ¬ ReuseInvariant M cfg k1 k2 :=
  reuse_invariant_fails_of_capacity M cfg h1 h2 (real_u_gt_b hb hK)

end PhaseSpaceFix
end PvsNP

#print axioms PvsNP.PhaseSpaceFix.enumPeak_le_enumPeakAdd
#print axioms PvsNP.PhaseSpaceFix.enumPeakAdd_eq_certPeak_succ
#print axioms PvsNP.PhaseSpaceFix.space_le_enumPeakAdd
#print axioms PvsNP.PhaseSpaceFix.peak_le_enumPeakAdd
#print axioms PvsNP.PhaseSpaceFix.init_peak_le_enumPeakAdd
#print axioms PvsNP.PhaseSpaceFix.enumPeakAdd_bound
#print axioms PvsNP.PhaseSpaceFix.reuse_invariant_fails_of_capacity
#print axioms PvsNP.PhaseSpaceFix.real_u_gt_b
#print axioms PvsNP.PhaseSpaceFix.reuse_invariant_fails_real
