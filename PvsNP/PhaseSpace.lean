import PvsNP.CertEnumTM

/-!
# S2-N75 · 逐相空间上界（`PhaseSpace`）

本卡补 `PvsNP/CertEnumTM.lean` §3 自述卡点第 1 条：`enumPeak` 是**各阶段预算的最大值**，
但仓库没证过「机器实际峰值就能取这个 `max`」。现有空间定理只到 `space ≤ 入口 + 步数`
（单步涨一格），没有逐相上界。

## 本文件说什么（诚实边界先摆上）

`Cfg.space c = c.left.length + 1 + c.right.length`，且**沿运行单调不降**
（`PvsNP.space_le_step_space`）。由此有两件必须明说的事：

* 一旦写下就不回收 —— 「清场」（写空白）**不减少 `space`**，因为 `space` 数的是长度不是内容。
  所以「第二阶段复用第一阶段带子后清场」既不省空间，也不能把峰值压回第一阶段之下。
* 两相拼接的**真账是加法**（§2 `twoPhase_space_add`）；
  `max` 只有在「第二阶段**从第一阶段出口续跑**仍装进工作预算」时才成立
  （§2 `twoPhase_space_max`）。把第二阶段的「隔离跑峰值」直接拿去替换——**是错的**，
  §2 给了可证伪的反例（`twoPhase_space_max_fails`）。

判据：零 sorry / 零 admit；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP
namespace PhaseSpace

open PvsNP

/-! ## §1 单相空间：只数「向右多写一格」的步

`space` 只有一种涨法：右移到最右端外再多写一格。左移/右上都有格子时长度不变。
所以单相的空间增长 = 这一相里「在右端外新写一格」的次数，而不是步数。 -/

/-- **延长步计数**：跑 `k` 步里，`space` 严格增加的那些步有几条。
（每次增加必为 `+1`，见 `PvsNP.step_space_le_succ`。） -/
def extendCount {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) : ℕ → Cfg Q Γ → ℕ
  | 0, _ => 0
  | k + 1, c =>
      (if c.space < (M.step c).space then 1 else 0) + extendCount M k (M.step c)

/-- **§1 主引理**：`k` 步之后的空间 ≤ 入口空间 + 这一相里延长了几格。 -/
theorem space_le_add_extendCount {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) :
    ∀ (k : ℕ) (c : Cfg Q Γ), (M.run k c).space ≤ c.space + extendCount M k c := by
  intro k
  induction k with
  | zero => intro c; simp [TM.run, extendCount]
  | succ k ih =>
    intro c
    have hstep : (M.step c).space
        ≤ c.space + (if c.space < (M.step c).space then 1 else 0) := by
      by_cases h : c.space < (M.step c).space
      · simp only [h, if_true]
        have := step_space_le_succ M c
        omega
      · simp only [h, if_false, Nat.add_zero]
        have hm := space_le_step_space M c
        omega
    have h2 := ih (M.step c)
    show (M.run k (M.step c)).space
      ≤ c.space + ((if c.space < (M.step c).space then 1 else 0)
          + extendCount M k (M.step c))
    omega

/-- 延长步数 ≤ 总步数（所以 §1 的界永不比「入口 + 步数」更松）。 -/
theorem extendCount_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) :
    ∀ (k : ℕ) (c : Cfg Q Γ), extendCount M k c ≤ k := by
  intro k
  induction k with
  | zero => intro c; simp [extendCount]
  | succ k ih =>
    intro c
    have h := ih (M.step c)
    show (if c.space < (M.step c).space then 1 else 0) + extendCount M k (M.step c) ≤ k + 1
    split <;> omega

/-- **§1 交付（卡片形状）**：这一相最多延长 `outputLen` 格，则
`space(出口) ≤ outputLen + space(入口)`。

⚠️ 形状上就是 `outputLen + 入口`，**不是** `入口 + 步数`：步数比 `outputLen` 大得多，
真正吃空间的是「新写了多少格」，由 `hout` 单独交代（对具体机器是结构性的账）。 -/
theorem phase_space_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (k : ℕ) (cfg : Cfg Q Γ)
    (outputLen : ℕ) (hout : extendCount M k cfg ≤ outputLen) :
    (M.run k cfg).space ≤ outputLen + cfg.space := by
  have h := space_le_add_extendCount M k cfg
  omega

/-- 推论：把「步数形状」的旧界也接上（它对任意机器都成立，但只是退化情形）。 -/
theorem phase_space_le_steps {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (k : ℕ)
    (cfg : Cfg Q Γ) : (M.run k cfg).space ≤ cfg.space + k :=
  run_space_le_add M k cfg

/-! ## §2 两相拼接：真账是加法，`max` 需要续跑假设

`run (k₁+k₂) cfg = run k₂ (run k₁ cfg)`（`TM.run_add`）。因此第二阶段的空间是
**从第一阶段的出口续跑**，它的入口不一定等于「隔离跑」的入口。 -/

/-- **§2 无条件真界（加法）**：总空间 ≤ 第一阶段出口空间 + 第二阶段续跑的延长格数。 -/
theorem twoPhase_space_add {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (k1 k2 : ℕ)
    (cfg : Cfg Q Γ) :
    (M.run (k1 + k2) cfg).space
      ≤ (M.run k1 cfg).space + extendCount M k2 (M.run k1 cfg) := by
  rw [M.run_add k1 k2 cfg]
  exact space_le_add_extendCount M k2 (M.run k1 cfg)

/-- **§2 交付（`max` 的正确形状）**：若「第二阶段**从第一阶段出口续跑**」的终点空间
≤ `P2`，则总空间 ≤ `max (第一阶段出口空间) P2`。

注意 `h2` 的入口是 `M.run k1 cfg`，**不是**一个全新的初态：
把 `P2` 换成「第二阶段隔离跑的峰值」不合法 —— §2 末尾反例说明为什么。 -/
theorem twoPhase_space_max {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (k1 k2 : ℕ)
    (cfg : Cfg Q Γ) {P2 : ℕ}
    (h2 : (M.run k2 (M.run k1 cfg)).space ≤ P2) :
    (M.run (k1 + k2) cfg).space ≤ max ((M.run k1 cfg).space) P2 := by
  rw [M.run_add k1 k2 cfg]
  exact le_trans h2 (le_max_right _ _)

/-- **§2 反例机**：永不左移，每步在右端外新写一格再右移一格。 -/
def growTM : TM (Fin 3) (Option Bool) where
  start := 0
  accept := 1
  reject := 2
  blank := none
  inp := fun b => some b
  δ := fun _ _ => (0, some true, Dir.right)

/-- 不变式：`state = 0` 且 `right = []` 的格局，一步后仍满足（且 `step` 只在
右侧为空时才延长带子，所以这条正是「每步延长一格」需要的条件）。 -/
theorem growTM_step_inv (c : Cfg (Fin 3) (Option Bool)) (hq : c.state = 0)
    (hr : c.right = []) :
    (growTM.step c).state = 0 ∧ (growTM.step c).right = [] := by
  obtain ⟨q, l, a, r⟩ := c
  have hq' : q = 0 := hq
  have hr' : r = [] := hr
  subst hq'
  subst hr'
  have hhalt : ¬ growTM.halted ⟨0, l, a, []⟩ := by
    simp [TM.halted, growTM]
  rw [TM.step, if_neg hhalt]
  simp [growTM, TM.move]

/-- 反例机在 `state = 0`、`right = []` 的格局上：一步正好多占一格。 -/
theorem growTM_step_space (c : Cfg (Fin 3) (Option Bool)) (hq : c.state = 0)
    (hr : c.right = []) : (growTM.step c).space = c.space + 1 := by
  obtain ⟨q, l, a, r⟩ := c
  have hq' : q = 0 := hq
  have hr' : r = [] := hr
  subst hq'
  subst hr'
  have hhalt : ¬ growTM.halted ⟨0, l, a, []⟩ := by
    simp [TM.halted, growTM]
  rw [TM.step, if_neg hhalt]
  simp [growTM, TM.move, Cfg.space]
  try omega

/-- 反例机跑 `t` 步：不变式保持。 -/
theorem growTM_run_inv (t : ℕ) (c : Cfg (Fin 3) (Option Bool)) (hq : c.state = 0)
    (hr : c.right = []) :
    (growTM.run t c).state = 0 ∧ (growTM.run t c).right = [] := by
  induction t generalizing c with
  | zero => exact ⟨hq, hr⟩
  | succ t ih =>
    show (growTM.run t (growTM.step c)).state = 0 ∧ (growTM.run t (growTM.step c)).right = []
    obtain ⟨h1, h2⟩ := growTM_step_inv c hq hr
    exact ih (growTM.step c) h1 h2

/-- 反例机从 `state = 0`、`right = []` 出发：`t` 步后空间恰为入口 `+ t`。 -/
theorem growTM_run_space (t : ℕ) (c : Cfg (Fin 3) (Option Bool)) (hq : c.state = 0)
    (hr : c.right = []) : (growTM.run t c).space = c.space + t := by
  induction t generalizing c with
  | zero => simp [TM.run]
  | succ t ih =>
    show (growTM.run t (growTM.step c)).space = c.space + (t + 1)
    obtain ⟨h1, h2⟩ := growTM_step_inv c hq hr
    rw [ih (growTM.step c) h1 h2, growTM_step_space c hq hr]
    omega

/-- 反例机初态的空间 = 1。 -/
theorem growTM_init_space : (growTM.init []).space = 1 := by
  simp [TM.init, Cfg.space]

/-- 反例机初态在状态 `0`。 -/
theorem growTM_init_state : (growTM.init []).state = 0 := by
  simp [TM.init, growTM]

/-- 反例机初态右侧为空。 -/
theorem growTM_init_right : (growTM.init []).right = [] := by
  simp [TM.init]

/-- **§2 核心否证**：两相都只「延长 1 格」的预算（`max = 2`），拼接后却占 3 格。

`k₁ = 1`（第一阶段延长 1 格，出口空间 2），`k₂ = 1`（隔离跑也是 2），
但 `run 2` 的实际空间是 `1 + 2 = 3 > max 2 2`。
**这说明：用「隔离跑峰值」替代 `h2` 里的「续跑终点」是错的——`enumPeak` 的 `max` 需要续跑假设。** -/
theorem twoPhase_space_max_fails :
    ¬ ((growTM.run 2 (growTM.init [])).space
        ≤ max ((growTM.run 1 (growTM.init [])).space)
              ((growTM.run 1 (growTM.init [])).space)) := by
  intro h
  have hfull := growTM_run_space 2 (growTM.init []) growTM_init_state growTM_init_right
  have hone := growTM_run_space 1 (growTM.init []) growTM_init_state growTM_init_right
  rw [hfull, hone, growTM_init_space] at h
  norm_num at h

/-! ## §3 收口：接 `CertEnumTM.enumPeak`

`enumPeak q K n = max (q.eval n + 2) (2·u + 2 + 8·(u+2)²)`，`u = q.eval n ^ K + K`。
下面把 §2 的 `max` 接到它上面：**条件正是「第二阶段从第一阶段出口续跑」**。 -/

/-- `enumPeak` 就是两段预算的 `max`（展开式）。 -/
theorem enumPeak_eq (q : Polynomial ℕ) (K n : ℕ) :
    CertEnumTM.enumPeak q K n
      = max (q.eval n + 2)
            (2 * (q.eval n ^ K + K) + 2 + 8 * (q.eval n ^ K + K + 2) ^ 2) := rfl

/-- **§3 交付**：给定两段各自的账（`h1` 第一阶段出口 ≤ 计数器预算，
`h2` 第二阶段**续跑**终点 ≤ 工作预算），拼接后 ≤ `enumPeak`。

`h2` 的入口是 `M.run k1 cfg`（续跑），不是隔离跑 —— 见 §2 反例。 -/
theorem twoStage_le_enumPeak {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (k1 k2 : ℕ)
    (cfg : Cfg Q Γ) (q : Polynomial ℕ) (K n : ℕ)
    (h1 : (M.run k1 cfg).space ≤ q.eval n + 2)
    (h2 : (M.run k2 (M.run k1 cfg)).space
            ≤ 2 * (q.eval n ^ K + K) + 2 + 8 * (q.eval n ^ K + K + 2) ^ 2) :
    (M.run (k1 + k2) cfg).space ≤ CertEnumTM.enumPeak q K n := by
  rw [M.run_add k1 k2 cfg]
  exact le_trans h2 (CertEnumTM.enumWork_le_enumPeak q K n)

/-- **§3 落地（枚举相单独）**：枚举阶段计数器 `m + 2`（`m ≤ q.eval n`）装进 `enumPeak`。 -/
theorem counter_stage_le_enumPeak (q : Polynomial ℕ) (K n m : ℕ) (hm : m ≤ q.eval n) :
    m + 2 ≤ CertEnumTM.enumPeak q K n :=
  le_trans (by omega) (CertEnumTM.enumCounter_le_enumPeak q K n)

/-- **§3 落地（验证相单独）**：验证阶段 `2u + 2 + 8(u+2)²` 装进 `enumPeak`。 -/
theorem work_stage_le_enumPeak (q : Polynomial ℕ) (K n : ℕ) :
    2 * (q.eval n ^ K + K) + 2 + 8 * (q.eval n ^ K + K + 2) ^ 2
      ≤ CertEnumTM.enumPeak q K n :=
  CertEnumTM.enumWork_le_enumPeak q K n

end PhaseSpace
end PvsNP

#print axioms PvsNP.PhaseSpace.space_le_add_extendCount
#print axioms PvsNP.PhaseSpace.extendCount_le
#print axioms PvsNP.PhaseSpace.phase_space_le
#print axioms PvsNP.PhaseSpace.twoPhase_space_add
#print axioms PvsNP.PhaseSpace.twoPhase_space_max
#print axioms PvsNP.PhaseSpace.growTM_run_space
#print axioms PvsNP.PhaseSpace.twoPhase_space_max_fails
#print axioms PvsNP.PhaseSpace.twoStage_le_enumPeak
#print axioms PvsNP.PhaseSpace.enumPeak_eq
