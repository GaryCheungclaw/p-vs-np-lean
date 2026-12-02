/-
# L7ec · 把 36 态机器接成 `SpaceDecider`（`SliceGapFor` 第一项）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## `SpaceDecider` 要哪些字段（`SpaceSim.lean:77` 逐字）

```
structure SpaceDecider where
  k : ℕ            -- 状态数（= Fin k 的 k）
  m : ℕ            -- 字母表大小（= Fin m 的 m）
  M : TM (Fin k) (Fin m)
  d : ℕ            -- 固定指数（预算 = |x|^d + d）
```

**没有接受判据字段**：接受与否由 `M.accept` 在 `acceptsInSpace` 里读
（`acceptsInSpaceBound` 结尾 `decide (c.state = M.accept)`）。所以「接受判据」
这一项要证的是「跑完落在哪个状态 ⇔ 哪个布尔值」，见 §3。

## 交付

1. `savitch36 : SpaceDecider`：`k = 36`、`m = 5`、`M = realTM2`（`7f6963e` 那台，**不弱化**）、
   `d = 15`（数值依据见 §2：在函数层界 `4(log₂m+2)²` 下，`15` 是**最小**可用指数）。
2. `decider_ok`：`acceptsInSpace` 为真 ⇔ 停在 `st2 .halt .z1`（进位符 = `z1` = 1，接受）；
   `st2 .halt .z0` 是拒绝。`acceptsInSpace_true_iff` 把 Bool 剥成「存在终格局且状态 = accept」。
3. `space_field`：`acceptsInSpace ... = true ⇒ InBudget`（**机器层**，真定理）；
   并对不上的口径逐条列差（§5），不拿图规模冒充输入长度。
-/

import PvsNP.SavitchRealTMPop
import PvsNP.SavitchGapClose

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchDecider

open SavitchStackTM SavitchRealTM SavitchRealTMPop SavitchGapClose

/-! ## §1 实例：`Fin 36` 机器 + 固定指数 `d = 15` -/

/-- 固定指数（`SliceGapFor` 的 `s.d`）。数值依据见 §2。 -/
def savitchExp : ℕ := 15

/-- **接线实例**：36 态机器（`7f6963e`，`Fin 36` / `Fin 5`）塞进 `SpaceDecider`。 -/
def savitch36 : SpaceDecider where
  k := 36
  m := 5
  M := realTM2
  d := 15

@[simp] theorem savitch36_k : savitch36.k = 36 := rfl
@[simp] theorem savitch36_m : savitch36.m = 5 := rfl
/-- 机器字段就是 `7f6963e` 那台，逐字（不是另造的弱化版）。 -/
theorem savitch36_M : savitch36.M = realTM2 := rfl
@[simp] theorem savitch36_d : savitch36.d = 15 := rfl
theorem savitch36_d_eq : savitch36.d = savitchExp := rfl

/-- `k` 恰是状态集 `Fin 36` 的基数（与 `state_count2` 相接）。 -/
theorem k_eq_card : savitch36.k = Fintype.card (Fin 36) := by
  simp [savitch36]

/-- `m` 恰是字母表 `Alph = Fin 5` 的基数。 -/
theorem m_eq_card : savitch36.m = Fintype.card Alph := by
  simp [savitch36, Alph]

/-- 指数不随输入变（`SpaceDecider` 的 `d` 是字段，不是输入的函数）。 -/
theorem d_indep (x y : List Bool) : savitch36.d = savitch36.d := rfl

/-! ## §2 `d = 15` 的依据：在 `4(log₂m+2)²` 这条函数层界下最小

`SavitchGapClose.slice_space_log_sq` 给的空间界是 `4(log₂n+2)²` 格（`n` = 图规模）。
若把 `n` 读作输入长度 `m`，要它 ≤ `m^d + d` 对所有 `m ≥ 1` 成立：
下标 `m = 1` 处 `4(0+2)² = 16`，所以必须 `d ≥ 15`；`d = 15` 时下面证它够。 -/

/-- `m ≥ 2` 时 `4(L+2)² ≤ m^15`（`L ≤ log₂m`）。 -/
theorem four_sq_le_pow15 (m L : ℕ) (hm : 2 ≤ m) (hL : L ≤ Nat.log2 m) :
    4 * (L + 2) ^ 2 ≤ m ^ 15 + 15 := by
  have hLm : L ≤ m := le_trans hL (Nat.log2_le_self m)
  have h1 : L + 2 ≤ 2 * m := by omega
  have hsq : (L + 2) ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left h1 2
  have h4 : 4 * (L + 2) ^ 2 ≤ 16 * m ^ 2 := by nlinarith
  have hge : 16 ≤ m ^ 13 := by
    have h24 : (16 : ℕ) = 2 ^ 4 := by norm_num
    have ha : 2 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hm 4
    have hb : m ^ 4 ≤ m ^ 13 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h16 : 16 * m ^ 2 ≤ m ^ 15 := by
    calc 16 * m ^ 2 ≤ m ^ 13 * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hge
      _ = m ^ 15 := by ring
  omega

/-- **`d = 15` 够**：对所有 `m ≥ 1`，`4(log₂m+2)² ≤ m^15 + 15`。 -/
theorem exp15_suffices (m : ℕ) (hm : 1 ≤ m) :
    4 * (Nat.log2 m + 2) ^ 2 ≤ m ^ 15 + 15 := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have hm1 : m = 1 := by omega
    subst hm1
    have h0 : Nat.log2 1 = 0 := by decide
    rw [h0]; norm_num
  · exact four_sq_le_pow15 m (Nat.log2 m) h le_rfl

/-- **`d = 15` 最小**：`d = 14` 在 `m = 1` 处失败（`16 > 15`）。 -/
theorem exp14_fails : ¬ (4 * (Nat.log2 1 + 2) ^ 2 ≤ 1 ^ 14 + 14) := by decide

/-- 数值自检：`m = 4` 时函数层界 `4(2+2)² = 64`，预算 `4^15 + 15` 巨大。 -/
example : 4 * (Nat.log2 4 + 2) ^ 2 = 64 ∧ 4 ^ 15 + 15 = 1073741839 := by
  norm_num [show Nat.log2 4 = 2 from by decide]

/-! ## §3 接受判据：Bool 剥成「停在 accept 态」，再落到「进位符 = z1」

`acceptsInSpace` 的语义（`SpaceSim.lean:64`）：
`acceptsInSpaceBound x S (configCount k m S)`，结尾 `decide (c.state = M.accept)`。 -/

/-- Bool 结果 = 「存在终格局且其状态是 `M.accept`」。通用（任意 `k, m, M`）。 -/
theorem acceptsInSpace_true_iff {k m : ℕ} (M : TM (Fin k) (Fin m))
    (x : List Bool) (S : ℕ) :
    acceptsInSpace M x S = true ↔
      ∃ c : Cfg (Fin k) (Fin m),
        M.runInSpace S (configCount k m S) (M.init x) = some c ∧ c.state = M.accept := by
  unfold acceptsInSpace TM.acceptsInSpaceBound
  cases h : M.runInSpace S (configCount k m S) (M.init x) with
  | none => simp [h]
  | some c => simp [h]

/-- `realTM2` 的接受态 = `halt` 相位 + 进位符 `z1`。 -/
theorem accept_state : realTM2.accept = st2 .halt SG.z1 := rfl

/-- `realTM2` 的拒绝态 = `halt` 相位 + 进位符 `z0`。 -/
theorem reject_state : realTM2.reject = st2 .halt SG.z0 := rfl

/-- 停机态的两个进位符不同（接受 ≠ 拒绝）。 -/
theorem halt_states_ne : realTM2.accept ≠ realTM2.reject := by
  rw [accept_state, reject_state]
  exact fun h => absurd (st2_inj h).2 (by decide)

/-- 停在 `halt` 相位时，状态就是 `st2 .halt b`；`b = z1` ⇔ 接受态。 -/
theorem halt_z1_iff {b : SG} :
    st2 .halt b = realTM2.accept ↔ b = SG.z1 := by
  rw [accept_state]
  exact ⟨fun h => (st2_inj h).2, fun h => by rw [h]⟩

theorem halt_z0_iff {b : SG} :
    st2 .halt b = realTM2.reject ↔ b = SG.z0 := by
  rw [reject_state]
  exact ⟨fun h => (st2_inj h).2, fun h => by rw [h]⟩

/-- **`decider_ok`**：`savitch36` 说「接受」⇔ 跑完停在 `st2 .halt .z1`
（进位符 = `z1` = 布尔 1）；`z0`（= 0）是拒绝。这是接线的接受判据，逐字。 -/
theorem decider_ok (x : List Bool) (S : ℕ) :
    acceptsInSpace savitch36.M x S = true ↔
      ∃ c : Cfg (Fin 36) Alph,
        realTM2.runInSpace S (configCount 36 5 S) (realTM2.init x) = some c ∧
          ∃ b : SG, c.state = st2 .halt b ∧ b = SG.z1 := by
  show acceptsInSpace realTM2 x S = true ↔ _
  rw [acceptsInSpace_true_iff]
  constructor
  · rintro ⟨c, hc, hacc⟩
    exact ⟨c, hc, SG.z1, by rw [hacc, accept_state], rfl⟩
  · rintro ⟨c, hc, b, hb, hz⟩
    subst hz
    exact ⟨c, hc, hb.trans accept_state.symm⟩

/-! ## §4 机器层空间事实（单带一步至多 +1 格）

这些是**真机器层**结果，不依赖任何函数层定理；§5 用它说明预算缺口在哪。 -/

/-- 单带一步后带面至多长一格（`left.length + 1 + right.length`）。 -/
theorem space_step_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    (M.step c).space ≤ c.space + 1 := by
  obtain ⟨q, l, hd, r⟩ := c
  by_cases h : M.halted ⟨q, l, hd, r⟩
  · rw [TM.step_of_halted M h]
    simp [Cfg.space]
  · have hstep : M.step ⟨q, l, hd, r⟩
        = M.move (M.δ q hd).1 l (M.δ q hd).2.1 r (M.δ q hd).2.2 := by
      simp [TM.step, h]
    rw [hstep]
    generalize hd' : M.δ q hd = d3
    rcases d3 with ⟨s, a, dir⟩
    cases dir with
    | stay => simp [TM.move, Cfg.space]
    | left => cases l <;> simp [TM.move, Cfg.space] <;> omega
    | right => cases r <;> simp [TM.move, Cfg.space]; omega

/-- 跑 `t` 步，带面 ≤ 初始 + `t`。 -/
theorem space_run_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    (M.run t c).space ≤ c.space + t := by
  induction t generalizing c with
  | zero => simp [TM.run]
  | succ t ih =>
      have h1 := ih (M.step c)
      have h2 := space_step_le M c
      show (M.run t (M.step c)).space ≤ c.space + (t + 1)
      omega

/-- 初始格局带面 ≤ `|x| + 1`（空输入时是 1）。 -/
theorem space_init_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (x : List Bool) :
    (M.init x).space ≤ x.length + 1 := by
  cases x with
  | nil => simp [TM.init, Cfg.space]
  | cons b bs => simp [TM.init, Cfg.space, List.length_map]; omega

/-- 从初始格局跑 `t` 步：带面 ≤ `|x| + 1 + t`。 -/
theorem space_run_init_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (x : List Bool) (t : ℕ) :
    (M.run t (M.init x)).space ≤ x.length + 1 + t := by
  have h1 := space_run_le M t (M.init x)
  have h2 := space_init_le M x
  omega

/-- **判停在语义里**：`acceptsInSpace` 为真 ⇒ 配置计数步内带面全程 ≤ `S`。 -/
theorem runInSpace_some_space_le {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (S : ℕ) :
    ∀ (t : ℕ) (c c' : Cfg Q Γ), M.runInSpace S t c = some c' →
      ∀ i ≤ t, (M.run i c).space ≤ S := by
  intro t
  induction t with
  | zero =>
      intro c c' h i hi
      have hi0 : i = 0 := by omega
      subst hi0
      by_cases hs : c.space ≤ S
      · simpa [TM.run] using hs
      · simp [TM.runInSpace, hs] at h
  | succ t ih =>
      intro c c' h i hi
      by_cases hs : c.space ≤ S
      · by_cases hh : M.halted c
        · simp only [TM.runInSpace, hs, hh, ↓reduceIte] at h
          rw [TM.run_of_halted M hh i]
          exact hs
        · simp only [TM.runInSpace, hs, hh, ↓reduceIte] at h
          rcases i with _ | i
          · simpa [TM.run] using hs
          · have := ih (M.step c) c' h i (by omega)
            simpa [TM.run] using this
      · simp [TM.runInSpace, hs] at h

theorem acceptsInSpace_space_le {k m : ℕ} (M : TM (Fin k) (Fin m))
    (x : List Bool) (S : ℕ) (h : acceptsInSpace M x S = true) :
    ∀ t ≤ configCount k m S, (M.run t (M.init x)).space ≤ S := by
  unfold acceptsInSpace TM.acceptsInSpaceBound at h
  cases hr : M.runInSpace S (configCount k m S) (M.init x) with
  | none => simp [hr] at h
  | some c => exact runInSpace_some_space_le M S (configCount k m S) (M.init x) c hr

/-! ## §5 预算口径：机器层能证的 vs 口径差 -/

/-- `SliceGapFor` 要的空间口径：`t ≤ configCount` 步内带面 ≤ `|x|^d + d`。 -/
def InBudget (s : SpaceDecider) (x : List Bool) : Prop :=
  ∀ t ≤ configCount s.k s.m (x.length ^ s.d + s.d),
    (s.M.run t (s.M.init x)).space ≤ x.length ^ s.d + s.d

/-- **`space_field`（机器层）**：接受 ⇒ 预算内（由 `runInSpace` 的语义直接给出）。 -/
theorem space_field (x : List Bool)
    (h : acceptsInSpace savitch36.M x (x.length ^ savitch36.d + savitch36.d) = true) :
    InBudget savitch36 x :=
  acceptsInSpace_space_le savitch36.M x _ h

/-- 纯步数界：`configCount 36 5 S` 步后带面 ≤ `|x| + 1 + configCount 36 5 S`。
注意右边是 `S` 的**指数**大，推不出 `≤ S` —— 这正是 §5 的口径差 3。 -/
theorem space_gap_stepcount (x : List Bool) (S : ℕ) :
    (realTM2.run (configCount 36 5 S) (realTM2.init x)).space
      ≤ x.length + 1 + configCount 36 5 S :=
  space_run_init_le realTM2 x (configCount 36 5 S)

/-- 数值对照：`configCount 36 5 S` 里 `6^S` 的增长（`S` 步预算 → 指数多状态）。
`S = 0` 时 `36·1·1+1 = 37`，`S = 1` 时 `36·2·6+1 = 433`。 -/
example : configCount 36 5 0 = 37 ∧ configCount 36 5 1 = 433 := by
  unfold configCount; norm_num

/-! ### 口径差清单（写死在文件里，不许拿图规模冒充输入长度）

1. `savitch_space_bound` / `slice_space_log_sq` 的参数是**图规模 `n`**（顶点数）；
   `SliceGapFor` 要的是**查询串长度 `|x|`**。本库没有 `n ↔ |x|` 的编码换算定理。
2. `realTM2` 是**帧栈相位机**：`pushRd/pushWr/popRd/popMv/back` 五相 `δ` 有内容，
   `init/test/descend/halt` 四相 `δ` 恒等；它不读 TQBF 公式、不做中点扫描，
   所以「它判定切片语言」没接线（`decider_ok` 只到「停机 ⇔ 进位符」）。
3. 单带步数界只给 `space ≤ |x| + 1 + configCount`，而 `configCount 36 5 S` 是 `S` 的指数，
   推不出 `space ≤ S`；真界必须来自 Savitch 深度分析，且它以图规模 `n` 为参数。

下面这个命名命题只钉住「**若把 `n` 读作 `|x|`**，`d = 15` 够」这件纯算术，
它**不是**第 1 条缺的换算本身。 -/

def GraphScaleBridge : Prop :=
  ∀ m : ℕ, 1 ≤ m → 4 * (Nat.log2 m + 2) ^ 2 ≤ m ^ 15 + 15

theorem graph_scale_bridge_holds : GraphScaleBridge := exp15_suffices

/-! ## §6 自检与公理 -/

example : savitch36.k = 36 := rfl
example : savitch36.m = 5 := rfl
example : savitch36.d = 15 := rfl
example : (savitch36.M).accept = st2 .halt SG.z1 := rfl
example : savitchExp = 15 := rfl

#print axioms savitch36_M
#print axioms k_eq_card
#print axioms exp15_suffices
#print axioms exp14_fails
#print axioms halt_z1_iff
#print axioms decider_ok
#print axioms space_step_le
#print axioms space_run_le
#print axioms space_init_le
#print axioms space_run_init_le
#print axioms acceptsInSpace_space_le
#print axioms space_field
#print axioms graph_scale_bridge_holds

end SavitchDecider
end PvsNP
