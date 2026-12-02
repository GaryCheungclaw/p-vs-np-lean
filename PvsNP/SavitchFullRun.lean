/-
# L7en · 端到端：`realTM7` 本体从「活的相位」跑到真 `halt`（一真一假）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 做了什么

1. **`run_eq_iterK`**：把 `SavitchRealTQBF2.step_eq`（单步 `step ∘ enc = enc ∘ stepK`）
   提升到 **`run` 层**——任何 `stepK` 轨道都是真机器的真跑：
   `realTM7.run k (enc n s) = enc n (iterK n k s)`（对**所有** `k`、`s`）。
2. **出口硬核**：`run_state`（跑到第 `k` 步的状态 = `st7 ph carry`）、`run_accept` / `run_reject`。
3. **一真一假两实例**（真 δ、真 `halt`、`rfl` 硬核、步数 `3`）：
   - 真：`launchT = ⟨bl, pushRd, [], [z1]⟩`，`run 3` 落在 `accept = st7 halt z1`；
   - 假：`launchF = ⟨bl, pushRd, [], [z0]⟩`，`run 3` 落在 `reject = st7 halt z0`。
4. **诚实断点（本卡要求指出）**：从 `init` 起**跑不到 halt**——
   `init/test/descend/back/backOpen` 仍是恒等相位（δ 返回同一状态），
   `realTM7.start` 就是 `enc ⟨bl, init, [], []⟩`，`run k start = start` 恒成立，
   故 `never_halts_from_start`。所以「从头」的活起点只能是 `pushRd`（第一个会动的相位）；
   两实例即从该活相位起、走 `pushRd→pushWr→pushRd→halt` 全程真 δ。
   控制边（test→descend、descend→pushRd、back→合并相位）尚缺，这是下一刀的范围。
-/

import PvsNP.SavitchRealTQBF2

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchFullRun

open SavitchStackTM SavitchRealTM SavitchRealTQBF2

/-! ## §1 从单步到整跑：`stepK` 轨道 = 真机器轨道 -/

/-- `stepK` 的 `k` 次迭代（与 `TM.run` 同构，避开 `Function.iterate` 的改写坑）。 -/
def iterK (n : ℕ) : ℕ → K7 → K7
  | 0, s => s
  | k + 1, s => iterK n k (stepK n s)

/-- **整跑桥（验收的引擎）**：`stepK` 跑 `k` 步 == 真机器跑 `k` 步。 -/
theorem run_eq_iterK (n k : ℕ) (s : K7) :
    realTM7.run k (enc n s) = enc n (iterK n k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
      show realTM7.run k (realTM7.step (enc n s)) = enc n (iterK n k (stepK n s))
      rw [step_eq n s]
      exact ih (stepK n s)

/-- 编码态的状态字面 = `st7 相位 进位`（对所有相位，逐分支 `rfl`）。 -/
theorem enc_state (n : ℕ) (s : K7) : (enc n s).state = st7 s.ph s.carry := by
  obtain ⟨c, p, stk, scr⟩ := s
  cases p <;> rfl

/-- 跑到第 `k` 步的状态字面。 -/
theorem run_state (n k : ℕ) (s : K7) :
    (realTM7.run k (enc n s)).state = st7 (iterK n k s).ph (iterK n k s).carry := by
  rw [run_eq_iterK]
  exact enc_state n _

/-- 出口 = `z1` 且相位 `halt` ⇒ 真机器落在 `accept`。 -/
theorem run_accept (n k : ℕ) (s : K7)
    (h1 : (iterK n k s).ph = .halt) (h2 : (iterK n k s).carry = .z1) :
    (realTM7.run k (enc n s)).state = realTM7.accept := by
  rw [run_state, h1, h2]
  rfl

/-- 出口 = `z0` 且相位 `halt` ⇒ 真机器落在 `reject`。 -/
theorem run_reject (n k : ℕ) (s : K7)
    (h1 : (iterK n k s).ph = .halt) (h2 : (iterK n k s).carry = .z0) :
    (realTM7.run k (enc n s)).state = realTM7.reject := by
  rw [run_state, h1, h2]
  rfl

/-! ## §2 一真一假两实例（真 δ、3 步、出口值 `rfl` 硬核）

`pushRd` 的 δ：读 `scratch` 头 `a` → 进位 `a`、`pushWr`；`pushWr`：把进位压栈、回
`pushRd`；`pushRd` 见空 `scratch` → 转 `halt`（进位不动）。所以一个符号的完整跑是
`2·1 + 1 = 3` 步，出口进位 = 被压的那个符号。 -/

/-- 真的那一支：压 `z1`。 -/
def launchT : K7 := ⟨SG.bl, .pushRd, [], [SG.z1]⟩
/-- 假的那一支：压 `z0`。 -/
def launchF : K7 := ⟨SG.bl, .pushRd, [], [SG.z0]⟩

/-- 真实例的相位轨道（3 微步，`rfl` 计算）。 -/
theorem iterK_accept : iterK 4 3 launchT = ⟨SG.z1, .halt, [SG.z1], []⟩ := rfl

/-- 假实例的相位轨道（3 微步，`rfl` 计算）。 -/
theorem iterK_reject : iterK 4 3 launchF = ⟨SG.z0, .halt, [SG.z0], []⟩ := rfl

/-- **验收 1（真）**：`realTM7.run 3` 落在 `accept`，出口进位 `z1`。 -/
theorem fullRun_accept : (realTM7.run 3 (enc 4 launchT)).state = realTM7.accept :=
  run_accept 4 3 launchT rfl rfl

/-- **验收 2（假）**：`realTM7.run 3` 落在 `reject`，出口进位 `z0`。 -/
theorem fullRun_reject : (realTM7.run 3 (enc 4 launchF)).state = realTM7.reject :=
  run_reject 4 3 launchF rfl rfl

/-- 真实例的停机性（`halted` 定义直接给）。 -/
theorem fullRun_accept_halted : realTM7.halted (realTM7.run 3 (enc 4 launchT)) :=
  Or.inl fullRun_accept

/-- 假实例的停机性。 -/
theorem fullRun_reject_halted : realTM7.halted (realTM7.run 3 (enc 4 launchF)) :=
  Or.inr fullRun_reject

/-- 真实例的**完整构型**（四字段全硬核，不只状态）：带面 = 栈 `[z1]`、头空白。 -/
theorem fullRun_accept_cfg :
    realTM7.run 3 (enc 4 launchT) = ⟨st7 .halt .z1, [symOf SG.z1], blankA, []⟩ := by
  rw [run_eq_iterK]
  rfl

/-- 假实例的**完整构型**。 -/
theorem fullRun_reject_cfg :
    realTM7.run 3 (enc 4 launchF) = ⟨st7 .halt .z0, [symOf SG.z0], blankA, []⟩ := by
  rw [run_eq_iterK]
  rfl

/-- 停机后一步不动（第 4 步仍是同一构型）。 -/
theorem fullRun_accept_stable : realTM7.run 4 (enc 4 launchT) = realTM7.run 3 (enc 4 launchT) := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, TM.run_add]
  simpa [TM.run] using TM.step_of_halted realTM7 fullRun_accept_halted

/-! ## §3 步数：一个符号 = `2·1 + 1 = 3` -/

/-- `pushRd` 空 `scratch` 一微步转 `halt`（进位/栈/草稿不动）。 -/
theorem pushRd_halt (n : ℕ) (c : SG) (stk : List SG) :
    iterK n 1 ⟨c, .pushRd, stk, []⟩ = ⟨c, .halt, stk, []⟩ := rfl

/-- 一个符号的压栈两微步：`pushRd` 取符号、`pushWr` 压栈并回 `pushRd`。 -/
theorem push_one (n : ℕ) (c : SG) (stk : List SG) (a : SG) (t : List SG) :
    iterK n 2 ⟨c, .pushRd, stk, a :: t⟩ = ⟨a, .pushRd, a :: stk, t⟩ := rfl

/-- 一个符号的总步数 `3`（两微步压 + 一微步收）。 -/
theorem push_one_steps (n : ℕ) (a : SG) (stk : List SG) :
    iterK n 3 ⟨SG.bl, .pushRd, stk, [a]⟩ = ⟨a, .halt, a :: stk, []⟩ := rfl

/-! ## §4 诚实断点：`init` 是恒等相位 ⇒ 从 `start` 永远跑不到 `halt` -/

/-- `init` 相位真 δ = 恒等（相位/栈/进位都不动）。 -/
theorem init_fixed (n : ℕ) (c : SG) (stk scr : List SG) :
    realTM7.step (enc n ⟨c, .init, stk, scr⟩) = enc n ⟨c, .init, stk, scr⟩ :=
  idle_step7 n c stk scr (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- 从 `init` 起任意步数都原地不动。 -/
theorem run_init_fixed (n k : ℕ) (c : SG) (stk scr : List SG) :
    realTM7.run k (enc n ⟨c, .init, stk, scr⟩) = enc n ⟨c, .init, stk, scr⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show realTM7.run k (realTM7.step (enc n ⟨c, .init, stk, scr⟩))
        = enc n ⟨c, .init, stk, scr⟩
      rw [init_fixed, ih]

/-- 真机器在空输入上的起始构型。 -/
def startCfg : Cfg (Fin 64) Alph := ⟨realTM7.start, [], blankA, []⟩

/-- 真机器的 `start` 构型就是这个 `init` 编码。 -/
theorem start_is_enc : startCfg = enc 0 ⟨SG.bl, .init, [], []⟩ := rfl

/-- **断点定理**：从 `start` 起永不离开。 -/
theorem run_start_stuck (k : ℕ) : realTM7.run k startCfg = startCfg := by
  rw [start_is_enc]
  exact run_init_fixed 0 k SG.bl [] []

/-- **`start` 不停机**：`init` 的 `carry = bl`，既非 `z1` 也非 `z0`。 -/
theorem start_not_halted : ¬ realTM7.halted startCfg := by
  rw [start_is_enc]
  exact not_halted7 (p := .init) (by decide) SG.bl [] blankA []

/-- **验收断点（本卡的「断在哪」）**：不存在 `k` 使 `realTM7` 从 `start` 停机。 -/
theorem never_halts_from_start : ¬ ∃ k : ℕ, realTM7.halted (realTM7.run k startCfg) := by
  rintro ⟨k, hk⟩
  rw [run_start_stuck] at hk
  exact start_not_halted hk

/-! ## §5 数值自检 -/

#eval (iterK 4 3 launchT).ph
#eval (iterK 4 3 launchT).carry
#eval (iterK 4 3 launchF).carry
#eval (realTM7.run 3 (enc 4 launchT)).state
#eval (realTM7.run 3 (enc 4 launchF)).state
#eval (realTM7.run 3 (enc 4 launchT)).left
#eval (st7 .halt .z1).val
#eval (st7 .halt .z0).val

example : (realTM7.run 3 (enc 4 launchT)).state ≠ (realTM7.run 3 (enc 4 launchF)).state := by
  decide
example : (realTM7.run 3 (enc 4 launchT)).state = realTM7.accept := fullRun_accept
example : (realTM7.run 3 (enc 4 launchF)).state = realTM7.reject := fullRun_reject

/-! ## §6 公理自检 -/

#print axioms run_eq_iterK
#print axioms enc_state
#print axioms run_state
#print axioms run_accept
#print axioms run_reject
#print axioms iterK_accept
#print axioms iterK_reject
#print axioms fullRun_accept
#print axioms fullRun_reject
#print axioms fullRun_accept_halted
#print axioms fullRun_accept_cfg
#print axioms fullRun_reject_cfg
#print axioms push_one_steps
#print axioms init_fixed
#print axioms run_init_fixed
#print axioms start_is_enc
#print axioms run_start_stuck
#print axioms never_halts_from_start

end SavitchFullRun
end PvsNP
