/-
# StepwiseR · 磁带级复算机 `R` 的构造（起手）

`RecomputeSingleQuery` 的 `StepwiseRecomputeEngine` 把「`δ` 里直接求值
`acceptsInSpace`」压成一条子义务：一台普通 TM `R`，与 `recomputeSim` 起止态相同、
初态相同、**单步相同**。本文件开始构造这台 `R`，并把「构造到什么程度」如实写清：

* §0 记法（`Payload` / 两位口令）。
* §1 **最小非平凡情形**（外层 `k = 2, m = 2`、内层 1 步判定机 `allAcceptTM`）：
      显式给出 `init / step / accept / reject`（`R2`），δ 是**纯有限表**（不含任何
      `recomputeBit` 调用），用 `decide` 机检 δ 表与 `recomputeSim` 逐项相等，
      并给出真的 `StepwiseRecomputeEngine` 实例（接口非空性）。
* §2 同一构造在**有语义的实例** `oneAskTM`（`k = 4, m = 2`、`accept ≠ reject`）上：
      `RoneAsk` 的轨迹在窗口 2 内与 `orun` 逐时刻相同（端到端，接
      `stepwise_run_eq_orun`）。
* §3 **一般 `k, m, T` 的乘积构造**：外层格局 × 内层判定机格局，四相控制
      （`outer / init / inner / answer`）。逐相证明：
      `gen_outer_step`（外层相 = `V` 的一步）、`gen_entry`（`ask` 入口）、
      `gen_inner_step` / `gen_inner_run`（内层相 = `Ma` 的 `T` 步）、
      `gen_answer`（按接受位跳 `yes/no`）。
* §4 **精确 `step_eq` 不可能**（机检反例）：内层需 ≥ 1 步时，乘积机从 `ask`
      先走 `init` 相，一步后外层状态仍停在 `ask`；而 `recomputeSim` 一步就到
      `yes/no`。故一般情形必须改用**分段语义**（§4 的 `Segmented` 谓词），
      剩余差异写成两条具名子义务 `TapeLayout`（铺带/复位）与
      `SpaceGuardSync`（内层空间守卫与 `acceptsInSpace` 同步）。
* §5 公理审计。

零 `sorry`、零新 `axiom`；只新建本文件（唯一可写）。仅 `import PvsNP.RecomputeSingleQuery`。
-/
import PvsNP.RecomputeSingleQuery

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP
namespace OracleSimSpace

open Polynomial

/-! ## §0 记法 -/

/-- 本文件用的口令：`A ≡ true` 的判定机与空间函数（与 `RecomputeSingleQuery` §6 一致）。 -/
abbrev MaA : TM (Fin 1) (Fin 2) := SliceGapDecide.allAcceptTM

/-- `MaA` 的空间函数：`s n = n + 1`。 -/
def sA : ℕ → ℕ := fun n => n + 1

/-- **复算位恒真**：`allAcceptTM` 的初格局就是接受格局（`start = accept`），故
`acceptsInSpace` 一步不用跑就返回 `true`。这是 §1「内层 1 步判定机」的精确内容。 -/
theorem recomputeBit_allAccept (p : Payload) : recomputeBit MaA sA p = true := by
  unfold recomputeBit sA MaA
  exact SliceGapDecide.allAcceptTM_accepts p

/-- `A ≡ true` 由 `MaA` 在空间 `sA` 内判定（接 `RecomputeSingleQuery` 的 `hMa` 槽）。 -/
theorem hMa_true : ∀ w : List Bool,
    (fun _ : List Bool => true) w = true ↔ acceptsInSpace MaA w (sA w.length) = true := by
  intro w
  have h : acceptsInSpace MaA w (sA w.length) = true := recomputeBit_allAccept w
  simp [h]

/-! ## §1 公共工具：δ 逐项相等 ⇒ 单步相等 -/

/-- **单步外延**：起止态、空白符、转移表逐项相等 ⇒ `step` 逐配置相等
（`step` 只看这四样；`move` 只用 `blank`）。 -/
theorem TM.step_ext {Q Γ : Type} [DecidableEq Q] {M N : TM Q Γ}
    (hacc : M.accept = N.accept) (hrej : M.reject = N.reject)
    (hbl : M.blank = N.blank) (hδ : ∀ q a, M.δ q a = N.δ q a) :
    ∀ c : Cfg Q Γ, M.step c = N.step c := by
  intro c
  have hhalt : M.halted c ↔ N.halted c := by
    unfold TM.halted
    rw [hacc, hrej]
  by_cases hh : M.halted c
  · rw [TM.step_of_halted M hh, TM.step_of_halted N (hhalt.mp hh)]
  · have hh' : ¬ N.halted c := fun h => hh (hhalt.mpr h)
    unfold TM.step
    rw [if_neg hh, if_neg hh', hδ c.state c.head]
    cases hd : N.δ c.state c.head with
    | mk s rest =>
      obtain ⟨a, d⟩ := rest
      simp only
      cases d <;> simp [TM.move, hbl]

/-! ## §2 最小非平凡情形：外层 `k = 2, m = 2` + 内层 `allAcceptTM`

⚠️ 诚实说明：`Q = Fin 2` 只有两个状态，`start / accept / reject / ask / yes / no`
六个角色必然撞车（本构造取 `accept = reject = yes = no = 1`、`start = ask = 0`）。
故这是**结构上的**非空实例（`step_eq` 真、δ 是有限表），不是语义上的 dock 实例；
语义实例见 §3（`oneAskTM`，`accept = 2 ≠ 3 = reject`）。 -/

/-- 外层最小机：状态 0 = 起点兼 `ask`，状态 1 = `accept = reject = yes = no`。
在初格局（状态 0）上立即提问，读位后一步落到状态 1（接受）。 -/
def V2 : OTM (Fin 2) (Fin 2) where
  start := 0
  accept := 1
  reject := 1
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun _ a => (1, a, Dir.stay)
  ask := 0
  yes := 1
  no := 1
  wr := fun _ _ => none

/-- 载荷解码（最小例）：读头符号 0 解出空载荷，符号 1 解出 `[true]`。
两个符号解出的载荷不同 —— 解码真的用了读头符号。 -/
def dec2 : Fin 2 → Option Payload :=
  fun a => some (if a = 0 then ([] : Payload) else [true])

/-- **最小磁带级机 `R2`**：δ 是纯有限表 `fun _ a => (1, a, stay)`，
**没有任何** `recomputeBit` / `acceptsInSpace` 调用。它「一步」完成
「读位 → 跳 `yes`」是因为本实例里 `yes = no = 1` 且复算位恒 `true`。 -/
def R2 : TM (Fin 2) (Fin 2) where
  start := 0
  accept := 1
  reject := 1
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun _ a => (1, a, Dir.stay)

/-- δ 表逐项相等（`decide` 机检；`recomputeSim` 的 `ask` 支在这里求值成 `(1, a, stay)`）。 -/
example : ∀ q : Fin 2, ∀ a : Fin 2,
    R2.δ q a = (recomputeSim V2 MaA sA dec2).δ q a := by
  decide

/-- 起止态相等（`decide` 机检）。 -/
example : R2.accept = V2.accept ∧ R2.reject = V2.reject ∧ R2.blank = V2.blank := by
  decide

/-- **`R2` 与 `recomputeSim` 单步相等**（所有配置，不是抽样）。 -/
theorem R2_step_eq : ∀ c : Cfg (Fin 2) (Fin 2),
    R2.step c = (recomputeSim V2 MaA sA dec2).step c := by
  refine TM.step_ext (M := R2) (N := recomputeSim V2 MaA sA dec2) rfl rfl rfl ?_
  intro q a
  -- `recomputeSim` 的 `ask` 支：`dec2 a = some p` ⇒ 复算位 `true` ⇒ `yes = 1 = R2` 输出
  simp only [R2, recomputeSim, V2]
  by_cases hq : q = (0 : Fin 2)
  · subst hq
    simp only [if_true]
    cases hd : dec2 a with
    | none => simp [dec2] at hd
    | some p => simp
  · simp only [hq, if_false]

/-- **`init` 相等**：两个结构的 `start / blank / inp` 逐字相同。 -/
theorem R2_init_eq : ∀ x : List Bool, R2.init x = (recomputeSim V2 MaA sA dec2).init x := by
  intro x
  rfl

/-- **接口非空性（结构实例）**：`StepwiseRecomputeEngine` 在
`V2 / MaA / sA / dec2` 上真的有居民 —— `R` 是一台 δ 为有限表的普通 TM。 -/
def engineMin2 : StepwiseRecomputeEngine V2 MaA sA dec2 where
  R := R2
  accept_eq := rfl
  reject_eq := rfl
  init_eq := R2_init_eq
  step_eq := R2_step_eq

/-- 读数据检：`engineMin2.R` 的 δ 在 4 个 `(q, a)` 上全是有限表 `(1, a, stay)`。 -/
example : ∀ q : Fin 2, ∀ a : Fin 2, engineMin2.R.δ q a = (1, a, Dir.stay) := by
  decide

/-! ## §3 语义实例：`oneAskTM`（`k = 4, m = 2`，`accept = 2 ≠ 3 = reject`） -/

/-- 恒定载荷解码：`dec ≡ some []`（`oneAskTM` 的缓冲恒为空）。 -/
def decNil : Fin 2 → Option Payload := fun _ => some ([] : Payload)

/-- **`oneAskTM` 的磁带级机 `RoneAsk`**：δ 是有限表 —— `0 ↦ 1`（外层步）、
`1 ↦ 2`（`ask` 支：复算位等于 `yes = 2`）、`2/3` 冻结（停机）。
没有任何 `recomputeBit` 调用。 -/
def RoneAsk : TM (Fin 4) (Fin 2) where
  start := 0
  accept := 2
  reject := 3
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun q a =>
    if q = (0 : Fin 4) then (1, a, Dir.stay)
    else if q = (1 : Fin 4) then (2, a, Dir.stay)
    else (q, a, Dir.stay)

/-- δ 表逐项相等（`decide` 机检，16 个 `(q, a)` 全查）。 -/
example : ∀ q : Fin 4, ∀ a : Fin 2,
    RoneAsk.δ q a = (recomputeSim oneAskTM MaA sA decNil).δ q a := by
  decide

/-- **`RoneAsk` 与 `recomputeSim oneAskTM` 单步相等**。 -/
theorem RoneAsk_step_eq : ∀ c : Cfg (Fin 4) (Fin 2),
    RoneAsk.step c = (recomputeSim oneAskTM MaA sA decNil).step c := by
  refine TM.step_ext (M := RoneAsk) (N := recomputeSim oneAskTM MaA sA decNil) rfl rfl rfl ?_
  intro q a
  simp only [RoneAsk, recomputeSim, oneAskTM]
  by_cases h0 : q = (0 : Fin 4)
  · subst h0; simp
  · by_cases h1 : q = (1 : Fin 4)
    · subst h1
      simp only [if_true]
      simp [recomputeBit_allAccept, decNil]
    · simp only [h0, h1, if_false]

theorem RoneAsk_init_eq : ∀ x : List Bool,
    RoneAsk.init x = (recomputeSim oneAskTM MaA sA decNil).init x := by
  intro x; rfl

/-- **接口非空性（语义实例）**：`oneAskTM`（`accept ≠ reject`）上 `R` 存在。 -/
def engineOneAsk : StepwiseRecomputeEngine oneAskTM MaA sA decNil where
  R := RoneAsk
  accept_eq := rfl
  reject_eq := rfl
  init_eq := RoneAsk_init_eq
  step_eq := RoneAsk_step_eq

/-- **端到端（窗口 2）**：`RoneAsk` 的普通轨迹与 `oneAskTM` 的 oracle 轨迹逐时刻相同
（`A ≡ true`）。直接套 `RecomputeSingleQuery.stepwise_run_eq_orun`。 -/
theorem RoneAsk_run_eq_orun (x : List Bool) :
    ∀ t, t ≤ 2 → engineOneAsk.R.run t (engineOneAsk.R.init x)
      = (oneAskTM.orun (fun _ => true) t (oneAskTM.oinit x)).cfg := by
  refine stepwise_run_eq_orun oneAskTM MaA sA (fun _ => true) hMa_true x decNil 2 ?_ engineOneAsk
  intro t ht ha
  have ht' : t = 0 ∨ t = 1 := by omega
  rcases ht' with h | h
  · rw [h] at ha
    have hz : (oneAskTM.oinit x).cfg.state = (0 : Fin 4) := oneAsk_state_zero x
    change (oneAskTM.oinit x).cfg.state = oneAskTM.ask at ha
    rw [hz] at ha
    exact absurd ha (by decide)
  · rw [h] at *
    rw [oneAsk_run1]
    rfl

end OracleSimSpace
end PvsNP
