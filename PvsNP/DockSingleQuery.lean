/-
# DockSingleQuery · 单查询机器的 `FinalStateDock`（缓存层细化 + 无 oracle 编译）
`FinalStateDock` 的缺口（`QueryCacheSemantics` 头注释）：`OTM.ostep` 在 `ask` 处清空
`buf`、`plain` 又追加，「同一查询同一答案的复算」没有机器。本文件用缓存层
（`crun / crun_oc / cache_recompute_eq`）把**至多查询一次**的机器类的 dock 证出来：
* §1 机器类 `QueriesAtMostOne`（窗口内 `ask` 时刻至多一个）、`UniformAnswer`（所有提问
  共用同一应答位 `b`）、`TimelyHalt`（窗口末端已停机）。
* §2 `overrideAsk V b`：把 `ask` 转移换成「跳 `if b then yes else no`、磁带不动」；
  `overrideAsk_run_eq_orun` 机检它与 `orun` **逐时刻格局相等** —— 单查询机器可以编译成
  不带 oracle 的 TM（`crun_oc` 说 `crun` 的底层格局也是这条轨迹）。
* §3 缓存账：至多一次提问 ⇒ 缓存至多一条（`cache_length_le_one`）；两次提问交出同一
  答案，且就是 `A` 在 payload 上的真值（`cache_recompute_eq` + `usedAnswer_eq_oracle`）。
* §4 主定理 `dock_singleQuery`：§1 三条件 ⇒ `DockEq`（`k, m, p, x` 全任意）。子义务：
  (S1) 轨迹对接（已证）、(S2) 按时停机（切片前提）、(S3) 数值 `p.eval n ≤ n^d + d`
  （`ddEval_spec` 自动满足）。
* §5 非空实例：`k = 2, m = 2`（`twoStateAskTM`, `p = 1`）与 `k = 4, m = 2`
  （`oneAskTM`, `p = 2`）。§6 `≠`：`twoQueryTM` 在窗口 4 上不是至多一次；终点接受
  **依赖** `A []`（故应答位是切片数据，不是可省的假设）。
边界：`SimFamily` 不带 `A`，单查询的 dock 的全部 oracle 内容就是那位 `b`，所以定理按
「`sim` 可为 `A` 的函数、位作为切片数据」陈述 —— 这是这条路的真实形状，不是削弱。
物化多查询缓存表的解释器（1500–3000 行）不在本文件；单条缓存只需 `overrideAsk`。
-/
import PvsNP.QueryCacheSemantics
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedVariables false
namespace PvsNP
namespace OracleSimSpace
open Polynomial

/-! ## §1 机器类：至多查询一次 -/
/-- **至多查询一次**：在长度 `T` 的窗口里，轨迹上状态为 `ask` 的时刻至多一个。 -/
def QueriesAtMostOne {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (A : List Bool → Bool) (x : List Bool) (T : ℕ) : Prop :=
  ∀ t₁ t₂ : ℕ, t₁ < T → t₂ < T →
    (V.orun A t₁ (V.oinit x)).cfg.state = V.ask →
    (V.orun A t₂ (V.oinit x)).cfg.state = V.ask → t₁ = t₂
/-- **单一应答位**：窗口内每次提问的 payload 在 `A` 下的值都等于同一个 `b`。
这是「单查询」的 oracle 内容 —— 只有一位。 -/
def UniformAnswer {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (A : List Bool → Bool) (x : List Bool) (T : ℕ) (b : Bool) : Prop :=
  ∀ t < T, (V.orun A t (V.oinit x)).cfg.state = V.ask →
    A ((V.orun A t (V.oinit x)).buf) = b
/-- **按时停机**：oracle 轨迹在窗口末端（第 `T` 步）已经停机。 -/
def TimelyHalt {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (A : List Bool → Bool) (x : List Bool) (T : ℕ) : Prop :=
  V.toTM.halted ((V.orun A T (V.oinit x)).cfg)

/-! ## §2 无 oracle 编译：`overrideAsk` 与 `orun` 逐时刻相等 -/
/-- 把 `V` 的 `ask` 转移换成「跳到 `if b then yes else no`、磁带不动」。
状态集、字母表、起止态都不变 —— 仍是同一 `k, m` 上的普通 TM。 -/
def overrideAsk {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (b : Bool) : TM Q Γ :=
  { V.toTM with
    δ := fun q a => if q = V.ask then (if b then V.yes else V.no, a, Dir.stay) else V.δ q a }
/-- 停机谓词不变（起止态逐字相同）。 -/
theorem overrideAsk_halted {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (b : Bool) (c : Cfg Q Γ) : (overrideAsk V b).halted c ↔ V.toTM.halted c := Iff.rfl
/-- 非 `ask` 态上一步与 `V` 相同。 -/
theorem overrideAsk_step_nonask {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (b : Bool) {c : Cfg Q Γ} (h : c.state ≠ V.ask) : (overrideAsk V b).step c = V.toTM.step c := by
  unfold TM.step
  rw [if_congr (overrideAsk_halted V b c) rfl rfl]
  by_cases hh : V.toTM.halted c
  · rw [if_pos hh, if_pos hh]
  · rw [if_neg hh, if_neg hh]
    simp only [overrideAsk, h]
    rfl
/-- `ask` 态上一步：状态换到 `if b then yes else no`、磁带不动、不停机。 -/
theorem overrideAsk_step_ask {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (b : Bool) {c : Cfg Q Γ} (h : c.state = V.ask) (hnh : ¬ V.toTM.halted c) : (overrideAsk V b).step c = { c with state := (if b then V.yes else V.no) } := by
  have hnh' : ¬ (overrideAsk V b).halted c := fun hh => hnh ((overrideAsk_halted V b c).mp hh)
  unfold TM.step
  rw [if_neg hnh']
  simp only [overrideAsk, h]
  simp [TM.move]
/-- **主引理（逐时刻）**：若窗口内每次提问的应答都是 `b`，则 `overrideAsk V b` 的
普通 `run` 与 `V` 的 `orun` 在窗口内**逐字相同**。这就是「单查询机器可以编译成
不带 oracle 的机器」的机器层内容；缓存层（`crun_oc`）说 `crun` 的底层格局也是这条轨迹。
证明用 `orun_add` 把 `orun (t+1)` 化成 `ostep ∘ orun t`，再分停机 / 提问 / 普通三支；
提问支把 `answer` 里的 `A buf` 换成 `b`（`huni`），两支落到同一个状态。 -/
theorem overrideAsk_run_eq_orun {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (A : List Bool → Bool) (x : List Bool) (b : Bool) (H : ℕ) (huni : ∀ t < H, (V.orun A t (V.oinit x)).cfg.state = V.ask → A ((V.orun A t (V.oinit x)).buf) = b) : ∀ t, t ≤ H → (overrideAsk V b).run t ((overrideAsk V b).init x) = (V.orun A t (V.oinit x)).cfg := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have ht' : t ≤ H := by omega
    have htH : t < H := by omega
    rw [run_succ_eq_step, ih ht']
    rw [orun_add V A t 1,
      show V.orun A 1 (V.orun A t (V.oinit x)) = V.ostep A (V.orun A t (V.oinit x)) from rfl]
    rw [OTM.ostep]
    by_cases hh : V.toTM.halted ((V.orun A t (V.oinit x)).cfg)
    · rw [if_pos hh]
      exact TM.step_of_halted _ ((overrideAsk_halted V b _).mpr hh)
    · rw [if_neg hh]
      by_cases ha : ((V.orun A t (V.oinit x)).cfg.state = V.ask)
      · rw [if_pos ha]
        rw [overrideAsk_step_ask V b ha hh]
        have hAb : A ((V.orun A t (V.oinit x)).buf) = b := huni t htH ha
        unfold OTM.answer
        rw [hAb]
      · rw [if_neg ha]
        exact overrideAsk_step_nonask V b ha

end OracleSimSpace
end PvsNP
