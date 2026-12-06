/-
# TimelyHaltFamily · 把 dock 的 `TimelyHalt` 切片条件变成对自然机器族的定理

`DockSingleQuery` / `DockTwoQuery` 的主定理都吃切片前提 `TimelyHalt V A x (p.eval |x|)`
——「oracle 轨迹恰好在窗口末端停机」。那里它是**假设**。本文件把它换成机器（+oracle+
时间多项式）层面的族条件并证成定理：

* §1 `HaltWithinSteps k m V A p`（对所有输入 `x`，轨迹在 `p.eval |x|` 步内某刻已停机）：
  `timelyHalt_of_haltWithinSteps`（⇒ `TimelyHalt`）、`haltTime_le_configCount`
  （停机时刻 ≤ `configCount k m (p.eval |x|)`）。
* §2 `dock_singleQuery_haltFamily` / `dock_twoQuery_haltFamily`：旧切片的 `TimelyHalt`
  换成 `HaltWithinSteps`，dock 结论逐字不变。
* §3 非空实例 `k = 2, m = 2`（1 步停机，`p = 1`）与 `k = 4, m = 2`（2 步停机，`p = 2`）。
* §4 反例：`loopTM` 永不停机（条件不可省）；`lateTM` 第 2 步才停（窗口界是紧的）。
* §5 自然充分条件 `RankDrops`（状态转移秩严格下降 = 无环 + 单调计数器）⇒ `HaltWithinSteps`；
  `twoStateAskTM`、`oneAskTM`、`lateTM` 都机检满足，与 §3/§4 吻合。

零 `sorry`、零新 `axiom`。
-/
import PvsNP.DockTwoQuery

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP
namespace OracleSimSpace
open Polynomial

/-! ## §1 「总在窗口内停机」的机器族 -/
/-- 对**任意**输入 `x`，`V` 在 `A` 下的轨迹在 `p.eval |x|` 步内某个时刻 `t` 已停机。
这是机器+oracle+时间多项式层面的族条件，比逐个 `(V,A,x,T)` 的 `TimelyHalt` 强。 -/
def HaltWithinSteps (k m : ℕ) (V : OTM (Fin k) (Fin m))
    (A : List Bool → Bool) (p : ℕ[X]) : Prop :=
  ∀ x : List Bool, ∃ t : ℕ, t ≤ p.eval x.length ∧
    V.toTM.halted ((V.orun A t (V.oinit x)).cfg)
/-- 停机是 `ostep` 的不动点，故「某个 `t ≤ T` 停机」⇒「恰好 `T` 停机」。 -/
theorem timelyHalt_of_haltWithinSteps {k m : ℕ} (V : OTM (Fin k) (Fin m))
    (A : List Bool → Bool) (p : ℕ[X]) (h : HaltWithinSteps k m V A p)
    (x : List Bool) : TimelyHalt V A x (p.eval x.length) := by
  obtain ⟨t, ht, hH⟩ := h x
  have hT : t + (p.eval x.length - t) = p.eval x.length := Nat.add_sub_cancel' ht
  show V.toTM.halted ((V.orun A (p.eval x.length) (V.oinit x)).cfg)
  rw [← hT, orun_add V A t (p.eval x.length - t) (V.oinit x),
    OTM.orun_of_halted V A hH (p.eval x.length - t)]
  exact hH
/-- 窗口内的停机时刻也在 `configCount k m (p.eval |x|)` 之内（`k > 0`）。 -/
theorem haltTime_le_configCount {k m : ℕ} (hk : 0 < k)
    (V : OTM (Fin k) (Fin m)) (A : List Bool → Bool) (p : ℕ[X]) (x : List Bool)
    (h : HaltWithinSteps k m V A p) :
    ∃ t : ℕ, t ≤ configCount k m (p.eval x.length) ∧
      V.toTM.halted ((V.orun A t (V.oinit x)).cfg) := by
  obtain ⟨t, ht, hH⟩ := h x
  exact ⟨t, le_trans ht (le_configCount k m (p.eval x.length) hk), hH⟩
/-- 窗口变宽：`p` 逐点被 `q` 盖住 ⇒ `HaltWithinSteps p ⇒ HaltWithinSteps q`。 -/
theorem haltWithinSteps_mono {k m : ℕ} (V : OTM (Fin k) (Fin m))
    (A : List Bool → Bool) {p q : ℕ[X]}
    (hle : ∀ x : List Bool, p.eval x.length ≤ q.eval x.length)
    (h : HaltWithinSteps k m V A p) : HaltWithinSteps k m V A q := by
  intro x; obtain ⟨t, ht, hH⟩ := h x
  exact ⟨t, le_trans ht (hle x), hH⟩
/-- `orun (t+1) = ostep ∘ orun t`。 -/
theorem orun_succ_ostep {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (A : List Bool → Bool)
    (t : ℕ) (c : OCfg Q Γ) : V.orun A (t + 1) c = V.ostep A (V.orun A t c) := by
  rw [orun_add V A t 1 c]; rfl
/-- 一步的状态投影：非停机时只由 `δ` 决定。 -/
theorem step_state_eq {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {c : Cfg Q Γ}
    (hnh : ¬ M.halted c) : (M.step c).state = (M.δ c.state c.head).1 := by
  unfold TM.step; rw [if_neg hnh]
  cases hd : M.δ c.state c.head with
  | mk s rest =>
    obtain ⟨a, d⟩ := rest
    dsimp only
    cases d <;> (cases c.left <;> cases c.right <;> rfl)

/-! ## §2 切片替换：把 `TimelyHalt` 换成 `HaltWithinSteps` -/
/-- 单查询 dock（新切片）；替换由 `timelyHalt_of_haltWithinSteps` 完成。 -/
theorem dock_singleQuery_haltFamily (A : List Bool → Bool) (s : ℕ → ℕ)
    (b : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), Bool) :
    FinalStateDockOn A s (singleQuerySim b)
      (fun k m V p x => QueriesAtMostOne V A x (p.eval x.length) ∧
        UniformAnswer V A x (p.eval x.length) (b k m V p) ∧
        HaltWithinSteps k m V A p) := by
  intro k m V p x hp; obtain ⟨hQ, hU, hHalt⟩ := hp
  exact dock_singleQuery A s b k m V p x
    ⟨hQ, hU, timelyHalt_of_haltWithinSteps V A p hHalt x⟩
/-- 两查询 dock（新切片）。 -/
theorem dock_twoQuery_haltFamily (A : List Bool → Bool) (s : ℕ → ℕ)
    (b : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), Bool) :
    FinalStateDockOn A s (singleQuerySim b)
      (fun k m V p x => QueriesAtMostTwo V A x (p.eval x.length) ∧
        UniformAnswer V A x (p.eval x.length) (b k m V p) ∧
        HaltWithinSteps k m V A p) := by
  intro k m V p x hp; obtain ⟨hQ, hU, hHalt⟩ := hp
  exact dock_twoQuery A s b k m V p x
    ⟨hQ, hU, timelyHalt_of_haltWithinSteps V A p hHalt x⟩

/-! ## §3 非空实例：`k = 2, m = 2` 与 `k = 4, m = 2` -/
/-- `twoStateAskTM` 在 `p = 1` 内（第 1 步）对所有输入停机。 -/
theorem haltWithinSteps_twoStateAsk (A : List Bool → Bool) :
    HaltWithinSteps 2 2 twoStateAskTM A 1 := by
  intro x
  exact ⟨1, by simp, by rw [twoStateAsk_run1]; exact twoStateAsk_halted_one rfl⟩
/-- `twoStateAskTM` 的单查询切片：至多问一次 ∧ 单一应答位 `A []`。 -/
theorem twoStateAsk_slice (A : List Bool → Bool) (x : List Bool) :
    QueriesAtMostOne twoStateAskTM A x ((1 : ℕ[X]).eval x.length) ∧
      UniformAnswer twoStateAskTM A x ((1 : ℕ[X]).eval x.length) (A []) := by
  refine ⟨?_, ?_⟩
  · intro t₁ t₂ h1 h2 _ _; simp only [Polynomial.eval_one] at h1 h2; omega
  · intro t ht _; simp only [Polynomial.eval_one] at ht
    rw [show t = 0 by omega]; rfl
/-- **`k = 2` dock（只吃 `HaltWithinSteps`）**。 -/
theorem dock_instance_k2_family (A : List Bool → Bool) (s : ℕ → ℕ) (x : List Bool) :
    DockEq A (singleQuerySim (fun _ _ _ _ => A [])) 2 2 twoStateAskTM 1 x := by
  obtain ⟨hQ, hU⟩ := twoStateAsk_slice A x
  exact dock_singleQuery_haltFamily A s (fun _ _ _ _ => A []) 2 2 twoStateAskTM 1 x
    ⟨hQ, hU, haltWithinSteps_twoStateAsk A⟩
/-- `oneAskTM` 在 `p = 2` 内（第 2 步）对所有输入停机。 -/
theorem haltWithinSteps_oneAsk (A : List Bool → Bool) :
    HaltWithinSteps 4 2 oneAskTM A 2 := by
  intro x
  exact ⟨2, by simp, oneAsk_halted_two A x⟩
/-- `oneAskTM` 的单查询切片（至多问一次 + 单一应答位 `A []`）。 -/
theorem oneAsk_slice (A : List Bool → Bool) (x : List Bool) :
    QueriesAtMostOne oneAskTM A x ((2 : ℕ[X]).eval x.length) ∧
      UniformAnswer oneAskTM A x ((2 : ℕ[X]).eval x.length) (A []) := by
  have hz : (oneAskTM.orun A 0 (oneAskTM.oinit x)).cfg.state = (0 : Fin 4) :=
    oneAsk_state_zero x
  have key : ∀ {t : ℕ}, t < 2 →
      (oneAskTM.orun A t (oneAskTM.oinit x)).cfg.state = oneAskTM.ask → t = 1 := by
    intro t ht ha
    have h0 : t = 0 ∨ t = 1 := by omega
    rcases h0 with h0 | h0
    · rw [h0, hz] at ha; exact absurd ha (by decide)
    · exact h0
  refine ⟨?_, ?_⟩
  · intro t₁ t₂ h1 h2 ha1 ha2
    have hp2 : ((2 : ℕ[X]).eval x.length) = 2 := Polynomial.eval_natCast
    rw [hp2] at h1 h2; rw [key h1 ha1, key h2 ha2]
  · intro t ht ha
    have hp2 : ((2 : ℕ[X]).eval x.length) = 2 := Polynomial.eval_natCast
    rw [hp2] at ht
    rw [key ht ha, oneAsk_run1]
/-- **`k = 4` dock（只吃 `HaltWithinSteps`）**。 -/
theorem dock_instance_k4_family (A : List Bool → Bool) (s : ℕ → ℕ) (x : List Bool) :
    DockEq A (singleQuerySim (fun _ _ _ _ => A [])) 4 2 oneAskTM 2 x := by
  obtain ⟨hQ, hU⟩ := oneAsk_slice A x
  exact dock_singleQuery_haltFamily A s (fun _ _ _ _ => A []) 4 2 oneAskTM 2 x
    ⟨hQ, hU, haltWithinSteps_oneAsk A⟩

/-! ## §4 反例：条件不可省，窗口界是紧的 -/
/-- 永不停机：`start = 0`、`δ` 恒留 `0`、`ask = 3` 永不进入、`accept = 1 / reject = 2`。 -/
def loopTM : OTM (Fin 4) (Fin 2) :=
  { start := 0, accept := 1, reject := 2, blank := 0, inp := fun b => if b then 1 else 0,
    δ := fun _ a => (0, a, Dir.stay), ask := 3, yes := 1, no := 2, wr := fun _ _ => none }

theorem loopTM_init_state (x : List Bool) : (loopTM.oinit x).cfg.state = (0 : Fin 4) := by
  cases x <;> rfl

theorem loopTM_not_halted_zero {c : OCfg (Fin 4) (Fin 2)} (h : c.cfg.state = (0 : Fin 4)) :
    ¬ loopTM.toTM.halted c.cfg := by
  intro hh; simp only [TM.halted] at hh; rw [h] at hh
  rcases hh with hh | hh <;> exact absurd hh (by decide)

theorem loopTM_ostep_eq (A : List Bool → Bool) {c : OCfg (Fin 4) (Fin 2)}
    (h : c.cfg.state = (0 : Fin 4)) : (loopTM.ostep A c).cfg.state = (0 : Fin 4) := by
  have hna : c.cfg.state ≠ loopTM.ask := by rw [h]; decide
  have hnh : ¬ loopTM.toTM.halted c.cfg := loopTM_not_halted_zero h
  unfold OTM.ostep; rw [if_neg hnh, if_neg hna]
  show (loopTM.toTM.step c.cfg).state = (0 : Fin 4)
  rw [step_state_eq loopTM.toTM hnh, h]; simp [loopTM]

theorem loopTM_state (A : List Bool → Bool) (x : List Bool) :
    ∀ t, (loopTM.orun A t (loopTM.oinit x)).cfg.state = (0 : Fin 4) := by
  intro t; induction t with
  | zero => exact loopTM_init_state x
  | succ t ih => rw [orun_succ_ostep, loopTM_ostep_eq]; exact ih
/-- `loopTM` 永不停机 ⇒ 违反 `HaltWithinSteps`（任何窗口）。 -/
theorem loopTM_not_haltWithinSteps (A : List Bool → Bool) (p : ℕ[X]) :
    ¬ HaltWithinSteps 4 2 loopTM A p := by
  intro h; obtain ⟨t, -, hH⟩ := h []
  exact loopTM_not_halted_zero (loopTM_state A [] t) hH
/-- `loopTM` 也违反每个固定窗口的 `TimelyHalt`。 -/
theorem loopTM_not_timelyHalt (A : List Bool → Bool) (x : List Bool) (T : ℕ) :
    ¬ TimelyHalt loopTM A x T := loopTM_not_halted_zero (loopTM_state A x T)

/-- 晚停机：`0 → 1 → 2(accept)`；第 1 步仍在 `1`（非停机态），第 2 步才进 `accept = 2`；
`ask = 4` 永不进入。 -/
def lateTM : OTM (Fin 5) (Fin 2) :=
  { start := 0, accept := 2, reject := 3, blank := 0, inp := fun b => if b then 1 else 0,
    δ := fun q a => if q = 0 then (1, a, Dir.stay)
      else if q = 1 then (2, a, Dir.stay) else (q, a, Dir.stay),
    ask := 4, yes := 2, no := 3, wr := fun _ _ => none }

theorem lateTM_ostep_state (A : List Bool → Bool) {c : OCfg (Fin 5) (Fin 2)}
    (hna : c.cfg.state ≠ lateTM.ask) (hnh : ¬ lateTM.toTM.halted c.cfg) :
    (lateTM.ostep A c).cfg.state = (lateTM.toTM.δ c.cfg.state c.cfg.head).1 := by
  unfold OTM.ostep; rw [if_neg hnh, if_neg hna]
  show (lateTM.toTM.step c.cfg).state = _
  rw [step_state_eq lateTM.toTM hnh]

theorem lateTM_init_state (x : List Bool) : (lateTM.oinit x).cfg.state = (0 : Fin 5) := by
  cases x <;> rfl

theorem lateTM_state1 (A : List Bool → Bool) (x : List Bool) :
    (lateTM.orun A 1 (lateTM.oinit x)).cfg.state = (1 : Fin 5) := by
  have h0 : (lateTM.orun A 0 (lateTM.oinit x)).cfg.state = (0 : Fin 5) := lateTM_init_state x
  have hna : (lateTM.orun A 0 (lateTM.oinit x)).cfg.state ≠ lateTM.ask := by rw [h0]; decide
  have hnh : ¬ lateTM.toTM.halted (lateTM.orun A 0 (lateTM.oinit x)).cfg := by
    intro hh; simp only [TM.halted] at hh; rw [h0] at hh
    rcases hh with hh | hh <;> exact absurd hh (by decide)
  rw [orun_succ_ostep, lateTM_ostep_state A hna hnh, h0]; simp [lateTM]

theorem lateTM_state2 (A : List Bool → Bool) (x : List Bool) :
    (lateTM.orun A 2 (lateTM.oinit x)).cfg.state = (2 : Fin 5) := by
  have h1 := lateTM_state1 A x
  have hna : (lateTM.orun A 1 (lateTM.oinit x)).cfg.state ≠ lateTM.ask := by rw [h1]; decide
  have hnh : ¬ lateTM.toTM.halted (lateTM.orun A 1 (lateTM.oinit x)).cfg := by
    intro hh; simp only [TM.halted] at hh; rw [h1] at hh
    rcases hh with hh | hh <;> exact absurd hh (by decide)
  have hstep : lateTM.orun A 2 (lateTM.oinit x)
      = lateTM.ostep A (lateTM.orun A 1 (lateTM.oinit x)) :=
    (orun_succ_ostep lateTM A 1 (lateTM.oinit x))
  rw [hstep, lateTM_ostep_state A hna hnh, h1]; simp [lateTM]

/-- `lateTM` 第 2 步进 `accept`（停机）。 -/
theorem lateTM_halted_two (A : List Bool → Bool) (x : List Bool) :
    lateTM.toTM.halted ((lateTM.orun A 2 (lateTM.oinit x)).cfg) := by
  left; rw [lateTM_state2 A x]; rfl

/-- `p = 1` 窗口上 `lateTM` 不停机：第 0 步在 `0`、第 1 步在 `1`，都不是停机态。 -/
theorem lateTM_not_haltWithinSteps_one (A : List Bool → Bool) :
    ¬ HaltWithinSteps 5 2 lateTM A 1 := by
  intro h; obtain ⟨t, ht, hH⟩ := h []
  simp only [Polynomial.eval_one] at ht
  have ht' : t = 0 ∨ t = 1 := by omega
  rcases ht' with rfl | rfl
  · have h0 : (lateTM.orun A 0 (lateTM.oinit [])).cfg.state = (0 : Fin 5) := lateTM_init_state []
    revert hH; simp only [TM.halted, h0]; decide
  · have h1 : (lateTM.orun A 1 (lateTM.oinit [])).cfg.state = (1 : Fin 5) := lateTM_state1 A []
    revert hH; simp only [TM.halted, h1]; decide

/-- `p = 2` 窗口上 `lateTM` 按时停机（窗口放一格就成立）。 -/
theorem lateTM_haltWithinSteps_two (A : List Bool → Bool) :
    HaltWithinSteps 5 2 lateTM A 2 := by
  intro x; exact ⟨2, by simp, lateTM_halted_two A x⟩

/-! ## §5 自然充分条件：状态转移秩下降（无环 + 单调计数器） -/

/-- **秩下降**：非停机态一步后状态秩严格变小；`ask` 态按 `yes / no` 两支出，
非 `ask` 态按 `δ` 出。等价于「状态转移无环 + 单调计数器」。 -/
def RankDrops {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (ρ : Q → ℕ) : Prop :=
  ∀ q : Q, ¬ (q = V.accept ∨ q = V.reject) →
    (q = V.ask → ρ V.yes < ρ q ∧ ρ V.no < ρ q) ∧
    (q ≠ V.ask → ∀ a : Γ, ρ (V.δ q a).1 < ρ q)

/-- 非停机格局上 `ostep` 把状态秩严格减小。 -/
theorem rank_drops_ostep {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (ρ : Q → ℕ)
    (hρ : RankDrops V ρ) (A : List Bool → Bool) {c : OCfg Q Γ}
    (hnh : ¬ V.toTM.halted c.cfg) :
    ρ (V.ostep A c).cfg.state < ρ c.cfg.state := by
  have hq : ¬ (c.cfg.state = V.accept ∨ c.cfg.state = V.reject) := by
    simpa only [TM.halted] using hnh
  obtain ⟨hask, hnonask⟩ := hρ c.cfg.state hq
  unfold OTM.ostep; rw [if_neg hnh]
  by_cases ha : c.cfg.state = V.ask
  · rw [if_pos ha]
    show ρ (if A c.buf then V.yes else V.no) < ρ c.cfg.state
    rcases hb : A c.buf with _ | _
    · exact (hask ha).2
    · exact (hask ha).1
  · rw [if_neg ha]
    show ρ (V.toTM.step c.cfg).state < ρ c.cfg.state
    rw [step_state_eq V.toTM hnh]; exact hnonask ha c.cfg.head

/-- 非停机态的状态秩 `≥ 1`（否则下一步无处可落）。 -/
theorem one_le_rank_of_not_halted {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (ρ : Q → ℕ)
    (hρ : RankDrops V ρ) {q : Q} (hq : ¬ (q = V.accept ∨ q = V.reject)) : 1 ≤ ρ q := by
  obtain ⟨hask, hnonask⟩ := hρ q hq
  by_cases ha : q = V.ask
  · have h1 := (hask ha).1; omega
  · have h1 := hnonask ha V.toTM.blank; omega

/-- 秩单调往下：第 `t` 步未停机 ⇒ `ρ(状态) + t ≤ ρ(初始状态)`。 -/
theorem rank_bound {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (ρ : Q → ℕ)
    (hρ : RankDrops V ρ) (A : List Bool → Bool) (c : OCfg Q Γ) :
    ∀ t : ℕ, ¬ V.toTM.halted ((V.orun A t c).cfg) →
      ρ ((V.orun A t c).cfg.state) + t ≤ ρ c.cfg.state := by
  intro t; induction t with
  | zero => intro _; simp only [OTM.orun]; omega
  | succ t ih =>
    intro hnh
    have hstep : V.orun A (t + 1) c = V.ostep A (V.orun A t c) := orun_succ_ostep V A t c
    have hnh' : ¬ V.toTM.halted ((V.orun A t c).cfg) := by
      intro hc; apply hnh; rw [hstep]; unfold OTM.ostep; rw [if_pos hc]; exact hc
    have hdrop := rank_drops_ostep V ρ hρ A hnh'
    have hbound := ih hnh'
    rw [hstep]; omega

/-- 秩下降 ⇒ 在 `ρ start` 步内停机。 -/
theorem halted_at_rank {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (ρ : Q → ℕ)
    (hρ : RankDrops V ρ) (A : List Bool → Bool) (x : List Bool) :
    V.toTM.halted ((V.orun A (ρ V.start) (V.oinit x)).cfg) := by
  by_cases hs : V.toTM.halted (V.oinit x).cfg
  · rw [OTM.orun_of_halted V A hs (ρ V.start)]; exact hs
  · by_contra hnh
    have hb := rank_bound V ρ hρ A (V.oinit x) (ρ V.start) hnh
    have hst : (V.oinit x).cfg.state = V.start := by cases x <;> rfl
    rw [hst] at hb
    have hq : ¬ ((V.orun A (ρ V.start) (V.oinit x)).cfg.state = V.accept ∨
        (V.orun A (ρ V.start) (V.oinit x)).cfg.state = V.reject) := by
      simpa only [TM.halted] using hnh
    have hge := one_le_rank_of_not_halted V ρ hρ hq
    omega

/-- **`HaltWithinSteps` 的自然充分条件**：秩下降 + 初始秩装进窗口。 -/
theorem haltWithinSteps_of_rank {k m : ℕ} (V : OTM (Fin k) (Fin m)) (ρ : Fin k → ℕ)
    (A : List Bool → Bool) (p : ℕ[X]) (hρ : RankDrops V ρ)
    (hbound : ∀ x : List Bool, ρ V.start ≤ p.eval x.length) :
    HaltWithinSteps k m V A p :=
  fun x => ⟨ρ V.start, hbound x, halted_at_rank V ρ hρ A x⟩

/-- 常多项式窗口特例：`p = C c`，只要初始秩 `≤ c`。 -/
theorem haltWithinSteps_of_rank_const {k m : ℕ} (V : OTM (Fin k) (Fin m)) (ρ : Fin k → ℕ)
    (A : List Bool → Bool) (c : ℕ) (hρ : RankDrops V ρ) (hc : ρ V.start ≤ c) :
    HaltWithinSteps k m V A (Polynomial.C c) := by
  refine haltWithinSteps_of_rank V ρ A (Polynomial.C c) hρ ?_
  intro x; simpa using hc

theorem rankDrops_twoStateAsk :
    RankDrops twoStateAskTM (fun q : Fin 2 => if q = 0 then 1 else 0) := by
  intro q hq; fin_cases q
  · decide
  · exact absurd (Or.inl rfl) hq

theorem rankDrops_oneAsk :
    RankDrops oneAskTM (fun q : Fin 4 => if q = 0 then 2 else if q = 1 then 1 else 0) := by
  intro q hq; fin_cases q
  · decide
  · decide
  · exact absurd (Or.inl rfl) hq
  · exact absurd (Or.inr rfl) hq

theorem rankDrops_late :
    RankDrops lateTM (fun q : Fin 5 =>
      if q = 0 then 2 else if q = 1 then 1 else if q = 4 then 1 else 0) := by
  intro q hq; fin_cases q
  · decide
  · decide
  · exact absurd (Or.inl rfl) hq
  · exact absurd (Or.inr rfl) hq
  · decide

/-- 秩路线在 §3/§4 的三台机器上复现同样的读数（窗口 `C 1`、`C 2`、`C 2`）。 -/
theorem haltWithinSteps_rank_instances (A : List Bool → Bool) :
    HaltWithinSteps 2 2 twoStateAskTM A (Polynomial.C 1) ∧
      HaltWithinSteps 4 2 oneAskTM A (Polynomial.C 2) ∧
      HaltWithinSteps 5 2 lateTM A (Polynomial.C 2) :=
  ⟨haltWithinSteps_of_rank_const twoStateAskTM (fun q : Fin 2 => if q = 0 then 1 else 0)
      A 1 rankDrops_twoStateAsk (by decide),
    haltWithinSteps_of_rank_const oneAskTM
      (fun q : Fin 4 => if q = 0 then 2 else if q = 1 then 1 else 0)
      A 2 rankDrops_oneAsk (by decide),
    haltWithinSteps_of_rank_const lateTM
      (fun q : Fin 5 => if q = 0 then 2 else if q = 1 then 1 else if q = 4 then 1 else 0)
      A 2 rankDrops_late (by decide)⟩

/-- 但秩 `2` 装不进窗口 `C 1`：秩路线在 `p = 1` 上失效（与 §4 反例一致）。 -/
theorem lateTM_rank_not_le_one :
    ¬ ((fun q : Fin 5 =>
        if q = 0 then 2 else if q = 1 then 1 else if q = 4 then 1 else 0) lateTM.start ≤ 1) := by
  decide

/-! ## §6 数值读数与公理审计 -/

example : configCount 2 2 1 = 13 := by decide
example : configCount 4 2 2 = 109 := by decide

#print axioms timelyHalt_of_haltWithinSteps
#print axioms haltTime_le_configCount
#print axioms dock_singleQuery_haltFamily
#print axioms dock_twoQuery_haltFamily
#print axioms dock_instance_k2_family
#print axioms dock_instance_k4_family
#print axioms loopTM_not_haltWithinSteps
#print axioms lateTM_not_haltWithinSteps_one
#print axioms lateTM_haltWithinSteps_two
#print axioms rank_drops_ostep
#print axioms halted_at_rank
#print axioms haltWithinSteps_of_rank
#print axioms haltWithinSteps_rank_instances
#print axioms rankDrops_twoStateAsk
#print axioms rankDrops_oneAsk
#print axioms rankDrops_late

end OracleSimSpace
end PvsNP
