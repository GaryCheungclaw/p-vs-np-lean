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
def UniformAnswer {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (A : List Bool → Bool) (x : List Bool)
    (T : ℕ) (b : Bool) : Prop :=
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
theorem overrideAsk_halted {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (b : Bool) (c : Cfg Q Γ) :
    (overrideAsk V b).halted c ↔ V.toTM.halted c := Iff.rfl
/-- 非 `ask` 态上一步与 `V` 相同。 -/
theorem overrideAsk_step_nonask {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (b : Bool) {c : Cfg Q Γ}
    (h : c.state ≠ V.ask) : (overrideAsk V b).step c = V.toTM.step c := by
  unfold TM.step
  rw [if_congr (overrideAsk_halted V b c) rfl rfl]
  by_cases hh : V.toTM.halted c
  · rw [if_pos hh, if_pos hh]
  · rw [if_neg hh, if_neg hh]
    simp only [overrideAsk, h]
    rfl
/-- `ask` 态上一步：状态换到 `if b then yes else no`、磁带不动、不停机。 -/
theorem overrideAsk_step_ask {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (b : Bool) {c : Cfg Q Γ} (h
    : c.state = V.ask) (hnh : ¬ V.toTM.halted c) : (overrideAsk V b).step c = { c with state := (if
    b then V.yes else V.no) } := by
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
theorem overrideAsk_run_eq_orun {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (A : List Bool → Bool) (x
    : List Bool) (b : Bool) (H : ℕ) (huni : ∀ t < H, (V.orun A t (V.oinit x)).cfg.state = V.ask → A
    ((V.orun A t (V.oinit x)).buf) = b) : ∀ t, t ≤ H → (overrideAsk V b).run t ((overrideAsk V
    b).init x) = (V.orun A t (V.oinit x)).cfg := by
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

/-! ## §3 缓存账：至多一条条目，「同一查询同一答案」退化成一位 -/
/-- `crun` 的加法（与 `orun_add` / `TM.run_add` 平行；`crun` 对第一参数递归）。 -/
theorem crun_add {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (A : List Bool → Bool) : ∀ (m n : ℕ) (cc
    : CacheCfg Q Γ), crun V A (m + n) cc = crun V A n (crun V A m cc) := by
  intro m
  induction m with
  | zero => intro n cc; simp [crun]
  | succ m ih =>
    intro n cc
    rw [Nat.succ_add]
    show crun V A (m + n) (cstep V A cc) = crun V A n (crun V A (m + 1) cc)
    rw [ih n (cstep V A cc)]
    rfl
/-- 单步展开：`crun` 的下一步就是 `cstep` 作用在当前缓存格局上。 -/
theorem crun_succ {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (A : List Bool → Bool) (t : ℕ) (cc :
    CacheCfg Q Γ) : crun V A (t + 1) cc = cstep V A (crun V A t cc) := by
  rw [crun_add V A t 1]
  rfl
/-- **不变量**：缓存非空 ⇒ 之前某个时刻提问过。 -/
theorem cache_nonempty_imp_ask {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (A : List Bool → Bool) (x
    : List Bool) : ∀ t, (crun V A t (cacheInit V x)).cache ≠ [] → ∃ s, s < t ∧ (V.orun A s (V.oinit
    x)).cfg.state = V.ask := by
  intro t
  induction t with
  | zero => intro h; exact absurd rfl h
  | succ t ih =>
    intro h
    rw [crun_succ] at h
    unfold cstep at h
    have hoc : (crun V A t (cacheInit V x)).oc = V.orun A t (V.oinit x) :=
      crun_oc_empty V A t x
    by_cases hh : V.toTM.halted (crun V A t (cacheInit V x)).oc.cfg
    · rw [if_pos hh] at h
      obtain ⟨s, hs, hsa⟩ := ih h
      exact ⟨s, by omega, hsa⟩
    · rw [if_neg hh] at h
      by_cases ha : (crun V A t (cacheInit V x)).oc.cfg.state = V.ask
      · rw [if_pos ha] at h
        cases hl : qlookup (crun V A t (cacheInit V x)).oc.buf
            (crun V A t (cacheInit V x)).cache with
        | some bv =>
            rw [hl] at h
            obtain ⟨s, hs, hsa⟩ := ih h
            exact ⟨s, by omega, hsa⟩
        | none =>
            rw [hl] at h
            refine ⟨t, by omega, ?_⟩
            rw [← hoc]
            exact ha
      · rw [if_neg ha] at h
        obtain ⟨s, hs, hsa⟩ := ih h
        exact ⟨s, by omega, hsa⟩
/-- **至多一次提问 ⇒ 缓存至多一条**：整个 `T` 步窗口里缓存长度 `≤ 1`。
（单查询机器从不复算：缓存层退化成「一个位」，这正是它真实的内容。）
反证：若某步缓存已有一条、又在 `ask` 处未命中插入，则插入时刻与先前那条的
来源时刻是两个**不同**的提问时刻，与 `QueriesAtMostOne` 冲突；所以插入只能发生在
空缓存上，每次 +1 至多到 1。 -/
theorem cache_length_le_one {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (A : List Bool → Bool) (x :
    List Bool) (T : ℕ) (hQ : QueriesAtMostOne V A x T) : ∀ t, t ≤ T → (crun V A t (cacheInit V
    x)).cache.length ≤ 1 := by
  intro t
  induction t with
  | zero => intro _; simp [crun, cacheInit]
  | succ t ih =>
    intro ht
    have htT : t < T := by omega
    have hprev : (crun V A t (cacheInit V x)).cache.length ≤ 1 := ih (by omega)
    rw [crun_succ]
    unfold cstep
    have hoc : (crun V A t (cacheInit V x)).oc = V.orun A t (V.oinit x) :=
      crun_oc_empty V A t x
    by_cases hh : V.toTM.halted (crun V A t (cacheInit V x)).oc.cfg
    · rw [if_pos hh]; exact hprev
    · rw [if_neg hh]
      by_cases ha : (crun V A t (cacheInit V x)).oc.cfg.state = V.ask
      · rw [if_pos ha]
        cases hl : qlookup (crun V A t (cacheInit V x)).oc.buf
            (crun V A t (cacheInit V x)).cache with
        | some bv => dsimp only; exact hprev
        | none =>
          dsimp only
          have hemp : (crun V A t (cacheInit V x)).cache = [] := by
            by_contra hne
            obtain ⟨s, hs, hsa⟩ := cache_nonempty_imp_ask V A x t hne
            have hsa' : (V.orun A t (V.oinit x)).cfg.state = V.ask := by
              rw [← hoc]; exact ha
            have hst : s = t := hQ s t (by omega) htT hsa hsa'
            omega
          rw [hemp]
          simp
      · rw [if_neg ha]; exact hprev
/-- **两次提问交出同一答案**：窗口内两次提问的 payload 相同，`cache_recompute_eq`
给出带缓存运行的交出值相等，再由 `usedAnswer_eq_oracle` 落回 `O` 的真值。 -/
theorem single_query_same_answer {Q Γ : Type} [DecidableEq Q] (V : OTM Q Γ) (A : List Bool → Bool)
    (x : List Bool) (T : ℕ) {t₁ t₂ : ℕ} (h1 : t₁ < T) (h2 : t₂ < T) (hbuf : (V.orun A t₁ (V.oinit
    x)).buf = (V.orun A t₂ (V.oinit x)).buf) : A ((V.orun A t₁ (V.oinit x)).buf) = A ((V.orun A t₂
    (V.oinit x)).buf) := by
  have hc : usedAnswer A (crun V A t₁ (cacheInit V x))
      = usedAnswer A (crun V A t₂ (cacheInit V x)) :=
    cache_recompute_eq V A x hbuf
  rw [usedAnswer_eq_oracle (crun_sound V A t₁ _ (cacheSound_nil A)).1,
    usedAnswer_eq_oracle (crun_sound V A t₂ _ (cacheSound_nil A)).1] at hc
  rw [crun_oc_empty V A t₁ x, crun_oc_empty V A t₂ x] at hc
  exact hc

/-! ## §4 子义务 ⇒ dock -/
/-- **(S1)+(S2)+(S3) ⇒ dock**：只要模拟器与 `orun` 在窗口内逐时刻格局相同（S1）、
`orun` 在窗口末端已停机（S2）、窗口长度不超预算（S3），dock 就成立。
停机把模拟器从 `p.eval n` 推到 `configCount ≥ p.eval n`。 -/
theorem dock_of_traj_and_halt {k m : ℕ} (V : OTM (Fin k) (Fin m)) (M : TM (Fin k) (Fin m)) (A : List
    Bool → Bool) (p : ℕ[X]) (x : List Bool) (d : ℕ) (hacc : M.accept = V.accept) (hrej : M.reject =
    V.reject) (htraj : ∀ t, t ≤ p.eval x.length → M.run t (M.init x) = (V.orun A t (V.oinit x)).cfg)
    (hhalt : V.toTM.halted ((V.orun A (p.eval x.length) (V.oinit x)).cfg)) (hnum : p.eval x.length ≤
    x.length ^ d + d) : (M.run (configCount k m (x.length ^ d + d)) (M.init x)).state = M.accept ↔
    (V.orun A (p.eval x.length) (V.oinit x)).cfg.state = V.accept := by
  have hk : 0 < k := by have := V.start.isLt; omega
  have hle : p.eval x.length ≤ configCount k m (x.length ^ d + d) :=
    le_trans hnum (le_configCount k m (x.length ^ d + d) hk)
  have hH : M.halted (M.run (p.eval x.length) (M.init x)) := by
    rw [htraj (p.eval x.length) le_rfl]
    rcases hhalt with h | h
    · exact Or.inl (by rw [hacc]; exact h)
    · exact Or.inr (by rw [hrej]; exact h)
  rw [run_stable_cfg M hH hle, htraj (p.eval x.length) le_rfl, hacc]
/-- 单查询切片的模拟器族：`(k, m)` 不变，`ask` 转移硬编码应答位 `b`。 -/
noncomputable def singleQuerySim (b : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin m)) (p : ℕ[X]), Bool) : SimFamily :=
  fun k m V p => ⟨k, m, overrideAsk V (b k m V p), ddEval k m V p⟩
/-- **主定理**：至多一次提问 ∧ 单一应答位 ∧ 按时停机 ⇒ dock。
`k, m, p, x` 全任意；`b` 是切片数据（单查询的全部 oracle 内容就是这一位）。 -/
theorem dock_singleQuery (A : List Bool → Bool) (s : ℕ → ℕ) (b : ∀ (k m : ℕ) (V : OTM (Fin k) (Fin
    m)) (p : ℕ[X]), Bool) : FinalStateDockOn A s (singleQuerySim b) (fun k m V p x =>
    QueriesAtMostOne V A x (p.eval x.length) ∧ UniformAnswer V A x (p.eval x.length) (b k m V p) ∧
    TimelyHalt V A x (p.eval x.length)) := by
  intro k m V p x hp
  obtain ⟨hQ, hU, hH⟩ := hp
  show ((overrideAsk V (b k m V p)).run
      (configCount k m (x.length ^ ddEval k m V p + ddEval k m V p))
      ((overrideAsk V (b k m V p)).init x)).state = (overrideAsk V (b k m V p)).accept
    ↔ (V.orun A (p.eval x.length) (V.oinit x)).cfg.state = V.accept
  refine dock_of_traj_and_halt V (overrideAsk V (b k m V p)) A p x (ddEval k m V p)
    rfl rfl ?_ ?_ (ddEval_spec k m V p x)
  · intro t ht
    exact overrideAsk_run_eq_orun V A x (b k m V p) (p.eval x.length) hU t ht
  · exact hH

/-! ## §5 非空实例：`k = 2, m = 2` 与 `k = 4, m = 2` -/
/-- `k = 2, m = 2` 的单查询机：`start = ask = 0`，一步就问；`yes = no = 1`（接受），
所以第 1 步起恒在终止态。 -/
def twoStateAskTM : OTM (Fin 2) (Fin 2) where
  start := 0
  accept := 1
  reject := 1
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun _ a => (0, a, Dir.stay)
  ask := 0
  yes := 1
  no := 1
  wr := fun _ _ => none
theorem twoStateAsk_state_zero (x : List Bool) : (twoStateAskTM.oinit x).cfg.state = (0 : Fin 2) := by cases x <;> rfl
theorem twoStateAsk_run1 (A : List Bool → Bool) (x : List Bool) : twoStateAskTM.orun A 1
    (twoStateAskTM.oinit x) = ⟨{ (twoStateAskTM.oinit x).cfg with state := 1 }, []⟩ := by
  have hst : (twoStateAskTM.oinit x).cfg.state = twoStateAskTM.ask :=
    twoStateAsk_state_zero x
  have hnh : ¬ twoStateAskTM.toTM.halted (twoStateAskTM.oinit x).cfg := by
    intro h
    rcases h with h | h <;> rw [twoStateAsk_state_zero x] at h <;> exact absurd h (by decide)
  show twoStateAskTM.ostep A (twoStateAskTM.oinit x) = _
  rw [OTM.ostep, if_neg hnh, if_pos hst]
  unfold OTM.answer
  cases hb : A (twoStateAskTM.oinit x).buf <;> simp [twoStateAskTM]
theorem twoStateAsk_halted_one {c : Cfg (Fin 2) (Fin 2)} (h : c.state = 1) : twoStateAskTM.toTM.halted c := Or.inl h
/-- **`k = 2, m = 2` 实例**：任意 `A`、任意 `x`，`p = 1` 上 dock 逐字成立。 -/
theorem dock_instance_k2 (A : List Bool → Bool) (s : ℕ → ℕ) (x : List Bool) : DockEq A
    (singleQuerySim (fun _ _ _ _ => A [])) 2 2 twoStateAskTM 1 x := by
  refine dock_singleQuery A s (fun _ _ _ _ => A []) 2 2 twoStateAskTM 1 x ⟨?_, ?_, ?_⟩
  · -- 至多一次提问（窗口 `p.eval |x| = 1`，只有 `t = 0`）
    intro t₁ t₂ h1 h2 _ _
    simp only [Polynomial.eval_one] at h1 h2
    omega
  · -- 单一应答位：`t = 0` 时 `buf = []`
    intro t ht ha
    simp only [Polynomial.eval_one] at ht
    have h0 : t = 0 := by omega
    rw [h0]
    rfl
  · -- 按时停机：第 1 步在 `accept = 1`
    show TimelyHalt twoStateAskTM A x ((1 : ℕ[X]).eval x.length)
    rw [show ((1 : ℕ[X]).eval x.length) = 1 from by simp]
    show twoStateAskTM.toTM.halted (twoStateAskTM.orun A 1 (twoStateAskTM.oinit x)).cfg
    rw [twoStateAsk_run1]
    exact twoStateAsk_halted_one rfl
/-- `k = 4, m = 2` 的单查询机：`0 → 1(ask) → 2(accept) / 3(reject)`，第 1 步提问，
第 2 步起终止。`wr` 恒 `none`，所以 payload 恒为 `[]`。 -/
def oneAskTM : OTM (Fin 4) (Fin 2) where
  start := 0
  accept := 2
  reject := 3
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun q a => if q = 0 then (1, a, Dir.stay) else (q, a, Dir.stay)
  ask := 1
  yes := 2
  no := 3
  wr := fun _ _ => none
theorem oneAsk_state_zero (x : List Bool) : (oneAskTM.oinit x).cfg.state = (0 : Fin 4) := by cases x <;> rfl
theorem oneAsk_not_halted_zero {c : Cfg (Fin 4) (Fin 2)} (h : c.state = 0) : ¬ oneAskTM.toTM.halted c := by
  intro hh
  rcases hh with hh | hh <;> rw [h] at hh <;> exact absurd hh (by decide)
/-- 第 0 步：`0 → 1`，缓冲仍为空。 -/
theorem oneAsk_run1 (A : List Bool → Bool) (x : List Bool) : oneAskTM.orun A 1 (oneAskTM.oinit x) =
    ⟨{ (oneAskTM.oinit x).cfg with state := 1 }, []⟩ := by
  have hnh := oneAsk_not_halted_zero (oneAsk_state_zero x)
  have hna : (oneAskTM.oinit x).cfg.state ≠ oneAskTM.ask := by
    rw [oneAsk_state_zero x]; decide
  show oneAskTM.ostep A (oneAskTM.oinit x) = _
  rw [OTM.ostep, if_neg hnh, if_neg hna]
  unfold OTM.plain
  rw [show (oneAskTM.oinit x).buf = [] from rfl]
  have hstep : oneAskTM.toTM.step (oneAskTM.oinit x).cfg
      = { (oneAskTM.oinit x).cfg with state := 1 } := by
    rw [TM.step, if_neg hnh, oneAsk_state_zero x]
    simp [oneAskTM, TM.move]
  rw [hstep]
  simp [oneAskTM]
/-- 第 1 步：提问，状态按 `A []` 跳 `yes = 2` / `no = 3`，缓冲清空。 -/
theorem oneAsk_run2 (A : List Bool → Bool) (x : List Bool) : oneAskTM.orun A 2 (oneAskTM.oinit x) =
    ⟨{ (oneAskTM.oinit x).cfg with state := (if A [] then 2 else 3) }, []⟩ := by
  have h1 : oneAskTM.orun A 2 (oneAskTM.oinit x)
      = oneAskTM.orun A 1 (oneAskTM.orun A 1 (oneAskTM.oinit x)) :=
    orun_add oneAskTM A 1 1 _
  rw [h1, oneAsk_run1 A x]
  show oneAskTM.ostep A ⟨{ (oneAskTM.oinit x).cfg with state := (1 : Fin 4) }, []⟩
    = ⟨{ (oneAskTM.oinit x).cfg with state := (if A [] then 2 else 3) }, []⟩
  have hst : ({ (oneAskTM.oinit x).cfg with state := (1 : Fin 4) }).state = oneAskTM.ask := rfl
  have hnh : ¬ oneAskTM.toTM.halted
      ({ (oneAskTM.oinit x).cfg with state := (1 : Fin 4) }) := by
    intro h
    rcases h with h | h <;> (simp [oneAskTM] at h <;> exact absurd h (by decide))
  rw [OTM.ostep, if_neg hnh, if_pos hst]
  unfold OTM.answer
  rfl
/-- 第 2 步起终止（状态 `2` 或 `3`）。 -/
theorem oneAsk_halted_two (A : List Bool → Bool) (x : List Bool) : oneAskTM.toTM.halted
    (oneAskTM.orun A 2 (oneAskTM.oinit x)).cfg := by
  rw [oneAsk_run2]
  rcases h : A [] with _ | _
  · exact Or.inr rfl
  · exact Or.inl rfl
/-- **`k = 4, m = 2` 实例**：任意 `A`、任意 `x`，`p = 2` 上 dock 逐字成立。 -/
theorem dock_instance_k4 (A : List Bool → Bool) (s : ℕ → ℕ) (x : List Bool) : DockEq A
    (singleQuerySim (fun _ _ _ _ => A [])) 4 2 oneAskTM 2 x := by
  refine dock_singleQuery A s (fun _ _ _ _ => A []) 4 2 oneAskTM 2 x ⟨?_, ?_, ?_⟩
  · -- 至多一次提问：窗口 `p.eval |x| = 2`，只有 `t = 1` 的状态是 `ask = 1`
    intro t₁ t₂ h1 h2 ha1 ha2
    have hp2 : ((2 : ℕ[X]).eval x.length) = 2 := Polynomial.eval_natCast
    rw [hp2] at h1 h2
    have hz : (oneAskTM.orun A 0 (oneAskTM.oinit x)).cfg.state = (0 : Fin 4) := by
      show (oneAskTM.oinit x).cfg.state = (0 : Fin 4)
      exact oneAsk_state_zero x
    have e1 : t₁ = 1 := by
      have h0 : t₁ = 0 ∨ t₁ = 1 := by omega
      rcases h0 with h0 | h0
      · rw [h0, hz] at ha1; exact absurd ha1 (by decide)
      · exact h0
    have e2 : t₂ = 1 := by
      have h0 : t₂ = 0 ∨ t₂ = 1 := by omega
      rcases h0 with h0 | h0
      · rw [h0, hz] at ha2; exact absurd ha2 (by decide)
      · exact h0
    rw [e1, e2]
  · -- 单一应答位：`t = 1` 时缓冲为空
    intro t ht ha
    have hp2 : ((2 : ℕ[X]).eval x.length) = 2 := Polynomial.eval_natCast
    rw [hp2] at ht
    have hz : (oneAskTM.orun A 0 (oneAskTM.oinit x)).cfg.state = (0 : Fin 4) := by
      show (oneAskTM.oinit x).cfg.state = (0 : Fin 4)
      exact oneAsk_state_zero x
    have h1 : t = 1 := by
      have h0 : t = 0 ∨ t = 1 := by omega
      rcases h0 with h0 | h0
      · rw [h0, hz] at ha; exact absurd ha (by decide)
      · exact h0
    rw [h1, oneAsk_run1]
  · -- 按时停机：第 2 步已终止
    show TimelyHalt oneAskTM A x ((2 : ℕ[X]).eval x.length)
    rw [show ((2 : ℕ[X]).eval x.length) = 2 from by simp]
    exact oneAsk_halted_two A x

/-! ## §6 `≠` 读数 -/
/-- **`twoQueryTM` 不是至多一次**：窗口 4 里第 1、3 步都在 `ask`（两次提问）。 -/
theorem twoQuery_not_atMostOne (A : List Bool → Bool) (x : List Bool) : ¬ QueriesAtMostOne twoQueryTM A x 4 := by
  intro h
  have ha1 : (twoQueryTM.orun A 1 (twoQueryTM.oinit x)).cfg.state = twoQueryTM.ask := by
    rw [tq_run1]; rfl
  have ha3 : (twoQueryTM.orun A 3 (twoQueryTM.oinit x)).cfg.state = twoQueryTM.ask := by
    rw [tq_run3]; rfl
  have := h 1 3 (by decide) (by decide) ha1 ha3
  exact absurd this (by decide)
/-- **应答位真的影响终点**：`oneAskTM` 第 2 步的接受与否由 `A []` 决定。
故「单一应答位 `b`」是切片数据，不是可以省掉的技术条件。 -/
theorem oneAsk_answer_matters : (oneAskTM.orun (fun _ => true) 2 (oneAskTM.oinit [])).cfg.state =
    oneAskTM.accept ∧ (oneAskTM.orun (fun _ => false) 2 (oneAskTM.oinit [])).cfg.state ≠ oneAskTM.accept := by
  constructor
  · rw [oneAsk_run2]; rfl
  · rw [oneAsk_run2]; decide
/-- 缓存条目读数：`twoStateAskTM` 问一次后缓存恰好一条，且键是空串、值是 `A []`。 -/
theorem twoStateAsk_cache_reading (A : List Bool → Bool) : (crun twoStateAskTM A 1 (cacheInit
    twoStateAskTM [])).cache = [([], A [])] := by
  show (cstep twoStateAskTM A (cacheInit twoStateAskTM [])).cache = _
  unfold cstep cacheInit
  have hst : ((twoStateAskTM.oinit []).cfg).state = twoStateAskTM.ask :=
    twoStateAsk_state_zero []
  have hnh : ¬ twoStateAskTM.toTM.halted ((twoStateAskTM.oinit []).cfg) := by
    intro h
    rcases h with h | h <;> rw [twoStateAsk_state_zero []] at h <;>
      exact absurd h (by decide)
  simp [hnh, hst, qlookup]
  exact ⟨rfl, rfl⟩
/-- 数值读数：两台的 `configCount` 与终点态（都跑得到终止态）。 -/
example : configCount 2 2 1 = 13 := by decide
example : configCount 4 2 2 = 109 := by decide

/-! ## §7 公理审计 -/
#print axioms overrideAsk_run_eq_orun
#print axioms crun_add
#print axioms cache_length_le_one
#print axioms single_query_same_answer
#print axioms dock_of_traj_and_halt
#print axioms dock_singleQuery
#print axioms dock_instance_k2
#print axioms dock_instance_k4
#print axioms twoQuery_not_atMostOne
#print axioms oneAsk_answer_matters
end OracleSimSpace
end PvsNP
