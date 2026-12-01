import PvsNP.HsemInit
import PvsNP.UniversalSim

/-!
# T33 · 「停在 `reject` 态」的判定器：造机 + 精确障碍

T31（`HsemInit.lean`）把 `hsem` 的语义前提压到最弱形态：
`DeviceLayer` + `hS`（从 `homeAt B.start s` **跑到 `B.reject` 态** ⟺ `OtmAccept j s`）。
**真缺口**是一个同时满足 `InnerOK`（每候选干净停机 + 带子逐字回位）与 `hS` 的内层机 `B`。

本文件的结论：

## §1 一台「两种答案都停在明确态」的判定器（新定理，零 sorry）

`rejectTM v`（= `UniversalSim.simTM v`，状态 `⟨buf, phase, acc⟩`）从 **`homeAt` 形状**
出发也照样是判定器：

* `rejectTM_verdict_state`：跑满 `|s| + 1` 步后状态就是 `⟨[], true, v s⟩`（之后冻结）；
* `rejectTM_accept_home`：`∃t, 状态 = accept ⟺ v s = true`；
* `rejectTM_reject_home`：`∃t, 状态 = reject ⟺ v s = false`。

关键工具是一条**一般 TM 引理** `run_core_eq`：**永不左移**的机器，
`(state, head, right)` 轨迹与起点左边带着什么都无关 —— 所以 `homeAt`（左边多一格空白）
与 `init`（左边空）的状态轨迹逐字相同。

即：**「停在 reject」这一半在可计算性上一点不难**（`v := fun s => !(OtmAccept j s)` 直接给
`hS` 的 `⇔` 形状，见 `rejectTM_hS_states`）。真正卡住的只有 `InnerOK.clean` 要求的
**带子逐字回 `homeAt`**——§3 证明这在本模型里对「要读完整个输入」的机器**不可能**：
任何回到 `homeAt` 的轨迹宽度守恒（`width_eq_of_home_reach`），一格新格都不能踩；
而读输入末端必须踩上右端空白格。于是得到**精确的 no-go**：

* `rejectTM_hS_states`：`hS` 的状态层（用 `rejectTM (!OtmAccept j)`）**成立**；
* `hS_forces_ext_invariance`：若 `B` 在长度 `m`、`m+|e|` 上 `InnerOK` 且满足 `hS`，
  则 `OtmAccept j s ↔ OtmAccept j (s ++ e)`（`s ≠ []`）——
  **`hsem_of_device_init` 的正向装配因此只可能对「延长不变」的 oracle 成立**。

判据：零 sorry / admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
本文件不改任何已存在 `.lean`。
-/

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

namespace PvsNP
namespace RejectDecider

open TM
open PvsNP.UniversalSim

/-! ## §1 一般 TM 引理：永不左移 ⇒ `(state, head, right)` 轨迹与左侧带子无关 -/

/-- 单步：两个只差左侧带子的格局，`(state, head, right)` 仍相同（前提：`δ` 永不左移）。 -/
theorem step_core_eq {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (hL : ∀ q a, (M.δ q a).2.2 ≠ Dir.left)
    (q : Q) (l l' : List Γ) (a : Γ) (r : List Γ) :
    (M.step ⟨q, l, a, r⟩).state = (M.step ⟨q, l', a, r⟩).state ∧
    (M.step ⟨q, l, a, r⟩).head = (M.step ⟨q, l', a, r⟩).head ∧
    (M.step ⟨q, l, a, r⟩).right = (M.step ⟨q, l', a, r⟩).right := by
  by_cases hhalt : M.halted ⟨q, l, a, r⟩
  · have hhalt' : M.halted ⟨q, l', a, r⟩ := by
      simpa [TM.halted] using hhalt
    rw [TM.step_of_halted M hhalt, TM.step_of_halted M hhalt']
    exact ⟨rfl, rfl, rfl⟩
  · have hhalt' : ¬ M.halted ⟨q, l', a, r⟩ := by
      simpa [TM.halted] using hhalt
    generalize hδ : M.δ q a = dd at hL
    obtain ⟨q', a', d⟩ := dd
    have hd : d ≠ Dir.left := fun h => hL q a (by rw [hδ]; exact h)
    cases d with
    | stay =>
      simp [TM.step, ite_eq_right hhalt, ite_eq_right hhalt', hδ, TM.move]
    | left => exact absurd rfl hd
    | right =>
      cases r with
      | nil => simp [TM.step, ite_eq_right hhalt, ite_eq_right hhalt', hδ, TM.move]
      | cons b r' => simp [TM.step, ite_eq_right hhalt, ite_eq_right hhalt', hδ, TM.move]

/-- **永不左移的机器：`(state, head, right)` 轨迹与起点左侧带子无关。** -/
theorem run_core_eq {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (hL : ∀ q a, (M.δ q a).2.2 ≠ Dir.left) :
    ∀ (t : ℕ) (q q' : Q) (l l' : List Γ) (a a' : Γ) (r r' : List Γ),
      q = q' → a = a' → r = r' →
      (M.run t ⟨q, l, a, r⟩).state = (M.run t ⟨q', l', a', r'⟩).state ∧
      (M.run t ⟨q, l, a, r⟩).head = (M.run t ⟨q', l', a', r'⟩).head ∧
      (M.run t ⟨q, l, a, r⟩).right = (M.run t ⟨q', l', a', r'⟩).right := by
  intro t
  induction t with
  | zero => intro q q' l l' a a' r r' hq ha hr; subst hq ha hr; exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    intro q q' l l' a a' r r' hq ha hr
    subst hq ha hr
    show (M.run t (M.step ⟨q, l, a, r⟩)).state = (M.run t (M.step ⟨q, l', a, r⟩)).state ∧
      (M.run t (M.step ⟨q, l, a, r⟩)).head = (M.run t (M.step ⟨q, l', a, r⟩)).head ∧
      (M.run t (M.step ⟨q, l, a, r⟩)).right = (M.run t (M.step ⟨q, l', a, r⟩)).right
    have hkey := step_core_eq M hL q l l' a r
    exact ih (M.step ⟨q, l, a, r⟩).state (M.step ⟨q, l', a, r⟩).state
      (M.step ⟨q, l, a, r⟩).left (M.step ⟨q, l', a, r⟩).left
      (M.step ⟨q, l, a, r⟩).head (M.step ⟨q, l', a, r⟩).head
      (M.step ⟨q, l, a, r⟩).right (M.step ⟨q, l', a, r⟩).right
      hkey.1 hkey.2.1 hkey.2.2

/-! ## §2 判定器 `rejectTM v`：两种答案都停在明确态 -/

/-- **判定器**：`v : List Bool → Bool` 直接当答案。状态 `⟨buf, phase, acc⟩`。 -/
abbrev rejectTM (v : List Bool → Bool) : TM SimSt (Option Bool) := simTM v

/-- `rejectTM v` 的 `δ` 永不左移（它只右移或原地）。 -/
theorem rejectTM_δ_ne_left (v : List Bool → Bool) (q : SimSt) (a : Option Bool) :
    ((rejectTM v).δ q a).2.2 ≠ Dir.left := by
  cases hp : q.phase
  · cases a with
    | none => simp [rejectTM, simTM, simDelta, hp]
    | some b => simp [rejectTM, simTM, simDelta, hp]
  · simp [rejectTM, simTM, simDelta, hp]

/-- `homeAt` 形状与 `init` 形状只差左侧一格空白：状态轨迹相同。 -/
theorem run_home_state_eq (v : List Bool → Bool) (s : List Bool) (t : ℕ) :
    ((rejectTM v).run t (EnumLoop.homeAt (rejectTM v).start s)).state
      = ((rejectTM v).run t ((rejectTM v).init s)).state := by
  cases s with
  | nil =>
    have h := run_core_eq (rejectTM v) (rejectTM_δ_ne_left v) t (rejectTM v).start
      (rejectTM v).start [none] [] none none [] []
      rfl rfl rfl
    exact h.1
  | cons b bs =>
    have h := run_core_eq (rejectTM v) (rejectTM_δ_ne_left v) t (rejectTM v).start
      (rejectTM v).start [none] [] (some b) (some b) (bs.map some) (bs.map some)
      rfl rfl rfl
    exact h.1

/-- 跑满 `|s| + 1` 步：状态就是答案 `⟨[], true, v s⟩`（`homeAt` 入口）。 -/
theorem rejectTM_verdict_state (v : List Bool → Bool) (s : List Bool) :
    ((rejectTM v).run (s.length + 1) (EnumLoop.homeAt (rejectTM v).start s)).state
      = ⟨[], true, v s⟩ := by
  rw [run_home_state_eq]
  have hinit : (rejectTM v).init s = rdCfg [] s := init_eq_rdCfg v s
  rw [hinit, run_rdCfg_full]
  simp

/-- 答案态之后冻结（`accept` / `reject` 都是停机态）。 -/
theorem rejectTM_run_add_verdict (v : List Bool → Bool) (s : List Bool) (k : ℕ) :
    ((rejectTM v).run (s.length + 1 + k) (EnumLoop.homeAt (rejectTM v).start s)).state
      = ⟨[], true, v s⟩ := by
  have hverdict := rejectTM_verdict_state v s
  have hhalt : (rejectTM v).halted
      ((rejectTM v).run (s.length + 1) (EnumLoop.homeAt (rejectTM v).start s)) := by
    rw [TM.halted, hverdict]
    cases hv : v s
    · exact Or.inr rfl
    · exact Or.inl rfl
  calc ((rejectTM v).run (s.length + 1 + k) (EnumLoop.homeAt (rejectTM v).start s)).state
      = ((rejectTM v).run k
          ((rejectTM v).run (s.length + 1) (EnumLoop.homeAt (rejectTM v).start s))).state :=
        by rw [TM.run_add]
    _ = ((rejectTM v).run (s.length + 1) (EnumLoop.homeAt (rejectTM v).start s)).state :=
        by rw [TM.run_of_halted _ hhalt k]
    _ = ⟨[], true, v s⟩ := hverdict

/-- **`accept` 出口**：`∃t, 状态 = accept ⟺ v s = true`（`homeAt` 入口）。 -/
theorem rejectTM_accept_home (v : List Bool → Bool) (s : List Bool) :
    (∃ t : ℕ,
      ((rejectTM v).run t (EnumLoop.homeAt (rejectTM v).start s)).state = (rejectTM v).accept)
      ↔ v s = true := by
  constructor
  · rintro ⟨t, ht⟩
    by_cases hle : t ≤ s.length
    · have hst_eq : ((rejectTM v).run t (EnumLoop.homeAt (rejectTM v).start s)).state
          = ((rejectTM v).run t ((rejectTM v).init s)).state :=
        run_home_state_eq v s t
      rw [hst_eq] at ht
      rw [init_eq_rdCfg, run_rdCfg_take v t [] s hle] at ht
      have hp : (rdCfg ([] ++ s.take t) (s.drop t)).state.phase = false := rdCfg_phase _ _
      have hq : (rdCfg ([] ++ s.take t) (s.drop t)).state.phase = true := by
        rw [ht]; rfl
      exact absurd (hp.symm.trans hq) (by simp)
    · have hle' : s.length + 1 ≤ t := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle'
      rw [rejectTM_run_add_verdict] at ht
      have h2 : (⟨[], true, v s⟩ : SimSt) = (⟨[], true, true⟩ : SimSt) := ht
      exact congrArg SimSt.acc h2
  · intro hv
    refine ⟨s.length + 1, ?_⟩
    rw [rejectTM_verdict_state]
    rw [show (⟨[], true, v s⟩ : SimSt) = ⟨[], true, true⟩ from by rw [hv]]
    rfl

/-- **`reject` 出口**：`∃t, 状态 = reject ⟺ v s = false`（`homeAt` 入口）——
这就是 `hS` 要的形状（只差 oracle 那一支没接）。 -/
theorem rejectTM_reject_home (v : List Bool → Bool) (s : List Bool) :
    (∃ t : ℕ,
      ((rejectTM v).run t (EnumLoop.homeAt (rejectTM v).start s)).state = (rejectTM v).reject)
      ↔ v s = false := by
  constructor
  · rintro ⟨t, ht⟩
    by_cases hle : t ≤ s.length
    · have hst_eq : ((rejectTM v).run t (EnumLoop.homeAt (rejectTM v).start s)).state
          = ((rejectTM v).run t ((rejectTM v).init s)).state :=
        run_home_state_eq v s t
      rw [hst_eq] at ht
      rw [init_eq_rdCfg, run_rdCfg_take v t [] s hle] at ht
      have hp : (rdCfg ([] ++ s.take t) (s.drop t)).state.phase = false := rdCfg_phase _ _
      have hq : (rdCfg ([] ++ s.take t) (s.drop t)).state.phase = true := by
        rw [ht]; rfl
      exact absurd (hp.symm.trans hq) (by simp)
    · have hle' : s.length + 1 ≤ t := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle'
      rw [rejectTM_run_add_verdict] at ht
      have h2 : (⟨[], true, v s⟩ : SimSt) = (⟨[], true, false⟩ : SimSt) := ht
      exact congrArg SimSt.acc h2
  · intro hv
    refine ⟨s.length + 1, ?_⟩
    rw [rejectTM_verdict_state]
    rw [show (⟨[], true, v s⟩ : SimSt) = ⟨[], true, false⟩ from by rw [hv]]
    rfl

/-- 永远在有限步内停机（两个出口之一）。 -/
theorem rejectTM_halts_home (v : List Bool → Bool) (s : List Bool) :
    ∃ t : ℕ,
      ((rejectTM v).run t (EnumLoop.homeAt (rejectTM v).start s)).state = (rejectTM v).accept ∨
      ((rejectTM v).run t (EnumLoop.homeAt (rejectTM v).start s)).state = (rejectTM v).reject := by
  refine ⟨s.length + 1, ?_⟩
  rw [rejectTM_verdict_state]
  cases hv : v s
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- 反相 oracle 函数（`¬ OtmAccept`）—— `hS` 用的那一支。 -/
noncomputable def rejectOracle (j : ℕ) : List Bool → Bool := by
  classical
  exact fun s => if SelfRefSem.OtmAccept j s then false else true

theorem rejectOracle_false_iff (j : ℕ) (s : List Bool) :
    rejectOracle j s = false ↔ SelfRefSem.OtmAccept j s := by
  simp [rejectOracle]

/-- **`hS` 的状态层已经成立**（`v := rejectOracle j`）：
`∃t, 状态 = reject` ⟺ `OtmAccept j s`。缺的只剩 `InnerOK` 的带子回位。 -/
theorem rejectTM_hS_states (j : ℕ) (s : List Bool) :
    (∃ t : ℕ,
      ((rejectTM (rejectOracle j)).run t
        (EnumLoop.homeAt (rejectTM (rejectOracle j)).start s)).state
        = (rejectTM (rejectOracle j)).reject)
      ↔ SelfRefSem.OtmAccept j s := by
  rw [rejectTM_reject_home, rejectOracle_false_iff]

/-! ## §3 精确障碍：`InnerOK`（带子逐字回 `homeAt`）不可能配「读完整个输入」

`width = |left| + |right|` 沿轨迹只增（`UniversalSim.step_width_ge`），
`homeAt q s` 的宽度是 `max 1 |s|`。所以「从 `homeAt start s` 回到 `homeAt q s`」
这条轨迹上宽度**恒等** ⇒ 一格新格都不能踩 ⇒ 读不到输入末端的那格空白。

下面把这条守恒律变成对 `hS` 的**硬约束**：`hS` + `InnerOK` 迫使 `OtmAccept` 对「延长」不变。 -/

/-- 宽度守恒（出口状态任意）：回到 `homeAt q s`（`q` 任意）⇒ 沿途宽度恒为 `max 1 |s|`。 -/
theorem width_const_of_home_reach {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (q : Q) {s : List Bool} {t : ℕ}
    (h : M.run t (EnumLoop.homeAt M.start s) = EnumLoop.homeAt q s) :
    ∀ i ≤ t, Cfg.width (M.run i (EnumLoop.homeAt M.start s)) = max 1 s.length := by
  intro i hi
  have hge : max 1 s.length ≤ Cfg.width (M.run i (EnumLoop.homeAt M.start s)) := by
    have := run_width_ge M i (EnumLoop.homeAt M.start s)
    rwa [homeAt_width] at this
  have hrun : M.run t (EnumLoop.homeAt M.start s)
      = M.run (t - i) (M.run i (EnumLoop.homeAt M.start s)) := by
    rw [← TM.run_add]
    congr 1
    omega
  have hle : Cfg.width (M.run i (EnumLoop.homeAt M.start s))
      ≤ Cfg.width (M.run t (EnumLoop.homeAt M.start s)) := by
    rw [hrun]
    exact run_width_ge M (t - i) _
  rw [h, homeAt_width] at hle
  omega

/-- 在右端（`right = []`）还右移 ⇒ 宽度恰 +1。 -/
theorem step_width_succ {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ)
    (hhalt : ¬ M.halted c) (hdir : (M.δ c.state c.head).2.2 = Dir.right) (hnil : c.right = []) :
    Cfg.width (M.step c) = Cfg.width c + 1 := by
  unfold TM.step
  rw [ite_eq_right hhalt]
  generalize hδ : M.δ c.state c.head = dd
  obtain ⟨q', ad⟩ := dd
  obtain ⟨a', d⟩ := ad
  rw [hδ] at hdir
  have hd : d = Dir.right := hdir
  subst hd
  simp [TM.move, Cfg.width, hnil]

/-- 「延长一段」关系：`c'` 与 `c` 状态/头/左侧相同，右侧多出 `extra`。 -/
def Ext {Q Γ : Type} (c c' : Cfg Q Γ) (extra : List Γ) : Prop :=
  c'.state = c.state ∧ c'.left = c.left ∧ c'.head = c.head ∧ c'.right = c.right ++ extra

/-- `Ext` 单步保持（除「在右端还没停机却右移进新格」这一种）。 -/
theorem Ext_step {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    {c c' : Cfg Q Γ} {extra : List Γ} (hext : Ext c c' extra)
    (hok : c.right ≠ [] ∨ (M.δ c.state c.head).2.2 ≠ Dir.right ∨ M.halted c) :
    Ext (M.step c) (M.step c') extra := by
  obtain ⟨hst, hl, ha, hr⟩ := hext
  by_cases hhalt : M.halted c
  · have hhalt' : M.halted c' := by rw [TM.halted] at *; rw [hst]; exact hhalt
    rw [TM.step_of_halted M hhalt, TM.step_of_halted M hhalt']
    exact ⟨hst, hl, ha, hr⟩
  · have hhalt' : ¬ M.halted c' := by rw [TM.halted] at *; rw [hst]; exact hhalt
    generalize hδ : M.δ c.state c.head = dd at hok
    obtain ⟨q', a', d⟩ := dd
    have hδ' : M.δ c'.state c'.head = ⟨q', a', d⟩ := by
      rw [hst, ha]
      exact hδ
    cases d with
    | stay =>
      refine ⟨?_, ?_, ?_, ?_⟩
      all_goals simp [TM.step, ite_eq_right hhalt, ite_eq_right hhalt', hδ, TM.move, hst, hl, ha, hr]
    | left =>
      cases hl' : c.left with
      | nil =>
        refine ⟨?_, ?_, ?_, ?_⟩
        all_goals simp [TM.step, ite_eq_right hhalt, ite_eq_right hhalt', hδ, TM.move, hst, hl, ha, hr, hl']
      | cons b l' =>
        refine ⟨?_, ?_, ?_, ?_⟩
        all_goals simp [TM.step, ite_eq_right hhalt, ite_eq_right hhalt', hδ, TM.move, hst, hl, ha, hr, hl']
    | right =>
      rcases hok with hne | hne | hhalt'
      · cases hr' : c.right with
        | nil => exact absurd hr' hne
        | cons b r' =>
          refine ⟨?_, ?_, ?_, ?_⟩
          all_goals simp [TM.step, ite_eq_right hhalt, ite_eq_right hhalt', hδ, TM.move, hst, hl, ha, hr, hr']
      · exact absurd rfl hne
      · exact absurd hhalt' hhalt

/-- **影子不变量**：`s ≠ []`，短跑（输入 `s`）在 `T` 步内宽度守恒（`hw`），
则短跑与长跑（输入 `s ++ e`）在 `T` 步内逐时刻 `Ext`。 -/
theorem ext_invariant {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    {s : List Bool} (hs : s ≠ []) {e : List Bool} {T : ℕ}
    (hw : ∀ i ≤ T, Cfg.width (M.run i (EnumLoop.homeAt M.start s)) = max 1 s.length) :
    ∀ j ≤ T,
      Ext (M.run j (EnumLoop.homeAt M.start s))
        (M.run j (EnumLoop.homeAt M.start (s ++ e))) (e.map some) := by
  intro j
  induction j with
  | zero =>
    intro _
    cases s with
    | nil => exact absurd rfl hs
    | cons b bs =>
      refine ⟨rfl, rfl, rfl, ?_⟩
      simp only [TM.run, List.cons_append, EnumLoop.homeAt_cons, PvsNP.Count.pack,
        List.map_append]
  | succ j ih =>
    intro hj
    have hj' : j ≤ T := le_trans (Nat.le_succ j) hj
    have hext := ih hj'
    have hwj : Cfg.width (M.run j (EnumLoop.homeAt M.start s)) = max 1 s.length := hw j hj'
    have hwj1 : Cfg.width (M.run (j + 1) (EnumLoop.homeAt M.start s)) = max 1 s.length :=
      hw (j + 1) hj
    have hok : (M.run j (EnumLoop.homeAt M.start s)).right ≠ [] ∨
        (M.δ (M.run j (EnumLoop.homeAt M.start s)).state
          (M.run j (EnumLoop.homeAt M.start s)).head).2.2 ≠ Dir.right ∨
        M.halted (M.run j (EnumLoop.homeAt M.start s)) := by
      by_cases hhalt : M.halted (M.run j (EnumLoop.homeAt M.start s))
      · exact Or.inr (Or.inr hhalt)
      · by_cases hright : (M.run j (EnumLoop.homeAt M.start s)).right = []
        · refine Or.inr (Or.inl ?_)
          -- 右端右移 ⇒ 宽度 +1，与守恒冲突 ⇒ 方向不可能是 `right`
          intro hdir
          exfalso
          have hgrow : Cfg.width (M.run (j + 1) (EnumLoop.homeAt M.start s))
              = Cfg.width (M.run j (EnumLoop.homeAt M.start s)) + 1 := by
            rw [PvsNP.HSemAssembly.run_succ_eq_step]
            exact step_width_succ M (M.run j (EnumLoop.homeAt M.start s)) hhalt hdir hright
          rw [hwj, hwj1] at hgrow
          omega
        · exact Or.inl hright
    rw [PvsNP.HSemAssembly.run_succ_eq_step, PvsNP.HSemAssembly.run_succ_eq_step]
    exact Ext_step M hext hok

/-- **延长影子定理**：`s ≠ []` 且机器从 `homeAt start s` 干净回到 `homeAt q s`（逐字），
则在同样的步数 `t`，从 `homeAt start (s ++ e)` 出发也回到 `homeAt q (s ++ e)`。 -/
theorem run_ext_shadow {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    {s : List Bool} (hs : s ≠ []) {e : List Bool} {q : Q} {t : ℕ}
    (h : M.run t (EnumLoop.homeAt M.start s) = EnumLoop.homeAt q s) :
    M.run t (EnumLoop.homeAt M.start (s ++ e)) = EnumLoop.homeAt q (s ++ e) := by
  have hw := width_const_of_home_reach M q h
  have hmain := ext_invariant (M := M) (e := e) (T := t) hs hw t le_rfl
  obtain ⟨hst, hl, ha, hr⟩ := hmain
  cases s with
  | nil => exact absurd rfl hs
  | cons b bs =>
    simp only [List.cons_append] at h ⊢
    simp only [List.cons_append] at hst hl ha hr
    cases hcase : (M.run t (EnumLoop.homeAt M.start (b :: (bs ++ e)))) with
    | mk st lf hd rt =>
      rw [Cfg.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hcase] at hst
        rw [h] at hst
        simpa [EnumLoop.homeAt_cons] using hst
      · rw [hcase] at hl
        rw [h] at hl
        simpa [EnumLoop.homeAt_cons] using hl
      · rw [hcase] at ha
        rw [h] at ha
        simpa [EnumLoop.homeAt_cons] using ha
      · have hrt : rt = (M.run t (EnumLoop.homeAt M.start (b :: (bs ++ e)))).right := by
          rw [hcase]
        rw [hrt, hr, h]
        simp [EnumLoop.homeAt_cons, PvsNP.Count.pack]

/-- **no-go 主定理**：若 `B` 在长度 `m`、`m'` 上都 `InnerOK`，且满足 `hS`，
则 `OtmAccept j` 对「延长」不变（`s ≠ []`）。 -/
theorem hS_forces_ext_invariance {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (j m m' bb bb' : ℕ) (hb : EnumLoop.InnerOK B m bb) (hb' : EnumLoop.InnerOK B m' bb')
    (hS : ∀ n : ℕ, ∀ s : List Bool, s.length = n →
      ((∃ t : ℕ, (B.run t (EnumLoop.homeAt B.start s)).state = B.reject)
        ↔ SelfRefSem.OtmAccept j s))
    {s : List Bool} (hs : s ≠ []) (hsl : s.length = m)
    {e : List Bool} (hel : (s ++ e).length = m') :
    SelfRefSem.OtmAccept j s ↔ SelfRefSem.OtmAccept j (s ++ e) := by
  -- 短跑首次干净停机
  obtain ⟨t₀, -, hdisj, -⟩ := hb.clean s hsl
  have hshort : B.run t₀ (EnumLoop.homeAt B.start s) = EnumLoop.homeAt B.accept s ∨
      B.run t₀ (EnumLoop.homeAt B.start s) = EnumLoop.homeAt B.reject s := hdisj
  have hstate : (B.run t₀ (EnumLoop.homeAt B.start s)).state = B.accept ∨
      (B.run t₀ (EnumLoop.homeAt B.start s)).state = B.reject := by
    rcases hshort with h' | h'
    · exact Or.inl (by rw [h']; exact EnumLoop.homeAt_state_self B.accept s)
    · exact Or.inr (by rw [h']; exact EnumLoop.homeAt_state_self B.reject s)
  have hwShort : ∀ i ≤ t₀, Cfg.width (B.run i (EnumLoop.homeAt B.start s)) = max 1 s.length := by
    rcases hshort with h' | h'
    · exact width_const_of_home_reach B B.accept h'
    · exact width_const_of_home_reach B B.reject h'
  constructor
  · -- 短 ⇒ 长：状态层 reject 落到逐字 `homeAt reject s`，再影子到长跑
    intro hacc
    obtain ⟨t, ht⟩ := (hS m s hsl).2 hacc
    have hhome := PvsNP.HsemInit.config_of_state_reject B hb hsl ht
    have hshadow := run_ext_shadow (e := e) B hs hhome
    refine (hS m' (s ++ e) hel).1 ⟨t, ?_⟩
    rw [hshadow]
    exact EnumLoop.homeAt_state_self B.reject (s ++ e)
  · -- 长 ⇒ 短
    intro hacc
    obtain ⟨t, ht⟩ := (hS m' (s ++ e) hel).2 hacc
    have hhomeLong := PvsNP.HsemInit.config_of_state_reject B hb' hel ht
    rcases le_total t t₀ with hle | hle
    · -- `t ≤ t₀`：影子不变量在 `t` 时刻成立 ⇒ 短跑 `t` 时刻状态也是 `reject`
      have hmain := ext_invariant (M := B) (e := e) (T := t) hs
        (fun i hi => hwShort i (le_trans hi hle)) t le_rfl
      have hstEq : (B.run t (EnumLoop.homeAt B.start (s ++ e))).state
          = (B.run t (EnumLoop.homeAt B.start s)).state := hmain.1
      have hrej : (B.run t (EnumLoop.homeAt B.start s)).state = B.reject := by
        rw [← hstEq, hhomeLong]
        exact EnumLoop.homeAt_state_self B.reject (s ++ e)
      exact (hS m s hsl).1 ⟨t, hrej⟩
    · -- `t₀ < t`：长跑在 `t₀` 已是影子形态，状态是停机态 ⇒ 冻结到 `t`，
      -- 与 `homeAt reject (s++e)` 对上 ⇒ 短跑 `t₀` 时刻状态 = `reject`
      have hmain := ext_invariant (M := B) (e := e) (T := t₀) hs hwShort t₀ le_rfl
      have hstEq : (B.run t₀ (EnumLoop.homeAt B.start (s ++ e))).state
          = (B.run t₀ (EnumLoop.homeAt B.start s)).state := hmain.1
      have hhaltLong : B.halted (B.run t₀ (EnumLoop.homeAt B.start (s ++ e))) := by
        rw [TM.halted, hstEq]
        exact hstate
      have hfrozen : B.run t (EnumLoop.homeAt B.start (s ++ e))
          = B.run t₀ (EnumLoop.homeAt B.start (s ++ e)) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
        rw [TM.run_add]
        exact TM.run_of_halted B hhaltLong k
      have hrej : (B.run t₀ (EnumLoop.homeAt B.start s)).state = B.reject := by
        have : (B.run t₀ (EnumLoop.homeAt B.start (s ++ e))).state = B.reject := by
          rw [← hfrozen, hhomeLong]
          exact EnumLoop.homeAt_state_self B.reject (s ++ e)
        rw [← hstEq]
        exact this
      exact (hS m s hsl).1 ⟨t₀, hrej⟩

/-- **no-go 推论（逐步延长）**：在 `InnerOK` + `hS` 下，`OtmAccept j` 只由「首符号」
（长度 ≥ 1 时）决定：任意非空 `s` 与任意延长同值。 -/
theorem hS_forces_prefix_determined {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (j : ℕ) (b : ℕ → ℕ) (hb : ∀ n : ℕ, EnumLoop.InnerOK B n (b n))
    (hS : ∀ n : ℕ, ∀ s : List Bool, s.length = n →
      ((∃ t : ℕ, (B.run t (EnumLoop.homeAt B.start s)).state = B.reject)
        ↔ SelfRefSem.OtmAccept j s))
    {s : List Bool} (hs : s ≠ []) (e : List Bool) :
    SelfRefSem.OtmAccept j s ↔ SelfRefSem.OtmAccept j (s ++ e) :=
  hS_forces_ext_invariance B j s.length (s ++ e).length (b s.length) (b (s ++ e).length)
    (hb s.length) (hb (s ++ e).length) hS hs rfl rfl

/-- **no-go 的判定形态**：若 `OtmAccept j` 在某个「非空 `s` → `s ++ e`」上变号，
则**没有任何**机器能同时满足 `InnerOK`（所有长度、任意界）与 `hS`
—— 即 `hsem_of_device_init` 的正向装配对该 `j` 不可能闭合。 -/
theorem no_machine_of_not_ext_invariant {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (j : ℕ) (b : ℕ → ℕ) (hb : ∀ n : ℕ, EnumLoop.InnerOK B n (b n))
    (hS : ∀ n : ℕ, ∀ s : List Bool, s.length = n →
      ((∃ t : ℕ, (B.run t (EnumLoop.homeAt B.start s)).state = B.reject)
        ↔ SelfRefSem.OtmAccept j s))
    {s : List Bool} (hs : s ≠ []) {e : List Bool}
    (hne : ¬ (SelfRefSem.OtmAccept j s ↔ SelfRefSem.OtmAccept j (s ++ e))) : False :=
  hne (hS_forces_prefix_determined B j b hb hS hs e)

end RejectDecider
end PvsNP

/-! ## 公理审计 -/
#print axioms PvsNP.RejectDecider.step_core_eq
#print axioms PvsNP.RejectDecider.run_core_eq
#print axioms PvsNP.RejectDecider.run_home_state_eq
#print axioms PvsNP.RejectDecider.rejectTM_verdict_state
#print axioms PvsNP.RejectDecider.rejectTM_accept_home
#print axioms PvsNP.RejectDecider.rejectTM_reject_home
#print axioms PvsNP.RejectDecider.rejectTM_halts_home
#print axioms PvsNP.RejectDecider.rejectTM_hS_states
#print axioms PvsNP.RejectDecider.width_const_of_home_reach
#print axioms PvsNP.RejectDecider.step_width_succ
#print axioms PvsNP.RejectDecider.Ext_step
#print axioms PvsNP.RejectDecider.ext_invariant
#print axioms PvsNP.RejectDecider.run_ext_shadow
#print axioms PvsNP.RejectDecider.hS_forces_ext_invariance
#print axioms PvsNP.RejectDecider.hS_forces_prefix_determined
#print axioms PvsNP.RejectDecider.no_machine_of_not_ext_invariant
