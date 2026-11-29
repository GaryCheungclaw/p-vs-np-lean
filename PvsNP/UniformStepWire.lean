import PvsNP.UniformStep
import PvsNP.UniformState
import PvsNP.ApplyTM
import PvsNP.SetStateTM
import PvsNP.PatchStateTM
import PvsNP.PhaseNoHalt

/-!
# P33 `UniformStepWire`：一致版「单步」的接线 + 对齐（执行半边，零编译期参数）

`GAP_AUDIT_2` 判 `stepHTM` 是**一族**机（`W g' q' d` 全烧进 `δ`）。仓库里两块执行半边
早已补成**一台**机：

* `UniformStep.patchSymFrom : TM PS ΓH`——写新符号 + 挪头标，`W/g'/q'/d` 全从带上读，
  出口 `PS.halt`，常驻参数区 `hm :: hw :: regionRight W g' q' d rest` 原样保留；
* `UniformState.setStateFrom : TM SSt ΓH`——`q'` 从带上读并写状态段，`cells` 侧完全不变。

本文件把两半**接成一条链**（`stepRTM`），并把交付一次做全：

1. `stepRTM : TM (PS ⊕ SSt) ΓH`——一台机、一个 `δ`：`PS` 相位走 `patchSymFrom.δ`，
   在 `PS.halt` 处一步 `stay` 换相到 `SSt.s0`，此后走 `setStateFrom.δ`。
2. 相位运输：`run_inl`（带显式闸门）/ `run_inr`（无条件）；`stepRTM_run_glue` 拼相位。
3. **闸门真证**：`gate_right` 把 `PhaseNoHalt.PatchSeg.patchSymFrom_noHalt` 搬到本布局上
   （上界 `N1` 与 `patchSymFrom_right` 的步数**同一个数**——这台机没有填充步）。
4. **主规格**：`stepRTM_run_right`（`Dir.right`）——入口带形 → 出口带形逐字，
   步数闭式 `N1 + 1 + (2q' + 2q + 12)`。
5. **全程不停机**：`stepRTM_noHalt_right`——`N1 + 1 + (2q' + 2q + 10)` 步之内状态不踩
   `inr SSt.done`（`SSt.done` 是 `stepRTM` 的 accept = reject）。⚠️ 上界是 `+10` 不是 `+12`：
   `setStateFrom_run` 的 `+12` 里末 2 步是 `donePad` 填充（`PhaseNoHalt` 文件头用 `decide`
   在两例上核过 `done` 落在 `+10`），所以「不停机」的**真命题**只能到 `+10`；
   本文件**不声称**在第 `+10` 步就已经是 accept——只证「`+10` 步之内确实没停」。
6. **与旧机逐字一致**：`agree_patchState_right`（旧 `patchStateTM q' W g' d` 一步，即
   `applyTM ▸ setStateTM`）——在同一段「带上显式给出 W 与 q'」的带子上，两者出口**右带是
   同一个表达式** `rtPayload ++ hm :: hw :: regionRight …`；左带只差 `hz^(q'+1)`
   （`agree_left_tape`）——正好是旧机烧在 `δ` 里、新机写在带上的 `hw^q' ++ [hz]` 那块的空白。

## 上一棒「几何接不上」的死结，怎么解的

上一棒（`scratch/wire_sibling_1049.lean`）认为 `patchSymFrom` 出口（头在 `hs`、格区在**右**）
与 `setStateFrom` 入口（状态段在**左**）几何不兼容，缺一段「参数区 → 左侧状态块」的转写。
**这一步不需要**：`patchSymFrom` 的入口左带 `L1` 是**任意**且出口原样保留，取
`L1 := entryL n q q'`（= 状态段）即可——同一条物理带：左 = 状态段、头 = `hs`、
右 = 格区 `++ hm :: hw :: regionRight`。`patchSymFrom` 从不读 `L1`、左行只撞 `hs` 止步，
所以状态段原封不动地带到出口，正好是 `setStateFrom` 的入口。见 §7 的实例化。

零 `sorry`、零 `admit`；公理只用 `propext` / `Quot.sound` / `Classical.choice`。
-/

namespace PvsNP
namespace UniformStepWire

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.UniformStep
open PvsNP.UniformState.SetStateFrom
open PvsNP.PatchState (patchStateTM patchState_run)
open PvsNP.PrepSeqH (NoHaltG)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.deprecated false

/-! ## 1. 相位拼接机 -/

/-- 整步机：`PS`（写符号 + 挪头标）→ 换相 → `SSt`（写状态）。零参数。 -/
def stepRTM : TM (PS ⊕ SSt) ΓH where
  start := Sum.inl PS.pre
  accept := Sum.inr SSt.done
  reject := Sum.inr SSt.done
  blank := hz
  inp := inpB
  δ := fun s g =>
    match s with
    | Sum.inl s =>
        match s with
        | PS.halt => (Sum.inr SSt.s0, g, Dir.stay)
        | _ => (let r := patchSymFrom.δ s g; (Sum.inl r.1, r.2.1, r.2.2))
    | Sum.inr s => (let r := setStateFrom.δ s g; (Sum.inr r.1, r.2.1, r.2.2))

/-! ## 2. 转移表拆分 -/

theorem inl_ne_done (s : PS) : (Sum.inl s : PS ⊕ SSt) ≠ Sum.inr SSt.done := by
  intro e; cases e

theorem δ_inl (s : PS) (h : s ≠ PS.halt) (g : ΓH) :
    stepRTM.δ (Sum.inl s) g
      = (Sum.inl (patchSymFrom.δ s g).1, (patchSymFrom.δ s g).2.1,
          (patchSymFrom.δ s g).2.2) := by
  cases s <;> first | exact absurd rfl h | rfl

theorem δ_switch (g : ΓH) :
    stepRTM.δ (Sum.inl PS.halt) g = (Sum.inr SSt.s0, g, Dir.stay) := rfl

theorem δ_inr (s : SSt) (g : ΓH) :
    stepRTM.δ (Sum.inr s) g
      = (Sum.inr (setStateFrom.δ s g).1, (setStateFrom.δ s g).2.1,
          (setStateFrom.δ s g).2.2) := rfl

theorem move_inl (s : PS) (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    stepRTM.move (Sum.inl s) l a r d
      = ⟨Sum.inl (patchSymFrom.move s l a r d).state,
          (patchSymFrom.move s l a r d).left, (patchSymFrom.move s l a r d).head,
          (patchSymFrom.move s l a r d).right⟩ := by
  cases d with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

theorem move_inr (s : SSt) (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    stepRTM.move (Sum.inr s) l a r d
      = ⟨Sum.inr (setStateFrom.move s l a r d).state,
          (setStateFrom.move s l a r d).left, (setStateFrom.move s l a r d).head,
          (setStateFrom.move s l a r d).right⟩ := by
  cases d with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

/-! ## 3. 单步运输 -/

theorem step_inl (s : PS) (h : s ≠ PS.halt) (L : List ΓH) (a : ΓH) (R : List ΓH) :
    stepRTM.step (⟨Sum.inl s, L, a, R⟩ : Cfg (PS ⊕ SSt) ΓH)
      = ⟨Sum.inl (patchSymFrom.step ⟨s, L, a, R⟩).state,
          (patchSymFrom.step ⟨s, L, a, R⟩).left, (patchSymFrom.step ⟨s, L, a, R⟩).head,
          (patchSymFrom.step ⟨s, L, a, R⟩).right⟩ := by
  have h1 : ¬ stepRTM.halted (⟨Sum.inl s, L, a, R⟩ : Cfg (PS ⊕ SSt) ΓH) := by
    rintro (e | e) <;> exact inl_ne_done s (by simpa [stepRTM] using e)
  have h2 : ¬ patchSymFrom.halted (⟨s, L, a, R⟩ : Cfg PS ΓH) := by
    rintro (e | e) <;> exact h e
  unfold TM.step
  rw [if_neg h1, if_neg h2, δ_inl s h a]
  dsimp only
  rw [move_inl]

theorem step_switch (L : List ΓH) (a : ΓH) (R : List ΓH) :
    stepRTM.step (⟨Sum.inl PS.halt, L, a, R⟩ : Cfg (PS ⊕ SSt) ΓH)
      = ⟨Sum.inr SSt.s0, L, a, R⟩ := by
  have h1 : ¬ stepRTM.halted (⟨Sum.inl PS.halt, L, a, R⟩ : Cfg (PS ⊕ SSt) ΓH) := by
    rintro (e | e) <;> exact inl_ne_done PS.halt (by simpa [stepRTM] using e)
  unfold TM.step
  rw [if_neg h1, δ_switch]
  rfl

theorem halted_inr_iff (s : SSt) (L : List ΓH) (a : ΓH) (R : List ΓH) :
    stepRTM.halted (⟨Sum.inr s, L, a, R⟩ : Cfg (PS ⊕ SSt) ΓH)
      ↔ setStateFrom.halted (⟨s, L, a, R⟩ : Cfg SSt ΓH) := by
  simp [TM.halted, stepRTM, setStateFrom]

theorem step_inr (s : SSt) (L : List ΓH) (a : ΓH) (R : List ΓH) :
    stepRTM.step (⟨Sum.inr s, L, a, R⟩ : Cfg (PS ⊕ SSt) ΓH)
      = ⟨Sum.inr (setStateFrom.step ⟨s, L, a, R⟩).state,
          (setStateFrom.step ⟨s, L, a, R⟩).left, (setStateFrom.step ⟨s, L, a, R⟩).head,
          (setStateFrom.step ⟨s, L, a, R⟩).right⟩ := by
  by_cases hh : setStateFrom.halted (⟨s, L, a, R⟩ : Cfg SSt ΓH)
  · have hstep : setStateFrom.step (⟨s, L, a, R⟩ : Cfg SSt ΓH) = ⟨s, L, a, R⟩ := by
      unfold TM.step; rw [if_pos hh]
    rw [hstep]
    unfold TM.step
    rw [if_pos ((halted_inr_iff s L a R).mpr hh)]
  · have h1 : ¬ stepRTM.halted (⟨Sum.inr s, L, a, R⟩ : Cfg (PS ⊕ SSt) ΓH) :=
      fun hc => hh ((halted_inr_iff s L a R).mp hc)
    have h2 : ¬ setStateFrom.halted (⟨s, L, a, R⟩ : Cfg SSt ΓH) := hh
    unfold TM.step
    rw [if_neg h1, if_neg h2, δ_inr s a]
    dsimp only
    rw [move_inr]

/-! ## 4. 整段运输 -/

/-- `PS` 相位：`n` 步内不进 `PS.halt` 时，`stepRTM` 就是 `patchSymFrom`（状态打 `Sum.inl`）。 -/
theorem run_inl (n : ℕ) : ∀ (c : Cfg PS ΓH),
    (∀ t, t < n → (patchSymFrom.run t c).state ≠ PS.halt) →
    stepRTM.run n ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inl (patchSymFrom.run n c).state, (patchSymFrom.run n c).left,
          (patchSymFrom.run n c).head, (patchSymFrom.run n c).right⟩ := by
  induction n with
  | zero => intro c _; rfl
  | succ k ih =>
    intro c hg
    have h0 : c.state ≠ PS.halt := hg 0 (by omega)
    show stepRTM.run k
        (stepRTM.step (⟨Sum.inl c.state, c.left, c.head, c.right⟩ : Cfg (PS ⊕ SSt) ΓH))
      = ⟨Sum.inl (patchSymFrom.run (k + 1) c).state,
          (patchSymFrom.run (k + 1) c).left, (patchSymFrom.run (k + 1) c).head,
          (patchSymFrom.run (k + 1) c).right⟩
    rw [step_inl c.state h0 c.left c.head c.right,
      show patchSymFrom.run (k + 1) c = patchSymFrom.run k (patchSymFrom.step c) from rfl]
    exact ih (patchSymFrom.step c) (fun t ht => by
      rw [show patchSymFrom.run t (patchSymFrom.step c)
        = patchSymFrom.run (t + 1) c from rfl]
      exact hg (t + 1) (by omega))

/-- `SSt` 相位：无条件（`done` 在两台机里都是停机态，行为一致）。 -/
theorem run_inr (n : ℕ) : ∀ (c : Cfg SSt ΓH),
    stepRTM.run n ⟨Sum.inr c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr (setStateFrom.run n c).state, (setStateFrom.run n c).left,
          (setStateFrom.run n c).head, (setStateFrom.run n c).right⟩ := by
  induction n with
  | zero => intro c; rfl
  | succ k ih =>
    intro c
    show stepRTM.run k
        (stepRTM.step (⟨Sum.inr c.state, c.left, c.head, c.right⟩ : Cfg (PS ⊕ SSt) ΓH))
      = ⟨Sum.inr (setStateFrom.run (k + 1) c).state,
          (setStateFrom.run (k + 1) c).left, (setStateFrom.run (k + 1) c).head,
          (setStateFrom.run (k + 1) c).right⟩
    rw [step_inr c.state c.left c.head c.right,
      show setStateFrom.run (k + 1) c = setStateFrom.run k (setStateFrom.step c) from rfl]
    exact ih (setStateFrom.step c)

/-! ## 5. 相位拼接主引理 -/

/-- **接线主引理**：`patchSymFrom` 端点 + 闸门 + `setStateFrom` 端点 ⇒ 整步机端点。 -/
theorem stepRTM_run_glue (N1 : ℕ) (c : Cfg PS ΓH) (c1 : Cfg PS ΓH)
    (hg : ∀ t, t < N1 → (patchSymFrom.run t c).state ≠ PS.halt)
    (h1 : patchSymFrom.run N1 c = c1) (h1h : c1.state = PS.halt)
    (N2 : ℕ) (c2 : Cfg SSt ΓH) (d0 : Cfg SSt ΓH)
    (h2 : setStateFrom.run N2 d0 = c2)
    (h0 : d0 = ⟨SSt.s0, c1.left, c1.head, c1.right⟩) :
    stepRTM.run (N1 + 1 + N2) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr c2.state, c2.left, c2.head, c2.right⟩ := by
  have hN : N1 + 1 + N2 = N1 + (1 + N2) := by omega
  have hswitch : stepRTM.run N1 ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inl PS.halt, c1.left, c1.head, c1.right⟩ := by
    rw [run_inl N1 c hg, h1, h1h]
  have hone : stepRTM.run 1 ⟨Sum.inl PS.halt, c1.left, c1.head, c1.right⟩
      = ⟨Sum.inr SSt.s0, c1.left, c1.head, c1.right⟩ :=
    step_switch c1.left c1.head c1.right
  rw [hN, TM.run_add (M := stepRTM) N1 (1 + N2), hswitch,
    TM.run_add (M := stepRTM) 1 N2, hone, show (⟨Sum.inr SSt.s0, c1.left, c1.head,
      c1.right⟩ : Cfg (PS ⊕ SSt) ΓH) = (⟨Sum.inr d0.state, d0.left, d0.head, d0.right⟩ :
      Cfg (PS ⊕ SSt) ΓH) from by rw [h0], run_inr N2 d0, h2]

/-! ## 6. 带形与步数 -/

/-- 入口左带（`setStateFrom` 的入口状态段；与 `RoundDrv.stateIn` 逐字相同）。 -/
abbrev entryL (n q q' : ℕ) : List ΓH :=
  List.reverse (List.replicate n hz ++ List.replicate (q + 1) ho ++ [hz]
    ++ List.replicate q' hw ++ [hz])

/-- 出口左带（旧状态段 + 显式 q' 块一起化成空白，新段 `ho^(q'+1)` 贴着 `hs`）。 -/
abbrev exitL (n q q' : ℕ) : List ΓH :=
  List.reverse (List.replicate n hz ++ List.replicate (q + 1) hz
    ++ List.replicate (q' + 1) ho ++ [hz])

/-- 入口左带就是**回合布局**的状态段 `RoundDrv.stateIn`（逐字同一个表达式）。 -/
theorem entryL_eq_stateIn (n q q' : ℕ) : entryL n q q' = PvsNP.RoundDrv.stateIn n q q' := rfl

/-- 出口左带就是回合布局的新状态段 `RoundDrv.stateOut`（`hz^n ++ hz^(q+1) = hz^(n+q+1)`）。 -/
theorem exitL_eq_stateOut (n q q' : ℕ) : exitL n q q' = PvsNP.RoundDrv.stateOut n q q' := by
  have h : List.replicate n hz ++ List.replicate (q + 1) hz
      = List.replicate (n + q + 1) hz := by
    rw [show n + q + 1 = n + (q + 1) from by omega, List.replicate_add n (q + 1) hz]
  dsimp only [exitL, PvsNP.RoundDrv.stateOut]
  rw [h]

/-- 入口格区（含待改格的**旧**头标 `headcell W v`）。 -/
abbrev rtCellsIn (W v u : ℕ) (vsL vsR : List ℕ) : List ΓH :=
  cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR

/-- 出口格区载荷（与 `ApplyTM.applyTM_right` 的出口**同一个表达式**）。 -/
abbrev rtPayload (W g' u : ℕ) (vsL vsR : List ℕ) : List ΓH :=
  cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR

/-- `Dir.right` 第一步（`patchSymFrom`）的步数。 -/
abbrev stepsPS (W g' q' v u : ℕ) (vsL vsR : List ℕ) : ℕ :=
  2 * (rtCellsIn W v u vsL vsR).length + 2 * (W + g' + q' + 5)
    + 2 * (cellsOf W vsL).length + 2 * W + 10

/-- `setStateFrom` 的步数（`setStateFrom_run` 的闭式，含末 2 步 `donePad`）。 -/
abbrev stepsSSt (q q' : ℕ) : ℕ := 2 * q' + 2 * q + 12

/-- 去掉 `donePad` 后的步数（`PhaseNoHalt` 文件头核过的真停机点；本文件只用它作不停机上界）。 -/
abbrev stepsSStReal (q q' : ℕ) : ℕ := 2 * q' + 2 * q + 10

/-! ## 7. 闸门（`patchSymFrom` 跑到 `halt` 之前不停机） -/

/-- 参数区 `pRegion` 与「`hw :: regionRight`」两种写法一致（`hm` 之后那一段）。 -/
theorem pRegion_bridge (W g' q' : ℕ) (hW : 1 ≤ W) (hg1 : 1 ≤ g') (hq1 : 1 ≤ q')
    (rest : List ΓH) :
    pRegion W g' q' Dir.right ++ hz :: rest = hw :: regionRight W g' q' Dir.right rest := by
  have hrep : ∀ m : ℕ, 1 ≤ m → hw :: List.replicate (m - 1) hw = List.replicate m hw := by
    intro m hm1
    rw [show m = (m - 1) + 1 from by omega, List.replicate_succ]
    simp
  simp only [pRegion, dblk, regionRight]
  rw [← hrep W hW, ← hrep g' hg1, ← hrep q' hq1]
  simp [List.append_assoc]

/-- **闸门**：`Dir.right` 入口起 `N1` 步之内（不含最后 `home → halt` 那一格）状态不踩 `halt`。 -/
theorem gate_right (n q q' W g' v u : ℕ) (vsL vsR : List ℕ) (rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g') (hq1 : 1 ≤ q') :
    ∀ t, t < stepsPS W g' q' v u vsL vsR →
      (patchSymFrom.run t
        (⟨PS.pre, entryL n q q', hs,
          rtCellsIn W v u vsL vsR
            ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ : Cfg PS ΓH)).state
        ≠ PS.halt := by
  have hnh := PvsNP.PhaseNoHalt.PatchSeg.patchSymFrom_noHalt W g' q' v u vsL vsR
    (entryL n q q') rest hW hWg hv hg1 hq1
  have e : (⟨PS.pre, entryL n q q', hs,
        rtCellsIn W v u vsL vsR
          ++ hm :: (pRegion W g' q' Dir.right ++ hz :: rest)⟩ : Cfg PS ΓH)
      = (⟨PS.pre, entryL n q q', hs,
          rtCellsIn W v u vsL vsR
            ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ : Cfg PS ΓH) := by
    rw [pRegion_bridge W g' q' (by omega) hg1 hq1 rest]
  have hnh' : NoHaltG patchSymFrom (⟨PS.pre, entryL n q q', hs,
        rtCellsIn W v u vsL vsR
          ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ : Cfg PS ΓH)
      (stepsPS W g' q' v u vsL vsR) := NoHaltG.congr e hnh
  intro t ht h
  exact hnh' t ht (Or.inl h)

/-! ## 8. 主规格（`Dir.right`）：入口 ▸ 出口，闭式步数 -/

/-- **整步（`d = right`）主规格**：一台无参数机把「旧符号 `v` 的头标格」改写成「新符号 `g'`，
头标挪到右邻格 `u`」，并把状态段从 `entryL` 改写成 `exitL`；参数区原样留在 `hm` 之后。

步数闭式 **`N1 + 1 + (2q' + 2q + 12)`**（`N1 = stepsPS W g' q' v u vsL vsR`；
`setStateFrom_run` 的 `+12` 含末 2 步 `donePad`）。 -/
theorem stepRTM_run_right (n q q' W g' v u : ℕ) (vsL vsR : List ℕ) (rest : List ΓH)
    (hn : 1 ≤ n) (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g')
    (hq1 : 1 ≤ q') :
    stepRTM.run (stepsPS W g' q' v u vsL vsR + 1 + stepsSSt q q')
      ⟨Sum.inl PS.pre, entryL n q q', hs,
        rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩
      = ⟨Sum.inr SSt.done, exitL n q q', hs,
          rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ := by
  refine stepRTM_run_glue (stepsPS W g' q' v u vsL vsR)
    (⟨PS.pre, entryL n q q', hs,
      rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ : Cfg PS ΓH)
    (⟨PS.halt, entryL n q q', hs,
      rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ : Cfg PS ΓH)
    (fun t ht => by
      dsimp only [stepsPS, entryL, rtCellsIn]
      exact gate_right n q q' W g' v u vsL vsR rest hW hWg hv hg1 hq1 t ht)
    (patchSymFrom_right W g' q' v u vsL vsR (entryL n q q') rest hW hWg hv hg1 hq1)
    rfl (stepsSSt q q')
    (⟨SSt.done, exitL n q q', hs,
      rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ : Cfg SSt ΓH)
    (⟨SSt.s0, entryL n q q', hs,
      rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ : Cfg SSt ΓH)
    (setStateFrom_run n q q' hn hq1
      (rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest)) rfl

/-! ## 9. 全程不停机（真证） -/

/-- **整步全程不停机**：`N1 + 1 + (2q' + 2q + 10)` 步之内，`stepRTM` 从未落到停机态
（`inr SSt.done`）——即真跑完（到达 accept）之前一步都没停。 -/
theorem stepRTM_noHalt_right (n q q' W g' v u : ℕ) (vsL vsR : List ℕ) (rest : List ΓH)
    (hn : 1 ≤ n) (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g')
    (hq1 : 1 ≤ q') :
    NoHaltG stepRTM
      ⟨Sum.inl PS.pre, entryL n q q', hs,
        rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩
      (stepsPS W g' q' v u vsL vsR + 1 + stepsSStReal q q') := by
  -- 三段共有的大带形（写成局部缩写，`abbrev` 保证展开后逐字同一）
  have hg : ∀ t, t < stepsPS W g' q' v u vsL vsR →
      (patchSymFrom.run t (⟨PS.pre, entryL n q q', hs,
        rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ :
        Cfg PS ΓH)).state ≠ PS.halt :=
    fun t ht => gate_right n q q' W g' v u vsL vsR rest hW hWg hv hg1 hq1 t ht
  -- (1) `PS` 相位
  have hA : NoHaltG stepRTM
      ⟨Sum.inl PS.pre, entryL n q q', hs,
        rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩
      (stepsPS W g' q' v u vsL vsR) := by
    intro j hj
    rw [run_inl j ⟨PS.pre, entryL n q q', hs,
      rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩
      (fun t ht => hg t (by omega))]
    rintro (e | e) <;> exact inl_ne_done _ e
  have he1 : stepRTM.run (stepsPS W g' q' v u vsL vsR)
      ⟨Sum.inl PS.pre, entryL n q q', hs,
        rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩
      = ⟨Sum.inl PS.halt, entryL n q q', hs,
          rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ := by
    rw [run_inl _ _ hg,
      patchSymFrom_right W g' q' v u vsL vsR (entryL n q q') rest hW hWg hv hg1 hq1]
  -- (2) 换相那一步
  have hB : NoHaltG stepRTM
      ⟨Sum.inl PS.halt, entryL n q q', hs,
        rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ 1 := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rintro (e | e) <;> exact inl_ne_done PS.halt e
  -- (3) `SSt` 相位
  have hC : NoHaltG stepRTM
      ⟨Sum.inr SSt.s0, entryL n q q', hs,
        rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩
      (stepsSStReal q q') := by
    intro j hj
    have hr : stepRTM.run j
        (⟨Sum.inr SSt.s0, entryL n q q', hs,
          rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ :
          Cfg (PS ⊕ SSt) ΓH)
        = ⟨Sum.inr (setStateFrom.run j ⟨SSt.s0, entryL n q q', hs,
            rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ :
            Cfg SSt ΓH).state,
          (setStateFrom.run j ⟨SSt.s0, entryL n q q', hs,
            rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ :
            Cfg SSt ΓH).left,
          (setStateFrom.run j ⟨SSt.s0, entryL n q q', hs,
            rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ :
            Cfg SSt ΓH).head,
          (setStateFrom.run j ⟨SSt.s0, entryL n q q', hs,
            rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ :
            Cfg SSt ΓH).right⟩ :=
      run_inr j ⟨SSt.s0, entryL n q q', hs,
        rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩
    rw [hr]
    have hnh := PvsNP.PhaseNoHalt.StateSeg.setStateFrom_noHalt n q q' hn hq1
      (rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest)
    rintro (e | e)
    · exact hnh j hj (Or.inl (Sum.inr.inj e))
    · exact hnh j hj (Or.inr (Sum.inr.inj e))
  have he2 : stepRTM.run (stepsPS W g' q' v u vsL vsR + 1)
      ⟨Sum.inl PS.pre, entryL n q q', hs,
        rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩
      = ⟨Sum.inr SSt.s0, entryL n q q', hs,
          rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ := by
    rw [TM.run_add (M := stepRTM) (stepsPS W g' q' v u vsL vsR) 1, he1,
      show stepRTM.run 1
          (⟨Sum.inl PS.halt, entryL n q q', hs,
            rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ :
            Cfg (PS ⊕ SSt) ΓH)
        = stepRTM.step
          (⟨Sum.inl PS.halt, entryL n q q', hs,
            rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ :
            Cfg (PS ⊕ SSt) ΓH) from rfl,
      step_switch]
  exact NoHaltG.add (NoHaltG.add hA he1 hB) he2 hC

/-! ## 10. 与旧机的逐字一致性 -/

/-- 旧机 `patchStateTM q' W g' right`（`= applyTM ▸ setStateTM`）在「同一段带子、`q'` 显式写在
带上、`W` 显式写在参数区里」的一步。前提：状态段前有 `n ≥ q'+1` 格空白（旧机要拿空白换新段）。 -/
theorem agree_patchState_right (n q q' W g' v u : ℕ) (vsL vsR : List ℕ) (rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hn : q' + 1 ≤ n) :
    (patchStateTM q' W g' Dir.right).run
        (2 * (cellsOf W vsL).length + 2 * W + 5 + 1 + (2 * q + 2 * q' + 14))
      ⟨Sum.inl PvsNP.ApplyTM.St.scan,
        List.reverse (List.replicate n hz ++ List.replicate (q + 1) ho ++ [hz]), hs,
        rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩
      = ⟨Sum.inr PvsNP.SetStateTM.St.halt,
          List.reverse (List.replicate (n + q - q') hz ++ List.replicate (q' + 1) ho ++ [hz]),
          hs, rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ := by
  dsimp only [rtCellsIn, rtPayload]
  simpa using (patchState_run q q' W g' v u (List.replicate n hz) vsL vsR
    (hw :: regionRight W g' q' Dir.right rest)
    (fun b hb => List.eq_of_mem_replicate hb) (by simpa using hn) hW hWg hv)

/-- **左侧带子的逐字关系**：新机出口左带 = 旧机出口左带 `++ hz^(q'+1)`——
多出来的那 `q'+1` 格空白，正好是旧机烧在 `δ` 里、新机写在带上的 `hw^q' ++ [hz]` 那块。
贴着 `hs` 的那段（`ho^(q'+1) :: [hz]`）两边**逐字相同**。 -/
theorem agree_left_tape (n q q' : ℕ) (hn : q' + 1 ≤ n) :
    exitL n q q'
      = List.reverse (List.replicate (n + q - q') hz ++ List.replicate (q' + 1) ho ++ [hz])
        ++ List.replicate (q' + 1) hz := by
  have e1 : List.replicate (n + q + 1) hz
      = List.replicate (q' + 1) hz ++ List.replicate (n + q - q') hz := by
    rw [show n + q + 1 = (q' + 1) + (n + q - q') from by omega, List.replicate_add]
  have e2 : List.replicate (n + q + 1) hz
      = List.replicate n hz ++ List.replicate (q + 1) hz := by
    rw [show n + q + 1 = n + (q + 1) from by omega, List.replicate_add]
  have hA : List.replicate n hz ++ List.replicate (q + 1) hz
      ++ List.replicate (q' + 1) ho ++ [hz]
      = List.replicate (q' + 1) hz
        ++ (List.replicate (n + q - q') hz ++ List.replicate (q' + 1) ho ++ [hz]) := by
    rw [← e2, e1]
    simp only [List.append_assoc]
  dsimp only [exitL]
  rw [hA, List.reverse_append, List.reverse_replicate]

end UniformStepWire
end PvsNP

#print axioms PvsNP.UniformStepWire.stepRTM_run_glue
#print axioms PvsNP.UniformStepWire.gate_right
#print axioms PvsNP.UniformStepWire.stepRTM_run_right
#print axioms PvsNP.UniformStepWire.stepRTM_noHalt_right
#print axioms PvsNP.UniformStepWire.agree_patchState_right
#print axioms PvsNP.UniformStepWire.agree_left_tape
#print axioms PvsNP.UniformStepWire.exitL_eq_stateOut
#print axioms PvsNP.UniformStep.patchSymFrom_right
