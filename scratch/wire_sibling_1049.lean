import PvsNP.UniformStep
import PvsNP.UniformState
import PvsNP.ApplyTM

/-!
# P33 `UniformStepWire`：一致版「单步」的**接线层**（零编译期参数）

## 背景（`scratch/diff_C.md`）

`GAP_AUDIT_2` 判 `stepHTM` 只是**一族**机：`W g' q' d` 全烧进 `δ`。仓库里两块执行半边
早已补成**一台**机（零编译期参数，参数全从带上读）：

* `UniformStep.patchSymFrom : TM PS ΓH` —— 写新符号 + 挪头标（`W/g'/q'/d` 从带上读），
  出口 `PS.halt`，常驻参数区 `hm :: hw :: regionRight W g' q' d rest` 原样保留；
* `UniformState.setStateFrom : TM SSt ΓH` —— `q'` 从带上读、写状态段，`cells` 侧完全不变。

**本文件不新造等价机器**，只做接线。

## 交付

1. `stepδ` / `stepRTM : TM (PS ⊕ SSt) ΓH`：`PS` 相位走 `patchSymFrom.δ`；
   `PS.halt` 处一步 `stay` 换相到 `SSt.s0`；此后走 `setStateFrom.δ`。
2. 单步引理：`step_inl`（`s ≠ PS.halt`）/ `step_switch` / `step_inr`（无条件）。
3. 整段运输：`run_inl`（带**显式闸门**：`N1` 步内不进 `PS.halt`）、`run_inr`（无条件）。
4. `stepRTM_run_glue`：两半的端点 + 闸门 ⇒ 整步机端点。
5. `stepRTM_right_half`：`Dir.right` 的**第一半 + 换相**（可证）。
6. `rtPayload` / `rtPayload_applyTM_exit`：出口 cell 区与 `ApplyTM.applyTM_right` 的出口
   是**同一个表达式**（逐字对齐）。

## 已确认的**真缺**（本文件范围外，见 `scratch/diff_C.md` §3）

`patchSymFrom` 的出口带 `⟨halt, L1, hs, cells ++ hm :: hw :: regionRight …⟩` 与
`setStateFrom` 的入口带 `⟨s0, reverse(hz^n ++ ho^{q+1} ++ hz ++ hw^{q'} ++ hz), hs, cells⟩`
**几何不兼容**：状态块要在读头**左**侧、cell 区在**右**侧，而参数区现在在右侧。
两半之间还缺一段「参数区 → 左侧状态块」的转写段。故本文件只交可证的接线 + 右半段，
不声称整步已闭合。

零 `sorry`、零 `admit`；公理仅 `propext` / `Quot.sound` / `Classical.choice`。
-/

namespace PvsNP
namespace UniformStepWire

open PvsNP.HeadTM3
open PvsNP.UniformStep
open PvsNP.UniformState.SetStateFrom
open PvsNP.ApplyTM

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## 1. 拼接转移表与拼接机 -/

/-- 拼接转移表：`PS` 相位原样转 `patchSymFrom.δ`，`PS.halt` 一步 `stay` 换相。 -/
def stepδ : (PS ⊕ SSt) → ΓH → (PS ⊕ SSt) × ΓH × Dir
  | Sum.inl PS.halt, g => (Sum.inr SSt.s0, g, Dir.stay)
  | Sum.inl s, g =>
      let r := patchSymFrom.δ s g
      (Sum.inl r.1, r.2.1, r.2.2)
  | Sum.inr s, g =>
      let r := setStateFrom.δ s g
      (Sum.inr r.1, r.2.1, r.2.2)

/-- 整步机（零编译期参数）。 -/
def stepRTM : TM (PS ⊕ SSt) ΓH where
  start := Sum.inl PS.pre
  accept := Sum.inr SSt.done
  reject := Sum.inr SSt.done
  blank := hz
  inp := inpB
  δ := stepδ

/-! ## 2. 转移表拆分 -/

theorem δ_inl (s : PS) (h : s ≠ PS.halt) (g : ΓH) :
    stepRTM.δ (Sum.inl s) g
      = (Sum.inl (patchSymFrom.δ s g).1, (patchSymFrom.δ s g).2.1,
          (patchSymFrom.δ s g).2.2) := by
  simp only [stepRTM, stepδ]

theorem δ_switch (g : ΓH) :
    stepRTM.δ (Sum.inl PS.halt) g = (Sum.inr SSt.s0, g, Dir.stay) := by
  simp only [stepRTM, stepδ]

theorem δ_inr (s : SSt) (g : ΓH) :
    stepRTM.δ (Sum.inr s) g
      = (Sum.inr (setStateFrom.δ s g).1, (setStateFrom.δ s g).2.1,
          (setStateFrom.δ s g).2.2) := by
  simp only [stepRTM, stepδ]

theorem inl_ne_done (s : PS) : (Sum.inl s : PS ⊕ SSt) ≠ Sum.inr SSt.done := by
  intro e; cases e

/-! ## 3. `move` 级对齐（两机 `blank` 都是 `hz`，只差状态标签） -/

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

/-- `patchSymFrom` 的单步展开（非停机时）。 -/
theorem patch_step_mv (s : PS) (h : s ≠ PS.halt) (L : List ΓH) (a : ΓH) (R : List ΓH) :
    patchSymFrom.step (⟨s, L, a, R⟩ : Cfg PS ΓH)
      = patchSymFrom.move (patchSymFrom.δ s a).1 L (patchSymFrom.δ s a).2.1 R
          (patchSymFrom.δ s a).2.2 := by
  unfold TM.step
  rw [if_neg (by rintro (e | e) <;> exact h e)]

/-- `setStateFrom` 的单步展开（非停机时）。 -/
theorem sstate_step_mv (s : SSt) (L : List ΓH) (a : ΓH) (R : List ΓH)
    (h : ¬ setStateFrom.halted (⟨s, L, a, R⟩ : Cfg SSt ΓH)) :
    setStateFrom.step (⟨s, L, a, R⟩ : Cfg SSt ΓH)
      = setStateFrom.move (setStateFrom.δ s a).1 L (setStateFrom.δ s a).2.1 R
          (setStateFrom.δ s a).2.2 := by
  unfold TM.step
  rw [if_neg h]

/-! ## 4. 单步运输 -/

theorem step_inl (s : PS) (h : s ≠ PS.halt) (L : List ΓH) (a : ΓH) (R : List ΓH) :
    stepRTM.step (⟨Sum.inl s, L, a, R⟩ : Cfg (PS ⊕ SSt) ΓH)
      = ⟨Sum.inl (patchSymFrom.step ⟨s, L, a, R⟩).state,
          (patchSymFrom.step ⟨s, L, a, R⟩).left, (patchSymFrom.step ⟨s, L, a, R⟩).head,
          (patchSymFrom.step ⟨s, L, a, R⟩).right⟩ := by
  have h1 : ¬ stepRTM.halted (⟨Sum.inl s, L, a, R⟩ : Cfg (PS ⊕ SSt) ΓH) := by
    rintro (e | e) <;> exact inl_ne_done s (by simpa [stepRTM] using e)
  rw [show patchSymFrom.step (⟨s, L, a, R⟩ : Cfg PS ΓH)
      = patchSymFrom.move (patchSymFrom.δ s a).1 L (patchSymFrom.δ s a).2.1 R
          (patchSymFrom.δ s a).2.2 from patch_step_mv s h L a R]
  unfold TM.step
  rw [if_neg h1, δ_inl s h a]
  exact move_inl _ L _ R _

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
  have hiff := halted_inr_iff s L a R
  by_cases hh : setStateFrom.halted (⟨s, L, a, R⟩ : Cfg SSt ΓH)
  · have hstep : setStateFrom.step (⟨s, L, a, R⟩ : Cfg SSt ΓH) = ⟨s, L, a, R⟩ := by
      unfold TM.step; rw [if_pos hh]
    rw [hstep]
    unfold TM.step
    rw [if_pos (hiff.mpr hh)]
  · have hstep := sstate_step_mv s L a R hh
    rw [hstep]
    unfold TM.step
    rw [if_neg (fun h1 => hh (hiff.mp h1)), δ_inr s a]
    exact move_inr _ L _ R _

/-! ## 5. 整段运输 -/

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

/-! ## 6. 整步机：抽象 glue -/

/-- **接线主引理**：`patchSymFrom` 端点 + 闸门 + `setStateFrom` 端点 ⇒ 整步机端点。

两半的**几何桥接**由调用方负责（本引理只负责相位拼接）。 -/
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
      = ⟨Sum.inr SSt.s0, c1.left, c1.head, c1.right⟩ := by
    show stepRTM.step (⟨Sum.inl PS.halt, c1.left, c1.head, c1.right⟩ : Cfg (PS ⊕ SSt) ΓH)
      = ⟨Sum.inr SSt.s0, c1.left, c1.head, c1.right⟩
    exact step_switch c1.left c1.head c1.right
  calc stepRTM.run (N1 + 1 + N2) ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = stepRTM.run (N1 + (1 + N2)) ⟨Sum.inl c.state, c.left, c.head, c.right⟩ := by
        rw [hN]
    _ = stepRTM.run (1 + N2) (stepRTM.run N1 ⟨Sum.inl c.state, c.left, c.head, c.right⟩) :=
        stepRTM.run_add N1 (1 + N2) _
    _ = stepRTM.run (1 + N2) ⟨Sum.inl PS.halt, c1.left, c1.head, c1.right⟩ := by rw [hswitch]
    _ = stepRTM.run N2 (stepRTM.run 1 ⟨Sum.inl PS.halt, c1.left, c1.head, c1.right⟩) :=
        stepRTM.run_add 1 N2 _
    _ = stepRTM.run N2 ⟨Sum.inr SSt.s0, c1.left, c1.head, c1.right⟩ := by rw [hone]
    _ = stepRTM.run N2 ⟨Sum.inr d0.state, d0.left, d0.head, d0.right⟩ := by rw [h0]
    _ = ⟨Sum.inr c2.state, c2.left, c2.head, c2.right⟩ := by
        rw [run_inr N2 d0, h2]

/-! ## 7. 右方向：第一半 + 换相（可证部分） -/

/-- 出口 cell 区载荷（与 `ApplyTM.applyTM_right` 的出口**同一表达式**）。 -/
def rtPayload (W g' u : ℕ) (vsL vsR : List ℕ) : List ΓH :=
  cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR

/-- **逐字对齐**：`applyTM_right` 的出口右带 = `rtPayload ++ hm :: rest`
（`rfl`：两边是同一个表达式，差异只有参数区本身）。 -/
theorem rtPayload_applyTM_exit (W g' u : ℕ) (vsL vsR : List ℕ) (rest : List ΓH) :
    rtPayload W g' u vsL vsR ++ hm :: rest
      = cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR ++ hm :: rest := rfl

/-- `Dir.right` 的**第一半 + 换相**：从入口跑到 `patchSymFrom` 出口，再切到 `SSt.s0`。
（第二半的几何桥接见文件头「真缺」。） -/
theorem stepRTM_right_half (W g' v u q' : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g') (hq1 : 1 ≤ q')
    (hg : ∀ t, t < 2 * (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
        + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10 →
        (patchSymFrom.run t
          (⟨PS.pre, L1, hs,
            cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
              ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ : Cfg PS ΓH)).state
          ≠ PS.halt) :
    stepRTM.run
      (2 * (cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR).length
        + 2 * (W + g' + q' + 5) + 2 * (cellsOf W vsL).length + 2 * W + 10 + 1)
      ⟨Sum.inl PS.pre, L1, hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
          ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩
      = ⟨Sum.inr SSt.s0, L1, hs,
          rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ := by
  have hN1 := patchSymFrom_right W g' q' v u vsL vsR L1 rest hW hWg hv hg1 hq1
  rw [stepRTM.run_add]
  rw [run_inl _ _ hg, hN1]
  show stepRTM.step (⟨Sum.inl PS.halt, L1, hs,
      cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
        ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ : Cfg (PS ⊕ SSt) ΓH) = _
  rw [show cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
      = rtPayload W g' u vsL vsR from rfl]
  exact step_switch _ _ _

end UniformStepWire
end PvsNP
