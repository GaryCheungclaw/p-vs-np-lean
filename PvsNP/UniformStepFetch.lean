import PvsNP.UniformStepDL
import PvsNP.Fetch3H

/-!
# P33 C4：整步 = 「读 q 从表」（`fetch3H`）▸ 换相 ▸ 执行半边（`stepRTM`）

起点 `4872350`（C 线三件：`UniformStepWire` / `PhaseNoHaltD` / `UniformStepDL` 全绿）。
本文件只**新增**，不动任何已存在的 `.lean`。

## 交付

1. `stepFetchTM : TM ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH`——一台机、一个 `δ`：
   `fetch3H` 相位（跑表、读三元组）→ **一步换相** → `stepRTM` 相位（写符号 + 写状态段）。
2. 两段运输：`run_inl_fetch`（带显式闸门）/ `run_inr_step`（无条件）；
   `stepFetch_run_glue` 拼相位（步数 = `N₁ + 1 + N₂`）。
3. 主规格（三分支）：`stepFetch_run_right` / `stepFetch_run_stay` / `stepFetch_run_left`——
   入口带形 → 出口带形**逐字**，步数 = 读表段 + 1 + 执行段（两段相加）。
4. `fetch3H_reads` / `fetch3H_reads_tape`：`fetch3H` 出口把表项三元组读成 `o` 块
   （`entry q' g' dcode`），这是「读 q / g' / d」的内容面。
5. `decide` 小实例：`demo_switch`（换相一步、带子一字不动）。

## 说清楚：两半之间的物理缺口（不是本文件能填的）

`fetch3H` 的出口左带是 `out3 q' g' dcode X`（`z o^dcode z o^g' z o^q'…`），
而 `stepRTM` 的入口左带是状态段 `entryL n q q'`（`hw^q'` 块 + `ho^(q+1)` 块）。
**这两个表达式不相等**（`o` 块 vs `hw` 块，位置也不同），仓库里也没有那台「状态段改写机」
（`InterpRoundH` 的侦察结论同此：格串反向 / 计数器重灌 / 弃置区跳过三台搬运机都没有）。
所以「读表三件组」到「执行半边入口」之间还差一台搬运机；本文件把这一点写成
**显式前提**（`stepFetch_run_*` 的 `h1`：读表段跑完落在执行半边的入口带形上），
并在 `fetch3H_reads*` 里给出三元组确实被读出来的证据。**不假装无条件。**

零 `sorry`、零 `admit`；公理只用 `propext` / `Quot.sound` / `Classical.choice`。
-/

namespace PvsNP
namespace UniformStepFetch

open PvsNP.HeadTM3
open PvsNP.Fetch3H
open PvsNP.UniformStep
open PvsNP.UniformState.SetStateFrom
open PvsNP.UniformStepWire
open PvsNP.UniformStepDL
open PvsNP.Read3TM (read3TM out3 entry)
open PvsNP.SkipMul (skipMulTM cntRev cntSteps segsH)
open PvsNP.SkipTM (skipSteps)
open PvsNP.SkipDyn (hctr)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.deprecated false

/-! ## 0. 交接态 -/

/-- `fetch3H` 的交接态：`read3TM` 的 accept = reject = `3`。 -/
abbrev fetchHalt : ℕ ⊕ ℕ := Sum.inr 3

theorem fetch3HTM_accept : fetch3HTM.accept = fetchHalt := rfl

theorem fetch3HTM_reject : fetch3HTM.reject = fetchHalt := rfl

theorem fetch3HTM_blank_eq : fetch3HTM.blank = hz := rfl

theorem stepRTM_blank_eq : stepRTM.blank = hz := rfl

/-! ## 1. 复合机（一台、一个 `δ`） -/

/-- **整步机**：`fetch3H` 相位 → 在 `fetchHalt` 处一步换相 → `stepRTM` 相位。 -/
def stepFetchTM : TM ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH where
  start := Sum.inl fetch3HTM.start
  accept := Sum.inr stepRTM.accept
  reject := Sum.inr stepRTM.reject
  blank := hz
  inp := inpB
  δ := fun s g =>
    match s with
    | Sum.inl s =>
        if s = fetchHalt then (Sum.inr stepRTM.start, g, Dir.stay)
        else (let r := fetch3HTM.δ s g; (Sum.inl r.1, r.2.1, r.2.2))
    | Sum.inr s => (let r := stepRTM.δ s g; (Sum.inr r.1, r.2.1, r.2.2))

/-- 复合机的接受态（= 执行半边的接受态，只在 `inr` 半边）。 -/
theorem stepFetchTM_accept : stepFetchTM.accept = Sum.inr (Sum.inr SSt.done) := rfl

/-- 复合机的拒绝态。 -/
theorem stepFetchTM_reject : stepFetchTM.reject = Sum.inr (Sum.inr SSt.done) := rfl

/-! ## 2. 转移表拆分 -/

theorem inl_ne_accept (s : ℕ ⊕ ℕ) :
    (Sum.inl s : (ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ≠ Sum.inr (stepRTM.accept) :=
  fun h => Sum.inl_ne_inr h

theorem inl_ne_reject (s : ℕ ⊕ ℕ) :
    (Sum.inl s : (ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ≠ Sum.inr (stepRTM.reject) :=
  fun h => Sum.inl_ne_inr h

theorem δ_inl (s : ℕ ⊕ ℕ) (h : s ≠ fetchHalt) (g : ΓH) :
    stepFetchTM.δ (Sum.inl s) g
      = (Sum.inl (fetch3HTM.δ s g).1, (fetch3HTM.δ s g).2.1,
          (fetch3HTM.δ s g).2.2) := by
  show (if s = fetchHalt then (Sum.inr stepRTM.start, g, Dir.stay)
      else (let r := fetch3HTM.δ s g; (Sum.inl r.1, r.2.1, r.2.2)))
    = (Sum.inl (fetch3HTM.δ s g).1, (fetch3HTM.δ s g).2.1,
        (fetch3HTM.δ s g).2.2)
  rw [if_neg h]

theorem δ_switch (g : ΓH) :
    stepFetchTM.δ (Sum.inl fetchHalt) g = (Sum.inr stepRTM.start, g, Dir.stay) := by
  simp only [stepFetchTM, if_true]

theorem δ_inr (s : PS ⊕ SSt) (g : ΓH) :
    stepFetchTM.δ (Sum.inr s) g
      = (Sum.inr (stepRTM.δ s g).1, (stepRTM.δ s g).2.1,
          (stepRTM.δ s g).2.2) := rfl

theorem move_inl (s : ℕ ⊕ ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    stepFetchTM.move (Sum.inl s) l a r d
      = ⟨Sum.inl (fetch3HTM.move s l a r d).state,
          (fetch3HTM.move s l a r d).left, (fetch3HTM.move s l a r d).head,
          (fetch3HTM.move s l a r d).right⟩ := by
  cases d with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

theorem move_inr (s : PS ⊕ SSt) (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    stepFetchTM.move (Sum.inr s) l a r d
      = ⟨Sum.inr (stepRTM.move s l a r d).state,
          (stepRTM.move s l a r d).left, (stepRTM.move s l a r d).head,
          (stepRTM.move s l a r d).right⟩ := by
  cases d with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

/-! ## 3. 单步运输 -/

theorem step_inl (s : ℕ ⊕ ℕ) (h : s ≠ fetchHalt) (L : List ΓH) (a : ΓH) (R : List ΓH) :
    stepFetchTM.step (⟨Sum.inl s, L, a, R⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH)
      = ⟨Sum.inl (fetch3HTM.step ⟨s, L, a, R⟩).state,
          (fetch3HTM.step ⟨s, L, a, R⟩).left, (fetch3HTM.step ⟨s, L, a, R⟩).head,
          (fetch3HTM.step ⟨s, L, a, R⟩).right⟩ := by
  have h1 : ¬ stepFetchTM.halted (⟨Sum.inl s, L, a, R⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH) := by
    rintro (e | e)
    · exact inl_ne_accept s (by simpa [stepFetchTM] using e)
    · exact inl_ne_reject s (by simpa [stepFetchTM] using e)
  have h2 : ¬ fetch3HTM.halted (⟨s, L, a, R⟩ : Cfg (ℕ ⊕ ℕ) ΓH) := by
    rintro (e | e)
    · exact h (by rw [← fetch3HTM_accept]; exact e)
    · exact h (by rw [← fetch3HTM_reject]; exact e)
  unfold TM.step
  rw [if_neg h1, if_neg h2, δ_inl s h a]
  dsimp only
  rw [move_inl]

theorem step_switch (L : List ΓH) (a : ΓH) (R : List ΓH) :
    stepFetchTM.step (⟨Sum.inl fetchHalt, L, a, R⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH)
      = ⟨Sum.inr stepRTM.start, L, a, R⟩ := by
  have h1 : ¬ stepFetchTM.halted (⟨Sum.inl fetchHalt, L, a, R⟩
      : Cfg ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH) := by
    rintro (e | e) <;> exact Sum.inl_ne_inr e
  unfold TM.step
  rw [if_neg h1, δ_switch]
  rfl

theorem halted_inr_iff (s : PS ⊕ SSt) (L : List ΓH) (a : ΓH) (R : List ΓH) :
    stepFetchTM.halted (⟨Sum.inr s, L, a, R⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH)
      ↔ stepRTM.halted (⟨s, L, a, R⟩ : Cfg (PS ⊕ SSt) ΓH) := by
  simp [TM.halted, stepFetchTM, stepRTM]

theorem step_inr (s : PS ⊕ SSt) (L : List ΓH) (a : ΓH) (R : List ΓH) :
    stepFetchTM.step (⟨Sum.inr s, L, a, R⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH)
      = ⟨Sum.inr (stepRTM.step ⟨s, L, a, R⟩).state,
          (stepRTM.step ⟨s, L, a, R⟩).left, (stepRTM.step ⟨s, L, a, R⟩).head,
          (stepRTM.step ⟨s, L, a, R⟩).right⟩ := by
  by_cases hh : stepRTM.halted (⟨s, L, a, R⟩ : Cfg (PS ⊕ SSt) ΓH)
  · rw [TM.step_of_halted stepRTM hh]
    exact TM.step_of_halted stepFetchTM ((halted_inr_iff s L a R).mpr hh)
  · have h1 : ¬ stepFetchTM.halted (⟨Sum.inr s, L, a, R⟩
        : Cfg ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH) :=
      fun hc => hh ((halted_inr_iff s L a R).mp hc)
    unfold TM.step
    rw [if_neg h1, if_neg hh, δ_inr]
    dsimp only
    rw [move_inr]

/-! ## 4. 整段运输 -/

/-- 读表相位：`n` 步内不进 `fetchHalt` 时，复合机就是 `fetch3H`（状态打 `Sum.inl`）。 -/
theorem run_inl_fetch (n : ℕ) : ∀ (c : Cfg (ℕ ⊕ ℕ) ΓH),
    (∀ t, t < n → (fetch3HTM.run t c).state ≠ fetchHalt) →
    stepFetchTM.run n ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inl (fetch3HTM.run n c).state, (fetch3HTM.run n c).left,
          (fetch3HTM.run n c).head, (fetch3HTM.run n c).right⟩ := by
  induction n with
  | zero => intro c _; rfl
  | succ k ih =>
    intro c hg
    have h0 : c.state ≠ fetchHalt := hg 0 (by omega)
    show stepFetchTM.run k
        (stepFetchTM.step (⟨Sum.inl c.state, c.left, c.head, c.right⟩
          : Cfg ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH))
      = ⟨Sum.inl (fetch3HTM.run (k + 1) c).state,
          (fetch3HTM.run (k + 1) c).left, (fetch3HTM.run (k + 1) c).head,
          (fetch3HTM.run (k + 1) c).right⟩
    rw [step_inl c.state h0 c.left c.head c.right,
      show fetch3HTM.run (k + 1) c = fetch3HTM.run k (fetch3HTM.step c) from rfl]
    exact ih (fetch3HTM.step c) (fun t ht => by
      rw [show fetch3HTM.run t (fetch3HTM.step c) = fetch3HTM.run (t + 1) c from rfl]
      exact hg (t + 1) (by omega))

/-- 执行相位：无条件（停机态两边一致，带子一字不动）。 -/
theorem run_inr_step (n : ℕ) : ∀ (c : Cfg (PS ⊕ SSt) ΓH),
    stepFetchTM.run n ⟨Sum.inr c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inr (stepRTM.run n c).state, (stepRTM.run n c).left,
          (stepRTM.run n c).head, (stepRTM.run n c).right⟩ := by
  induction n with
  | zero => intro c; rfl
  | succ k ih =>
    intro c
    show stepFetchTM.run k
        (stepFetchTM.step (⟨Sum.inr c.state, c.left, c.head, c.right⟩
          : Cfg ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH))
      = ⟨Sum.inr (stepRTM.run (k + 1) c).state,
          (stepRTM.run (k + 1) c).left, (stepRTM.run (k + 1) c).head,
          (stepRTM.run (k + 1) c).right⟩
    rw [step_inr c.state c.left c.head c.right,
      show stepRTM.run (k + 1) c = stepRTM.run k (stepRTM.step c) from rfl]
    exact ih (stepRTM.step c)

/-! ## 5. 相位拼接主引理 -/

/-- **接线主引理**：读表段端点 + 闸门 + 一步换相 + 执行段端点 ⇒ 整步机端点。 -/
theorem stepFetch_run_glue (N₁ : ℕ) (c₁ : Cfg (ℕ ⊕ ℕ) ΓH) (c' : Cfg (ℕ ⊕ ℕ) ΓH)
    (hg : ∀ t, t < N₁ → (fetch3HTM.run t c₁).state ≠ fetchHalt)
    (h1 : fetch3HTM.run N₁ c₁ = c') (h1h : c'.state = fetchHalt)
    (N₂ : ℕ) (c₂ : Cfg (PS ⊕ SSt) ΓH)
    (h2 : stepRTM.run N₂ ⟨stepRTM.start, c'.left, c'.head, c'.right⟩ = c₂) :
    stepFetchTM.run (N₁ + 1 + N₂) ⟨Sum.inl c₁.state, c₁.left, c₁.head, c₁.right⟩
      = ⟨Sum.inr c₂.state, c₂.left, c₂.head, c₂.right⟩ := by
  have hN : N₁ + 1 + N₂ = N₁ + (1 + N₂) := by omega
  have hread : stepFetchTM.run N₁ ⟨Sum.inl c₁.state, c₁.left, c₁.head, c₁.right⟩
      = ⟨Sum.inl fetchHalt, c'.left, c'.head, c'.right⟩ := by
    rw [run_inl_fetch N₁ c₁ hg, h1, h1h]
  have hone : stepFetchTM.run 1 ⟨Sum.inl fetchHalt, c'.left, c'.head, c'.right⟩
      = ⟨Sum.inr stepRTM.start, c'.left, c'.head, c'.right⟩ :=
    step_switch c'.left c'.head c'.right
  rw [hN, TM.run_add (M := stepFetchTM) N₁ (1 + N₂), hread,
    TM.run_add (M := stepFetchTM) 1 N₂, hone,
    run_inr_step N₂ ⟨stepRTM.start, c'.left, c'.head, c'.right⟩, h2]

/-! ## 6. 主规格：三个方向（入口 ▸ 出口，步数 = 两段相加） -/

/-- **整步（`d = right`）**：读表段 `N₁` 步 → 换相 1 步 → 执行段
`stepsPS + 1 + stepsSSt` 步，入口带形 → 出口带形逐字。 -/
theorem stepFetch_run_right (N₁ : ℕ) (c₁ : Cfg (ℕ ⊕ ℕ) ΓH) (n q q' W g' v u : ℕ)
    (vsL vsR : List ℕ) (rest : List ΓH)
    (hg : ∀ t, t < N₁ → (fetch3HTM.run t c₁).state ≠ fetchHalt)
    (h1 : fetch3HTM.run N₁ c₁
      = ⟨fetchHalt, entryL n q q', hs,
          rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩)
    (hn : 1 ≤ n) (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g')
    (hq1 : 1 ≤ q') :
    stepFetchTM.run (N₁ + 1 + (stepsPS W g' q' v u vsL vsR + 1 + stepsSSt q q'))
      ⟨Sum.inl c₁.state, c₁.left, c₁.head, c₁.right⟩
      = ⟨Sum.inr (Sum.inr SSt.done), exitL n q q', hs,
          rtPayload W g' u vsL vsR
            ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ := by
  refine stepFetch_run_glue N₁ c₁ _ hg h1 rfl
    (stepsPS W g' q' v u vsL vsR + 1 + stepsSSt q q')
    ⟨Sum.inr SSt.done, exitL n q q', hs,
      rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩ ?_
  exact stepRTM_run_right n q q' W g' v u vsL vsR rest hn hW hWg hv hg1 hq1

/-- **整步（`d = stay`）**：出口载荷是 `rtPayloadStay`（符号改在**同一格**）。 -/
theorem stepFetch_run_stay (N₁ : ℕ) (c₁ : Cfg (ℕ ⊕ ℕ) ΓH) (n q q' W g' v u : ℕ)
    (vsL vsR : List ℕ) (rest : List ΓH)
    (hg : ∀ t, t < N₁ → (fetch3HTM.run t c₁).state ≠ fetchHalt)
    (h1 : fetch3HTM.run N₁ c₁
      = ⟨fetchHalt, entryL n q q', hs,
          rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩)
    (hn : 1 ≤ n) (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g')
    (hq1 : 1 ≤ q') :
    stepFetchTM.run (N₁ + 1 + (stepsPSD W g' q' v u vsL vsR + 1 + stepsSSt q q'))
      ⟨Sum.inl c₁.state, c₁.left, c₁.head, c₁.right⟩
      = ⟨Sum.inr (Sum.inr SSt.done), exitL n q q', hs,
          rtPayloadStay W g' u vsL vsR
            ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ := by
  refine stepFetch_run_glue N₁ c₁ _ hg h1 rfl
    (stepsPSD W g' q' v u vsL vsR + 1 + stepsSSt q q')
    ⟨Sum.inr SSt.done, exitL n q q', hs,
      rtPayloadStay W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.stay rest⟩ ?_
  exact stepRTM_run_stay n q q' W g' v u vsL vsR rest hn hW hWg hv hg1 hq1

/-- **整步（`d = left`）**：出口载荷是 `rtPayloadLeft`（头标挪到**左邻格** `w`）。 -/
theorem stepFetch_run_left (N₁ : ℕ) (c₁ : Cfg (ℕ ⊕ ℕ) ΓH) (n q q' W g' v u w : ℕ)
    (vsL' vsR : List ℕ) (rest : List ΓH)
    (hg : ∀ t, t < N₁ → (fetch3HTM.run t c₁).state ≠ fetchHalt)
    (h1 : fetch3HTM.run N₁ c₁
      = ⟨fetchHalt, entryL n q q', hs,
          rtCellsIn W v u (vsL' ++ [w]) vsR
            ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩)
    (hn : 1 ≤ n) (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hvw : w + 2 ≤ W)
    (hne0 : vsL' ≠ []) (hg1 : 1 ≤ g') (hq1 : 1 ≤ q') :
    stepFetchTM.run (N₁ + 1 + (stepsPSL W g' q' v u w vsL' vsR + 1 + stepsSSt q q'))
      ⟨Sum.inl c₁.state, c₁.left, c₁.head, c₁.right⟩
      = ⟨Sum.inr (Sum.inr SSt.done), exitL n q q', hs,
          rtPayloadLeft W g' u w vsL' vsR
            ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ := by
  refine stepFetch_run_glue N₁ c₁ _ hg h1 rfl
    (stepsPSL W g' q' v u w vsL' vsR + 1 + stepsSSt q q')
    ⟨Sum.inr SSt.done, exitL n q q', hs,
      rtPayloadLeft W g' u w vsL' vsR ++ hm :: hw :: regionRight W g' q' Dir.left rest⟩ ?_
  exact stepRTM_run_left n q q' W g' v u w vsL' vsR rest hn hW hWg hv hvw hne0 hg1 hq1

/-! ## 7. 读表内容面：三元组确实从表里读出来了 -/

/-- **读表（配置口径）**：`fetch3H` 出口状态 `3`、左带 `out3 q' g' dcode X`——即
近端三个 `z` 隔开的 `o` 块恰好是读出的 `q'`、`g'`、`dcode`。 -/
theorem fetch3H_reads (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (L0 rest : List ΓH) (q' g' dcode : ℕ) :
    read3TM.run (((q' + 1) + (g' + 1) + (dcode + 1)))
      (skipMulTM.run (cntSteps q m g + skipSteps (pre.take (3 * (q * m + g))))
        ⟨1, cntRev q m g ++ (hctr :: L0), hz, segsH (pre ++ [q', g', dcode]) ++ rest⟩)
      = cfH 3 (out3 q' g' dcode
          ((segsH (pre.take (3 * (q * m + g)))).reverse ++
            (List.replicate ((cntRev q m g).length + 1) hx ++ (hctr :: L0)))) rest :=
  fetch3H_run q m g hk pre hpre L0 rest q' g' dcode

/-- **读表（带串口径）**：整条带子上读出的三元组就是 `entry q' g' dcode`
（`o^q' z o^g' z o^dcode z`），跳过的表项原封不动。 -/
theorem fetch3H_reads_tape (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (L0 : List ΓH) (q' g' dcode : ℕ)
    (x : ΓH) (r : List ΓH) :
    tapeBits (read3TM.run (((q' + 1) + (g' + 1) + (dcode + 1)))
      (skipMulTM.run (cntSteps q m g + skipSteps (pre.take (3 * (q * m + g))))
        ⟨1, cntRev q m g ++ (hctr :: L0), hz,
          segsH (pre ++ [q', g', dcode]) ++ x :: r⟩))
      = L0.reverse ++ hctr :: (List.replicate ((cntRev q m g).length + 1) hx ++
          (segsH (pre.take (3 * (q * m + g))) ++ (entry q' g' dcode ++ x :: r))) :=
  fetch3H_tape q m g hk pre hpre L0 q' g' dcode x r

/-! ## 8. `decide` 小实例 -/

/-- 换相一步（`fetchHalt → inl PS.pre`）：状态改写、带子一字不动。 -/
theorem demo_switch :
    stepFetchTM.run 1
      (⟨Sum.inl fetchHalt, [hz, ho], hs, [hw, hm]⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH)
      = ⟨Sum.inr (Sum.inl PS.pre), [hz, ho], hs, [hw, hm]⟩ := by decide

/-- 停机是吸收态（`decide`）：接受态上再跑 3 步不动。 -/
theorem demo_stable :
    stepFetchTM.run 3
      (⟨Sum.inr (Sum.inr SSt.done), [hz], hs, [hw]⟩ : Cfg ((ℕ ⊕ ℕ) ⊕ (PS ⊕ SSt)) ΓH)
      = ⟨Sum.inr (Sum.inr SSt.done), [hz], hs, [hw]⟩ := by decide

/-- 主规格的 `N₁ = 0` 实例（`W = 4`，格区空）：换相 + 执行半边一条链。 -/
theorem demo_stepFetch_right :
    stepFetchTM.run (0 + 1 + (stepsPS 4 1 1 1 1 [] [] + 1 + stepsSSt 1 1))
      ⟨Sum.inl fetchHalt, entryL 1 1 1, hs,
        rtCellsIn 4 1 1 [] [] ++ hm :: hw :: regionRight 4 1 1 Dir.right []⟩
      = ⟨Sum.inr (Sum.inr SSt.done), exitL 1 1 1, hs,
          rtPayload 4 1 1 [] [] ++ hm :: hw :: regionRight 4 1 1 Dir.right []⟩ :=
  stepFetch_run_right 0 ⟨fetchHalt, entryL 1 1 1, hs,
      rtCellsIn 4 1 1 [] [] ++ hm :: hw :: regionRight 4 1 1 Dir.right []⟩
    1 1 1 4 1 1 1 [] [] [] (fun t ht => by omega) rfl
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end UniformStepFetch
end PvsNP

/-! ## 9. 审计 -/

#print axioms PvsNP.UniformStepFetch.run_inl_fetch
#print axioms PvsNP.UniformStepFetch.run_inr_step
#print axioms PvsNP.UniformStepFetch.stepFetch_run_glue
#print axioms PvsNP.UniformStepFetch.stepFetch_run_right
#print axioms PvsNP.UniformStepFetch.stepFetch_run_stay
#print axioms PvsNP.UniformStepFetch.stepFetch_run_left
#print axioms PvsNP.UniformStepFetch.fetch3H_reads
#print axioms PvsNP.UniformStepFetch.fetch3H_reads_tape
#print axioms PvsNP.UniformStepFetch.demo_switch
