import PvsNP.UniformStepFinal

/-!
# P33 C9：四相位整链封口（`StepChainFinal`）

起点 `672149a`（C8 已交 `UniformStepFinal`：`PadEq` / `PadEq_run` / `stepFetch_final_run` /
`drop_out3_to_srcSeg` / `landing_eq_srcSeg`）。本文件只**新增**，不改任何已存在的 `.lean`。

## 本文件清掉 C8 留下的三件

**① `out3` 出口 → 删格机入口的逐字接口（含读头位置口径）**

* `dropEntry`：删格机入口配置**定义成** `out3` 出口左带的 `tail` 再补「深端哨兵
  `hctr :: hz^p₀`」，读头 `hk1`、右带 `x :: r`；
* `out3_exit_to_dropEntry`：逐字（`rfl`）—— 这是接口，不是一台运输机：
  C8 已证「逐字删格」物理不可能（`drop_out3_srcSeg_impossible`），
  差别**只有一格的口径**：`out3` 出口左带首格 `hz`（离删格区最近那格）是删格机入口的
  「删格区之前的格」，删格机读头压 `hk1`，从它**左边**那格开始删；
* `dropEntry_run`：从该入口真跑 `iterSteps |delBlk| |delBlk| … + 2` 步，
  出口 `srcSeg q q' K ++ hz^(p₀+|delBlk|)`（`drop_out3_to_srcSeg` 的入口改写）。

**② `segOut3TM` 在 pad 入口上的 run（无条件版）**

* `segOut3_run_pad`：`srcSeg q q' K ++ hz^p` 上跑同一条闭式 `2K+2q+2q'+10` 步，
  出口 `entryL (K+1) q q' ++ hz^p`。pad **不**吃掉（它在 `hctr` 之外，读头永不越过
  `hctr`），证明手法：把 `segOut3_run_pre` 的十段逐字重跑一遍，只把 `L := hz^p` 两处传入；
* `step_pad_weak` / `run_pad_weak`：一般机上的「只在左移时要求左带不空」的垫片引理
  （C8 的 `run_pad` 要求**全程**不空，`segOut3` 在 `hctr` 那格左带会空，所以那条用不上）；
  `segOut3` 的不变式版本作为 `segOut3_run_pad_guard`。

**③ 整链 `stepRTM_full_run`：读表 → 删格 → 搬运 → 状态段，一条闭式总账**

* `dropSteps` / `segSteps` / `stepSteps` / `chainSteps`：四段步数（各段相加，显式）；
* `dropSteps_closed`：删格段用 `iterSteps_closed` 收成闭式；
* `stepRTM_full_run`：从「读表出口 = `out3` 带（计数区 `ctrSeg` 形）」出发，四段真跑
  + 三个显式接口，出口 = 状态段机的出口；`PadEq pad` 对齐旧机（`pad = p₀+|delBlk|`）。

## 口径（全部显式，不声称无条件）

1. 四台机状态类型不同（`fetch3HTM : (ℕ⊕ℕ)`、`dropTM : DSt`、`segOut3TM : ℕ`、
   `stepRTM : PS⊕SSt`），所以「整链」= **四条 run 等式 + 三个带形接口**，
   不可能是一条单机等式（`drop_exact_impossible` 已说明物理原因）；
2. 读表出口的带形（`out3 … (ctrSeg q K)`）与右带换相段 (`r = rtCellsIn … ++ hm :: hw :: …`)
   都是**显式前提**；
3. pad 在 `entryL` / `exitL` 里的作用等价于把 `n` 加大（`entryL_pad` / `exitL_pad`），
   所以状态段**不需要**新的 pad 容忍证明，直接 `n := K+1+pad`。

零 `sorry`、零 `admit`；公理只用 `propext` / `Quot.sound` / `Classical.choice`。
-/

namespace PvsNP
namespace StepChainFinal

open PvsNP.HeadTM3
open PvsNP.UniformStep
open PvsNP.UniformState.SetStateFrom
open PvsNP.UniformStepWire
open PvsNP.UniformStepDL
open PvsNP.UniformStepFetch
open PvsNP.UniformStepAlign
open PvsNP.UniformStepFinal
open PvsNP.SegOut3
open PvsNP.DropSegOut3
open PvsNP.Read3TM (out3)
open PvsNP.SkipDyn (hctr)
open PvsNP.Fetch3H

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.deprecated false

/-! ## 0. 计数区形态 -/

/-- 计数区：`z · o^(q+1) · x^K`（旧状态块 + 计数器；`hctr` 在它**之后**）。 -/
def ctrSeg (q K : ℕ) : List ΓH :=
  hz :: (List.replicate (q + 1) ho ++ List.replicate K hx)

theorem ctrSeg_eq (q K : ℕ) :
    ctrSeg q K = [hz] ++ (List.replicate (q + 1) ho ++ List.replicate K hx) := rfl

theorem hctr_notMem_ctrSeg (q K : ℕ) : hctr ∉ ctrSeg q K :=
  hctr_notMem_counter q K

theorem hk1_notMem_ctrSeg (q K : ℕ) : hk1 ∉ ctrSeg q K :=
  hk1_notMem_counter q K

/-! ## 1. ① `out3` 出口 → 删格机入口（逐字接口 + 真跑） -/

/-- **删格机入口（接口定义）**：左带 = `out3` 出口左带的 `tail`（丢掉近端那格 `hz`）
再补深端哨兵 `hctr :: hz^p₀`；读头 `hk1`；右带 `x :: r`。 -/
def dropEntry (q q' g' dcode K p₀ : ℕ) (x : ΓH) (r : List ΓH) : Cfg DSt ΓH :=
  ⟨((delBlk dcode g').length, DPh.start),
    (out3 q' g' dcode (ctrSeg q K)).tail ++ (hctr :: List.replicate p₀ hz), hk1, x :: r⟩

/-- **接口是逐字的（`rfl`）**：入口左带 = `out3` 出口左带的 `tail` ++ `hctr :: hz^p₀`。 -/
theorem out3_exit_to_dropEntry (q q' g' dcode K p₀ : ℕ) (x : ΓH) (r : List ΓH) :
    (dropEntry q q' g' dcode K p₀ x r).left
      = (out3 q' g' dcode (ctrSeg q K)).tail ++ (hctr :: List.replicate p₀ hz) := rfl

/-- **读头位置口径**：`out3` 出口左带 = 近端 `hz` ++ 删格区（`delBlk` ++ `q'` 块 ++ 计数区）。
那格 `hz` 是删格机入口读头（`hk1`）**左边那格**，既不是删格区的第一格，也没被删。 -/
theorem out3_band_neck (q' g' dcode : ℕ) (T : List ΓH) :
    out3 q' g' dcode T = hz :: (delBlk dcode g' ++ (List.replicate q' ho ++ T)) :=
  out3_split q' g' dcode T

/-- `out3` 出口左带的 `tail` 就是**删格区本体**（`delBlk` ++ `q'` 块 ++ 计数区）。 -/
theorem out3_tail_eq_dropNeck (q' g' dcode : ℕ) (T : List ΓH) :
    (out3 q' g' dcode T).tail
      = delBlk dcode g' ++ (List.replicate q' ho ++ T) := by
  rw [out3_split]
  rfl

/-- 入口左带的 `delBlk` 形（喂给 `drop_out3_to_srcSeg` 的逐字形）。 -/
theorem dropEntry_left (q q' g' dcode K p₀ : ℕ) (x : ΓH) (r : List ΓH) :
    (dropEntry q q' g' dcode K p₀ x r).left
      = delBlk dcode g' ++ (List.replicate q' ho
          ++ ([hz] ++ (List.replicate (q + 1) ho ++ List.replicate K hx))
          ++ hctr :: List.replicate p₀ hz) := by
  unfold dropEntry
  rw [out3_tail_eq_dropNeck]
  simp [ctrSeg, List.append_assoc]

/-- **删格段真跑（①的主结论）**：从接口入口跑 `iterSteps |delBlk| |delBlk| (|o^q' ++ 计数区|) + 2`
步，出口左带**逐字**是 `srcSeg q q' K ++ hz^(p₀+|delBlk|)`，读头回到 `x`、右带 `r`。 -/
theorem dropEntry_run (q q' g' dcode K p₀ : ℕ) (x : ΓH) (r : List ΓH) :
    dropTM.run (iterSteps (delBlk dcode g').length (delBlk dcode g').length
        (List.replicate q' ho ++ ([hz] ++ (List.replicate (q + 1) ho
          ++ List.replicate K hx))).length + 2)
      (dropEntry q q' g' dcode K p₀ x r)
      = ⟨(0, DPh.halt),
          srcSeg q q' K ++ List.replicate (p₀ + (delBlk dcode g').length) hz, x, r⟩ := by
  have hleft : (out3 q' g' dcode (ctrSeg q K)).tail ++ (hctr :: List.replicate p₀ hz)
      = delBlk dcode g' ++ (List.replicate q' ho
          ++ ([hz] ++ (List.replicate (q + 1) ho ++ List.replicate K hx))
          ++ hctr :: List.replicate p₀ hz) := by
    rw [out3_tail_eq_dropNeck]
    simp [ctrSeg, List.append_assoc]
  unfold dropEntry
  rw [hleft]
  exact drop_out3_to_srcSeg q q' g' dcode K p₀ x r

/-! ## 2. 深端垫片：只在「左移」时要求左带不空（`run_pad` 的弱化版）

C8 的 `run_pad` 要求**全程**左带不空；`segOut3` 在 `hctr` 那格左带会空（随后右移），
所以那样用不上。这里把闸门弱化成「**只有在左移时**左带不许空」（这恰是 `step_pad`
真正需要的条件），`segOut3` 满足它。 -/

/-- **单步垫片（弱闸门）**：只要「这一步要左移 ⇒ 左带不空」，深端垫片不影响这一步。 -/
theorem step_pad_weak {Q : Type} [DecidableEq Q] (M : TM Q ΓH) (s : Q) (L R : List ΓH)
    (a : ΓH) (pads : List ΓH) (hL : (M.δ s a).2.2 = Dir.left → L ≠ []) :
    M.step ⟨s, L ++ pads, a, R⟩
      = ⟨(M.step ⟨s, L, a, R⟩).state, (M.step ⟨s, L, a, R⟩).left ++ pads,
          (M.step ⟨s, L, a, R⟩).head, (M.step ⟨s, L, a, R⟩).right⟩ := by
  by_cases h : M.halted (⟨s, L, a, R⟩ : Cfg Q ΓH)
  · have h2 : M.halted (⟨s, L ++ pads, a, R⟩ : Cfg Q ΓH) := h
    rw [TM.step_of_halted M h, TM.step_of_halted M h2]
  · have h2 : ¬ M.halted (⟨s, L ++ pads, a, R⟩ : Cfg Q ΓH) := h
    have e1 : M.step ⟨s, L, a, R⟩
        = M.move (M.δ s a).1 L (M.δ s a).2.1 R (M.δ s a).2.2 := by
      simp [TM.step, h]
    have e2 : M.step ⟨s, L ++ pads, a, R⟩
        = M.move (M.δ s a).1 (L ++ pads) (M.δ s a).2.1 R (M.δ s a).2.2 := by
      simp [TM.step, h2]
    rw [e1, e2]
    generalize hδ : M.δ s a = δ0 at hL ⊢
    obtain ⟨s', bd⟩ := δ0
    obtain ⟨b, d⟩ := bd
    cases d with
    | stay => rfl
    | left =>
      cases L with
      | nil => exact absurd rfl (hL rfl)
      | cons l₀ l' => simp [TM.move]
    | right =>
      cases R with
      | nil => simp [TM.move]
      | cons r₀ r' => simp [TM.move]

/-- **运行垫片（弱闸门）**：整段运行里「左移 ⇒ 左带不空」，则深端垫片逐字保持。 -/
theorem run_pad_weak {Q : Type} [DecidableEq Q] (M : TM Q ΓH) :
    ∀ (n : ℕ) (c : Cfg Q ΓH) (pads : List ΓH),
      (∀ t, t < n → (M.δ (M.run t c).state (M.run t c).head).2.2 = Dir.left →
        (M.run t c).left ≠ []) →
      M.run n ⟨c.state, c.left ++ pads, c.head, c.right⟩
        = ⟨(M.run n c).state, (M.run n c).left ++ pads, (M.run n c).head,
            (M.run n c).right⟩ := by
  intro n
  induction n with
  | zero => intro c pads _; rfl
  | succ k ih =>
    intro c pads h
    have hstep : M.step ⟨c.state, c.left ++ pads, c.head, c.right⟩
        = ⟨(M.step c).state, (M.step c).left ++ pads, (M.step c).head,
            (M.step c).right⟩ :=
      step_pad_weak M c.state c.left c.right c.head pads (h 0 (by omega))
    calc M.run (k + 1) ⟨c.state, c.left ++ pads, c.head, c.right⟩
        = M.run k (M.step ⟨c.state, c.left ++ pads, c.head, c.right⟩) := rfl
      _ = M.run k ⟨(M.step c).state, (M.step c).left ++ pads, (M.step c).head,
              (M.step c).right⟩ := by rw [hstep]
      _ = ⟨(M.run k (M.step c)).state, (M.run k (M.step c)).left ++ pads,
              (M.run k (M.step c)).head, (M.run k (M.step c)).right⟩ :=
            ih (M.step c) pads (fun t ht => by
              rw [show M.run t (M.step c) = M.run (t + 1) c from rfl]
              exact h (t + 1) (by omega))
      _ = ⟨(M.run (k + 1) c).state, (M.run (k + 1) c).left ++ pads,
              (M.run (k + 1) c).head, (M.run (k + 1) c).right⟩ := rfl

/-! ## 3. ② `segOut3` 在 pad 入口上的 run -/

/-- **收尾计数（带 pad）**：`hz^n ++ [hz] ++ [hz] ++ P = hz^(n+2) ++ P`。 -/
theorem hz_two_pad (n p : ℕ) :
    List.replicate n hz ++ ([hz, hz] : List ΓH) ++ List.replicate p hz
      = List.replicate (n + 2) hz ++ List.replicate p hz := by
  rw [show (List.replicate n hz ++ ([hz, hz] : List ΓH)) = List.replicate (n + 2) hz from by
    rw [show ([hz, hz] : List ΓH) = [hz] ++ [hz] from rfl, ← List.append_assoc,
      ← List.replicate_succ', ← List.replicate_succ']]

/-- **搬运段（停机前一步，pad 版）**：`srcSeg q q' (n+1) ++ hz^p` 跑
`2·(n+1)+2q+2q'+9` 步，落在状态 `5`、读头压着 `hs`、左带 `entryL (n+2) q q' ++ hz^p`。 -/
theorem segOut3_run_pre_pad (q q' n p : ℕ) (hq' : 1 ≤ q') (x : ΓH) (r0 : List ΓH) :
    segOut3TM.run (2 * (n + 1) + 2 * q + 2 * q' + 9)
      ⟨0, srcSeg q q' (n + 1) ++ List.replicate p hz, x, r0⟩
      = ⟨5, entryL (n + 2) q q' ++ List.replicate p hz, hs, r0⟩ := by
  have hband : srcSeg q q' (n + 1) ++ List.replicate p hz
      = hz :: (ho :: (List.replicate (q' - 1) ho
          ++ (hz :: (ho :: (List.replicate q ho
            ++ (hx :: (List.replicate n hx ++ ([hctr] ++ List.replicate p hz)))))))) := by
    rw [srcSeg_eq q q' n hq']
    simp only [List.cons_append, List.append_assoc, List.nil_append]
  rw [hband]
  set A2 : List ΓH := List.replicate (q' - 1) ho with hA2
  set A3 : List ΓH := List.replicate q ho with hA3
  set A4 : List ΓH := List.replicate n hx ++ ([hctr] ++ List.replicate p hz) with hA4
  set P : List ΓH := List.replicate p hz with hP
  set R4 : List ΓH := hz :: (List.replicate q' hw ++ (hz :: hs :: r0)) with hR4
  set R5 : List ΓH := List.replicate (q + 1) ho ++ R4 with hR5
  set C5 : List ΓH := List.replicate n hz ++ (List.replicate (q + 1) ho
    ++ (hz :: (List.replicate q' hw ++ [hz]))) with hC5
  have e1 : segOut3TM.run 1
      ⟨0, hz :: (ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))))), x, r0⟩
      = ⟨1, ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4))))), hz, hs :: r0⟩ :=
    s0 hz (ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))))) x r0
  have e2 : segOut3TM.run 1
      ⟨1, ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4))))), hz, hs :: r0⟩
      = ⟨2, A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))), ho, hz :: hs :: r0⟩ :=
    s1 ho (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4))))) (hs :: r0)
  have e3 : segOut3TM.run (q' - 1 + 1)
      ⟨2, A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))), ho, hz :: hs :: r0⟩
      = ⟨2, ho :: (A3 ++ (hx :: A4)), hz,
          List.replicate (q' - 1 + 1) hw ++ (hz :: hs :: r0)⟩ :=
    s2 (q' - 1) hz (ho :: (A3 ++ (hx :: A4))) (hz :: hs :: r0)
  have e4 : segOut3TM.run 1
      ⟨2, ho :: (A3 ++ (hx :: A4)), hz, List.replicate (q' - 1 + 1) hw ++ (hz :: hs :: r0)⟩
      = ⟨3, A3 ++ (hx :: A4), ho,
          hz :: (List.replicate (q' - 1 + 1) hw ++ (hz :: hs :: r0))⟩ :=
    s2x ho (A3 ++ (hx :: A4)) hz (by decide)
      (List.replicate (q' - 1 + 1) hw ++ (hz :: hs :: r0))
  have e4' : List.replicate (q' - 1 + 1) hw ++ (hz :: hs :: r0)
      = List.replicate q' hw ++ (hz :: hs :: r0) := by
    rw [show q' - 1 + 1 = q' from by omega]
  have e5 : segOut3TM.run (q + 1)
      ⟨3, A3 ++ (hx :: A4), ho, R4⟩
      = ⟨3, A4, hx, R5⟩ := by
    rw [hA3, hR5]
    exact s3 q hx A4 R4
  have e6 : segOut3TM.run 1 ⟨3, A4, hx, R5⟩ = ⟨4, A4, hx, R5⟩ :=
    s3x A4 hx (by decide) R5
  have e7 : segOut3TM.run (n + 1) ⟨4, A4, hx, R5⟩
      = ⟨4, P, hctr, List.replicate (n + 1) hz ++ R5⟩ := by
    rw [hA4, hP]
    exact s4 n hctr P R5
  have e8 : segOut3TM.run 1 ⟨4, P, hctr, List.replicate (n + 1) hz ++ R5⟩
      = ⟨5, hz :: P, hz, C5 ++ hs :: r0⟩ := by
    have hcfg : List.replicate (n + 1) hz ++ R5 = hz :: (C5 ++ hs :: r0) := by
      rw [show List.replicate (n + 1) hz = hz :: List.replicate n hz from by
        rw [List.replicate_succ], hR5, hR4, hC5]
      simp
    rw [hcfg]
    exact s4x P hctr (by decide) hz (C5 ++ hs :: r0)
  have e9 : segOut3TM.run (C5.length + 1) ⟨5, hz :: P, hz, C5 ++ hs :: r0⟩
      = ⟨5, C5.reverse ++ (hz :: (hz :: P)), hs, r0⟩ :=
    retPrev C5 (hz :: P) hz (by decide) (by
      intro y hy
      have hy' : y = hz ∨ y = ho ∨ y = hw := by
        simp only [hC5, List.mem_append, List.mem_cons, List.mem_replicate] at hy
        tauto
      rcases hy' with rfl | rfl | rfl
      · exact fun e => hs_ne_hz e.symm
      · exact fun e => hs_ne_ho e.symm
      · exact fun e => hs_ne_hw e.symm) r0
  have T1 : segOut3TM.run 1
      ⟨0, hz :: (ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))))), x, r0⟩
      = ⟨1, ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4))))), hz, hs :: r0⟩ := e1
  have T2 : segOut3TM.run (1 + 1)
      ⟨0, hz :: (ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))))), x, r0⟩
      = ⟨2, A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))), ho, hz :: hs :: r0⟩ := by
    rw [TM.run_add (M := segOut3TM), T1, e2]
  have T3 : segOut3TM.run (1 + 1 + (q' - 1 + 1))
      ⟨0, hz :: (ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))))), x, r0⟩
      = ⟨2, ho :: (A3 ++ (hx :: A4)), hz,
          List.replicate (q' - 1 + 1) hw ++ (hz :: hs :: r0)⟩ := by
    rw [TM.run_add (M := segOut3TM), T2, e3]
  have T4 : segOut3TM.run (1 + 1 + (q' - 1 + 1) + 1)
      ⟨0, hz :: (ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))))), x, r0⟩
      = ⟨3, A3 ++ (hx :: A4), ho,
          hz :: (List.replicate (q' - 1 + 1) hw ++ (hz :: hs :: r0))⟩ := by
    rw [TM.run_add (M := segOut3TM), T3, e4]
  have T5 : segOut3TM.run (1 + 1 + (q' - 1 + 1) + 1 + (q + 1))
      ⟨0, hz :: (ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))))), x, r0⟩
      = ⟨3, A4, hx, R5⟩ := by
    rw [TM.run_add (M := segOut3TM), T4, e4', e5]
  have T6 : segOut3TM.run (1 + 1 + (q' - 1 + 1) + 1 + (q + 1) + 1)
      ⟨0, hz :: (ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))))), x, r0⟩
      = ⟨4, A4, hx, R5⟩ := by
    rw [TM.run_add (M := segOut3TM), T5, e6]
  have T7 : segOut3TM.run (1 + 1 + (q' - 1 + 1) + 1 + (q + 1) + 1 + (n + 1))
      ⟨0, hz :: (ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))))), x, r0⟩
      = ⟨4, P, hctr, List.replicate (n + 1) hz ++ R5⟩ := by
    rw [TM.run_add (M := segOut3TM), T6, e7]
  have T8 : segOut3TM.run (1 + 1 + (q' - 1 + 1) + 1 + (q + 1) + 1 + (n + 1) + 1)
      ⟨0, hz :: (ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))))), x, r0⟩
      = ⟨5, hz :: P, hz, C5 ++ hs :: r0⟩ := by
    rw [TM.run_add (M := segOut3TM), T7, e8]
  have T9 : segOut3TM.run (1 + 1 + (q' - 1 + 1) + 1 + (q + 1) + 1 + (n + 1) + 1
        + (C5.length + 1))
      ⟨0, hz :: (ho :: (A2 ++ (hz :: (ho :: (A3 ++ (hx :: A4)))))), x, r0⟩
      = ⟨5, C5.reverse ++ (hz :: (hz :: P)), hs, r0⟩ := by
    rw [TM.run_add (M := segOut3TM), T8, e9]
  have hlen : C5.length = n + q + q' + 3 := by
    simp [hC5]
    omega
  have hstep : 2 * (n + 1) + 2 * q + 2 * q' + 9
      = 1 + 1 + (q' - 1 + 1) + 1 + (q + 1) + 1 + (n + 1) + 1 + (C5.length + 1) := by
    rw [hlen]
    omega
  have hE : C5.reverse ++ ([hz, hz] : List ΓH) = entryL (n + 2) q q' := by
    rw [entryL_eq, hC5]
    simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.append_assoc]
    rw [hz_two n]
  rw [hstep, T9]
  have hfin : C5.reverse ++ (hz :: hz :: P) = entryL (n + 2) q q' ++ P := by
    rw [show (hz :: hz :: P : List ΓH) = ([hz, hz] : List ΓH) ++ P from rfl,
      ← List.append_assoc, hE]
  rw [hfin]

/-- **② 主定理：`segOut3` 在 pad 入口上的 run（无条件）**：`srcSeg q q' K ++ hz^p` 跑
`2K+2q+2q'+10` 步，出口左带 `entryL (K+1) q q' ++ hz^p`、读头 `hs`、状态 `6`。 -/
theorem segOut3_run_pad (q q' K p : ℕ) (hq' : 1 ≤ q') (hK : 1 ≤ K) (x : ΓH)
    (r0 : List ΓH) :
    segOut3TM.run (2 * K + 2 * q + 2 * q' + 10)
      ⟨0, srcSeg q q' K ++ List.replicate p hz, x, r0⟩
      = ⟨6, entryL (K + 1) q q' ++ List.replicate p hz, hs, r0⟩ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have hT : 2 * (n + 1) + 2 * q + 2 * q' + 10
      = (2 * (n + 1) + 2 * q + 2 * q' + 9) + 1 := by omega
  rw [hT, TM.run_add (M := segOut3TM), segOut3_run_pre_pad q q' n p hq' x r0,
    s5_hs (entryL (n + 2) q q' ++ List.replicate p hz) r0]

/-- **② 的闸门版**（`run_pad_weak` + 已证闭式）：同样结论，但前提是显式的左带不空不变式
（与无条件版 `segOut3_run_pad` 互相印证）。 -/
theorem segOut3_run_pad_guard (q q' K p : ℕ) (hq' : 1 ≤ q') (hK : 1 ≤ K) (x : ΓH)
    (r0 : List ΓH)
    (hguard : ∀ t, t < 2 * K + 2 * q + 2 * q' + 10 →
      (segOut3TM.δ (segOut3TM.run t ⟨0, srcSeg q q' K, x, r0⟩).state
          (segOut3TM.run t ⟨0, srcSeg q q' K, x, r0⟩).head).2.2 = Dir.left →
      (segOut3TM.run t ⟨0, srcSeg q q' K, x, r0⟩).left ≠ []) :
    segOut3TM.run (2 * K + 2 * q + 2 * q' + 10)
      ⟨0, srcSeg q q' K ++ List.replicate p hz, x, r0⟩
      = ⟨6, entryL (K + 1) q q' ++ List.replicate p hz, hs, r0⟩ := by
  rw [run_pad_weak segOut3TM (2 * K + 2 * q + 2 * q' + 10) ⟨0, srcSeg q q' K, x, r0⟩
    (List.replicate p hz) hguard, segOut3_run q q' K hq' hK x r0]

/-! ## 4. `entryL` 的 pad 账：垫深端空白 = 把 `n` 加大 -/

/-- **`entryL` 深端垫片**：`entryL (n+m)` 就是 `entryL n` 往深端垫 `m` 格空白。 -/
theorem entryL_pad (n m q q' : ℕ) :
    entryL (n + m) q q' = entryL n q q' ++ List.replicate m hz := by
  have h1 : entryL (n + m) q q'
      = List.reverse (List.replicate (q + 1) ho ++ [hz] ++ List.replicate q' hw ++ [hz])
        ++ List.replicate m hz ++ List.replicate n hz := by
    simp only [entryL, List.replicate_add, List.reverse_append, List.reverse_replicate,
      List.append_assoc]
  have h2 : entryL n q q'
      = List.reverse (List.replicate (q + 1) ho ++ [hz] ++ List.replicate q' hw ++ [hz])
        ++ List.replicate n hz := by
    simp only [entryL, List.reverse_append, List.reverse_replicate, List.append_assoc]
  have hfin : List.replicate m hz ++ List.replicate n hz
      = List.replicate n hz ++ List.replicate m hz := by
    rw [← List.replicate_add, ← List.replicate_add, Nat.add_comm m n]
  rw [h1, h2, List.append_assoc, hfin, ← List.append_assoc]

/-! ## 5. ③ 整链：四段步数 + 一条总账 -/

/-- 删格段步数（`iterSteps` 那条）。 -/
abbrev dropSteps (q q' g' dcode K : ℕ) : ℕ :=
  iterSteps (delBlk dcode g').length (delBlk dcode g').length
    (List.replicate q' ho ++ ([hz] ++ (List.replicate (q + 1) ho
      ++ List.replicate K hx))).length + 2

/-- 搬运段步数。 -/
abbrev segSteps (q q' K : ℕ) : ℕ := 2 * K + 2 * q + 2 * q' + 10

/-- 状态段步数。 -/
abbrev stepSteps (W g' q q' v u : ℕ) (vsL vsR : List ℕ) : ℕ :=
  stepsPS W g' q' v u vsL vsR + 1 + stepsSSt q q'

/-- **整链总步数**（四段相加，显式）。 -/
abbrev chainSteps (N₁ q q' g' dcode K W v u : ℕ) (vsL vsR : List ℕ) : ℕ :=
  N₁ + dropSteps q q' g' dcode K + segSteps q q' K + stepSteps W g' q q' v u vsL vsR

/-- **删格段步数闭式**：`iterSteps_closed` 把 `dropSteps` 收成一条乘积式。 -/
theorem dropSteps_closed (q q' g' dcode K : ℕ) :
    iterSteps (delBlk dcode g').length (delBlk dcode g').length
        (List.replicate q' ho ++ ([hz] ++ (List.replicate (q + 1) ho
          ++ List.replicate K hx))).length + 2
      = 2 * ((dcode + g' + 2) * ((dcode + g' + 2)
          + (List.replicate q' ho ++ ([hz] ++ (List.replicate (q + 1) ho
            ++ List.replicate K hx))).length))
        + 4 * (dcode + g' + 2) - (dcode + g' + 2) * (dcode + g' + 2) + 2 := by
  have h := iterSteps_closed (delBlk dcode g').length (delBlk dcode g').length
    (List.replicate q' ho ++ ([hz] ++ (List.replicate (q + 1) ho
      ++ List.replicate K hx))).length (le_refl _)
  rw [delBlk_length] at h ⊢
  omega

/-- **③ 整链 `stepRTM_full_run`**：读表 → 删格 → 搬运 → 状态段。

* 四段真跑各一条等式（四台机状态类型不同，所以是四条 run + 三个带形接口）；
* 总步数 = `chainSteps`（定义即四段相加，见 `chainSteps`）；
* 出口 `PadEq pad` 对齐旧机口径（旧机出口左带 = `exitL (K+1)`，新链 = `exitL (K+1+pad)`；
  C8 `stepFetch_final_run` 已把它接到旧机 `stepHTM` 出口上）。 -/
theorem stepRTM_full_run
    (N₁ : ℕ) (c₁ : Cfg (ℕ ⊕ ℕ) ΓH)
    (q q' g' dcode K p₀ W v u : ℕ) (vsL vsR : List ℕ) (x : ΓH) (rest R₀ : List ΓH)
    (hR₀ : R₀ = rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest)
    (hf : fetch3HTM.run N₁ c₁
      = ⟨fetchHalt, out3 q' g' dcode (ctrSeg q K), hs, x :: R₀⟩)
    (hq' : 1 ≤ q') (hK : 1 ≤ K)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hg1 : 1 ≤ g') :
    -- ① 读表
    (fetch3HTM.run N₁ c₁
      = ⟨fetchHalt, out3 q' g' dcode (ctrSeg q K), hs, x :: R₀⟩) ∧
    -- ② 删格
    (dropTM.run (dropSteps q q' g' dcode K)
      (dropEntry q q' g' dcode K p₀ x R₀)
      = ⟨(0, DPh.halt),
          srcSeg q q' K ++ List.replicate (p₀ + (delBlk dcode g').length) hz, x, R₀⟩) ∧
    -- ③ 搬运
    (segOut3TM.run (segSteps q q' K)
      ⟨0, srcSeg q q' K ++ List.replicate (p₀ + (delBlk dcode g').length) hz, x, R₀⟩
      = ⟨6, entryL (K + 1 + (p₀ + (delBlk dcode g').length)) q q', hs, R₀⟩) ∧
    -- ④ 状态段
    (stepRTM.run (stepSteps W g' q q' v u vsL vsR)
      ⟨Sum.inl PS.pre, entryL (K + 1 + (p₀ + (delBlk dcode g').length)) q q', hs, R₀⟩
      = ⟨Sum.inr SSt.done, exitL (K + 1 + (p₀ + (delBlk dcode g').length)) q q', hs,
          rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩) ∧
    -- 出口口径：与旧机 `exitL (K+1)` 只差深端 `hz^pad`
    PadEq (p₀ + (delBlk dcode g').length)
      (tapH (⟨Sum.inr SSt.done, exitL (K + 1) q q', hs,
          rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩
        : Cfg (PS ⊕ SSt) ΓH))
      (tapH (⟨Sum.inr SSt.done, exitL (K + 1 + (p₀ + (delBlk dcode g').length)) q q', hs,
          rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest⟩
        : Cfg (PS ⊕ SSt) ΓH)) := by
  subst hR₀
  refine ⟨hf, ?_, ?_, ?_, ?_⟩
  · -- ② 删格
    exact dropEntry_run q q' g' dcode K p₀ x
      (rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest)
  · -- ③ 搬运（`entryL (K+1) ++ hz^pad = entryL (K+1+pad)`）
    rw [segOut3_run_pad q q' K (p₀ + (delBlk dcode g').length) hq' hK x
      (rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' Dir.right rest),
      ← entryL_pad (K + 1) (p₀ + (delBlk dcode g').length) q q']
  · -- ④ 状态段（`n := K+1+pad`）
    exact stepRTM_run_right (K + 1 + (p₀ + (delBlk dcode g').length)) q q' W g' v u vsL vsR rest
      (by omega) hW hWg hv hg1 hq'
  · -- 出口 PadEq
    exact ⟨rfl, rfl, exitL_pad (K + 1) q q' (p₀ + (delBlk dcode g').length)⟩

/-! ## 6. `decide` 小实例 -/

/-- `decide`：`entryL` 深端垫两格 = 把 `n` 从 1 加到 3。 -/
theorem demo_entryL_pad :
    entryL 3 1 1 = entryL 1 1 1 ++ List.replicate 2 hz := by decide

/-- `decide`：`out3` 出口左带的 `tail` 正好是删格区本体（近端 `hz` 被摘掉）。 -/
theorem demo_out3_tail :
    (out3 1 0 0 [hz, ho]).tail = delBlk 0 0 ++ (List.replicate 1 ho ++ [hz, ho]) := by
  decide

/-- `decide`：删格段步数闭式在 `dcode=2, g'=1, q=1, q'=1, K=1` 上取值一致（非空洞）。 -/
theorem demo_dropSteps_closed :
    dropSteps 1 1 1 2 1
      = 2 * ((2 + 1 + 2) * ((2 + 1 + 2)
          + (List.replicate 1 ho ++ ([hz] ++ (List.replicate (1 + 1) ho
            ++ List.replicate 1 hx))).length))
        + 4 * (2 + 1 + 2) - (2 + 1 + 2) * (2 + 1 + 2) + 2 := by
  dsimp only [dropSteps]
  rw [dropSteps_closed]

/-- `decide`：搬运段 pad 版真跑一例（`q=1, q'=1, K=1, p=2`，16 步）。 -/
theorem demo_segOut3_run_pad :
    segOut3TM.run (2 * 1 + 2 * 1 + 2 * 1 + 10)
      ⟨0, srcSeg 1 1 1 ++ List.replicate 2 hz, hw, []⟩
      = ⟨6, entryL 2 1 1 ++ List.replicate 2 hz, hs, []⟩ := by decide

/-- `decide`：① 的整段真跑（`dcode=0, g'=0, q=0, q'=1, K=0, p₀=0`）：
从接口入口跑 30 步，出口 = `srcSeg 0 1 0 ++ hz^2`。 -/
theorem demo_dropEntry_run :
    dropTM.run (dropSteps 0 1 0 0 0)
      (dropEntry 0 1 0 0 0 0 hw [])
      = ⟨(0, DPh.halt), srcSeg 0 1 0 ++ List.replicate 2 hz, hw, []⟩ := by
  decide

/-- **整链总步数闭式**：删格段也收成乘积后，四段一条显式总和。 -/
theorem chainSteps_closed (N₁ q q' g' dcode K W v u : ℕ) (vsL vsR : List ℕ) :
    chainSteps N₁ q q' g' dcode K W v u vsL vsR
      = N₁
        + (2 * ((dcode + g' + 2) * ((dcode + g' + 2)
            + (List.replicate q' ho ++ ([hz] ++ (List.replicate (q + 1) ho
              ++ List.replicate K hx))).length))
          + 4 * (dcode + g' + 2) - (dcode + g' + 2) * (dcode + g' + 2) + 2)
        + (2 * K + 2 * q + 2 * q' + 10)
        + (stepsPS W g' q' v u vsL vsR + 1 + stepsSSt q q') := by
  dsimp only [chainSteps, dropSteps, segSteps, stepSteps]
  rw [dropSteps_closed]

end StepChainFinal
end PvsNP

/-! ## 7. 审计 -/

#print axioms PvsNP.StepChainFinal.out3_exit_to_dropEntry
#print axioms PvsNP.StepChainFinal.dropEntry_run
#print axioms PvsNP.StepChainFinal.step_pad_weak
#print axioms PvsNP.StepChainFinal.run_pad_weak
#print axioms PvsNP.StepChainFinal.segOut3_run_pad
#print axioms PvsNP.StepChainFinal.segOut3_run_pad_guard
#print axioms PvsNP.StepChainFinal.entryL_pad
#print axioms PvsNP.StepChainFinal.dropSteps_closed
#print axioms PvsNP.StepChainFinal.chainSteps_closed
#print axioms PvsNP.StepChainFinal.stepRTM_full_run
#print axioms PvsNP.StepChainFinal.demo_dropEntry_run
#print axioms PvsNP.StepChainFinal.demo_segOut3_run_pad
