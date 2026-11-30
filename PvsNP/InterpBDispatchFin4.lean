import PvsNP.InterpBMachineDispatch
import PvsNP.MulVarBlockSim4Run

/-!
# L232 · `Fin 4` 上的相位派发器（4′ → 4.5′ → 5′ → 6′）+ 总装义务重算

新文件（**不改任何已存在 `.lean`**），namespace `PvsNP.InterpBDispatchFin4`。

## 交什么

L208 在 `Option Bool` 格（3 符号 5′）上建了派发器骨架；L220 判定、L222/L228/L231 把 5′
搬到 **`Fin 4`** 块机（`blockSim4`，每格 4 个符号）并跑通「`11` 步 = 被模拟机一步」+ 6′ 带形路由。
本卡把派发器**在 `Fin 4` 上重建**：

| 部分 | 内容 |
|---|---|
| §1 槽位 | `slotPhase : Fin 4 → Phase` 四槽位（0=4′ init / 1=4.5′ transcribe / 2=5′ step / 3=6′ write），双射 + 相位链合法 + **自环只在第 3 槽**（下标 `2`） |
| §2 派发器 | `Dispatcher4`（四个槽、五条出边） + `Dispatcher4.legsAt` + `Dispatcher4.closed` |
| §3 路由 | 三条**真证**：5′ 自环（L231 `bs4_stepPhase_run`）、5′→6′（L231 `f4_step_to_write_run`）、6′→终态（L208 `rfl`）；一条**未交付**：4′→4.5′（= L208 `RouteInitTranscribe`） |
| §4 步数账 | `dispatcherSteps4`（= `dispatcherSteps`，逐字同一函数） + `dispatcherSteps4_closed` / `_le_of_bounds` / `dispatcherBudget4_absorb`（引 `budget_absorb`）/ 5′ 常数 `11` |
| §5 总装 | `assemblyObligation4` ≡ **仅一条缺口** `Dispatcher4Gap = RouteInitTranscribe4`（`assemblyObligation4_iff_gap`） |

## 诚实边界（重要）

* **缺口只有一条**是相对于 **`Fin 4` 派发器**而言：L208 的 `DispatcherGap` 是两条
  （转写机 + `RouteStepWrite`）。后者的**带形路由部分**在 `Fin 4` 上已由 L231 交付，
  本卡把它写成 `RouteStepWrite4` 并**真证**；L208 原版 `RouteStepWrite`（`Option Bool` 格、
  `lift5 ∘ stepPhaseOut = writePhaseIn` 的整带等式）**本卡不声称**，也不再需要——
  `Fin 4` 路线的 5′ 就是 `blockSim4`，其出口由 `bz4` 直接构造（`bs4_stepPhaseOut_eq_in`）。
* `RouteStepWrite4` 交付的是「**存在一串 `Fin 4` 源格，其 `blockCode` 像恰为 6′ 带形
  `wmL · pack t · wmR`**」+「`11` 步落在同形状出口」。它**不**声称 6′ 写回机自己的 `run`
  （那由 L205 `writePhase_run` 负责，本卡只接入口形状）。
* 4′→4.5′ 在 `Fin 4` 上不是 `rfl`：5′ 入口是 `bz4 M e c`（**由内层配置构造**），
  所以「转写机的出口恰是块编码带」这一件事本身就是转写机规格的内容，与 L208 的
  `RouteInitTranscribe` 同一条（`def` 别名，`Iff.rfl` 可验，**不声称成立**）。

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace InterpBDispatchFin4

open PvsNP.TM
open PvsNP.BlockSim4
open PvsNP.BlockSim4Run
open PvsNP.InterpBMachineDispatch

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## §1 四槽位：`Fin 4 ↪ Phase` 恰好是四相位 -/

/-- **第 `i` 个槽位的相位**（派发顺序 4′ → 4.5′ → 5′ → 6′）。 -/
def slotPhase (i : Fin 4) : Phase :=
  match i.val with
  | 0 => Phase.init
  | 1 => Phase.transcribe
  | 2 => Phase.step
  | _ => Phase.write

/-- 槽位下标（`slotPhase` 的逆）。 -/
def slotIndex : Phase → Fin 4
  | Phase.init => 0
  | Phase.transcribe => 1
  | Phase.step => 2
  | Phase.write => 3

/-- 左逆：先取下标再取相位 = 原相位。 -/
theorem slotPhase_slotIndex (p : Phase) : slotPhase (slotIndex p) = p := by
  cases p <;> rfl

/-- 右逆：先取相位再取下标 = 原下标。 -/
theorem slotIndex_slotPhase (i : Fin 4) : slotIndex (slotPhase i) = i := by
  fin_cases i <;> rfl

/-- **四槽位恰好覆盖四相位**（单射）。 -/
theorem slotPhase_injective : Function.Injective slotPhase := by
  intro i j h
  have := congrArg slotIndex h
  simpa [slotIndex_slotPhase] using this

/-- **四槽位恰好覆盖四相位**（满射）。 -/
theorem slotPhase_surjective : Function.Surjective slotPhase :=
  fun p => ⟨slotIndex p, slotPhase_slotIndex p⟩

/-- 双射：`Fin 4 ≃ Phase`（派发器「四槽、无空槽」的精确说法）。 -/
theorem slotPhase_bijective : Function.Bijective slotPhase :=
  ⟨slotPhase_injective, slotPhase_surjective⟩

/-- 派发顺序 `[init, transcribe, step, write]` 是**合法相位链**。 -/
theorem slotPhase_chainOK :
    ChainOK [slotPhase 0, slotPhase 1, slotPhase 2, slotPhase 3] := by
  have h0 : slotPhase 0 = Phase.init := rfl
  have h1 : slotPhase 1 = Phase.transcribe := rfl
  have h2 : slotPhase 2 = Phase.step := rfl
  have h3 : slotPhase 3 = Phase.write := rfl
  simp only [h0, h1, h2, h3, ChainOK, phaseStep, and_self]

/-- **自环只在第 3 个槽位（下标 `2`，即 5′）**：`Fin 4` 版的 `phaseStep_self_iff`。 -/
theorem slotPhase_self_iff (i : Fin 4) :
    phaseStep (slotPhase i) (slotPhase i) ↔ i = 2 := by
  fin_cases i <;> simp [slotPhase, phaseStep]

/-- 6′ 是末槽：无出边（`Fin 4` 版 `phaseStep_write_none`）。 -/
theorem slotPhase_write_none (q : Phase) : ¬ phaseStep (slotPhase 3) q := by
  have h3 : slotPhase 3 = Phase.write := rfl
  rw [h3]
  exact phaseStep_write_none q

/-! ## §2 `Dispatcher4`：四槽位 + 五条出边 -/

/-- **`Fin 4` 派发器**：四个槽位各挂自己的出边契约（全为 `Prop` 字段，由 §3 的真证定理填）。

* 槽 0（4′）出边 `initToTrans`：转写机（4′ → 4.5′ → 5′ 一体，**唯一未交付**）；
* 槽 1（4.5′）出边 `transToStep`：转写出口 = 5′ 入口（在 `Fin 4` 上与 `initToTrans` 是同一规格的两半）；
* 槽 2（5′）出边两条：`stepSelf`（自环）与 `stepToWrite`（进 6′）；
* 槽 3（6′）出边 `writeToEnd`：交回外层状态（末槽）。 -/
structure Dispatcher4 where
  /-- 4′ → 4.5′ → 5′（转写机）。 -/
  initToTrans : Prop
  /-- 4.5′ 出口契约（= 5′ 入口形状）。 -/
  transToStep : Prop
  /-- 5′ 自环（`11` 步循环不变量）。 -/
  stepSelf : Prop
  /-- 5′ → 6′（带形路由 + `11` 步落地）。 -/
  stepToWrite : Prop
  /-- 6′ → 终态。 -/
  writeToEnd : Prop

/-- 第 `i` 个槽位挂的出边契约表（5′ 那槽有两条出边，故总数 5）。 -/
def Dispatcher4.legsAt (D : Dispatcher4) : Fin 4 → List Prop
  | 0 => [D.initToTrans]
  | 1 => [D.transToStep]
  | 2 => [D.stepSelf, D.stepToWrite]
  | _ => [D.writeToEnd]

/-- 派发器**全闭合**：五条出边全成立。 -/
def Dispatcher4.closed (D : Dispatcher4) : Prop :=
  D.initToTrans ∧ D.transToStep ∧ D.stepSelf ∧ D.stepToWrite ∧ D.writeToEnd

theorem Dispatcher4.legsAt_zero (D : Dispatcher4) : D.legsAt 0 = [D.initToTrans] := rfl

theorem Dispatcher4.legsAt_one (D : Dispatcher4) : D.legsAt 1 = [D.transToStep] := rfl

/-- 5′ 槽是**唯一有两条出边**的槽（自环 + 进 6′）。 -/
theorem Dispatcher4.legsAt_two (D : Dispatcher4) :
    D.legsAt 2 = [D.stepSelf, D.stepToWrite] := rfl

theorem Dispatcher4.legsAt_three (D : Dispatcher4) : D.legsAt 3 = [D.writeToEnd] := rfl

/-- 出边总数 = 4 槽 + 1 条额外自环 = **5**。 -/
theorem Dispatcher4.legsAt_total (D : Dispatcher4) :
    (D.legsAt 0).length + (D.legsAt 1).length + (D.legsAt 2).length
        + (D.legsAt 3).length = 5 := by
  simp [Dispatcher4.legsAt]

/-- `closed` 逐字就是五条出边的合取（不重证内容）。 -/
theorem Dispatcher4.closed_iff (D : Dispatcher4) :
    D.closed ↔
      (D.initToTrans ∧ D.transToStep ∧ D.stepSelf ∧ D.stepToWrite ∧ D.writeToEnd) :=
  Iff.rfl

/-! ## §3 逐条路由（三条真证 + 一条未交付） -/

/-- **5′ 自环路由（`Fin 4`，真证）**：块机跑恰好 `11` 步，从入口 `bs4_stepPhaseIn M e c`
回到**同形状**的下一轮入口 `bs4_stepPhaseIn M e (M.step c)`。
底层 L231 `bs4_stepPhase_run` + `bs4_stepPhaseOut_eq_in`（出口即入口）。 -/
def StepSelfRoute4 : Prop :=
  ∀ {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : TM Q Γ) (e : Γ → Blk4f) (dec : Blk4f → Γ), (∀ g, dec (e g) = g) →
      ∀ (q : Q) (l : List Γ) (a : Γ) (r : List Γ),
        ¬ M.halted ⟨q, l, a, r⟩ →
        ((M.δ q a).2.2 = Dir.left → l ≠ []) →
        ((M.δ q a).2.2 = Dir.right → r ≠ []) →
        (blockSim4 M e dec).run 11 (bs4_stepPhaseIn M e ⟨q, l, a, r⟩)
          = bs4_stepPhaseIn M e (M.step ⟨q, l, a, r⟩)

/-- **5′ 自环成立**（真证）。 -/
theorem stepSelfRoute4_holds : StepSelfRoute4 := by
  intro Q Γ _ _ M e dec hdec q l a r hc hsL hsR
  rw [bs4_stepPhase_run M e dec hdec q l a r hc hsL hsR, bs4_stepPhaseOut_eq_in]

/-- **5′ → 6′ 路由（`Fin 4`，真证）**：`11` 步后落在同形状出口（相位回 `r0`），
且**存在**一串 `Fin 4` 源格，其 `blockCode` 像恰为 6′ 真带 `wmL · pack t · wmR`。
底层 L231 `f4_step_to_write_run`（路由部分引 L228 `routeStepWrite_block_nil`，**无条件**）。 -/
def RouteStepWrite4 : Prop :=
  ∀ {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (m B : ℕ) (B2 : 2 ≤ B)
    (M : TM Q Γ) (e : Γ → Blk4f) (dec : Blk4f → Γ), (∀ g, dec (e g) = g) →
      ∀ (t : List InterpBSeg2c.G10) (q : Q) (l : List Γ) (a : Γ) (r : List Γ),
        ¬ M.halted ⟨q, l, a, r⟩ →
        ((M.δ q a).2.2 = Dir.left → l ≠ []) →
        ((M.δ q a).2.2 = Dir.right → r ≠ []) →
        (∃ l6 : List (Fin 4),
            l6.map (PvsNP.BlockSim4Wire.blockCode (m := m) (B := B) B2)
              = PvsNP.InterpBMachineWrite.wmL (m := m) (B := B) B2
                  :: InterpBSeg2c.pack (m := m) (B := B) t
                    ++ [PvsNP.InterpBMachineWrite.wmR (m := m) (B := B) B2])
          ∧ (blockSim4 M e dec).run 11 (bs4_stepPhaseIn M e ⟨q, l, a, r⟩)
              = bs4_stepPhaseIn M e (M.step ⟨q, l, a, r⟩)
          ∧ (bs4_stepPhaseOut M e (M.step ⟨q, l, a, r⟩)).state.ph = Ph.r0

/-- **5′ → 6′ 成立**（真证：引 L231 `f4_step_to_write_run`，取前三项）。 -/
theorem routeStepWrite4_holds : RouteStepWrite4 := by
  intro Q Γ _ _ m B B2 M e dec hdec t q l a r hc hsL hsR
  obtain ⟨hroute, hrun, hph, -, -⟩ :=
    f4_step_to_write_run (m := m) (B := B) B2 M e dec hdec t q l a r hc hsL hsR
  exact ⟨hroute, by rw [hrun, bs4_stepPhaseOut_eq_in], hph⟩

/-- **6′ → 终态路由（`Fin 4`）**：逐字就是 L208 的 `WriteTerminalRoute`（写回相出口状态 = 外层状态）。 -/
def WriteEndRoute4 : Prop := PvsNP.InterpBMachineDispatch.WriteTerminalRoute

/-- **6′ → 终态成立**（真证：L208 `writeTerminalRoute_holds`，`rfl` 级）。 -/
theorem writeEndRoute4_holds : WriteEndRoute4 :=
  PvsNP.InterpBMachineDispatch.writeTerminalRoute_holds

/-- **4′ → 4.5′ → 5′（转写机）：唯一未交付项**。定义别名沿用 L208 `RouteInitTranscribe`
（= `InterpBEntryBridge.TranscribeSpec`）。在 `Fin 4` 上这条规格要做的事更多一点
（出口必须是 `bz4` 构造的块编码带，而不是 `lift5` 的 `Option Bool` 像），
但「存在过渡机、全程不停机、出口 = 5′ 入口」是同一条规格，故**不另立新 Prop**、也不声称它成立。 -/
def RouteInitTranscribe4 : Prop := PvsNP.InterpBMachineDispatch.RouteInitTranscribe

/-- 缺口与规格的同一性（`Iff.rfl` 级）：`RouteInitTranscribe4` 就是 `TranscribeSpec`。 -/
theorem routeInitTranscribe4_iff_spec :
    RouteInitTranscribe4 ↔ PvsNP.InterpBEntryBridge.TranscribeSpec :=
  Iff.rfl

/-! ## §4 总步数账：`init + transcribe + 11·n + write`（与 L208 同一函数） -/

/-- **`Fin 4` 派发器总步数**：与 L208 `dispatcherSteps` **同一个函数**（只是换个名字便于本层引用）。 -/
def dispatcherSteps4 (init trans n write : ℕ) : ℕ :=
  dispatcherSteps init trans n write

theorem dispatcherSteps4_eq (init trans n write : ℕ) :
    dispatcherSteps4 init trans n write = dispatcherSteps init trans n write := rfl

/-- 按相位分组：`i + t + w + 11n`。 -/
theorem dispatcherSteps4_closed (i t n w : ℕ) :
    dispatcherSteps4 i t n w = i + t + w + 11 * n := by
  unfold dispatcherSteps4
  exact dispatcherSteps_closed i t n w

/-- 5′ 那一段的常数口径：每模拟一步恰 `11` 块机步（L231 `bs4_stepPhase_steps_const`）。 -/
theorem dispatcherSteps4_uses_11 (i t w n : ℕ) :
    dispatcherSteps4 i t n w = i + t + 11 * n + w := by
  unfold dispatcherSteps4 dispatcherSteps
  omega

/-- 各相 ≤ `B` ⇒ 总步数 ≤ `4B`。 -/
theorem dispatcherSteps4_le_of_bounds {i t n w B : ℕ}
    (hi : i ≤ B) (ht : t ≤ B) (hn : 11 * n ≤ B) (hw : w ≤ B) :
    dispatcherSteps4 i t n w ≤ 4 * B := by
  unfold dispatcherSteps4
  exact dispatcherSteps_le_of_bounds hi ht hn hw

/-- **指数预算吸收**（引 `InterpBStep1.budget_absorb`，不重证）：总步数 `≤ configCount k m S`、
每步开销 `C+1 ≤ configCount kA mA S` ⇒ 乘积被 `(k+1)(kA+1)` 态、`4(m+1)(mA+1)` 字母表的
`configCount` 吸收，**空间界 `S` 不变**。 -/
theorem dispatcherBudget4_absorb {k m kA mA S i t n w C : ℕ}
    (hsum : dispatcherSteps4 i t n w ≤ configCount k m S)
    (hC : C + 1 ≤ configCount kA mA S) :
    dispatcherSteps4 i t n w * (C + 1)
      ≤ configCount ((k + 1) * (kA + 1)) (4 * (m + 1) * (mA + 1)) S := by
  unfold dispatcherSteps4
  exact dispatcherBudget_absorb hsum hC

/-- 代入三相已交的闭式步数（初始化 `|x|+1+N`、5′ `11n`、写回 `2|pack t|+4`；转写 `T` 待定）。 -/
theorem dispatcherSteps4_concrete {m B : ℕ} (x : List Bool) (N T n : ℕ)
    (t : List InterpBSeg2c.G10) :
    dispatcherSteps4 (x.length + 1 + N) T n
        (2 * (InterpBSeg2c.pack (m := m) (B := B) t).length + 4)
      = (x.length + 1 + N) + T + 11 * n
          + (2 * (InterpBSeg2c.pack (m := m) (B := B) t).length + 4) := by
  unfold dispatcherSteps4 dispatcherSteps
  omega

/-! ## §5 总装义务：`Fin 4` 派发器只剩**一条**缺口 -/

/-- **`Fin 4` 派发器总装义务**：四条腿全闭合（槽 1 的出边与槽 0 是同一规格的两半，计入槽 0）。 -/
def AssemblyObligation4 : Prop :=
  RouteInitTranscribe4 ∧ StepSelfRoute4 ∧ RouteStepWrite4 ∧ WriteEndRoute4

/-- **`Fin 4` 派发层剩余缺口**：仅转写机一条。 -/
def Dispatcher4Gap : Prop :=
  RouteInitTranscribe4

/-- **主定理**：`assemblyObligation4` **等价于**「仅转写机这一条缺口成立」。
⇒ 5′ 自环、5′→6′、6′→终态**三条已交付**，不再计入剩余工作量。 -/
theorem assemblyObligation4_iff_gap :
    AssemblyObligation4 ↔ Dispatcher4Gap := by
  unfold AssemblyObligation4 Dispatcher4Gap
  constructor
  · rintro ⟨a, _, _, _⟩; exact a
  · intro a
    exact ⟨a, stepSelfRoute4_holds, routeStepWrite4_holds, writeEndRoute4_holds⟩

/-- 缺口一填，总装义务即成立。 -/
theorem assemblyObligation4_of_gap (h : Dispatcher4Gap) : AssemblyObligation4 :=
  assemblyObligation4_iff_gap.mpr h

/-- **三条已交付腿的合取本身就成立**（真证，不依赖缺口）。 -/
theorem three_legs_closed : StepSelfRoute4 ∧ RouteStepWrite4 ∧ WriteEndRoute4 :=
  ⟨stepSelfRoute4_holds, routeStepWrite4_holds, writeEndRoute4_holds⟩

/-- 规模口径：四条腿里三条真证 ⇒ 剩余恰是 `RouteInitTranscribe4`。 -/
theorem assemblyObligation4_size :
    (RouteInitTranscribe4 ∧ StepSelfRoute4 ∧ RouteStepWrite4 ∧ WriteEndRoute4)
      ↔ RouteInitTranscribe4 :=
  assemblyObligation4_iff_gap

/-- **标准派发器实例**：4.5′ 槽的出边与 4′ 槽填**同一条**转写规格（`Fin 4` 上这两格是同一件事），
三条已交付腿用真证填。`dispatcher4Canonical.closed` 于是与缺口等价。 -/
def dispatcher4Canonical : Dispatcher4 where
  initToTrans := RouteInitTranscribe4
  transToStep := RouteInitTranscribe4
  stepSelf := StepSelfRoute4
  stepToWrite := RouteStepWrite4
  writeToEnd := WriteEndRoute4

/-- **标准派发器的闭合 ⇔ 转写机这一条缺口**。 -/
theorem dispatcher4Canonical_closed_iff :
    dispatcher4Canonical.closed ↔ Dispatcher4Gap := by
  unfold Dispatcher4.closed Dispatcher4Gap
  constructor
  · rintro ⟨a, -, -, -, -⟩; exact a
  · intro a
    exact ⟨a, a, stepSelfRoute4_holds, routeStepWrite4_holds, writeEndRoute4_holds⟩

/-- 标准派发器的槽位表就是四相位（与 `slotPhase` 一致）。 -/
theorem dispatcher4Canonical_slots :
    (List.map slotPhase [0, 1, 2, 3]) = [Phase.init, Phase.transcribe, Phase.step, Phase.write] := by
  simp [slotPhase]

end InterpBDispatchFin4
end PvsNP

#print axioms PvsNP.InterpBDispatchFin4.slotPhase_slotIndex
#print axioms PvsNP.InterpBDispatchFin4.slotIndex_slotPhase
#print axioms PvsNP.InterpBDispatchFin4.slotPhase_bijective
#print axioms PvsNP.InterpBDispatchFin4.slotPhase_chainOK
#print axioms PvsNP.InterpBDispatchFin4.slotPhase_self_iff
#print axioms PvsNP.InterpBDispatchFin4.stepSelfRoute4_holds
#print axioms PvsNP.InterpBDispatchFin4.routeStepWrite4_holds
#print axioms PvsNP.InterpBDispatchFin4.writeEndRoute4_holds
#print axioms PvsNP.InterpBDispatchFin4.dispatcherSteps4_closed
#print axioms PvsNP.InterpBDispatchFin4.dispatcherBudget4_absorb
#print axioms PvsNP.InterpBDispatchFin4.assemblyObligation4_iff_gap
#print axioms PvsNP.InterpBDispatchFin4.Dispatcher4.legsAt_total
#print axioms PvsNP.InterpBDispatchFin4.dispatcher4Canonical_closed_iff
