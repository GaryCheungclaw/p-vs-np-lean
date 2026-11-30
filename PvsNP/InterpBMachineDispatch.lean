import PvsNP.InterpBMachineInit
import PvsNP.InterpBMachineStep
import PvsNP.InterpBMachineWriteRun
import PvsNP.InterpBTranscribe
import PvsNP.InterpBTranscribeExpand
import PvsNP.InterpBEntryBridge
import PvsNP.InterpBStep1
import PvsNP.InterpBSeg456Sketch

/-!
# L208 · 整机 δ 的相位派发器：把 4′ / 4.5′ / 5′ / 6′ 四相串成一台机

**只做派发骨架，不重证任何一相。** 详见 `NOTES_L208_DISPATCH.md`。

## 这一轮的定位

L190（`NOTES_L190_SEG456.md` §2）把整机缺口收成「同一台 δ 的三个相」，L192/L196/L205 分别
交付了 4′（`initPhase_run`）、5′（`stepPhase_run`）、6′（`writePhase_run`），L206 在跑 4.5′
移位相。本文件不证任何相的内容，只做**相位派发层**的四件事：

| § | 内容 |
|---|---|
| §1 | **相位代数**：`Phase` 标签、推进关系 `phaseStep`、单调性（`tag` 不减）、**自环只在 5′**、可达链 `init → transcribe → step → write` |
| §2 | **派发器骨架** `Dispatcher`：状态 = 相位标签 × 各相状态类型（`PhaseSlot`）；4′ 首相、5′ 循环相、6′ 末相；4.5′ 槽位可为 `none` |
| §3 | **相位路由引理**：逐条把「出口」接到「下一相入口」——**已交付的三条真证**（逐字引用各相 `…_run`），**未交付的两条写成 `def … : Prop` 占位** |
| §4 | **总步数账**：`init + transcribe + 11n + write`，闭式 + `≤ 4B` 形式 + 指数预算吸收（`budget_absorb`） |
| §5 | **`assemblyObligation : Prop`** + **`assemblyObligation_iff_gap`**：总装义务 ≡ 仅剩的两条路由（其余已证） |

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`（见文件尾）；
**不改任何已存在 `.lean`**。
-/

namespace PvsNP
namespace InterpBMachineDispatch

open PvsNP.TM
open PvsNP.InterpBMachineInit (Q G)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## §1 相位代数：单调推进 + 自环只在 5′ -/

/-- 整机 δ 的四个相位标签（顺序即派发顺序）。 -/
inductive Phase where
  | init
  | transcribe
  | step
  | write
  deriving DecidableEq, Repr

/-- 相位的时间戳：`tag` 只增不减，「相位单调推进」就是「`tag` 单调」。 -/
def Phase.tag : Phase → ℕ
  | .init => 0
  | .transcribe => 1
  | .step => 2
  | .write => 3

/-- 允许的相位推进：4′→4.5′→5′→5′（**唯一自环**）→6′。 -/
def phaseStep : Phase → Phase → Prop
  | .init, .transcribe => True
  | .transcribe, .step => True
  | .step, .step => True
  | .step, .write => True
  | _, _ => False

/-- **单调推进**：任何一条允许的边都不使 `tag` 减小。 -/
theorem phaseStep_tag_le {p q : Phase} (h : phaseStep p q) : p.tag ≤ q.tag := by
  rcases p with _ | _ | _ | _ <;> rcases q with _ | _ | _ | _ <;>
    first
      | (exfalso; exact h)
      | (simp [Phase.tag])

/-- **自环只在 5′（`step`）**：这是「循环相」的精确定义（唯一允许 `p → p` 的相位）。 -/
theorem phaseStep_self_iff (p : Phase) : phaseStep p p ↔ p = Phase.step := by
  constructor
  · intro h
    rcases p with _ | _ | _ | _
    · exact absurd h (by simp [phaseStep])
    · exact absurd h (by simp [phaseStep])
    · rfl
    · exact absurd h (by simp [phaseStep])
  · intro h; subst h; simp [phaseStep]

/-- **严格推进**：不同的相位之间，边必使 `tag` 严格增大。 -/
theorem phaseStep_strict {p q : Phase} (h : phaseStep p q) (hne : p ≠ q) :
    p.tag < q.tag := by
  rcases p with _ | _ | _ | _ <;> rcases q with _ | _ | _ | _ <;>
    first
      | (exfalso; exact h)
      | (exfalso; exact hne rfl)
      | (simp [Phase.tag])

/-- 6′ 是末相：没有出边。 -/
theorem phaseStep_write_none (q : Phase) : ¬ phaseStep Phase.write q := by
  intro h
  rcases q with _ | _ | _ | _ <;> exact h

/-- 相位链（相邻对都满足 `phaseStep`）。 -/
def ChainOK : List Phase → Prop
  | [] => True
  | [_] => True
  | p :: q :: l => phaseStep p q ∧ ChainOK (q :: l)

/-- **派发顺序本身是一条合法链**：`[init, transcribe, step, write]`。 -/
theorem dispatcherOrder_chainOK :
    ChainOK [Phase.init, Phase.transcribe, Phase.step, Phase.write] := by
  simp [ChainOK, phaseStep]

/-- **可达 ⇒ `tag` 不减**（`ReflTransGen` 上的归纳）：整条派发路径的时间戳单调。 -/
theorem phaseReach_tag_le {p q : Phase} (h : Relation.ReflTransGen phaseStep p q) :
    p.tag ≤ q.tag := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ hstep ih => exact Nat.le_trans ih (phaseStep_tag_le hstep)

/-- **四相确实串得通**（4′ 能走到 6′）：派发顺序可实现，不是空表。 -/
theorem phaseReach_init_write :
    Relation.ReflTransGen phaseStep Phase.init Phase.write :=
  .tail
    (.tail
      (.tail .refl (show phaseStep Phase.init Phase.transcribe from trivial))
      (show phaseStep Phase.transcribe Phase.step from trivial))
    (show phaseStep Phase.step Phase.write from trivial)

/-! ## §2 派发器骨架：状态 = 相位标签 × 各相状态类型 -/

/-- **一个相位的契约包**：它的机器、入口参数域 `dom`、入口配置 `inCfg`、闭式步数 `steps`、
出口契约 `outP`，以及**运行等式**（真证字段，由各相 `…_run` 定理给出）。
`lands` 就是「这一相真的走到出口」，是路由与总账的接缝。 -/
structure PhaseSlot (σ α : Type) [DecidableEq σ] where
  /-- 该相的机器（4′/6′ 在外层字母表，5′ 在块字母表）。 -/
  machine : TM σ α
  /-- 入口参数域（如 `(x, N)`、被模拟配置 + 补白、`(t, L₀, a, tl)`）。 -/
  dom : Type
  /-- 入口配置。 -/
  inCfg : dom → Cfg σ α
  /-- 闭式步数。 -/
  steps : dom → ℕ
  /-- 出口契约（下一相的入口契约，或终态）。 -/
  outP : dom → Cfg σ α → Prop
  /-- **运行等式**：从入口跑 `steps d` 步必满足出口契约。 -/
  lands : ∀ d : dom, outP d (machine.run (steps d) (inCfg d))

/-- **派发器骨架**：每个相位一个槽位，挂在自己的状态/字母表类型上。

* 4′ **首相**、5′ **循环相**（`phaseStep_self_iff` 保证只有它能自环）、6′ **末相**；
* 4.5′ 槽位是 `Option`：`none` 表示相位尚未交付（当前正是此情形，见 §5 与 NOTES）。

「状态 = 相位标签 × 各相状态类型」在此结构里落实为：派发时刻由 `Phase` 选槽位，
槽位自带该相的状态类型 `σ` 与字母表 `α`。 -/
structure Dispatcher (σO αO σB αB : Type) [DecidableEq σO] [DecidableEq σB] where
  /-- 4′ 初始化相（首相）。 -/
  initPhase : PhaseSlot σO αO
  /-- 4.5′ 转写相（`none` = 未交付）。 -/
  transPhase : Option (PhaseSlot σO αO)
  /-- 5′ 单步相（循环相）。 -/
  stepPhase : PhaseSlot σB αB
  /-- 6′ 写回相（末相）。 -/
  writePhase : PhaseSlot σO αO

/-- 派发器是否**四相俱全**。 -/
def Dispatcher.complete {σO αO σB αB : Type} [DecidableEq σO] [DecidableEq σB]
    (D : Dispatcher σO αO σB αB) : Prop :=
  D.transPhase.isSome = true

/-- **当前派发器的缺口就是 4.5′ 槽位**：`complete` 等价于「4.5′ 已填」。 -/
theorem dispatcher_complete_iff {σO αO σB αB : Type} [DecidableEq σO] [DecidableEq σB]
    (D : Dispatcher σO αO σB αB) : D.complete ↔ D.transPhase.isSome = true :=
  Iff.rfl

/-! ## §3 相位路由引理

每条路由的陈述都是「**上一相的出口配置**满足**下一相的入口契约**」，证法统一为
「逐字引用该相已交的 `…_run`，再点出出口/入口是同一个表达式」。**不重证内容。**

已交付 3 条（真证）：

| 路由 | 依据 |
|---|---|
| 4.5′ → 5′ | `transcribeTape` 的**定义**就是 5′ 入口的 `lift5` 像（`InterpBTranscribe.lean:201`） |
| 5′ → 5′（自环） | `stepPhase_run` + `stepPhaseOut_eq_in`（`InterpBMachineStep.lean`） |
| 6′ → 终态 | `writePhaseOut` 的状态分量逐字是 `outerState p ans`（`InterpBMachineWrite.lean:145`） |

未交付 2 条（`def … : Prop` 占位，**不声称**成立）：

| 路由 | 缺什么 |
|---|---|
| 4′ → 4.5′ | 转写机时序整体（`InterpBEntryBridge.TranscribeSpec`，含 `qback` 移位相；L206 在跑） |
| 5′ → 6′ | `bz`/`padCfg` 的**右带分解**引理（把块机出口右带切成 `wmL·pack t·wmR·tl`） |
-/

section Routing

variable {k m P ki ctrl B : ℕ}

/-- **路由 4.5′ → 5′（真证，`rfl`）**：转写相的数据层出口 `transcribeTape` **逐字**就是
5′ 入口 `stepPhaseIn M.toTM e (cfgOfEntry M s) 0 0` 的 `lift5` 提升像。
⇒ 转写机一旦把带子做成 `transcribeTape`，它的出口**天生**就是 5′ 的合法入口。 -/
theorem route_transcribeStep (M : OTM (Fin k) (Fin m))
    (ι : Option Bool → Fin (InterpBSeg2.altCount m B)) (e : Fin m → BlockSim.Blk4)
    (qc : Fin ctrl) (s : List (Fin m)) :
    InterpBTranscribe.transcribeTape (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
        (M := M) ι e qc s
      = InterpBEntryBridge.lift5 (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
          (Fin k) (Fin m) ι qc
          (InterpBMachineStep.stepPhaseIn M.toTM e (InterpBTranscribe.cfgOfEntry M s) 0 0) :=
  rfl

/-- **路由 5′ → 5′（自环，真证）**：块机跑 `11` 步，出口**落在 5′ 的入口形状**上
（同相位的下一轮入口 `stepPhaseIn M e (M.step c) i' j'`）。
⇒ 5′ 是「入口 → 入口」的循环相，这就是循环不变量。 -/
theorem route_stepSelf {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : TM Q Γ) (e : Γ → BlockSim.Blk4) (dec : BlockSim.Blk4 → Γ)
    (hdec : ∀ g, dec (e g) = g) (c : Cfg Q Γ) (i j : ℕ)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hc : ¬ M.halted c) :
    ∃ i' j', i' ≤ i ∧ j' ≤ j ∧ i ≤ i' + 1 ∧ j ≤ j' + 1 ∧
      (BlockSim.blockSim M e dec).run 11 (InterpBMachineStep.stepPhaseIn M e c i j)
        = InterpBMachineStep.stepPhaseIn M e (M.step c) i' j' := by
  obtain ⟨i', j', h1, h2, h3, h4, hrun⟩ :=
    InterpBMachineStep.stepPhase_run M e dec hdec c i j hi hj hc
  exact ⟨i', j', h1, h2, h3, h4, by
    rw [hrun, InterpBMachineStep.stepPhaseOut_eq_in]⟩

/-- **路由 6′ → 终态（真证，`rfl`）**：写回相出口的状态分量逐字是 `outerState p ans`
（外层编码区的状态），⇒ 6′ 真的把控制权交回外层（末相无出边，与 `phaseStep_write_none` 一致）。 -/
theorem route_writeTerminal (B2 : 2 ≤ B) (p : Fin P) (ans : Fin k)
    (M : OTM (Fin k) (Fin m)) (t : List InterpBSeg2c.G10)
    (L₀ : List (Fin (InterpBSeg2.altCount m B)))
    (tl : List (Fin (InterpBSeg2.altCount m B))) :
    (InterpBMachineWrite.writePhaseOut (k := k) (m := m) (P := P) (ki := ki)
        (ctrl := ctrl) (B := B) (B2 := B2) p ans M t L₀ tl).state
      = InterpBSeg2.outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p ans :=
  rfl

end Routing

section RoutingPlaceholders

variable {k m P ki ctrl B : ℕ}

/-- **路由 4′ → 4.5′（占位，未证）**：这正是 `InterpBEntryBridge.TranscribeSpec`——
存在过渡机把 4′ 出口（`entryTape` 形状）走到 `lift5` 后的 5′ 入口，全程不停机。
它含 `qback` 移位相（L206 在跑）。**本文件不声称它成立**，只是把它挂在派发表的这一格。 -/
def RouteInitTranscribe : Prop :=
  InterpBEntryBridge.TranscribeSpec

/-- **路由 5′ → 6′（占位，未证）**：块机出口经 `lift5 ι qc` 提升后，其右带必须是
6′ 入口 `writePhaseIn` 要求的切分 `wmL · pack t · wmR · tl`（左栈/头格同理）。
缺的是 `BlockSim.bz` / `BlankNorm.padCfg` 的**右带形状分解**引理。**不声称**成立。 -/
def RouteStepWrite : Prop :=
  ∀ (k m P ki ctrl B : ℕ) (hc : 4 ≤ ctrl) (B2 : 2 ≤ B)
    (M : OTM (Fin k) (Fin m)) (e : Fin m → BlockSim.Blk4)
    (c' : Cfg (Fin k) (Fin m)) (i j : ℕ)
    (ι : Option Bool → Fin (InterpBSeg2.altCount m B)) (qc : Fin ctrl),
    ∃ (t : List InterpBSeg2c.G10) (L₀ : List (Fin (InterpBSeg2.altCount m B)))
      (a : Fin (InterpBSeg2.altCount m B)) (tl : List (Fin (InterpBSeg2.altCount m B))),
      InterpBEntryBridge.lift5 (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
          (Fin k) (Fin m) ι qc
          (InterpBMachineStep.stepPhaseOut M.toTM e c' i j)
        = InterpBMachineWrite.writePhaseIn (k := k) (m := m) (P := P) (ki := ki)
            (ctrl := ctrl) (B := B) hc B2 t L₀ a tl

end RoutingPlaceholders

/-! ## §4 总步数账：`init + transcribe + 11n + write` -/

/-- **派发器总步数**（闭式）：初始化相 + 转写相 + `11·n`（5′ 每步常数 `11`）+ 写回相。 -/
def dispatcherSteps (init trans n write : ℕ) : ℕ :=
  init + trans + 11 * n + write

/-- 闭式的另一种写法（按相位分组）。 -/
theorem dispatcherSteps_closed (i t n w : ℕ) :
    dispatcherSteps i t n w = i + t + w + 11 * n := by
  unfold dispatcherSteps; omega

/-- **各相 ≤ B ⇒ 总步数 ≤ 4B**（朴素的线性上界；`B` 取峰值预算）。 -/
theorem dispatcherSteps_le_of_bounds {i t n w B : ℕ}
    (hi : i ≤ B) (ht : t ≤ B) (hn : 11 * n ≤ B) (hw : w ≤ B) :
    dispatcherSteps i t n w ≤ 4 * B := by
  unfold dispatcherSteps; omega

/-- **指数预算吸收**（逐字引用 `InterpBStep1.budget_absorb`，不重证）：
若四相**总步数** ≤ `configCount k m S`、每步开销 `C+1` ≤ `configCount kA mA S`，
则「总步数 × 每步开销」被一台状态数 `(k+1)(kA+1)`、字母表 `4(m+1)(mA+1)` 的机器的
`configCount` 吸收——**空间界 `S` 不变**。这就是 `NOTES_L190` §3 理由 3 的派发器版本。 -/
theorem dispatcherBudget_absorb {k m kA mA S i t n w C : ℕ}
    (hsum : dispatcherSteps i t n w ≤ configCount k m S)
    (hC : C + 1 ≤ configCount kA mA S) :
    dispatcherSteps i t n w * (C + 1)
      ≤ configCount ((k + 1) * (kA + 1)) (4 * (m + 1) * (mA + 1)) S :=
  PvsNP.budget_absorb hsum hC

/-- **代入三相已交的闭式步数**（初始化 `|x|+1+N`、写回 `2·|pack t|+4`、5′ `11·n`；
转写相 `T` 为待定常数，落地后代入 `TranscribeSpec` 的 `bd`）。 -/
theorem dispatcherSteps_concrete {m B : ℕ} (x : List Bool) (N T n : ℕ)
    (t : List InterpBSeg2c.G10) :
    dispatcherSteps (x.length + 1 + N) T n
        (2 * (InterpBSeg2c.pack (m := m) (B := B) t).length + 4)
      = (x.length + 1 + N) + T + 11 * n
          + (2 * (InterpBSeg2c.pack (m := m) (B := B) t).length + 4) :=
  rfl

/-! ## §5 `assemblyObligation`：总装义务 ≡ 仅剩两条路由

派发器要拼成一台整机（`Seg2MachinePending` 的机器骨架），需要按序闭合 5 条路由。
其中 3 条**已证**（§3），2 条**未交付**（4′→4.5′、5′→6′）。
`assemblyObligation` 把 5 条写成一个合取；主定理 `assemblyObligation_iff_gap` 说明
它**等价于**「仅两条缺口成立」——即派发层的剩余工作量被精确压到那两条上。

⚠️ 诚实边界：本文件只管**相位派发层**。离 `Seg2MachinePending` 还差两笔**不属派发**的账：
a) 询问相（oracle 当场跑 `sA` 并把 `buf` 搬进内层区，`InterpBMachineOTM.otmStep_run` 已备零件）；
b) 声明空间 `= n^E+E` 的精确记账（`interp_space_poly` + `peak_space_poly_slack`）。
见 NOTES §4 的分账表。
-/

/-- **5′ 自环路由（∀ 版）**：`route_stepSelf` 的全称包装，供 `assemblyObligation` 使用。 -/
def StepSelfLoopRoute : Prop :=
  ∀ {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : TM Q Γ) (e : Γ → BlockSim.Blk4) (dec : BlockSim.Blk4 → Γ),
      (∀ g, dec (e g) = g) →
      ∀ (c : Cfg Q Γ) (i j : ℕ), 1 ≤ i → 1 ≤ j → ¬ M.halted c →
        ∃ i' j', i' ≤ i ∧ j' ≤ j ∧ i ≤ i' + 1 ∧ j ≤ j' + 1 ∧
          (BlockSim.blockSim M e dec).run 11 (InterpBMachineStep.stepPhaseIn M e c i j)
            = InterpBMachineStep.stepPhaseIn M e (M.step c) i' j'

/-- **5′ 自环路由成立**（真证：`route_stepSelf`）。 -/
theorem stepSelfLoopRoute_holds : StepSelfLoopRoute := by
  intro Q Γ _ _ M e dec hdec c i j hi hj hc
  exact route_stepSelf M e dec hdec c i j hi hj hc

/-- **4.5′ → 5′ 路由（∀ 版）**。 -/
def TranscribeStepRoute : Prop :=
  ∀ (k m P ki ctrl B : ℕ) (M : OTM (Fin k) (Fin m))
    (ι : Option Bool → Fin (InterpBSeg2.altCount m B)) (e : Fin m → BlockSim.Blk4)
    (qc : Fin ctrl) (s : List (Fin m)),
    InterpBTranscribe.transcribeTape (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
        (M := M) ι e qc s
      = InterpBEntryBridge.lift5 (k := k) (P := P) (ki := ki) (ctrl := ctrl) (B := B)
          (Fin k) (Fin m) ι qc
          (InterpBMachineStep.stepPhaseIn M.toTM e (InterpBTranscribe.cfgOfEntry M s) 0 0)

/-- **4.5′ → 5′ 路由成立**（真证：`route_transcribeStep`）。 -/
theorem transcribeStepRoute_holds : TranscribeStepRoute := by
  intro k m P ki ctrl B M ι e qc s
  exact route_transcribeStep M ι e qc s

/-- **6′ → 终态路由（∀ 版）**。 -/
def WriteTerminalRoute : Prop :=
  ∀ (k m P ki ctrl B : ℕ) (B2 : 2 ≤ B) (p : Fin P) (ans : Fin k)
    (M : OTM (Fin k) (Fin m)) (t : List InterpBSeg2c.G10)
    (L₀ : List (Fin (InterpBSeg2.altCount m B)))
    (tl : List (Fin (InterpBSeg2.altCount m B))),
    (InterpBMachineWrite.writePhaseOut (k := k) (m := m) (P := P) (ki := ki)
        (ctrl := ctrl) (B := B) (B2 := B2) p ans M t L₀ tl).state
      = InterpBSeg2.outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p ans

/-- **6′ → 终态路由成立**（真证：`route_writeTerminal`）。 -/
theorem writeTerminalRoute_holds : WriteTerminalRoute := by
  intro k m P ki ctrl B B2 p ans M t L₀ tl
  exact route_writeTerminal (B2 := B2) p ans M t L₀ tl

/-- **派发器总装义务**：五条路由全闭合。 -/
def AssemblyObligation : Prop :=
  RouteInitTranscribe ∧ TranscribeStepRoute ∧ StepSelfLoopRoute
    ∧ RouteStepWrite ∧ WriteTerminalRoute

/-- **派发层剩余缺口**：仅两条未交付路由。 -/
def DispatcherGap : Prop :=
  RouteInitTranscribe ∧ RouteStepWrite

/-- **主定理**：`assemblyObligation` **等价于**「仅两条缺口成立」。
⇒ 中间三条路由（4.5′→5′、5′→5′、6′→终态）已经交付，不再计入剩余工作量。 -/
theorem assemblyObligation_iff_gap :
    AssemblyObligation ↔ DispatcherGap := by
  unfold AssemblyObligation DispatcherGap
  constructor
  · rintro ⟨a, _, _, b, _⟩; exact ⟨a, b⟩
  · rintro ⟨a, b⟩
    exact ⟨a, transcribeStepRoute_holds, stepSelfLoopRoute_holds, b,
      writeTerminalRoute_holds⟩

/-- **缺口一填，总装义务即成立**（把两条未交付路由当假设）。 -/
theorem assemblyObligation_of_gap (h : DispatcherGap) : AssemblyObligation :=
  assemblyObligation_iff_gap.mpr h

/-- **总装义务的规模**：五条路由里三条已证 ⇒ 剩余是 `DispatcherGap`（两条）。 -/
theorem assemblyObligation_size :
    (RouteInitTranscribe ∧ TranscribeStepRoute ∧ StepSelfLoopRoute
        ∧ RouteStepWrite ∧ WriteTerminalRoute)
      ↔ (RouteInitTranscribe ∧ RouteStepWrite) :=
  assemblyObligation_iff_gap

end InterpBMachineDispatch
end PvsNP

#print axioms PvsNP.InterpBMachineDispatch.phaseStep_tag_le
#print axioms PvsNP.InterpBMachineDispatch.phaseStep_self_iff
#print axioms PvsNP.InterpBMachineDispatch.phaseStep_strict
#print axioms PvsNP.InterpBMachineDispatch.phaseReach_tag_le
#print axioms PvsNP.InterpBMachineDispatch.phaseReach_init_write
#print axioms PvsNP.InterpBMachineDispatch.dispatcherOrder_chainOK
#print axioms PvsNP.InterpBMachineDispatch.route_transcribeStep
#print axioms PvsNP.InterpBMachineDispatch.route_stepSelf
#print axioms PvsNP.InterpBMachineDispatch.route_writeTerminal
#print axioms PvsNP.InterpBMachineDispatch.dispatcherSteps_closed
#print axioms PvsNP.InterpBMachineDispatch.dispatcherSteps_le_of_bounds
#print axioms PvsNP.InterpBMachineDispatch.dispatcherBudget_absorb
#print axioms PvsNP.InterpBMachineDispatch.dispatcherSteps_concrete
#print axioms PvsNP.InterpBMachineDispatch.stepSelfLoopRoute_holds
#print axioms PvsNP.InterpBMachineDispatch.transcribeStepRoute_holds
#print axioms PvsNP.InterpBMachineDispatch.writeTerminalRoute_holds
#print axioms PvsNP.InterpBMachineDispatch.assemblyObligation_iff_gap
