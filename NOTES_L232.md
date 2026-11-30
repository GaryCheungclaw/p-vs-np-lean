# L232 · `Fin 4` 上的相位派发器（4′ → 4.5′ → 5′ → 6′）+ 总装义务重算

**文件**：`PvsNP/InterpBDispatchFin4.lean`（新，不改任何已存在 `.lean`）
**namespace**：`PvsNP.InterpBDispatchFin4`
**gate**：`lake env lean PvsNP/InterpBDispatchFin4.lean` → `EXIT=0`，零 `sorry`/`admit`
**公理**：全部 ⊆ `{propext, Classical.choice, Quot.sound}`（`routeStepWrite4_holds` 只吃 `propext, Quot.sound`）

## 做了什么

| 部分 | 名字 | 内容 |
|---|---|---|
| §1 槽位 | `slotPhase` / `slotIndex` | `Fin 4 → Phase` 四槽位：0=4′ init、1=4.5′ transcribe、2=5′ step、3=6′ write |
| | `slotPhase_slotIndex` / `slotIndex_slotPhase` / `slotPhase_bijective` | 互逆 ⇒ **双射**（四槽、无空槽、无重复） |
| | `slotPhase_chainOK` | 派发顺序 `[init,transcribe,step,write]` 是合法 `ChainOK` |
| | `slotPhase_self_iff` | **自环只在槽 2（5′）**：`phaseStep (slotPhase i) (slotPhase i) ↔ i = 2` |
| | `slotPhase_write_none` | 6′ 末槽无出边 |
| §2 派发器 | `Dispatcher4` | 四槽五个 `Prop` 出边（`initToTrans/transToStep/stepSelf/stepToWrite/writeToEnd`） |
| | `Dispatcher4.legsAt` + `legsAt_zero/one/two/three/total` | 槽→出边表；**5′ 槽是唯一有两条出边的槽**；总数 5 |
| | `Dispatcher4.closed` / `closed_iff` | 五条出边合取 |
| §3 路由 | `StepSelfRoute4` / `stepSelfRoute4_holds` | **真证**：`11` 步落回同形状入口（L231 `bs4_stepPhase_run` + `bs4_stepPhaseOut_eq_in`） |
| | `RouteStepWrite4` / `routeStepWrite4_holds` | **真证**：`11` 步落地 + 相位 `r0` + **存在 Fin 4 源格串使 `blockCode` 像 = `wmL·pack t·wmR`**（L231 `f4_step_to_write_run`） |
| | `WriteEndRoute4` / `writeEndRoute4_holds` | **真证**：L208 `WriteTerminalRoute`（`rfl` 级） |
| | `RouteInitTranscribe4` / `routeInitTranscribe4_iff_spec` | **未交付**：别名 = L208 `RouteInitTranscribe` = `InterpBEntryBridge.TranscribeSpec`（`Iff.rfl`） |
| §4 步数 | `dispatcherSteps4`（= `dispatcherSteps`，同一函数） | `dispatcherSteps4_eq`（`rfl`）/ `_closed` / `_uses_11` / `_le_of_bounds` / `dispatcherBudget4_absorb`（引 `budget_absorb`）/ `_concrete` |
| §5 总装 | `AssemblyObligation4` / `Dispatcher4Gap` | 四条腿 ∧ ⇔ **仅 `RouteInitTranscribe4`**（`assemblyObligation4_iff_gap`） |
| | `three_legs_closed` | 三条已交付腿的合取**无条件成立** |
| | `dispatcher4Canonical` / `dispatcher4Canonical_closed_iff` | 标准派发器：`closed ↔ 缺口 ⇔ 转写机` |
| | `dispatcher4Canonical_slots` | 槽位表 = 四相位（与 `slotPhase` 一致） |

## 与 L208 `DispatcherGap` 的差别（诚实边界）

* L208 缺口 **2 条**：`RouteInitTranscribe`（转写机）+ `RouteStepWrite`（`Option Bool` 格上
  `lift5 ∘ stepPhaseOut = writePhaseIn` 的整带等式）。
* 本卡 **`Fin 4` 派发器缺口 1 条**：只剩转写机。理由：
  1. `Fin 4` 的 5′ 就是 `blockSim4`，出口由 `bz4` **构造**（`bs4_stepPhaseOut_eq_in`），
     不需要 `lift5` 等式；
  2. 进 6′ 只需要「带形可路由」——即**存在**源格串其 `blockCode` 像 = `wmL·pack t·wmR`，
     L228 `routeStepWrite_block_nil` **无条件**给出，本卡 `RouteStepWrite4` 真证。
* **不声称**的：① 6′ 写回机自己的 `run`（L205 负责）；② L208 原版 `RouteStepWrite`；
  ③ 转写机存在性（`TranscribeSpec`，L206 在跑）。
* 4′→4.5′→5′ 在 `Fin 4` 上**不是 `rfl`**：5′ 入口是 `bz4 M e c`（由内层配置构造，含 `e : Γ → Blk4f`
  的块编码），所以「转写机出口恰是块编码带」本身就是转写规格内容，与 L208 那条同规格 ⇒ 用 `def` 别名，不另立。

## 环境坑（沿用）

* `namespace PvsNP` 内非限定 `simCells` / `pack` 会解析到数值版 ⇒ 本文件一律 `InterpBSeg2c.pack`、
  `PvsNP.BlockSim4Wire.blockCode`、`PvsNP.InterpBMachineWrite.wmL/wmR` 全限定。
* `MulVarBlockSim4Run.olean` 未预编，先 `lake env lean -o .lake/build/lib/lean/PvsNP/MulVarBlockSim4Run.olean …`（`EXIT=0`）。
