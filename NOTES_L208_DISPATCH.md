# L208 · 整机 δ 的相位派发器（骨架 + 相位路由 + 总账）

文件：`PvsNP/InterpBMachineDispatch.lean`（**新文件**，~400 行；未改任何已存在 `.lean`，未改 lakefile）
Gate：`lake env lean PvsNP/InterpBMachineDispatch.lean` ⇒ **EXIT=0**，零 `sorry` / 零 `admit`
公理：17 条 `#print axioms` 全部 ⊆ `[propext, Classical.choice, Quot.sound]`（文件尾）。

本卡**只做派发层**：不重证任何一相的内容，四件事 = 相位代数 / 派发器骨架 / 路由引理 / 总账。

---

## 1. 相位代数（§1，全部真证）

| 名字 | 内容 |
|---|---|
| `Phase` | 四标签：`init`(4′) / `transcribe`(4.5′) / `step`(5′) / `write`(6′) |
| `Phase.tag` | `0/1/2/3`，**单调推进 = `tag` 单调** |
| `phaseStep` | 允许的边：4′→4.5′→5′→5′（**唯一自环**）→6′ |
| `phaseStep_tag_le` | 每条边 `tag` 不减 |
| `phaseStep_self_iff` | `phaseStep p p ↔ p = step` ⇒ **自环只在 5′**（循环相的精确刻画） |
| `phaseStep_strict` | 不同相位之间的边 `tag` **严格**增 |
| `phaseStep_write_none` | 6′ 无出边（末相） |
| `ChainOK` / `dispatcherOrder_chainOK` | 派发顺序 `[init, transcribe, step, write]` 是合法链 |
| `phaseReach_tag_le` | `ReflTransGen` 归纳：整条路径 `tag` 不减 |
| `phaseReach_init_write` | **四相真的串得通**：`init →…→ write`（派发顺序可实现） |

## 2. 派发器骨架（§2）

* `PhaseSlot σ α`：一相的契约包 = `machine` / `dom`（入口参数域）/ `inCfg` / `steps` / `outP`（出口契约）/ **`lands`（运行等式，真证字段）**。
  `lands` 就是「这一相真的走到出口」，是路由与总账的接缝。
* `Dispatcher σO αO σB αB`：四个槽位，**4′ 首相、5′ 循环相、6′ 末相**；4.5′ 槽位是 `Option`（`none` = 未交付）。
  「状态 = 相位标签 × 各相状态类型」= 派发时刻由 `Phase` 选槽位，槽位自带该相状态类型 `σ` 与字母表 `α`。
  外层相（4′/4.5′/6′）共用 `σO αO`，5′ 在块类型 `σB αB` 上（与 L196 一致）。
* `Dispatcher.complete` / `dispatcher_complete_iff`：四相俱全 ⇔ 4.5′ 槽位已填。

## 3. 相位路由引理（§3）——**5 条，3 已交 2 占位**

| 路由 | 状态 | 依据 |
|---|---|---|
| **4.5′ → 5′** | ✅ 真证（`route_transcribeStep`，`rfl`） | `transcribeTape` 的**定义**逐字 = 5′ 入口的 `lift5` 像（`InterpBTranscribe.lean:201`） |
| **5′ → 5′（自环）** | ✅ 真证（`route_stepSelf`） | `stepPhase_run` + `stepPhaseOut_eq_in`：出口 = 下一轮入口形状 |
| **6′ → 终态** | ✅ 真证（`route_writeTerminal`，`rfl`） | `writePhaseOut` 状态分量逐字 = `outerState p ans` |
| **4′ → 4.5′** | ⬜ 占位（`RouteInitTranscribe := InterpBEntryBridge.TranscribeSpec`） | 转写机时序整体（含 `qback` 移位相，L206 在跑） |
| **5′ → 6′** | ⬜ 占位（`RouteStepWrite`，`def … : Prop`，不声称） | 缺 `BlockSim.bz`/`BlankNorm.padCfg` 的**右带分解**引理（把块机出口右带切成 `wmL·pack t·wmR·tl`） |

> 「逐条列举，不重证」：三条已交路由的证明体都是**一行**（`rfl` 或 `stepPhase_run` + `rw`），
> 数学内容全在被引用的 `…_run` 定理里。

## 4. 总步数账（§4）

* `dispatcherSteps i t n w := i + t + 11*n + w`（初始化 + 转写 + 5′ 的 `11·n` + 写回）
* `dispatcherSteps_closed`：`= i + t + w + 11*n`（闭式，按相位分组）
* `dispatcherSteps_le_of_bounds`：各相 ≤ `B` ⇒ 总 ≤ `4B`（线性上界）
* **`dispatcherBudget_absorb`**：四相总步数 ≤ `configCount k m S`、每步开销 `C+1` ≤ `configCount kA mA S`
  ⇒ `总 × 每步 ≤ configCount ((k+1)(kA+1)) (4(m+1)(mA+1)) S`。**逐字引用** `InterpBStep1.budget_absorb`
  （`NOTES_L190` §3 理由 3 的派发器版本：`Θ(L·n)` 拷贝成本被指数预算吸收，空间界 `S` 不变）。
* `dispatcherSteps_concrete`：代入三相已交闭式 —— 初始化 `|x|+1+N`、写回 `2·|pack t|+4`、5′ `11·n`；
  转写相 `T` 待 L206 落地后代入 `TranscribeSpec` 的 `bd`。

## 5. 总装义务（§5）——**主定理：等价于仅剩两条路由**

```lean
def AssemblyObligation : Prop :=
  RouteInitTranscribe ∧ TranscribeStepRoute ∧ StepSelfLoopRoute ∧ RouteStepWrite ∧ WriteTerminalRoute
def DispatcherGap : Prop := RouteInitTranscribe ∧ RouteStepWrite

theorem assemblyObligation_iff_gap : AssemblyObligation ↔ DispatcherGap   -- 真证
```

⇒ **派发层的剩余工作量被精确压到 `DispatcherGap` 那两条**（4′→4.5′、5′→6′）；
中间三条（4.5′→5′、5′→5′、6′→终态）已交，不再计入。

### 逐条核对：「派发器能拼成 `Seg2MachinePending` 还需哪几条」

| # | 条目 | 状态 |
|---|---|---|
| 1 | 4′ 初始化相 `initPhase_run`（`\|x\|+1+N` 步 → `entryTape`） | ✅ L192（`InitPhaseLanded` 已证） |
| 2 | 4.5′ 转写相：数据层 `transcribeTape` + `O(L²)` 成本 | ✅ L200（`TranscribeObligation` 是唯一运行义务） |
| 3 | 4.5′ 转写相：**时序机**（含 `qback` 移位） | ⬜ **L206 在跑**（`RouteInitTranscribe` 占位） |
| 4 | 5′ 单步相 `stepPhase_run`（11 步）/ `stepPhase_run_many` | ✅ L196 |
| 5 | 5′ → 5′ 自环路由 | ✅ 本卡 `route_stepSelf` |
| 6 | 5′ → 6′ 右带切分（`bz` 形状） | ⬜ 本卡 `RouteStepWrite` 占位 |
| 7 | 6′ 写回相 `writePhase_run`（`2\|pack t\|+4` 步） | ✅ L205 |
| 8 | 6′ → 终态（`outerState p ans`） | ✅ 本卡 `route_writeTerminal` |
| 9 | **询问相**：oracle 当场跑 `sA`、`buf` 搬进内层区 | 零件已备（`InterpBMachineOTM.otmStep_run` / `otmGlue_space`），**未拼进派发表** |
| 10 | **声明空间** `= n^E+E` 的精确记账 | 账已备（`interp_space_poly` + `peak_space_poly_slack` + 本卡 `dispatcherBudget_absorb`），**未接进整机 `space` 等式** |

⇒ 9、10 **不属于相位派发**（是整机 δ 的另两笔账，见 `NOTES_L190` §1 的 ⑤/⑧）；
派发层只剩 3、6 两条（= `DispatcherGap`）。

## 6. 判定（明确结论）

> **派发层已闭合到「两条路由」**：4.5′→5′ 是定义级直通（`rfl`），5′ 是唯一的自环相（`phaseStep_self_iff`），
> 6′ 交回 `outerState`（末相无出边）；总账 `init + transcribe + 11n + write` 可闭式写、被 `budget_absorb` 吸收。
> **缺的两条都不是数学障碍**：3 = 工程量（L206 在跑），6 = 一条 `bz` 右带分解引理（纯结构，预计 ≤ 200 行）。

## 7. 下一步（给 L209+）

1. **先做第 6 条**（5′→6′ 右带切分）：不依赖 L206，纯 `BlockSim.bz`/`padCfg` 的结构引理，
   把 `RouteStepWrite` 从 `def … : Prop` 变成定理 ⇒ `dispatcherGap` 只剩 4′→4.5′。
2. L206 的 `qback` 移位相落地后，`RouteInitTranscribe` 直接由 `TranscribeSpec` 兑现；
   届时 `assemblyObligation_iff_gap` 两边全真 ⇒ `AssemblyObligation` 成立。
3. 再往上才接 9（询问相）/ 10（空间账）；两者都是 `Seg2MachinePending` 的剩余，**别**混进派发层。

## 8. 这一轮踩的坑

1. `writePhaseIn` 的签名里 `hc : 4 ≤ ctrl` 是**隐式位置**（body 用了 `q3 ... hc`，section 变量前置），
   按 `writePhaseIn B2 ...` 调用会报「expected `4 ≤ ctrl`」⇒ 要 `writePhaseIn (hc := hc) (B2 := B2) ...`。
2. `autoImplicit false` 下，§4 的 `dispatcherSteps_concrete` 用了 `pack (m := m) (B := B)` 却没在
   该定理的 binder 里声明 `m B`（它们在 §3 的 `section Routing` 里，已 `end`）⇒ 必须显式 `{m B : ℕ}`。
3. `rcases p with _ | _ | _ | _ <;> first | (exfalso; exact h) | (simp [Phase.tag])` 是证有限相位单调性的
   最短路线：不可能分支里 `h : False` 由第一支关掉，可能分支 `simp` 关掉具体 `n ≤ m`。别硬丢给 `omega`
   （`Phase.tag` 是 `match` 定义，`omega` 不展开）。
4. 缺 olean：`InterpBMachineWriteRun` / `InterpBTranscribeExpand` 之前没编过 ⇒ 先
   `lake env lean -o .lake/build/lib/lean/PvsNP/<M>.olean PvsNP/<M>.lean` 各编一次（EXIT=0 后再 gate 主文件）。

## 9. 记账

- 新文件 1 个（`PvsNP/InterpBMachineDispatch.lean`）＋ 本 NOTES。
- 零 `sorry` / 零 `admit` / 零假定理；17 条 `#print axioms` 全部 ⊆ 允许集。
- 未改任何已有 `.lean`；未跑 `lake build`（只 `lake env lean` 单文件 + 两个 `-o` 补 olean）。
