# L194 · 「待消 Prop / Residual」全量清单（真值盘点 + 修正版接口统一）

> 本卡只**新增** `PvsNP/InterpBPendingFix.lean` 与本清单，**未改任何已存在 `.lean`**。
> gate：`lake env lean PvsNP/InterpBPendingFix.lean`，零 `sorry`/`admit`。

## 0. 一句话结论

现存 6 条 `def … : Prop` 形式的「缺口」里：

* **1 条为假**（`Seg1CounterLandPending`，L191 已给反例）；
* **1 条完全空洞**（`Seg3ContentRelocateSpec`：`∀ s` 而**没有任何关于 `s` 的假设**，
  取 `n = 0` 即真——L190 记作「过度规定」，实为「假设漏写」⇒ 是恒真命题，不是义务）；
* 因此 **`Seg3AssemblePending` 与 `Residual` 都是真的**，而且
  **`Residual ↔ Seg2MachinePending`**（本卡证明）；
* 2 条「真但弱」（`Seg1InitPending`、`Seg3WritebackPending`），本卡各给一条
  **可证的加强版**（步数 ≥ 1、机不随 `c`/输入定制、`start ≠ accept`）；
* 真正开放的义务只剩 `Seg2MachinePending`（整机）一条。

## 1. 盘点表（名字 / 文件 / 真值 / 修正版）

| # | 名字 | 定义位置 | 真值状态 | 修正版（本卡） |
|---|---|---|---|---|
| 1 | `Seg2MachinePending` | `InterpBSeg2Assemble.lean:245` | **开放**（真值未知，整机义务，仓库自评 1500–3000 行） | 无（它就是接口唯一硬需求） |
| 2 | `Seg1InitPending` | `InterpBSeg2Assemble.lean:257` | **真但弱**（L189 `seg1InitPending_holds`，`steps := 0`） | `Seg1InitPendingFix`（步数 ≥ 1 ∧ `M.start ≠ M.accept ⇒ s.start ≠ s.accept`，已证） |
| 3 | `Seg3WritebackPending` | `InterpBSeg2Assemble.lean:270` | **真但弱**（L187 `seg3WritebackPending_holds`，`steps = 0`，`s` 可依赖 `c`） | `Seg3WritebackFix`（`1 ≤ steps ≤ 8` ∧ 一台 `s` 管所有 `c` ∧ `start ≠ accept`，已证） |
| 4 | `Seg1CounterLandPending` | `InterpBSeg1Init.lean:270` | **假**（L191 反例 `k=m=1, P=1, ki=ctrl=0, B=1` ⇒ `stateCount = 1`，带长恒 1，`ContainsRun mark 5` 不可能） | `Seg1CounterLandPending'`（L191 已证，本卡 re-export） |
| 5 | `Seg1CounterLandPending'` | `InterpBSeg1Counter.lean:232` | **真**（L191 `seg1CounterLandPending'_holds`） | —（已是修正版） |
| 6 | `Seg3ContentRelocateSpec` | `InterpBSeg3.lean:271` | **恒真但空洞**（`∀ s` 无假设 ⇒ `n = 0` 即真；本卡 `seg3ContentRelocateSpec_vacuous`） | `Seg3ContentFix`（具体写回机 + 达 `accept` + 线性步数 + 区域内可解码，已证，非空洞） |
| 7 | `Seg3AssemblePending` | `InterpBSeg3.lean:275` | **真**（`accept=2`/`start=0` 是 `rfl`；内容那件空洞 ⇒ 整体真，本卡 `seg3AssemblePending_holds`） | 由 `Seg3WritebackFix` + `Seg3ContentFix` 取代 |
| 8 | `InitPhaseSpec` | `InterpBSeg456Sketch.lean:115` | = #2 的别名（真但弱） | 见 #2 |
| 9 | `StepPhaseSpec` | `InterpBSeg456Sketch.lean:122` | = `Seg2Machine` 的别名（开放） | 无 |
| 10 | `AnswerPhaseSpec` | `InterpBSeg456Sketch.lean:129` | = #6 的别名（空洞真） | 见 #6 |
| 11 | `Residual` | `InterpBSeg456Sketch.lean:131` | **真**（`Seg2MachinePending ∧ Seg1InitPending ∧ Seg3AssemblePending`，后两件已证 ⇒ `Residual ↔ Seg2MachinePending`，本卡证） | `Residual'`（`Seg2MachinePending ∧ Seg1InitPendingFix ∧ Seg3WritebackFix ∧ ∀m B, Seg3ContentFix m B`；`Residual ↔ Residual' ↔ Seg2MachinePending`） |

### 范围外（同名不同物，不在本卡处理）

| 名字 | 位置 | 说明 |
|---|---|---|
| `ResidualMachine (j : ℕ)` | `FinalStatement.lean:109` | 「存在一台 `TM` 在 `homeAt` 形状上跑 accept ⟺ 证书非 OTM 接受」——HFlip 设备支线的剩余义务，与段 1/3 接口无关 |
| `ResidualObligation (j : ℕ)` | `HFlipReal.lean:186` | 同上（带 `InnerOK`/`bb` 的版本），`ResidualMachine` 由它推出 |
| `PrefixSuffGap (j : ℕ)` | `PrefixSuff.lean:545` | `PrefixClosed j → ResidualMachine j` 的形状缺口，同上支线 |

## 2. 两个最关键的真值判定（细节）

### 2.1 `Seg3ContentRelocateSpec` 是**恒真命题**，不是义务

```lean
def Seg3ContentRelocateSpec (m B : ℕ) : Prop :=
  ∀ (h : 4 ≤ B) (s : TM (Fin 4) (Fin (altCount m B))) (t : List G10) (tl : …),
    ∃ n ≤ 4*(len+1), unpack (readRegion markRb (s.run n (wbIn t tl)).right) = some t
```

文档注释说「`Relocate` 作为**假设**出现（不是定理）」，但**语法上没有对 `s` 的任何假设**。
于是：

* `s.run 0 (wbIn t tl) = wbIn t tl`（`run 0` 是恒等）；
* `wbIn` 的右带 `= pack t ++ markRb :: tl`；
* `pack t` 里全是位格（`bitEmbed`，值 `m`/`m+1`），`markRb` 是标记格（值 `m+3`），
  故 `readRegion markRb (pack t ++ markRb :: tl) = pack t`（`readRegion_append`）；
* `unpack (pack t) = some t`（`unpack_pack`）。

⇒ 对**任意** `s`、`n := 0` 就成立。`Seg3ContentRelocateSpec` 因此是恒真命题，
`Seg3AssemblePending`、`Residual` 也随之真（本卡 §4–§5 真证）。**「搬运能力」这一条
约束根本没进语法**——这是 L190 说「过度规定」的真实成因：它规定的不是 `s` 该多强，
而是**忘了规定 `s`**（同时 `∃ n` 使 `n = 0` 永远是最省见证）。

### 2.2 `Seg1CounterLandPending` 是假命题（L191，re-export）

`stateCount 1 1 0 0 = 1` ⇒ 状态集 `Fin 1` 单点 ⇒ 任何机恒停 ⇒ `run = id` ⇒
带长恒 `= 1`，而 `ContainsRun mark N` 要求 `N ≤ 带长`。修正版加 `1 < stateCount` 即真。

## 3. 加强版为什么选这些约束（诚实边界）

| 原缺口 | 漏掉的约束 | 本卡加强 | 能证否 | 备注 |
|---|---|---|---|---|
| `Seg1InitPending` | `steps` 可为 `0`（`TM.init` 白送）；`s` 可已是停机态 | `1 ≤ steps`；`M.start ≠ M.accept ⇒ s.start ≠ s.accept` | ✅ 用 `initTM` + `steps := 1`（`δ = stay` ⇒ `run = id`），`outerState` 单射给 `start ≠ accept` | **仍不能**要求 `s` 不依赖 `p`：`encCfg p` 的状态寄存器随 `p` 变（`outerState p q = q + k·p`），故 `s.start` 必须随 `p` 变——这是编码的固有性质，不是缺陷 |
| `Seg3WritebackPending` | `steps = 0`；`∃ s` 在 `∀ c` **之内**（`s` 可逐 `c` 定制） | `1 ≤ steps ≤ 8`；一台 `s` 管**所有** `c`（提到 `∀ c` 外）；`start ≠ accept` | ✅ 同一台 `initTM`，`steps := 1`，`run = id`，状态判据走 `outerState` 单射 | 仍只是**状态层**：内容层由 `Seg3ContentFix`（具体机 + 达 accept + 解码）承担 |
| `Seg3ContentRelocateSpec` | 对 `s` 零假设 ⇒ 恒真 | 换成 `Seg3ContentFix`：**具体** `wbTM` 一台机、对**任意** `t` 线性步数内**达 accept** 且区域解码 `= t` | ✅ 直接由 L187 的 `writeBack_run`/`writeBack_steps_le`/`writeBack_decode` 拼出 | 真正的「把内容搬到第二个物理位置」依旧是单带 `Θ(L·n)`，**未**在本卡出现（本卡不造假定理） |

## 4. 本卡在新文件里交了哪些定理

| 定理 | 内容 |
|---|---|
| `seg1_counter_verdict` | `¬ Seg1CounterLandPending ∧ Seg1CounterLandPending'`（re-export L191） |
| `Seg1InitPendingFix` / `seg1InitPendingFix_holds` | 加强版初始化落带（≥1 步、非退化 start/accept），**真证** |
| `Seg3WritebackFix` / `seg3WritebackFix_holds` | 加强版写回状态层（1..8 步、单机管所有 `c`、非退化），**真证** |
| `seg3WritebackFix_imp_pending` | 加强版 ⇒ 原 `Seg3WritebackPending`（证明确属加强，不是绕路） |
| `Seg3ContentFix` / `seg3ContentFix_holds` | 对齐后的内容层义务（具体机、达 accept、线性、解码），**真证** |
| `bitEmbed_ne_markEmbed` / `pack_cells_ne_mark` | 位格与标记格不交（空洞性证明的零件） |
| `seg3ContentRelocateSpec_vacuous` | `Seg3ContentRelocateSpec m B` 对**所有** `m B` 成立（`n = 0`）⇒ 原 spec 恒真 |
| `seg3AssemblePending_holds` | `Seg3AssemblePending` 真 |
| `residual_iff_machine` | **`Residual ↔ Seg2MachinePending`** |
| `Residual'` / `residual'_iff_machine` / `residual_iff_residual'` | 修正版 Residual 与 `Residual` 等价，且两者都只等价于 `Seg2MachinePending` |
| `inlineWeak_of_residual'` / `spaceInterpB_of_residual'` | 修正版 Residual 照常喂下游接口 |
| `l194_summary` | 上述全部合取（一处拿全） |

## 5. 留给下一步的真缺口（不夸大）

1. `Seg2MachinePending` —— **唯一**真开放项（整机：逐位模拟 + 询问当场跑 + 相位记账 + 空间恰 `E`）。
2. 「内容搬到第二个物理位置」的单带代价 —— `Relocate` 从未被写成一个**带能力假设**的命题；
   正确写法应形如「若 `s` 在区域内保内容（`∀ n, region(s.run n cfg) = region cfg`）则解码成立」，
   或直接放弃双位置、改为「读一遍 + 原地保留」（L187 已给的就是后者）。
3. 本卡**没有**把 `Seg1CounterLandPending'` 接进 `Residual'`：计数器落带属于「整机内部记账」，
   接口只需要 `s.M`（L190 判定），强行接进来只会让 Residual 变强且无收益。
