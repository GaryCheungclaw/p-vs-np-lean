# L192 · δ 的初始化相（4′ 相）：`PvsNP/InterpBMachineInit.lean`

新文件，**未改任何已存在 `.lean`**（含 lakefile）。gate：
`lake env lean PvsNP/InterpBMachineInit.lean` → **EXIT=0**，零 `sorry` / 零 `admit`。
公理表（`#print axioms`，19 条）全部 ⊆ `{propext, Classical.choice, Quot.sound}`，**无 `sorryAx`**。

本文件 587 行（比预算 200–400 行多，主要是逐字等式 + 文档；无冗余定理）。

---

## 0. 交付清单（每条都是真定理）

| 名字 | 内容 | 步数 |
|---|---|---|
| `initPhaseTM` | 初始化相机器：**三相同一台机**（右扫 / 写分隔 / 写计数），`δ` 按「当前态 + 是否空白」分派 | — |
| `initPhase_init` | `s.init x = encCfg p (M.oinit x).cfg`（逐字，**复用 L189 `initTM_init`**，未改它） | 0 |
| `step_scan_{cons,nil}` / `step_seam` / `step_cnt_nil` | 四个相内单步的**逐字等式** | 1 |
| `scan_run` | 右扫真走带：`|R|+1` 步把右带整段扛到左栈、头落空白 | `|R|+1` |
| `scan_state_inv` | 扫描相 `t ≤ |R|+1` 步内状态恒 `scanState`（**`|R|+1` 是精确的**） | — |
| `cnt_run_nil` | 计数相 `N` 步写下 `N` 个一元标记（右带空、头恒空白） | `N` |
| `initPhase_run_scan` | `run |x| (init x) = ⟨scan相, 输入编码反读, 空白, []⟩` | `|x|` |
| `initPhase_run_seam` | `run (|x|+1) = ⟨计数相, 分隔 :: 输入编码反读, 空白, []⟩` | `|x|+1` |
| **`initPhase_run`** | **`run (|x|+1+N) (init x) = entryTape …`（逐字，不是 `≤`）** | **`|x|+1+N`** |
| **`initPhase_noHalt`** | 整段 `|x|+1+N` 步内**不停机**（状态恒为两相态之一，二者 ∉ `{acc,rej}`） | — |
| `entryTape_space` | 入口空间**精确** `= |x| + N + 2` | — |
| `entryOfCfg_space` | 入口空间（按编码配置）**精确** `= c.space + N + 2`（三区常数开销 2 格） | — |
| `entryOfCfg_readout` | 读带分解：`外层编码 ‖ 分隔 ‖ N 个计数 ‖ 空白`（`glueCfg` 口径的读带版） | — |
| `entryTape_cons_eq` | 非空输入时 `entryTape = entryOfCfg (M.oinit x).cfg`（两个表述对接） | — |
| **`InitPhaseLanded`** + `initPhaseLanded_holds` | **Residual 的初始化相部分精确收窄 + 真证** | — |

## 1. 入口形状（"单步相要求的入口形状"在这里的定义）

L190 §2 说三区并排：外层区 / 内层区 / 应答区，标记隔开。本卡把**初始化相交出的那一刻**
钉成 `entryTape`（= `IsStepEntry` 的四个分量）：

```
state = ctrlState ⟨0,·⟩                 -- 控制态「计数相」，不是接受/拒绝
left  = replicate N (markEmbed cnt)     -- N 个一元计数标记（最近者在前）
        ++ markEmbed sep :: (encCells (x.map M.inp)).reverse
head  = symEmbed M.blank                -- 头在最右空白
right = []
```

读带层（`entryOfCfg_readout`）= `外层编码 ‖ 分隔 ‖ N 个计数 ‖ 空白`。
空间 `= |x| + N + 2`（= `c.space + N + 2`，与 L190 §2 的「三段长 + 2 格」逐字一致）。

⚠️ **明确口径**：入口把**头钉在最右空白**，初始化相**不回走到外层读头位置**。
回走（左扫 `|c.right|+1+N` 格）留给 5′ 相：它不花空间（`space` 只算已写格），
步数被 `budget_absorb`（L190 §3 理由 3）无条件吸收。这不是缺口，是**相位切分口径**。

## 2. 唯一的额外假设：`hinp : ∀ b, M.inp b ≠ M.blank`

`δ` 按「态 + 是否空白」分派：扫描相一踩到空白就写分隔、转计数相。若某输入符号恰好
等于空白，扫描相会在**错误的格子**上触发分隔分支。所以初始化相要求被模拟机的输入
字母表不碰空白。这是「输入格与带尾空白可区分」的最小诚实前提（标准 TM 都满足）。
**接口 `InlineSimSpecB_weak` 没有这条假设** ⇒ 5′ 相收口时要处理它：
要么给被模拟机加 `hinp`（多数 TM 构造满足），要么在 δ 里加一个「先右扫一遍数长度」
的预处理相。本卡选择前者并写清楚。

## 3. `Residual` 的初始化相部分：**精确收窄 + 兑现**（任务第 3 条）

```lean
def InitPhaseLanded : Prop :=
  ∀ (k m P ki ctrl B : ℕ) (hC2 : 1 < ctrl) (M : OTM (Fin k) (Fin m)) (p : Fin P) (sep cnt : Fin B),
    (∀ b, M.toTM.inp b ≠ M.toTM.blank) →
    ∃ qcnt : Fin ctrl, ∃ s : TM (Q k P ki ctrl) (G m B),
      s.start = outerState p M.toTM.start        -- 起点就是外层起始态（不是「随便一台机」）
        ∧ ∀ x N, IsStepEntry … (s.run (x.length + 1 + N) (s.init x))
```

`initPhaseLanded_holds` **真证**（不是 `sorry` 占位）。它比 L189 的 `Seg1InitPending` 强：

| | `Seg1InitPending`（L189，已证） | `InitPhaseLanded`（本卡，已证） |
|---|---|---|
| 终点 | `encCfg p (M.oinit x).cfg`（编码初态） | **入口形状**（外层区 ‖ 分隔 ‖ N 个计数） |
| 步数 | `≤ 4(|x|+1)`（可取 0 ⇒ 无约束力） | **闭式 `|x|+1+N`**（含预算 `N`，有约束力） |
| 真的走带 | ❌（`δ := stay`） | ✅（右扫 + 分隔 + 计数，全真 `run` 等式） |
| 预算计数器 | ❌（写成 `Seg1CounterLandPending`，未证） | ✅（`N` 个 `markEmbed cnt` 落带） |
| 不停机 | 不要求 | ✅ `initPhase_noHalt` |
| 空间 | `= E`（白拿） | **精确 `= |x|+N+2`** |

⚠️ **仍不满足 L189 §6 的 `Seg1CounterLandPending`**：那条要求 `s` **不依赖相位 `p`**；
本卡的 `s.start = outerState p M.start` 依赖 `p`（相位必须进状态，这是 `stateCount` 的设计）。
所以「一台机服务所有相位」这条更强的目标**仍未做**——但它**不是接口前提**
（接口只谈单台 `s.M`）。NOTES 记清楚，免得下次又当缺口。

⇒ `Residual` 的三件里，初始化相这件**已从「缺口」降为「已证（强版）」**；
剩下的是 5′ `Seg2MachinePending` 与 6′ `Seg3AssemblePending`。

## 4. 步数/空间账（不给 5′ 添新账）

- 步数：`|x| + 1 + N`（三段：`|x|` 右扫 + `1` 分隔 + `N` 计数），全闭式。
- 空间：**精确等式** `|x| + N + 2`（`entryTape_space`）与 `c.space + N + 2`
  （`entryOfCfg_space`）。与 L190 `glueCfg_space` 的「三段长 + 2」逐字一致。
- 不重证 `interp_space_poly` / `peak_space_poly_slack` / `budget_absorb`（L190 §6 的嘱咐）。

## 5. 踩的坑（留档）

1. **`TM.init` 在 cons 上不是 `rfl`**：`init` 用 `bs.map (fun b => symEmbed (inp b))`，
   目标是 `encCells (bs.map inp)` = 复合 `List.map`，需要 `List.map_map`
   ⇒ 专门写 `initPhase_init_cons`（`simp [TM.init, initPhaseTM, encCells, List.map_map]`）。
2. **`simp only [TM.step, if_neg hnh, initPhaseTM, …]` 会失配**：`initPhaseTM` 一展开，
   `halted` 里的结构字面量就与 `hnh` 的 LHS 不同形 ⇒ 先 `rw [TM.step, if_neg hnh]`，
   再单独证 `hδ : δ sScan a = (sScan, a, right)`（`simp [initPhaseTM, ha]`），`rw [hδ]`，`rfl`。
3. **`if_pos rfl` 之后剩 `if True`**：`simp only` 里别指望 `if_pos` 吃掉 `if True`；
   显式给出 `hδ` 更稳。
4. **`scan_state_inv` 的界是 `|R|+1` 不是 `|R|`**：第 `|R|+1` 步踩在带尾空白上，
   这一步**还没**触发分隔分支，状态仍是扫描相。（初版写 `|R|` 导致 cons 分支差一格。）
5. **`replicate` 的 cons/append 交换**：Lean 这版 `List.replicate_succ : replicate (n+1) a = a :: replicate n a`
   （cons 形式），所以 `cnt_run_nil` 的归纳要过一手
   `cons_replicate_app : a :: (replicate n a ++ L) = replicate n a ++ (a :: L)`。
6. **`TM.run_add` 的 `M` 是自动隐参**：`rw [TM.run_add x.length 1]` 会让 `M := x.length`；
   要 `rw [TM.run_add (M := initPhaseTM …) …]`。
7. **`initPhaseTM (B := B) …` 报「Invalid argument name B」**：`B` 是隐参但名字不可用
   ⇒ 直接省掉（`B` 从 `sep : Fin B` 推断）。
8. **`entryTape` 不能挂在 `p` 上**：它其实**不用** `p`（初始化相只是扫入 + 落计数）；
   挂 `p` 会在 `variable` 顺序上出歧义 ⇒ `entryTape (M := M) x N sep cnt qcnt`。
9. **空输入的单列口径**：`x = []` 时 `(M.oinit []).cfg` 的头就是空白，`entryOfCfg`（按配置）
   与 `entryTape`（按输入）差一格；所以主等式按 `entryTape` 陈述（**逐字、统一**），
   按配置的表述只在非空输入上成立（`entryTape_cons_eq`）。

## 6. 给 5′ 的交接（最短路径续）

1. 5′ 的入口 = 本卡 `InitPhaseLanded` 的终点（`IsStepEntry`）：**状态已就位、计数区已落带、头在最右空白**。
   5′ 第一件事就是「左扫回外层读头 ⇒ 读一格 ⇒ 算 `M.δ`」，空间不动。
2. 5′ 需要处理 §2 的 `hinp`（要么给被模拟机加，要么加一个「先数长度」的预处理相）。
3. 空间/步数**不要重证**：`entryTape_space` + L190 的 `budget_absorb` / `configCount_mono`。
4. `Seg1CounterLandPending`（不依赖 `p` 的那条）仍空着，但它**不是接口前提**，别被它挡路。
