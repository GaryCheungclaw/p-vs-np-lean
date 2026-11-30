# L152 · `In` 桥 + 编码带机器的 `Station` 契约模板（S5 的接口层）

**结论先说**

* **`In` 桥：成了。** 块编码带机器的 `Station` 入口格局**逐字就是** `bz` 编码配置，
  且（不加补白时）「头 + 右文」**恰好等于** `encList w` —— 也就是 L129 §5 要求的
  「带子 = `encList w`」这个前提的**机器级版本**。正确性定理可以直接吃它，不需要 `TM.init`。
* **`Station` 模板：给了两版。**
  (a) 通用不变量版 `station_of_inv`：只要机器有一条「排除停机态 + 对 `step` 封闭」的
      不变量，`Station.safe` **零前提**；只剩 `exit` 要证。
  (b) 块带机专用 `station_of_blockSim`：入口 `bz (padCfg entryCfg N N)`，
      `safe` 由 `blockSim_run_safe` **免证**。
* **缺口（诚实）：纯 `blockSim` 机器当不了 `Station`。** 它的 `δ` 永不产出 `Ph.halt`，
  所以**永远到不了 `accept`**（`blockSim_never_accept`），而 `Station.exit` 要求落到
  `M.accept` ⇒ `hexit` 前提对它**不可满足**（`blockSim_exit_impossible`）。

`PvsNP/MulVarInBridge.lean`（≈250 行）`lake env lean` **EXIT=0**，零 sorry / 零 admit，
公理 ⊆ `{propext}`（逐条 `#print axioms` 核过）。**未改任何已存在 `.lean`**。

## 1. 交付表

| 名字 | 内容 |
|---|---|
| `entryCfg` | `List Γ` 输入 → 配置（读头在第一个符号，左空右余；`[]` 退到 `dflt`） |
| `bz_state_eq_start` | `bz` 的状态 = `blockSim.start`（只要被模拟机在 `M.start`）|
| **`ofTap_bz`** | **`In` 桥（状态面）**：`ofTap start (tap (bz c)) = bz c` |
| `enc10_eq_blkList` | `enc10 g = [(encBlk g).c0, …]`（块编码一字未改）|
| `encList4_encBlk` | `encList4 encBlk w = encList w`（与 `MulVarBits` 同一份整带编码）|
| **`bz_entry_content`** | **`In` 桥（内容面）**：`bz` 起点「头 + 右文」`= encList (g::gs)` |
| `inv_run` | 对 `step` 封闭的不变量 ⇒ 对 `run` 封闭 |
| **`station_of_inv`** | **`Station` 模板（不变量版）**，`safe` 零前提 |
| `move_state` / `blockSim_step_state` | `move` 不改状态；`blockSim` 一步后状态 = `δ.1` |
| `blockSim_step_ph_ne` / `blockSim_run_ph_ne` | 相位 `≠ halt` 对 `step` / `run` 封闭 |
| **`blockSim_run_safe`** | **块带机 `safe` 零前提**（`accept`/`reject` 相位都是 `halt`）|
| **`station_of_blockSim`** | **编码带机 `Station` 模板**（只差 `hexit`）|
| `blockSim_never_accept` | 从 `bz` 出发的任意步数，状态 ≠ `accept` |
| **`blockSim_exit_impossible`** | 纯 `blockSim` 的 `hexit` **不可满足** |

## 2. `In` 桥的确切形状（S5 怎么用）

S5 的正确性定理**不要**写成 `TM.init x`（L129 §5：`TM.inp : Bool → Γ` 只能映射单符号，
`x` 会被铺成 `x.map inp`，不是 `encList`）。写法固定成两段：

```lean
-- 1) 输入词：w : ℕ → List ΓH（外层的 unary → ΓH 词的翻译，见缺件 A）
-- 2) Station 的入口三元组：
In n := tap (bz M encBlk (padCfg M (entryCfg M.start hz (w n)) (N n) (N n)))
-- 3) 机器起点格局（ofTap_bz 直接给出）：
ofTap (blockSim M encBlk decBlk).start (In n) = bz M encBlk (padCfg …)
```

* `entryCfg M.start hz (w n)` 是「读头在第一个符号、左边空」的**符号带入口**——
  与 `MulUEnc.startCfg` / `AddUEnc.startCfg` 的入口形状同一个约定（`[hw^p ++ …]` 在右边）。
* **不加补白**时 `bz_entry_content` 给出 `head :: right = encList w`（`w` 非空）。
  这就是「带子 = `encList w`」的机器级前提；补白 `padCfg N N` 只是在两端各接 `N` 个
  `hz` 符号（编码成 `encBlk hz = some false ×4` 的块，**不是** `none` 格），
  与 `mulU_onBlocks_run'` / `addU_onBlocks_run'` 的起点**逐字一致**。
* 所以 S5 若要「从 `List Bool` 输入」出发，仍需**上游一层翻译**把 `1^n`/`x` 变成 `w n`
  （L129 §5 说的 `In` 桥的 S5 部分）——本文件给的是**这台翻译机的落点形状**，
  不是翻译机本身。

## 3. `Station` 模板的复用条件

### 3.1 通用版 `station_of_inv`

要证 `Station M In Out p`，只需给：

1. `hblank : M.blank = none`
2. `hexit`：跑 `p n` 步落到 `M.accept`，带子是 `Out n` 的空白加宽版；
3. 一条不变量 `inv : Cfg → Prop`，满足
   * `hinit`：入口格局满足 `inv`；
   * `hstep`：`inv` 对 `M.step` 封闭；
   * `hexcl`：`inv c → c.state ≠ M.accept ∧ c.state ≠ M.reject`。

⇒ `Station.safe` **自动成立**（`j < p n` 这个界甚至用不上——`safe` 对**所有** `j` 成立）。
这就是「什么样的机器能直接满足 `Station`」的精确答案：**有停机排除不变量的机器**。

### 3.2 块带机专用版 `station_of_blockSim`

`inv := fun c => c.state.ph ≠ Ph.halt`（`blockSim` 的相位永不进 `halt`），于是：

* `hinit`：`bz` 的相位是 `Ph.r0`；
* `hstep`：`blockSim_step_ph_ne`；
* `hexcl`：`accept`/`reject` 的相位都是 `Ph.halt`（`congrArg` 直接矛盾）。

⇒ 块带机器**唯一要证的**就是 `hexit`（出口落到 `blockSim.accept` + `PaddedTape`）。
`station_of_blockSim` 就是这个形状：入口 `bz (padCfg (cIn n) N N)`，`hstart` 只要
`(cIn n).state = M.start`，`hexit` 自己给，`safe` 一律免。

## 4. 还缺什么（S5 的下一步，诚实清单）

### 缺件 A：`unary → ΓH 词` 的翻译机（真正的 `In` 桥上游）

本文件给的是**落点**（`entryCfg` + `bz`），不是把你手里的 `1^n` / `List Bool` 变成
`w n : List ΓH` 的那台机。那台机的契约建议直接写成：

```
InitStation tr (fun n => tap (bz M encBlk (padCfg M (entryCfg M.start hz (w n)) N N))) p
```

即「从 `TM.init x` 起跑，`p x` 步后带子 = 我们要喂给块带机的那种 `bz` 起点」。
`SliceFamilyFront.InitStation` 已有现成的 `.comp`，可以直接 `InitStation ▸ Station`。

### 缺件 B：可停机的 `blockSim` 变体（**落地 gadget**）——S5 的硬缺口

`blockSim_never_accept` 证明：纯 `blockSim` **永远**到不了 `accept`（`δ` 无 `halt` 分支）。
而 `Station.exit` / `Station.comp` 都要求**落到 `accept`**。所以 `mulU_onBlocks_run'` /
`addU_onBlocks_run'` 这类**落点是 `bz (padCfg endCfg i' j')`（相位 `r0`）**的段，
**不能**直接当 `Station` 用——`blockSim_exit_impossible` 说的就是这个。

两条出路（二选一，都得**新造一台机**，本文件按规矩不造）：

1. **`blockSimHalt`**：`blockSim` 加一个「落地相位」，使得从指定的落地配置
   `bz (padCfg (cOut) i' j')` 起，**恰好在第 `11*N` 步**进入 `accept`（相位 `halt`）；
   其余步数与 `blockSim` 逐字相同（复用 `blockSim` 的 `δ`，只在最后一步换相）。
   要证的新义务只有两条：
   * 前 `11*N` 步相位仍 `≠ halt`（⇒ 复用 `blockSim_run_ph_ne` 的相位账，`safe` 仍免）；
   * 第 `11*N` 步落在 `accept`（这一步就是 `hexit`）。
   有了它，`station_of_blockSim` 直接吐 `Station`。
2. **不要求 `accept` 的段契约**：另起一个 `SegContract`（出口状态可任取，只要
   `PaddedTape`），复合时不走 `TM.seq`（`seq` 要 `accept` 才切换），而走一个显式的
   「带子搬运 + 换初始态」引理。代价是复合的 `safe` 要重证一遍（不能白嫖 `Station.comp`）。

推荐 1：`blockSim` 的相位账已经全在 `MulVarBlockSim`/`MulVarBlankNorm` 里，
`blockSimHalt` 只需在 `Ph` 末尾加一个 `fin` 相位 + 两条相位引理（约 60–100 行），
`station_of_blockSim` 立刻可用，且 `safe` 仍零前提。

## 5. 复现

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/MulVarInBridge.lean                 # EXIT=0
lake env lean -o .lake/build/lib/lean/PvsNP/MulVarInBridge.olean PvsNP/MulVarInBridge.lean
```

`#print axioms`（逐条）：
`bz_entry_content` / `ofTap_bz` / `blockSim_run_safe` / `station_of_blockSim` /
`blockSim_never_accept` / `blockSim_exit_impossible` ⊆ `{propext}`；
`station_of_inv` **不依赖任何公理**。
