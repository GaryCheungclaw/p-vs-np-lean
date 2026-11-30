# NOTES L220 · 5′ 源字母表扩展：`Option Bool` → 4 符号（判定卡）

> 任务：**只做判定**，不动已交付机器。产出 = 影响面清单 + 最小路径 + 一句话结论。
> 新文件：`PvsNP/InterpBAlphabetWiden.lean`（6 条引理，零 sorry/零 admit，公理 ⊆ {propext, Classical.choice, Quot.sound}）。
> 基线：L218 `37c8914`。

---

## 0. 一句话结论（先看这个）

**推荐候选 ①：把 `BlockSim` 的**带字母表**从写死的 `Option Bool` 泛化成参数 `G`（用 `G := Fin 4` 实例化），
`ι` 退化成 `id`，带形 `wmL :: pack t ++ wmR :: tl` 由构造直接成立。
改 3–4 个文件（**全是新并行副本 + 机械转写**，不动任何已存在 `.lean`），重证 ~40 条但全是逐字转写，
**已证的 11 步结构不失效**（`stepPhase_run` / `bz_moveL/R/S` 只依赖 `dec∘e = id` 与 δ 形状，与格类型无关）。
预算 **5–7 卡**。**

候选 ②（保留 3 符号、标记挪到位置/双格编码）和 ③（5′ 外再包一层）都**不是"另一条可能"，而是更贵的死路或等价更贵**，见 §3。

---

## 1. 接口核查：扩字母表**不会**破接口 ✅

| 事实 | 位置 | 结论 |
|---|---|---|
| `structure SpaceDecider where k m : ℕ; M : TM (Fin k) (Fin m); d : ℕ` | `PvsNP/SpaceSim.lean:77` | **`m` 是结构体字段，自由**（不是外生常量） |
| `InlineSimSpecB_weak := ∀ k m (M : OTM (Fin k) (Fin m)) …, ∃ s : SpaceDecider, …` | `PvsNP/InterpBSlack.lean:114` | 见证 `s` 只被"存在"，**`s.m` 完全不受约束** |
| `∃ s : SpaceDecider, s.k = k ∧ s.m = m ∧ s.d = d ∧ HEq s.M M` / `… ∧ s.m = altCount m B ∧ …` | `PvsNP/InterpBTranscribeFeasibility.lean:109,120` | 仓库**已经**在"随便挑 `s.m`"了（L211），扩字母表 = 挑更大的 `s.m` |
| `TranscribeSpec` 对 `ι` 与 `tr` 全称/存在量化，**不涉及 `s.m`** | `PvsNP/InterpBEntryBridge.lean:301` | 4′→5′ 过渡机的字母表是 `Fin (altCount m B)`，与 `s.m` 无关 |

⇒ **接口无约束，扩 5′ 源字母表纯属内部实现选择，不破任何已证接口。**
（L211 的 `escape_wide_state` / `pspace_state_free` 已把"扩字母表/状态不破接口"证过一遍，这里只复核。）

**本卡新增（钉死"4 恰好够"）**：`PvsNP/InterpBAlphabetWiden.lean`
- `four_le_altCount (m,B ≥ 1) : 4 ≤ altCount m B` —— 目标字母表装得下 4 个符号；
- `four_marker_vals : (bitEmbed false / true / wmL / wmR).val = m / m+1 / m+2 / m+3` —— 四个必需值两两互异；
- `not_surj_of_card_lt : |α| < 4 ⇒ 任何 ι 的像覆盖不了 4 个互异值`（L218 的**抽象一般化**，不绑 `Option Bool`）；
- `no_injective_fin_four_optionBool` / `exists_injective_fin_four` / `widen_verdict` —— **3 不行 ∧ 4 可行，下界恰为 4**。

---

## 2. 影响面清单（逐文件分类）

两类：**(T) 带字母表 = `Option Bool` 写死（承重）** vs **(I) 只把 `Option Bool` 当 `ι` 的定义域/接口（表面）**。

| 文件 | 行数 | `Option Bool` 出现 | 类型 | 说明 |
|---|---|---|---|---|
| `MulVarBlockSim.lean` | 475 | 20+（`Blk4` 四格、`BState` 三个 buffer、`blockSim.blank=none`、`inp=some`、`encList4/encLeft4`、`bz_moveL/R/S` 的 `{a w : Option Bool}`） | **T（核心）** | 5′ 机器的**定义所在**。这是唯一必须真正泛化的地方 |
| `MulVarBlankNorm.lean` | 254 | `padCfg` 两侧都用 `M.blank`（`Γ` 侧符号，编码后成格） | **T** | 边界补白；需 `padCfgLR`（左右不同 pad 符号）见 §4 |
| `MulVarBlockFin.lean` | 306 | 沿用 `BState Q Γ`（格仍是 `Option Bool`），只加 `δ` 落地分支 | **T** | 若 5′ 落地走 `blockSimFin`，同样要 G 版 |
| `InterpBMachineStep.lean` | 288 | 3 处：`stepPhaseIn/Out : Cfg (BState Q Γ) (Option Bool)`、`stepPhase_run` 的 `c0` | **T** | 5′ 单步相（22 条定理）；`stepPhase_run` 是 11 步结构本体 |
| `InterpBTranscribe.lean` | 365 | 14 处：`expandCells : … → List (Option Bool)`、`transcribeTape`、`iota` | **I→T 边界** | 4′→5′ 转写的**出口带**是 5′ 入口 ⇒ 出口格类型随 5′ 一起变成 G（14 条定理跟着转写） |
| `InterpBMachineDispatch.lean` | 415 | 3 处：`RouteStepWrite` 里的 `ι : Option Bool → Fin (altCount)` | **I** | 只改陈述里的 `ι` 域类型（Option Bool → G），证明不动 |
| `InterpBRouteStepWrite.lean` | 273 | 2 处（`ι` 域 + 具体 `ι0`） | **I** | 同上；`ι0` 换成 G 上的具体嵌入 |
| `InterpBTranscribeWide.lean` | 423 | 3 处，且**已带 `blank : Γ` 参数**（L212b） | **I（已就绪）** | `exOne`/`wStep` 早就是 `TM (ESt Γ) Γ` 泛型，只差把 `ι` 域从 `Option Bool` 换成 G |
| `InterpBMachineWrite.lean` / `WriteRun.lean` | 384 / 374 | **0** | **无关** | 6′ 写回相在 `Fin (altCount m B)` 上，**一格不用动** ✅ |
| `InterpBSeg2c.lean`（`pack/unpack/Blk4` 接口） | — | 0（全在 `Fin (altCount m B)` 上） | **无关** | `pack t` 本来就是**目标侧**的 `Fin (altCount)` 列表 → `ι` 作用在 `G` 上正好对上 |
| `InterpBRouteFinal.lean`（L218） | 334 | 20 | **记录** | 是"3 符号不可能"的证否档案，**保留不改**（新结论取代它的"必须扩"判断） |

**关键非对称**：**6′（写回）完全在 `Fin (altCount m B)` 上、零处 `Option Bool`** ⇒ 只要把 **5′ 侧**的格类型抬到 `G`，
带形就天然对上 `writePhaseIn`，**6′ 那 758 行全证不用碰**。这是候选 ① 便宜的根本原因。

---

## 3. 三条候选（含成本 / 是否失效 11 步结构）

### 候选 ①（推荐）：`BlockSim` 格类型泛化 `Option Bool → G`，`G := Fin 4`，`ι := id`
- **改几个文件**：新建 3–4 个并行副本
  - `MulVarBlockSimG.lean`（475 行转写，`Option Bool → G`、`none → blankG`、`some b → inpG b`）
  - `MulVarBlankNormG.lean`（`padCfgLR`：左 pad 格块 `LLLL`、右 pad 格块 `RRRR`）
  - `InterpBMachineStepG.lean`（288 行转写，22 条定理）
  - `MulVarBlockFinG.lean`（306 行，仅当 5′ 落地需要）
  - 路由/转写胶水（`transcribeTape` 改 G 值、`RouteStepWrite` 的 id 版）
- **要重证多少条**：~40 条，但**逐字转写**（唯一变化是类型参数与 `blankG`/`inpG` 两个参数），风险低
- **11 步结构**：**不失效**。`stepPhase_run` / `bz_moveL/R/S` / `bz_run_7` 的证明只用 `dec ∘ e = id` 与 δ 分支形状，**对格类型完全参数化**；`stepPhase_steps_const = 11` 是纯数值，不变
- **代价**：**5–7 卡**（机械为主）；唯一"真设计"= 边界标记（§4，~0.5 卡）

### 候选 ②：保留 `Option Bool`，标记挪到块边界位置 / 用双格编码
- **改几个文件**：必须改 **`writePhaseIn`**（`InterpBMachineWrite.lean`）+ 整个 6′ 写回相（`Write` 384 + `WriteRun` 374，~40 条**已证**定理全部重来）+ 路由
- **要重证多少条**：**40+ 条已证定理推倒重来**（不是转写，是重新设计解析器）
- **11 步结构**：不失效，但**6′ 的"靠 `wmR` 找区尾"整套解析逻辑**要重写
- **判定**：**更贵、更高风险**，且 6′ 是**已交付**资产 ⇒ **否决**

### 候选 ③：5′ 外再包一层（在 Γ 上模拟 5′ 块机）
- **改几个文件**：全新一台内联解释器（`TM (…)(Fin (altCount m B))` 模拟 `TM (BState Q Γ)(Option Bool)`）
- **要重证多少条**：等于把 L173–L196 那一整层（段 2 全部）再做一遍
- **11 步结构**：不失效，但**Ω(L²) 单带搬家 + 全新状态/字母桥**，且要从零构造
- **判定**：**8–15 卡**，最贵 ⇒ **否决**（除非 ① 也走不通，但 ① 已证明可行）

### 候选 ④（"省事幻想"）：不动 blockSim，只把 `ι` 域换成 4 元素类型
- **判定**：**类型上不成立**。`RouteStepWrite` 的 `l = γ.right : List (Option Bool)` 由 `stepPhaseOut` 的类型**强制**，`ι` 域必须就是 5′ 带类型。所以"只换 ι 域"= 必须换 5′ 带类型 = 回到 ①。

---

## 4. 候选 ① 里唯一的真设计点：边界标记（~0.5 卡）

带形要求**区首格 = `wmL`、区尾（内容后第一格）= `wmR`**，而 `padCfg` 现在两侧都用 `M.blank` 的编码块（L134：`enc M.blank = none⁴`），
**两侧同值 ⇒ 无法一侧 L 一侧 R**。两条子方案：

- **(a) 非对称补白 `padCfgLR`**：左 pad 块 `LLLL`、右 pad 块 `RRRR`，`TM.blank := L`。
  内容块不动 ⇒ **格数不变 ⇒ 11 步账不变**。`bz_padCfg_decomp` 改成两侧分解（rfl 级）。**推荐 (a)**。
- **(b) 插入标记格**：区首/区尾各多写 1 格。**格数变 ⇒ 11 步对齐要重算** ⇒ 便宜度下降，不推荐。

---

## 5. 交付（本卡）

`PvsNP/InterpBAlphabetWiden.lean` —— 6 条引理，钉死"下界恰为 4"：
`four_le_altCount` · `optionBool_card` · `four_marker_vals` · `not_surj_of_card_lt` ·
`no_injective_fin_four_optionBool` · `exists_injective_fin_four` · `widen_verdict`。
零 `sorry`/`admit`；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（已 `#print axioms` 核）。
不改任何已存在 `.lean`，未跑 `lake build`（仅单文件 `lake env lean` 验）。
