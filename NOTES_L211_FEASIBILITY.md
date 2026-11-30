# NOTES L211 — 转写可行性判定：单带模型能做 1→4 转写吗？扩状态破接口吗？

判定卡（只判定，不施工）。新文件：`PvsNP/InterpBTranscribeFeasibility.lean`（6 条小引理，零 sorry，
公理 ⊆ {propext, Classical.choice, Quot.sound}）。**未改任何已存在 `.lean`。**

---

## 0. 一句话结论

**`hInterpB` 还成立。走方案 (A)：把转写机的状态取成 `Q × Γ ×（块内相位）`（本仓库 `blockSim` 的
`BState` 就是这个形状，已在 `addU_blockSim_full` 里真用、真证）。接口根本不钉死状态数
（`SpaceDecider.k / m / d` 全自由），扩状态**不破接口**、不花带空间。L206 的
`stateCount k P ki ctrl = k*P+ki+ctrl` 是**自选设计**，不是接口约束——它「与字母表无关」只是那条
**具体施工路**的缺陷，换状态类型即可绕开。**

---

## 1. 互推关系：`|Q| ≥ |Γ|` 是符号搬运的必要条件 —— **成立，且已形式化内核**

模型事实（`TuringMachine.lean:33`）：`structure TM (Q Γ)` 的 `δ : Q → Γ → Q × Γ × Dir`，
一步**只读当前格、写当前格**、再移一格。`Γ = Fin m`，`Q = Fin k`。

**精确命题（已证，`carrier_requires_card`）**：设某台 `M : TM (Fin k) (Fin m)`，固定读格符号 `c`
（如目标格的空白），若「按携带符号 `a` 写下去」这个搬运存在载体 `carrier : Fin m → Fin k`，
满足 `∀ a, (M.δ (carrier a) c).2.1 = a`，则 **`m ≤ k`**（即 `|Γ| ≤ |Q|`）。

证明内核 = 鸽笼（`not_injective_fin_of_lt` / `exists_collision_of_lt`）：
若 `k < m`，`carrier` 非单射 ⇒ 存在 `a ≠ b` 落同一状态 ⇒ 因读格都是 `c`、写值只由状态定
⇒ `a = b`，矛盾。

**这就是 L206 障碍的精确语义**：写值 `(δ q c).2.1` 只依赖状态 `q`（读格固定），要把「不同的符号」
写到那格，符号必须编码进状态、且**单射**入 `Q` ⇒ 状态数 ≥ 字母表数。连「复制一个符号到相邻空白格」
都需要 `|Q| ≥ |Γ|`。**障碍是真的，不是空泛话。**

> 诚实边界：本卡只证了「写值只由状态决定的搬运」这一内核（够钉死判定）。
> 更宏观的「任意多步 run 都搬不动」需要建模整段 `run`，40 分钟内不硬凑。

---

## 2. 接口约束核查（最关键）—— **接口不钉死状态数**

### 2.1 `s.M` 的状态类型是被接口写死的吗？→ **否**

```lean
-- SpaceSim.lean:77
structure SpaceDecider where
  k : ℕ
  m : ℕ
  M : TM (Fin k) (Fin m)
  d : ℕ
```
- `k`、`m`、`d` 是**构造方自由选的字段**，`M` 只是 `TM (Fin s.k) (Fin s.m)`。
- `InlineSimSpecB_weak` / `Seg2Machine` / `PSPACE` 里都是 **`∃ s : SpaceDecider, …`**：
  `s.k` 是被存在量词**自由挑**的，没有一处要求它等于某个 `stateCount k P ki ctrl`。
- 形式化锚点（已证）：
  - `spaceDecider_state_free`：`(SpaceDecider.mk k m M d).M = M ∧ .k = k ∧ .m = m`。
  - `pspace_state_free`：任意 `k m M d` 都能装成一台 `SpaceDecider`，`HEq s.M M`。

**所以 `stateCount` 出现在 `InterpBSeg2` 里，是「某一条施工路选了这个状态格式」，
不是接口强加。改状态格式 = 换 `s.k`，接口照单全收。**

### 2.2 扩成 `Fin (stateCount …) × (Fin (altCount m B) ⊕ Fin 4)` 还收得住吗？→ **收得住**

- 只要新的 `s'.M : TM (Fin K') (Fin M')` 对某两个自然数 `K' M'`，就是合法 `SpaceDecider`。
- `escape_wide_state`（已证）：给定任意 `Mbig : TM (Fin (k₀·altCount·5)) (Fin (altCount))`，
  存在 `s : SpaceDecider` 满足 `s.k = k₀·altCount·5 ∧ s.m = altCount ∧ HEq s.M Mbig`。
  即「状态数 = 基线 × 字母表 × 5（仿 `BState` 的相位/缓冲），字母表 = `altCount`」这种机器接口直接收。
- **唯一要改的不是接口，是 L206 那条施工路自己的状态索引**（`outerState`/`stateDecode`/段总装）：
  把 `Fin (stateCount …)` 换成 `Fin (stateCount …) × (Fin (altCount m B) ⊕ Fin 4)`（或直接 `BState` 形状）。

### 2.3 空间账 `n^E + E` 还够吗？→ **够**

- `interp_space_poly`（`SpaceInterp.lean:239`）界的是**带子格数**：
  `(n^d+d) + askCells sA (n^d+d) ≤ (n^d+d) + 8·(…)²` —— **只含带空间，不含状态数**。
- **状态不占带格** ⇒ 扩状态对带空间**零成本**；`n^E + E` 的形态不受影响。
- 唯一随 `k,m` 变的是 `configCount k m S = k·(S+1)·(m+1)^S + 1`（`SpaceSim.lean:27`），
  但那是 `acceptsInSpace` 的**时间**上界：扩 `k,m` 只会让它**更大**（更宽松），
  且 `run_stable` 保证「早停的机在更大预算里仍早停」⇒ **安全**。

---

## 3. 替代方案盘点（成本 / 破不破接口）

| 方案 | 内容 | 成本 | 破接口？ |
|---|---|---|---|
| **(A) 扩状态空间** | 转写机状态 `Q × Γ × (Fin 4 或 Ph)`（= `BState` 形状），符号/块内下标随身带 | **低**：`blockSim` 已证明这类构造可跑可证（11 步/符号的真项目在 `MulVarAddEnc`），只需把 L206 的状态索引换成乘积、`stateDecode` 加一维 | **不破**（§2） |
| **(B) `Blk4 → Blk1`（1 格/符号）** | 内层编码改成每符号 1 格 ⇒ 转写退化成恒等，不需要搬运 | **中高**：`blockSim` 的 11 相位（`r0 r1 r2 rw w2 w1 w0 m0 m1 m2 m3`，`MulVarBlockSim.lean:58-113`）是**围绕 4 格**设计的（读 3+当前、写 4、移 4）；改成 1 格则读/写/移三相位塌缩，`encList4_length = 4·len`（已证）变 `1·len`，且下游 `MulVarAddEnc`/`MulVarInBridge` 的实例化全要跟着改 | 不破接口，但**改造面大、牵连已证文件多** |
| **(C) 单带双轨** | 用两格当一轨 | **无新增能力**：`TM` 每格只一个 `Γ`，没有原生多轨；「双轨」只能把一对符号编码进一个 `Γ`（字母表取乘积）——**这正是 `Blk4`/方案 (A) 在做的事**。故 (C) 可归约为 (A)/(B)，不单独成路 | 不破 |
| **(D) 承认 `TranscribeSpec` 不可达，换整体架构** | 放弃「原地 1→4 展开」 | **最高**：要重做 `5′` 入口形状 + 下游整链（L207/L208 的接缝、budget 吸收全废弃），且**没必要**——(A) 只改状态格式就够 | 不破但代价最大 |

**判定：走 (A)。** (B) 可作为「若想彻底免掉转写」的备选，但改造面比 (A) 大；
(C) 是 (A) 的马甲；(D) 不划算。

---

## 4. 与 L206 的关系（为什么不矛盾）

- L206 §4 的论证（`stateCount` 与字母表无关 ⇒ 状态不能携带符号 ⇒ 搬运不可实现）**是对的**，
  前提是「状态格式就是 `Fin (stateCount k P ki ctrl)`」。
- 我把它精确成 `carrier_requires_card`：`|Γ| ≤ |Q|` 是硬要求。
- 但那个前提是**施工自选**，接口允许换状态格式（§2）⇒ 把 `|Q|` 抬到 `≥ |Γ|`（乘 `altCount`）
  即解。`blockSim` 的 `BState`（含 `a : Γ` 字段）**就是现成的、「已证明可用」的抬法样板**。

---

## 5. 判据

* `lake env lean PvsNP/InterpBTranscribeFeasibility.lean` → **EXIT=0**。
* `grep -E "sorry|admit"` → 空。
* `#print axioms` 6 条：
  - `carrier_requires_card` ⊆ {propext, Classical.choice, Quot.sound}
  - `prod_carrier_injective` / `le_prod_card` / `pspace_state_free` / `escape_wide_state` → 无公理
  - `encList4_length` ⊆ {propext, Quot.sound}
* 未跑 `lake build`；未改已存在 `.lean`；`git add` 只加本文件 + 本 NOTES。

## 6. 引理清单

| 名字 | 内容 |
|---|---|
| `not_injective_fin_of_lt` | `k<m ⇒ Fin m → Fin k` 非单射（鸽笼） |
| `exists_collision_of_lt` | 推论：存在两不同符号同像 |
| **`carrier_requires_card`** | **搬运障碍内核：写值只由状态定 ⇒ `|Γ| ≤ |Q|`** |
| `prod_carrier_injective` | 逃逸：`a ↦ (q₀,a)` 单射（乘积状态可携带符号） |
| `le_prod_card` | 乘积状态数 ≥ 字母表（`|Q|≥1`） |
| `blk4_toList_length` / `encList4_length` | `Blk4` = 4 格/符号（方案 B 改造面刻度） |
| `spaceDecider_state_free` / `pspace_state_free` / `escape_wide_state` | 接口不钉死状态数，扩状态合法 |
