# L125 · 泛 `q` 的 Horner 前端：`HTM c₀ c₁` 能不能推广到任意系数表？

- 文件：`PvsNP/SliceFamilyHTMGen.lean`（新，未改任何已存在 `.lean`）
- gate：`lake env lean PvsNP/SliceFamilyHTMGen.lean` → **EXIT=0**
- 公理审计（`#print axioms`）：`propext` / `Quot.sound` /（个别）`Classical.choice`，**无 `sorryAx`**
- 零 sorry / 零 admit

## 1. 判决（三条，一句话版）

| # | 结论 | 机检依据 |
|---|---|---|
| A | **多串几段 `mulTM`/`addTM` 到不了二次**：这套积木的语义闭包只有仿射映射 | `affine_foldl` + `polyEval_three_not_affine` |
| B | **缺的唯一原语是「乘变数」**，仓库里只有 `MulU.mulU : TM ℕ ΓH`，而 `ΓH = Fin 10` 单射不进 `Option Bool` | `no_injective_ΓH_optionBool` |
| C | **「固定 `QH`」装不下泛系数表**（状态计数器规模随系数无界） | `counters_unbounded` + `KHh_unbounded` |

**所以 `HTMGen : List ℕ → TM QH (Option Bool)`（`QH` 固定、`In = oneEntry n`、任意长度系数表）
不在现有积木的闭包内 —— 不是「还没写」，是这三条各堵一头。**

## 2. A 条：为什么 V6 只能到一次多项式（这是唯一真正的原因）

`HTM c₀ c₁ = markTM ▸ (mulTM c₁ ▸ addTM c₀) ▸ cleanTM`，四段的 I/O 映射：

| 段 | 映射 | `Affine` |
|---|---|---|
| `markTM` | `n ↦ n` | `affine_block_mark` |
| `mulTM c₁` | `n ↦ c₁·n` | `affine_block_mul` |
| `addTM c₀` | `m ↦ c₀ + c₁·m` | `affine_block_add` |
| `cleanTM` | 复合结果 | 由 `hStation` 得 `affine_HTM` |

仿射对复合封闭（`affine_comp`），任意多段 `List.foldl` 仍仿射（`affine_foldl`）。
而 `polyEval [c₀,c₁,c₂] n = c₀ + c₁n + c₂n²`（`polyEval_three`）在 `c₂ ≠ 0` 时**非仿射**
（`polyEval_three_not_affine`，用 `n = 0,1,2` 三点逼出 `2c₂ = 0`）。

⇒ **`[c₀,c₁,c₂]` 这类系数表永远算不出来，加多少段 `mulC`/`addC` 都一样。**
（注：这不是「机器不可能」——变数乘法机的输出 `a·b` 就跳出仿射闭包；是「现有积木不够」。）

## 3. B 条：`mulU` 的口径差在哪（造价）

`MulU.mulU_run`：`hw^a hx hw^b ↦ hw^{a·b}`，**正是** Horner 一轮要的「乘变数」，
且它的 `ℕ` 状态**只当标号用**（`δ` 里只有 `| 0 => … | 30 => …`，无状态算术）
⇒ 状态侧几乎是白送的 `Fin k`。

**真障碍只有字母表**：`mulU : TM ℕ ΓH`，`ΓH = Fin 10`；每个相位靠 `hw/hs/hx/hz/hm/hy/ho`
共 7 个不同记号区分；`Option Bool` 只有 `{blank, 0, 1}` 三个。
`no_injective_ΓH_optionBool` 是硬结论（`Fintype.card` 鸽笼：`10 ≤ 3` 不可能）
⇒ 不存在逐符号对应机，只能**多格位编码**（一个 `ΓH` 记号 → 2 格 `Option Bool`）。

造价（诚实估算）：`MulU.lean` 本体 1208 行、全是 `hw/hs/hx/...` 的字面带形引理
（`mul_head`/`mul_push`/`mul_wall`/`mul_back`/`mul_emit`/`mul_round`/`mul_run_all` …），
改成 2 格编码后**每一条带形引理都要重写**，还要多一层编解码的 `PaddedTape` 桥。
按本仓历史效率：**≈ 1500–2500 行新证明，1–2 个完整会话**（不是「转录一遍」）。

## 4. C 条：`QH` 固定为什么堵

`SliceFamilyPerQ:56`：`Hof : List ℕ → TM QH (Option Bool)` —— `QH` 是**单一类型**。

- 现有做法把系数当**状态计数器**：`MQ c₁ = Fin (c₁+1) ⊕ Fin 12`、`MA c₀ = Fin (c₀+1) ⊕ Fin 6`，
  状态总数 `KHh c₀ c₁ = c₀ + c₁ + 35`（`KHh_eq`），随系数**无界**（`KHh_unbounded`）。
- 泛系数表就要 `Σᵢ Fin (cᵢ+1)` 个计数器，规模 `Σ(cᵢ+1)` 无界（`counters_unbounded`）。
- 固定有限 `QH` 装不下；要装下只有两条路：
  1. `QH` 依赖 `cs`（`QGen cs := …`）⇒ **不是**上游 `Hof` 的型；
  2. 把系数表**搬上带子** ⇒ 前端的 `In` 就不能是 `oneEntry n`（带上只有 `1^n`，
     没有放系数表的格子）⇒ 要改 `SliceFamilyFront` 的 `H` 契约与
     `coeffsOf`/`sliceMachineForAll` 那一层。

## 5. 替代设计（两条，任选）

**设计 A：`QH` 依赖系数表（改 `Hof` 的签名，最小改动面）**

```lean
def QGen (cs : List ℕ) : Type :=
  Fin 5 ⊕ (Σ i : Fin cs.length, Fin (cs.get i + 1)) ⊕ Fin 10
```
`HTMGen cs := mark ▸ round (cs.length-1) ▸ … ▸ round 0 ▸ clean`，
每轮 `round i := mulVar ▸ addTM (cs.get i)`（`mulVar` = B 条那台机）。
- 步数：`stepsGen cs n = mark + Σᵢ (mulVarSteps (accᵢ) n + addSteps (cs.get i))`，
  `accᵢ` 是第 `i` 轮前的累加值 —— **依赖 `cs` 全部成员**，不只 `cs.length`。
- 空间：`mulU` 段是 `O((a·b)²)` 量级 ⇒ 全程 `O(d · (c_max·n^d)²)`，**对 `d` 是双指数**。
- 能配 `PspE` 型指数：**能**（上游本来就是逐 `q` 的 `D q`，`e` 可以随 `q` 变），
  但**不配一个全局常数 `d`** —— 那正是 V6「钉死一族」的让步。

**设计 B：真正均匀（`QH` 固定），代价是改前端入口**

系数表放带上：`In := fun n => coeffEntry cs n`（把 `cs` 前置成 `1^{c₀} Z 1^{c₁} Z … Z 1^{c_d} Z 1^n`）。
- 优点：`QH` 真的固定，`Hof` 签名不用动一层。
- 代价：改 `SliceFamilyFront.sliceChainFront` 的 `H` 契约、`frontTM`、`hPsp` 的
  `oneEntry` 前提全部要跟着换形（`hPsp` 的 `oneEntry m` 出现 2 处，`PspB/PspC/PspC'`
  的空间账全部重推）—— 改动面比设计 A **大**。
- 指数：`e` 依赖 `cs` 的总位数 ⇒ 同样只能逐 `q`。

## 6. 本轮真交的东西

1. **三条堵点的机检形式**（§1 表，全部零 sorry）。
2. **`Hof` 显式系数形状的一度实例**（L118 §4 遗留第 1 条）：
   `Hof := fun cs => HTM (cs.getD 0 0) (cs.getD 1 0)` 在 `cs = [c₀,c₁]` 上
   `Station` 契约逐字成立 —— `Hof_getD_station`（靠 `getD` 的定义归约，`exact` 一步过）。
3. `Hof_getD_affine`：同一契约的 `Out` 仿射性，把 §2 的闭包与真实 `Station` 对上。

## 7. 下一步（按性价比排序）

1. **先做 `mulVar` 的 `Option Bool` 版**（2 格编码）—— 这是全局唯一硬骨头，
   做完 A/B 两条设计都只是拼装。建议单独一轮：`PvsNP/MulVarBits.lean`。
2. 设计 A 拼 `HTMGen`（`QGen` + 归纳步数账）。
3. 设计 B 才考虑改前端 `In`（要连带重推 `hPsp`）。

## 8. 不做的事

- 不改 `SliceFamilyV6.lean` / `SliceFamilyZeroMNum.lean` / `UniversalEngineFrameGen.lean`。
- 不声称「泛 `q` 的前端不可能」——它是**可造的**，只是要按上面顺序造。
