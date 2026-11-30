# L262 · `InlineSimSpec` 实例：对齐判定结论（没交出实例，交的是判定 + 结构性下界）

**结论先行：`InlineSimSpec` 的实例没有交出，也不该硬造。** 现成零件拼起来**不**恰好给出四条，
缺的是一整台「有限状态 + 布局编码 + 真模拟」的机器 = `UniversalSim.UniversalSpaceSimFin`
（`PvsNP/UniversalSim.lean:81`，目前仍是未证明的 `Prop`）。本批交的是**逐条对齐判定** +
**三条结构性结论**（都是真的、都不依赖真模拟）。

文件：`PvsNP/CollapseInlineSimImpl.lean`（新增，未动任何既有 `.lean`）。
commits：`f62cfbe`（判定 + 结构后果 + 条件 1 前提非空）、`0b1eb73`（条件 2 前提非空）。

## 1 逐条对齐（四个条件 vs 现成零件）

`InlineSimSpec k m U d`（`U : TM (Fin k) (Fin m)`）：

| # | 条件 | 判定 |
|---|---|---|
| 1 | 解码机接受 ⇒ `U` 在 `≤ \|w\|^d+d` 步到 `accept`，全程 `≤ \|w\|^d+d` 格 | ❌ 要真模拟，缺机器 |
| 2 | 解码机拒绝 ⇒ `U` 在 `∀ t ≤ configCount k m (…)` 不到 `accept` | ❌ 同上 |
| 3 | 非像串 ⇒ `U` 不到 `accept` | ⚠️ 不需模拟，但需「解码失败 ⇒ 拒」的解码机，仍缺 |

**逐件核对 §4 复用清单**：

1. **`CodeOracleRoute.codeQuery_inj`** —— ✅ 存在，可直接用（唯一解码）。但它是 **Prop 级**唯一性；
   做成「有限状态机在 `O(|w|)` 空间解码」需要另外的解码机（`Codec*` 一带仍在推进）。
2. **`InterpB*` / `UniversalStep6*`** —— 有「布局一步」，但都是**无限状态骨架**（布局在带上），
   压到 `TM (Fin k) (Fin m)` 仍靠 `UniversalFinS1..S10`，**未闭合**。
3. **`UniversalSim.simTM`（`UniversalSim.lean:117`）** —— 🔴 **不是实例，连类型都对不上**：
   - `simTM v : TM SimSt (Option Bool)`，`SimSt` 含 `buf : List Bool` ⇒ **状态集无限**，不是 `Fin k`；
   - 字母表 `Option Bool` ≠ `Fin m`；
   - **语义完全不同**：`simDelta` 只把输入整条读进 `buf`，最后吐 `v buf` —— **一步模拟都不做**。
     它满足的是 `SimSpecAt`（`⊨ w ⟺ v w`，`v` 是无约束 oracle 函数），而 `InlineSimSpec` 要求
     **真跑**解码出的 `s.M`。⇒ `simTM` 给不了条件 1、2，**不能拿来当实例**
     （`SimRel`/`UniversalSim` 里那台机根本不含 `s.M` 的信息）。

## 2 本批交付（全部 gate 通过：零 sorry/admit，公理 ⊆ {propext, Quot.sound}）

| 定理 | 内容 | 依赖 |
|---|---|---|
| `TM.init_state` | `(M.init x).state = M.start` | 无公理 |
| `space_init_le` | `(M.init x).space ≤ x.length + 1` | propext, Quot.sound |
| `codeQuery_ne_nil` | `codeQuery s z S ≠ []` ⇒ **空串不在像里** | propext, Quot.sound |
| **`inlineSimSpec_start_ne_accept`** | `InlineSimSpec ⟹ U.start ≠ U.accept`（条件 3 + `w = []`）| propext, Quot.sound |
| **`inlineSimSpec_two_le_k`** | `InlineSimSpec ⟹ 2 ≤ k` ⇒ **一状态机器不可能满足规格** | propext, Quot.sound |
| `acceptAllTM_accepts` | 常接受机在预算 `\|z\|+1` 下接受任意 `z` ⇒ **条件 1 前提非空** | propext, Quot.sound |
| `exists_accepting_decider` | 上句的 `∃ SpaceDecider` 版 | propext, Quot.sound |
| `rejectAllTM_run_state` | 常拒绝机跑 `i` 步状态恒 `0` | propext |
| `rejectAllTM_not_accepts` | `acceptsInSpace rejectAllTM z S = false`（任意 `z,S`）| propext, Quot.sound |
| `exists_rejecting_decider` | **条件 2 前提非空**（恒拒判定机存在）| propext, Quot.sound |

**价值**：
- `2 ≤ k` 是给造机的人的**硬下界**（一状态「通用机」直接排除），省得往死路走；
- `start ≠ accept` 是 `InlineSimSpec` 的**可检查必要条件**（未来真机先过这一关）；
- 两个「前提非空」证明 `InlineSimSpec` **不是空规格**（条件 1、2 的前提都真能成立），
  堵死「规格其实永假、定理空转」的质疑。

## 3 给下一棒（要真交实例，必须补的机器）

**唯一缺口 = `UniversalSim.UniversalSpaceSimFin`：`∃ k, ∃ U : TM (Fin k) (Option Bool), SimSpecAt (Fin k) U`**
（或 `Fin m` 字母表版），再把它升到**运行级界**（`|w|^d+d` 步 / 格）。分三段，每段都能独立 gate：

1. **解码段**：给定 `w`，判定是否存在唯一 `(s,z,S)` 满足 `w = codeQuery s z S`（用 `codeQuery_inj`
   保证不歧义），并把 `s,z,S` 写到带上。产出：`decodeTM` + 「解码正确 / 失败」两引理。
2. **模拟段**：`configCount k m S` 步内，用带上布局 `O(S·(k+m))` 格模拟 `s.M`（`InterpB*`/`UniversalStep6*`
   的「布局一步」是骨架，要压到 `Fin` 状态）。
3. **装配段**：把 1、2 串起来，界 `|w|^d + d`（`d` 取解码+模拟的多项式次数），最后喂给
   **`CollapseCodeQuerySim.codeQuerySim_of_inline`** ⇒ 自动得 `CodeQuerySim` ⇒ 两半（`A ∈ PSPACE`、
   `NP^A ⊆ PSPACE`）同时接通。**不需要任何 `≤ₚ` 归约**（`NOTES_L255_REDUCTION.md` §2）。

> 提醒：`InlineSimSpec` 的步/格界里 `d` 是**同一个**指数（`|w|^d + d` 步、`|w|^d + d` 格），
> 造机时要保证解码段与模拟段共用一个多项式上界；`sim_space_bound`（L258）已把
> `a + c·S ≤ (a+c)(|w|+1)` 这行算好，直接引用。
