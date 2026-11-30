# L258 · P5：通用空间有界模拟机的**组装面** — `InlineSimSpec ⇒ CodeQuerySim`

> 2026-11-30 · 新文件 `PvsNP/CollapseCodeQuerySim.lean`（`EXIT=0`）
> 公理：全部 ⊆ `{propext, Classical.choice, Quot.sound}`（`#print axioms` 无 `sorryAx`）
> **零 `sorry` / `admit`；未改任何已存在 `.lean`**；只跑 `lake env lean` 单文件。

## 0 一句话结论

`CodeQuerySim` **不是**一行能交的东西：它的陈述是 `acceptsInSpace` 版（空间 + `configCount` 步），
而任何真机器只能「一步一格」地跑，能写的只能是**运行级**规格。本卡把这段**翻译**证掉了：

> **给了那台机器的运行级规格（`InlineSimSpec`）⇒ `CodeQuerySim` 成立。**

于是 P5 的剩余工作量被压成**一条 `Prop`**（`InlineSimSpec`），且它**直接接上**两半：

- `codeQuerySim_of_inline : InlineSimSpec ⟹ CodeQuerySim`（主定理，本卡核心）
- `codeOracle2_in_PSPACE_of_inline : InlineSimSpec ⟹ codeOracle2Lang ∈ PSPACE`
  （复用 `OracleInPSPACE.codeOracle2_in_PSPACE_of_sim`，零新机器）

**没做的（诚实）**：`InlineSimSpec` 的**实例**（真 `Fin k` 通用机）仍未建 ——
与 `UniversalSim.UniversalSpaceSimFin` / `NOTES_L49_SYM5.md` 后面那些 `UniversalFin*` 是同一台机器。
本卡**不**声称 `CodeQuerySim` 无条件成立，只把它钉成一条**可验收、可直接用**的机器规格。

## 1 交付清单（全部 `EXIT=0`）

| 定理 | 内容 | 公理 |
|---|---|---|
| `runInSpace_some_run` | `runInSpace S t c = some d` ⇒ `∃ k ≤ t`，`d = run k c` 且前 `k` 步都在 `S` 内 | `{propext, Quot.sound}` |
| `acceptsInSpaceBound_true_imp` | `acceptsInSpaceBound = true` ⇒ 存在 `t ≤ tmax` 第 `t` 步状态 `accept` | 同上 |
| `le_configCount_self` | `0<k,0<m` ⇒ `S ≤ configCount k m S`（由 `TM (Fin k) (Fin m)` 的 `start`/`blank` 取 `k,m>0`）| + `Classical.choice` |
| **`InlineSimSpec`**（`def`）| 运行级规格：解码 ↦ 忠实复现 + `O(|w|^d)` 步 + `O(|w|^d)` 格；非像串判 `false` | — |
| **`codeQuerySim_of_inline`** | **`InlineSimSpec ⟹ CodeQuerySim`** | 干净 |
| `codeOracle2_in_PSPACE_of_inline` | `InlineSimSpec ⟹ codeOracle2Lang ∈ PSPACE` | 干净 |
| `simSpace_le_of_budget` | `S ≤ n ⇒ a + c·S ≤ (a+c)(n+1)` | 干净 |
| `budget_le_query_length` | 预算 `S ≤ |codeQuery s z S|`（= `codeQuery_budget_lt_length` 的 `≤` 版）| 干净 |
| **`sim_space_bound`** | `S ≤ |w| ∧ a + c·S ≤ (a+c)(|w|+1)` —— 两半都要的那条闭式 | 干净 |

## 2 `InlineSimSpec` 的精确定义（下一棒照着交实例）

```
def InlineSimSpec (k m : ℕ) (U : TM (Fin k) (Fin m)) (d : ℕ) : Prop :=
  (∀ s z S, acceptsInSpace s.M z S = true →
      ∃ t ≤ |codeQuery s z S|^d + d,
        (U.run t (U.init (codeQuery s z S))).state = U.accept ∧
        ∀ i ≤ t, (U.run i (U.init (codeQuery s z S))).space ≤ |codeQuery s z S|^d + d)
  ∧ (∀ s z S, acceptsInSpace s.M z S = false →
      ∀ t ≤ configCount k m (|codeQuery s z S|^d + d),
        (U.run t (U.init (codeQuery s z S))).state ≠ U.accept)
  ∧ (∀ w, (∀ s z S, w ≠ codeQuery s z S) →
      ∀ t ≤ configCount k m (|w|^d + d), (U.run t (U.init w)).state ≠ U.accept)
```

**为什么第 1 条只要求 `t ≤ |w|^d + d`（不是 `configCount`）**：这是「`U` 真的**短跑**」
（两半都要它 ≤ `poly(|w|)` 步，否则 `OracleP` 的步数上界不成立）。第 2、3 条放宽到 `configCount`
是因为反向（`acceptsInSpace U = true ⇒ 被模拟机接受`）只能从 `configCount` 内的轨迹反推。

⚠️ **诚实标注**：`InlineSimSpec` **严格强于** `CodeQuerySim`（第 1 条给了 `≤ |w|^d+d` 的**短跑**上界，
`CodeQuerySim` 自己不含这条）。所以本卡是「**充分条件装配**」，不是等价 —— 这一点故意如此：
两半里 `P^A` 的**时间**上界恰恰需要这台机器短跑，`CodeQuerySim` 单独不够。

## 3 翻译的两个方向（为什么对）

- **正向**（`U` 接受 ⇒ 被模拟机接受）：`acceptsInSpaceBound_true_imp` 把
  `acceptsInSpace U w B = true` 变成 `∃ t ≤ configCount, run t 状态 = accept`；
  再用第 2 条（`被模拟机拒绝 ⇒ 所有 t 都不到 accept`）反证 ⇒ 被模拟机**不拒绝** ⇒ (`Bool`) 接受。
- **反向**（被模拟机接受 ⇒ `U` 接受）：第 1 条直接给 `t ≤ B` 的接受轨迹 + 全程 `≤ B` 格；
  `acceptsInSpaceBound_of_run`（`AskLoop` 已有，generic）⇒ `acceptsInSpaceBound = true`。
  中间用 `le_configCount_self` 把 `t ≤ B` 升到 `t ≤ configCount k m B`。
- **非像串**：第 3 条 + 同一个 `acceptsInSpaceBound_true_imp` 反证 ⇒ `false`。

## 4 给下一棒（P5 续 / 真机）

1. **只要交 `InlineSimSpec` 的一个实例**，两半都自动接通（`codeQuerySim_of_inline` 已在）。
2. 造机的现成零件（别从零造，`grep` 过）：
   - 解码层：`CodeOracleRoute.codeQuery_inj`（唯一解码）、`codeTail` 的结构；
   - 一步语义：`InterpB*` / `UniversalStep6*` 的「布局一步」；
   - 通用机骨架：`UniversalSim.simTM`（**无限状态**版已证 `universalSpaceSim_run`：任意 `v` 都行）；
   - **卡点**：`Fin k` 有限状态 + 布局编码 —— 即 `UniversalSpaceSimFin`，仍在 `UniversalFinS1..S10` 推进。
3. **别做**：任何 `≤ₚ` 通用归约理论（`NOTES_L255_REDUCTION.md` §2 已论证不需要）。

## 5 红线自检

- 零 `sorry` / `admit`：✅（`#print axioms` 每条无 `sorryAx`）
- 公理 ⊆ `{propext, Classical.choice, Quot.sound}`：✅
- 未改既有 `.lean`：✅（只新增 `CollapseCodeQuerySim.lean` + 本 NOTES）
- 没写假定理：✅ 主定理是**条件**（`InlineSimSpec ⟹ …`），条件写死在语句里；
  没有声称 `CodeQuerySim` 无条件成立。
