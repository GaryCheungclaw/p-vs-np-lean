# L19 · `SpaceInterp`（空间解释器）：交付对账 + 关键发现

**一句话**：`A ∈ PSPACE` 时「问 `A`」可以换成「当场跑 `A` 的判定器」（内联、串行、
不存表）—— 这一层的**数学内容是全的、无条件证完的**（§1–§6）；但**第 5 条
（`A ∈ PSPACE ⇒ SpaceInterp A`）和第 6 条（无条件 `PSPACE^A = PSPACE`）没交**，
卡点有机器层和**模型层**两层，模型层那层是本轮新发现的、且它说明第 5 条在现有
定义下**很可能为假**。

文件：`PvsNP/SpaceInterp.lean`（432 行，EXIT=0，零 sorry，公理
⊆ `{propext, Classical.choice, Quot.sound}`）。

---

## 1. 交付清单

| # | 条目 | 定理 | 状态 |
|---|---|---|---|
| 0 | `A ∈ PSPACE` 的解包：`A = oracleAsDecider sA`（同一函数） | `oracleLang_mem_PSPACE_iff`, `oracle_eq_asDecider` | ✅ 无条件 |
| 1 | `interpCfg` / `interpStep`：内联解释器，答案**现算不存表** | `InterpCfg`, `interpStep` | ✅ 无条件 |
| 2 | `interp_run`：`t` 步解释器 = 原机 `orun` `t` 步（逐步逐个对应） | `interpRun_inner`, `interpRun_inner_eq` | ✅ 无条件 |
| 2′ | 空间单调：`interpRun` 保留 `orun_space_le` | `interpRun_space_le` | ✅ 无条件 |
| 2″ | 缓冲长度 ≤ 步数 | `ostep_buf_length_le`, `orun_buf_length_le`, `orun_buf_length_le_init` | ✅ 无条件 |
| 3 | `interp_space`：单次查询 `ℓ ≤ S` ⇒ 应答 `≤ 8(kA+mA+S^{dA}+dA+1)²` | `askCells_poly`, `askCells_poly_of_le`, `interp_space_le`, `interp_space_poly` | ✅ 无条件 |
| 4 | **`SpaceInterp A` ⟺ `PSPACE^A ⊆ PSPACE`** | `spaceInterp_iff_subset` | ✅ 无条件 |
| 5 | `SpaceInterp A ⇒ A ∈ PSPACE`（前提不可去） | `oracleLang_mem_PSPACE_of_spaceInterp`, `not_spaceInterp_of_oracleLang_not_mem` | ✅ 无条件 |
| 6 | 接 L11：`hA` 冗余版（只吃 `SpaceInterp`） | `pspaceWith_subset_pspace_of_spaceInterp'`, `pspaceWith_eq_pspace_of_spaceInterp` | ✅ 无条件（仍是**条件式**） |
| 7 | **模型缺陷**：`buf` 不记空间 ⇒ 查询可达 `configCount ≥ 2^S` | `spam_peak_statement`, `configCount_ge_two_pow`, `naive_cost_exponential` | ✅ 无条件 |
| **5′** | **`A ∈ PSPACE ⇒ SpaceInterp A`** | — | ❌ **没证** |
| **6′** | **无条件 `PSPACE^A = PSPACE`** | — | ❌ **没证** |

注：第 6 条我从「无条件」降成「只吃 `SpaceInterp A`」——这**不是**偷工：由 §4，
`SpaceInterp A` 与 `PSPACE^A ⊆ PSPACE` 是**同一句话**，所以「无条件第 5 条」与
「无条件第 6 条」是**同一个**数学命题，不可能只证一个。

---

## 2. 第 1–3 条到底证了什么（不是空话）

**`interpCfg` / `interpStep`**：解释器的配置 = `⟨内层机 OCfg, qlen⟩`。字母表**不换**——
内层机就是原机 `M : OTM (Fin k) (Fin m)`。`interpStep` 直接调 `M.ostep (oracleAsDecider sA) c`。
关键点：`oracleAsDecider sA = fun w => acceptsInSpace sA.M w (|w|^{dA}+dA)`
是一个**函数**；询问态的答案**当场**由它给出，任何时刻只持有 `buf`（长 `qlen`），
**从不**持有「所有查询→答案」的表（那有 `2^{qlen}` 项，就是指数）。

**`interp_run`**：`interpRun_inner` 说 `t` 步解释器的内层**正好**是
`M.orun (oracleAsDecider sA) t`。也就是说「回答查询」不花额外**机器步**
（在语义层：答案是函数值）。一旦把它做成机器，一次查询要花 `K(ℓ)` 步（跑 `sA`），
于是 `t` 个外层步 ⇒ `≤ Σ K(ℓᵢ)` 个内层步；这正是原任务里 `t·k` 口径的机器版，
本轮只做到语义版（因为机器不存在 ⇒ 见 §4）。

**`interp_space`**：单次查询（长度 `ℓ`）的应答工作区 = L11 的 `simCells`（按位存配置 +
计数器 + 状态）。`askCells sA ℓ := simCells sA.k sA.m (ℓ^{dA}+dA)`。
若 `ℓ ≤ S`，则 `askCells sA ℓ ≤ 8·(kA+mA+S^{dA}+dA+1)²`，**对所有查询同一个界**——
因为查询是**串行**回答的，工作区反复复用，**不按查询个数累加**；峰值 = 内层一条带 `S`
+ 一个答案工作区。代入 `S = n^d+d` 就是 `poly(n)`（指数 `2·d·dA`）。

---

## 3. 第 4/5/6 条：把义务压成一句话

- §4：`SpaceInterp A ↔ PSPACEWith A ⊆ PSPACE`（两向都是定义展开）。
- §5：`oracleLang A ∈ PSPACEWith A` **无条件**（`queryOTM` 问一句就答；用 L16 §5 的
  `oracleP_subset_pspaceWith` + `queryLang_mem_OracleP`）。于是
  **`SpaceInterp A ⇒ oracleLang A ∈ PSPACE`**。
  ⇒ **L11 `pspaceOracle_eq_pspace` 的 `hA` 是冗余的**（`hI` 自己给出 `hA`）；
  反过来，`A ∉ PSPACE` 时 `SpaceInterp A` 必假 ⇒ 第 5 条的 `A ∈ PSPACE` 前提**必要**。
- §6：`pspaceWith_eq_pspace_of_spaceInterp : SpaceInterp A → PSPACEWith A = PSPACE`
  （`⊇` 用 L11 的 `pspace_subset_pspaceWith`，无条件）。

**所以第 5 条的真身就一句**：`A ∈ PSPACE ⇒ PSPACEWith A ⊆ PSPACE`。
下面两层卡点说明它为什么在这套定义下**证不动**。

---

## 4. 卡点一（机器层）：`SpaceInterp` 要一台**有限状态**通用模拟机

`SpaceInterp A` 的输出是 `SpaceDecider`，其机器 `M : TM (Fin k) (Fin m)` —— **状态集有限**。
- 仓库的 `Retract`/`mapTM`（`Interp.lean` §3）能在状态集之间搬运，但
  `Retract Q (Fin K)` 存在 ⇒ `Q ↪ Fin K` ⇒ **Q 有限**。所以搬不了
  `UniversalSim.SimSt`（状态里装 `List Bool`）那台「无限状态」复现机。
- 真正的通用模拟机（单带、多轨道：模拟带 + 头标记 + 状态寄存器，查询时在同一条带上
  跑 `sA` 再做写回）是标准的，但 Lean 形式化工作量按仓库自评 **1500–3000 行**
  （见 `DeciderExists.UniversalSpaceSim`、`Interp.lean §4`、`OracleInPSPACE §4` 的
  `SpaceInterp` —— 三处指的都是这**同一台**机器）。

**结论**：这一层不是逻辑缺口，是工程量；本轮 300–600 行预算内不可完成。

---

## 5. 卡点二（**模型层，本轮新发现，更要命**）：查询缓冲不记空间

`Cfg.space = |left| + 1 + |right|`，而 `OCfg = ⟨cfg, buf⟩` —— **`buf` 不占空间**。

`spamOTM`（状态恒 `0`、不移动、每步往 `buf` 写一个 `true`、`ask=1` 永不触发）见证：
跑 `t` 步空间**恒为 `|x|+1`**、`buf` 长度**恰为 `t`**（`spam_peak_statement`）。
又 `configCount k m S ≥ 2^S`（`configCount_ge_two_pow`）。所以在 `PSPACEWith A` 里：
**一台机器可以在多项式空间内问一个长 `2^{n^d}` 的查询**。

后果（`naive_cost_exponential`）：若 `sA.d ≥ 1`，「按 `sA` 现算」这种答案的格子成本
是 `≥ 2^S = 2^{n^d}` —— **双指数，非 `poly(n)`**。于是 §3 的空间账里
**「查询 ≤ S」这个前提，`PSPACE^A` 给不出来**。

进一步（诚实判断）：可以构造 `PSPACEWith A` 里的机器，先写一个长 `2^{n^d}` 的查询
`q(x)`、再返回 `A(q(x))`；得到的语言 `{x | A(q(x)) = 1}` 在 `A` 是「难的」
（如 PSPACE-完全语言）时**几乎肯定不在 PSPACE**。所以

> 按现有 `PSPACEWith`/`OAcceptsInSpace` 的定义，第 5 条（进而第 6 条）**很可能为假**，
> 不只是「未证」。不能靠写机器解决，得先修模型。

（严格证伪需要分离结果，仓库没有，也不该在这轮编。）

### 修法（给主线，二选一，都不改已有 `.lean`）

1. **把 `buf` 记进空间**：定义 `PSPACEWithB A`，条件改成
   `∀ t ≤ T, c.cfg.space + c.buf.length ≤ S`（新 def，不动旧 def）。
   好处：`pspace_subset_pspaceWithB` 仍无条件（普通机 `buf` 恒空）；坏处：
   `PSPACEWithB A ⊊ PSPACEWith A`，L16 的 `oracleP_subset_pspaceWith` 那条链
   要重写一遍（估计 100–200 行，都是搬运）。
2. **显式限制查询长度**：`PSPACEWithShort A`，在 `∃` 里加
   `∀ x t, (M.orun A t (M.oinit x)).buf.length ≤ |x|^d + d`。
   好处：正好接上 §3 的空间账；坏处：这是**加强**了机器条件（类变小），
   坍缩链要重新对齐 `NP^A ⊆ PSPACE^A` 那一侧（L16 §6 的 `NPSliceSearchWith` 也得配）。

两条路修完之后，**还差** §4 那台通用模拟机（1500–3000 行），第 5 条才闭合。

---

## 6. 给主线的一句话建议

**别再往「`SpaceInterp A` 无条件」上投预算**：现有模型下它很可能假。
要么先修 `PSPACEWith`（上面的方案 1/2，小钱），要么把坍缩链的目标从
「`PSPACE^A = PSPACE`」降成「`PSPACE^A ⊆ PSPACE` **当**每台机的查询都 ≤ 空间」
（那是 §3 已经备好的账，只差机器）。§5 的 `SpaceInterp ⇒ A ∈ PSPACE` 可以
**立刻**当作 L11/L16 的清理条款用：L11 的 `hA` 从此可以删掉。

---

## 7. 文件与复现

```
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/SpaceInterp.lean   # EXIT=0，零 error，零 sorry
```
- 依赖：`PvsNP.OracleInPSPACE`、`PvsNP.NPOracleInPSPACE`（只读引用）。
- 未改任何已存在 `.lean`；`NPOracleInPSPACE.olean` 若缺失，用
  `lake env lean -o .lake/build/lib/lean/PvsNP/NPOracleInPSPACE.olean PvsNP/NPOracleInPSPACE.lean`
  生成（不跑 `lake build`）。

---

# L19b 补记：`buf` 缺陷的定性 + 第 5/6 条的条件版（`SpaceInterp.lean` §8）

文件现 **588 行**，EXIT=0，零 error、零 sorry，公理 ⊆ `{propext, Classical.choice, Quot.sound}`。

## 8.1 判断：`buf` 不计空间这个缺陷，**不能在本文件修**

结论：**必须靠前提**。依据（全部是「不可动」的既有定义）：

| 定义 | 位置 | 为什么修不了 |
|---|---|---|
| `Cfg.space = left.length + 1 + right.length` | `PvsNP/SpaceSim.lean:26` | 空间口径的**唯一**定义；改它 = 改别人的文件 |
| `OCfg = ⟨cfg, buf⟩`（`buf` 独立一格） | `PvsNP/Relativization.lean:31` | 同上 |
| `OAcceptsInSpace … S T = 状态 accept ∧ ∀ t ≤ T, cfg.space ≤ S` | `PvsNP/OracleInline.lean:132` | 量词只量 `cfg.space`，`buf` 完全不管 |
| `PSPACEWith` / `SpaceInterp` | `PvsNP/OracleInPSPACE.lean:341`、`:423` | 目标语句就在这两个定义上 |

我能在本文件里做的只有「换一套自己的空间度量」——但 `SpaceInterp` 的**陈述**用的是
`OAcceptsInSpace`，改成「`cfg.space + buf.length ≤ S`」就不再是同一个命题
（那是新定义 `PSPACEWithB`，属主线决策，见 §5 方案 1）。

并且：这个前提**不会自动成立**。`not_queryBoundedRun_spamOTM`（新定理）：
`spamOTM` 空间恒 `|x|+1`、缓冲每步 `+1`，而 `PSPACE^A` 给的步数是
`configCount ≥ 2^S > S`，所以它必在预算内把缓冲顶穿空间界。
⇒ `hQ` 是**真前提**，不是摆设。

## 8.2 交付（新增 4 条定理 + 2 个定义）

| 条目 | 名字 | 前提 |
|---|---|---|
| 模型补丁（前提谓词） | `QueryBoundedRun M A d` := `∀ x t, t ≤ configCount k m (|x|^d+d) → buf.length ≤ |x|^d + d` | —（定义） |
| 补丁**不自动** | `not_queryBoundedRun_spamOTM` | 无 |
| 峰值空间 → 单一 `n^e + e` | `peak_space_poly` | **无**（`ℕ[X]` + `Growth.exists_pow_add_bound`/`add_budget`） |
| 机器层义务（前提谓词） | `InlineSimSpec` | —（定义） |
| **第 5 条（条件版）** | `spaceInterp : oracleLang A ∈ PSPACE → (∀ M d, QueryBoundedRun M A d) → InlineSimSpec → SpaceInterp A` | `hA`, `hQ`, `hSim` |
| **第 6 条** | `pspaceWith_eq_pspace : oracleLang A ∈ PSPACE → SpaceInterp A → PSPACE^A = PSPACE` | `hA`, `hI` |

`spaceInterp` 的证明是**真组装**（不是把目标当前提）：`oracle_eq_asDecider` 把 `A`
换成 `oracleAsDecider sA`（函数相等 ⇒ `M.orun A = M.orun (oracleAsDecider sA)`），
`peak_space_poly` 给出机器义务需要的指数 `e`，`hSim` 给出那台 `SpaceDecider`。

`peak_space_poly` 的内容：`(n^d+d) + askCells sA (n^d+d) ≤ n^e + e`，做法是把
`8·(kA+mA+(n^d+d)^{dA}+dA+1)² + (n^d+d)` 写成 `ℕ[X]` 在 `n` 处的值
`q := C 8 * (C(kA+mA) + (X^d + C d)^{dA} + C dA + C 1)^2 + (X^d + C d)`，
再用 `Growth.exists_pow_add_bound`（`∃D, q.eval n ≤ n^D+D`）+ `Growth.add_budget`
合成；`n = 0` 由 `e` 里直接塞读数兜住。⇒ §3 的显式账正式成为**一个** `s.d`。

## 8.3 第 5 / 6 条各自的前提（精确）

- 第 5 条：`hA : oracleLang A ∈ PSPACE` + `hQ`（模型补丁：查询 ≤ 空间界）+ `hSim : InlineSimSpec`
  （有限状态通用模拟机）。**三个都不能去**：`hA` 由 §5 必要；`hQ` 由 `spamOTM` 必要；
  `hSim` 就是机器本身。
- 第 6 条：`hA` + `SpaceInterp A`（或 §6 的 `pspaceWith_eq_pspace_of_spaceInterp`，只吃 `hI`）。
  `⊇` 无条件（`pspace_subset_pspaceWith`）。这条**没有**再加新前提。

## 8.4 还剩什么

1. `InlineSimSpec` 实体化：一台 `TM (Fin k) (Fin m)` 上的通用模拟机（模拟带 + 状态寄存器 +
   查询时顺带跑 `sA` 再写回）。仓库自评 1500–3000 行，与
   `DeciderExists.UniversalSpaceSim` / `UniversalSim.UniversalSpaceSimFin` 同一台。
2. 模型决策（主线拍板）：修 `Cfg.space` 把 `buf` 记进去（新 `PSPACEWithB`）还是保留
   `hQ` 作显式前提（本文件走的就是这条）。
3. 若走 `PSPACEWithB`：`pspace_subset_pspaceWithB` 仍无条件，但 L16 的
   `oracleP_subset_pspaceWith` / `NPSliceSearchWith` 那条链要按新 def 重搬一遍。
