# NOTES · L7 证书搜索（`CertSearch.lean`）

## 结论一句话

**框架里没有非确定性机**（全仓库 `PvsNP/*.lean` 只有确定性 `TM` / `OTM`，
`orun`/`run` 都是函数），所以「非确定猜证书 → Savitch 转确定」在这套形式化里**没有对象**；
不硬造 NTM，改走：**计数钉子（预算 < 候选数）+ 无条件装配（证书搜索机 ⇒ 切片空间判定器）
+ PT 版障碍（⇒ 全切片 ∈ `P^A` ⇒ BGS 坍缩）**。零 sorry，9 条定理，EXIT=0，
公理只 `propext / Quot.sound / Classical.choice`。

## 交接卡的一条前提要改（重要）

卡上说「`2^{|x|^k}` 个候选，确定性多项式**空间**扫不完 ⇒ 缺 Savitch」。

**空间侧不需要 Savitch。** 带 `m` 位计数器的穷举只需空间 `O(m + S)`
（候选逐个重算、不存表，时间换空间），对 `m = q.eval|x| ≤ |x|^k` 与内层判定器空间
`p.eval|y|` 都是多项式 ⇒ **`SliceGapStrictForO`（只卡空间 `|x|^d+d`、时间给到
`configCount` 指数档）在数学上可达**，取 `d ≥ deg q` 即可。所以：
* 空间版的缺口是**纯工程**（在 Lean 里把枚举拼成 OTM），不是数学；
* 真正不可能的是 **PT 版**（`|x|^e+e` 步装不下 `2^{|x|^k}` 次判定）—— 就是 L2b 的 G3。

## 本文件交了什么（`PvsNP/CertSearch.lean`，251 行）

| 定理 | 内容 | 备注 |
|---|---|---|
| `certInj` | `Fin m → Bool` 单射进「长度 `m` 的位串」 | 候选数 ≥ `2^m`，不用 Fintype 实例 |
| `certConfigCount_le_two_pow` | `configCount k m S ≤ 2^(k(S+1)+(m+1)S+1)` | 只 `propext/Quot.sound` |
| `configCount_lt_certCount` | `n^e ≤ q.eval n`、`e ≥ d+2` ⇒ 终有 `configCount k m (n^d+d) < 2^(q.eval n)` | **算术钉子**：任何固定空间档的配置预算 < 候选数 |
| `CertSearchable`（def） | 确定性机：空间 `\|x\|^d+d`、`configCount` 步停机、接受 ⟺ 证书存在 | 第 1 条的**规格** |
| `sliceOAt_of_certSearchable` | 单实例：规格 ⇒ 切片空间判定器 | 第 1 条的最小交付接口 |
| `certSearchable_iff_spacedDecider` | `CertSearchable` ⟺ 「带空间界的切片判定器」 | **无白吃的午餐**：与 L2b G1 同一件事 |
| `sliceGapStrictForO_of_certSearch` | 全档 ⇒ `SliceGapStrictForO A` | **第 3 条，无条件** |
| `codeOracle2_sliceGap_of_certSearch` | `codeOracle2` 实例 | = `CodeOracleObligations` 第二条 |
| `CertSearchablePT`（def） | 时间换 `\|x\|^e+e` | PT 版规格 |
| `sliceGapStrictForOP_of_certSearchPT` | PT 全档 ⇒ `SliceGapStrictForOP A` | 与 `AnsMachine` 同口径 |
| `oracleP_of_certSearchPT` | PT 全档 ⇒ 每片 ∈ `P^A` | **障碍**：接 `bgs_collapse_of_sliceP` 即坍缩 |

## 障碍写死的准确读法（别夸大）

`configCount_lt_certCount` 只否掉「**每步前进一个候选**」这一族枚举策略的预算表，
**不是**任何算法的下界——聪明算法（不逐候选）不被排除，那正是 P vs NP 本身。
所以结论是：**PT 版证书搜索不可能靠「造台枚举机」得到**，它要么是假的（G3），
要么等价于坍缩；空间版则真的可造，只是工程量大。

## 三条备选口径（下一步选一条）

1. **真造 `certSearchTM`（空间版，可行）** —— 枚举 `2^m` 个位串 + 每次内联跑
   `enumDecider j`（预算 `p.eval |y|`），空间 `O(m+S)`、时间 `configCount`。
   需要「内联跑任意 OTM」的通用解释器（仓库有 `AskDevice`/`Interp` 一类部件）。
   **估 1500–3000 行**（参照 `ApplyTM` + `AskLoopNDec` + `T3_step` 链的量级），
   拆 8–12 个子卡；一旦有，`sliceGapStrictForO_of_certSearch` 直接接死。
2. **TQBF / PSPACE-完备路线（绕开枚举机）** —— 把 `codeOracle2` 每片归约到 TQBF，
   吃 `TqbfRoute` 已 Prop 化的两条（`PSPACE ⊆ P^A`、`SliceGapFor A`）。
   需要真 TQBF 判定器（同样是造机），**估 ≥2000 行**，且仍要处理
   `oracleSliceLang` 与 TQBF 的归约正确性。性价比低于 1。
3. **口径收口（便宜、稳）** —— (a) 消解 `SliceGapStrictForOP` 在两处
   （`AnsMachine.lean` 与 `SliceOAssemble.lean`）的重名：一侧改名为 `…OP'` +
   一条 `Iff.rfl` 桥；(b) 把 `oracleP_of_certSearchPT` 接到
   `SliceOAssemble.bgs_collapse_of_sliceP`，形成单前提的完整坍缩链
   `CertSearchablePT codeOracle2 ⇒ ∃ A, P^A = NP^A`。**估 60–120 行**，
   零新机器，只加不删。

## 工程备注（给下一个人）

* `SliceSemBridge.olean` 之前**没编**（只提交了 .lean），我用
  `lake env lean -o .lake/build/lib/lean/PvsNP/SliceSemBridge.olean PvsNP/SliceSemBridge.lean`
  补的（3 秒）。`SliceOAssemble.lean` 同样没编；本文件**不 import** 它，因为
  它与 `AnsMachine.lean` 都定义 `SliceGapStrictForOP`，同时 import 会重名冲突。
* `PvsNP/SpaceQuery2.lean` 已有同名 `configCount_le_two_pow`，本文件的版本改名
  `certConfigCount_le_two_pow` 以避让。
* 复现 gate：
  `export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/CertSearch.lean`
  → EXIT=0、零 error、零 sorry、公理白名单。
