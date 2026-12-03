# SEMANTIC_BRIDGE.md：口径桥，我们证的到底是什么

本文只回答一件事：**能对外说什么，不能说什么**。不改任何 `.lean` 证明。
依据：`AUDIT_REVIEW.md` §1、§2、§9。

---

## §1 我们证的类

定义在 `PvsNP/SpaceSim.lean:58-65`。`acceptsInSpace M x S` 是四件事的组合：

1. **限时模拟**。跑 `M.runInSpace S (configCount k m S)` 步。
2. **单带**。`TM (Fin k) (Fin m)` 是单带机。
3. **输入计入空间**。`Cfg.space` 把输入格和头格都算进空间。
4. **弱口径超时**。跑满步数没进接受态就返回 `false`。不停机和拒绝不可区分。

教科书 `DSPACE(S(n))`：多带，只算工作带，输入只读不计，机器处处停机，双向真判定。
和我们不是同一个谓词。

### 1.1 双向差距（逐条）

| # | 差什么 | 标准名字 | 现在 Lean 里有什么 | 要不要补 |
|---|---|---|---|---|
| 1 | 超时即拒绝，不停机也算拒绝；标准要求处处停机 | `DSPACE` 的 halting 要求；弱口径 `InSpaceWeakly` vs 严格 `InSpaceStrictly` | 两个定义都有（`ClockStrict.lean:23-29`）；`strictly_imp_weakly` 已证（严格 ⇒ 弱） | 反向只在停机机器上成立。可选补 `acceptsInSpace_mono_of_halts` |
| 2 | 单带；标准是多带 | 多带→单带模拟，空间 `O(S)`（常数因子内保持） | 无 | 要对外说教科书 `PSPACE` 才必须补；只是说 ①②（见 §2）不必 |
| 3 | 输入计入空间；标准只算工作带 | 输入只读不计，差一个 `n` 的加项 | 无单独陈述 | 不必单独补。多带模拟那条里用 `n^d+d` 的 `d` 吸收常数和 `n` 项 |
| 4 | 弱口径对 `S` 不单调（非停机机器上存在 `S=1` false、`S=3` true） | 标准 `DSPACE` 对 `S` 单调 | 无 | 对主定理无影响：打印机与 oracle 用同一个 `S`。可选补反例，把边界写死 |
| 5 | `d=0` 分支 | 见 §3 | `PSPACE` 定义本身正确 | 只改文档措辞 |

结论：**已证的包含链是**

```
DSPACEStrict  ⊆  PSPACE  ⊆  OracleP codeOracle2
   ClockStrict:42      CollapseExactD0Final:388
```

`DSPACEStrict` 是单带、`n^d+d` 预算、处处停机的严格类。它比教科书 `DSPACE` 也多一条单带限制。

---

## §2 主定理的三种 headline（按强度降序）

### ① 字面口径（已证）

```
PSPACE_weak ⊆ P^codeOracle2
```

`PSPACE_weak` 就是 `PvsNP/SpaceSim.lean:130` 那个定义：单带、输入计入空间、超时即拒绝。
Lean 定理：`pspace_subset_OracleP_unconditional_final`（`CollapseExactD0Final.lean:388`）。

### ② 严格子类口径（已证）

```
DSPACEStrict ⊆ P^codeOracle2
```

由 `DSPACEStrict_subset_PSPACE`（`ClockStrict.lean:42`）加 ① 立即得到。
Lean 定理：`DSPACEStrict_subset_OracleP_codeOracle2`（`CodeOracleStrict.lean:369`，直接证明），
另有组合版 `headline_strict_via_pspace`（`HeadlineStrict.lean`）。

这比 ① 更接近教科书：多一条处处停机，预算形状 `n^d+d` 写成显式多项式。只差多带模拟。

### ③ 教科书口径（未证）

```
PSPACE_textbook ⊆ P^A          （A = codeOracle2）
```

需要两层当前未形式化的桥：

1. **多带 → 单带**：标准模拟，空间 `O(S)`，`d` 取够大吸收常数因子和有限短输入。未 Lean。
2. **弱 = 严格**：`PSPACE ⊆ DSPACEStrict`。`PspaceOracle.lean:118-125` 把它等价成 `PSPACEHalting`，明确未证。反方向 `DSPACEStrict ⊆ PSPACE` 已证。

### 结论

**能对外说的只有 ①②。** ③ 只能写成条件式：
"若补上多带模拟与 `PSPACEHalting` 两条引理，则教科书 `PSPACE ⊆ P^codeOracle2`"。

还有一条要一起说清：`codeOracle2` 是合法通用 oracle，但不是标准 PSPACE 完全 oracle（`AUDIT_REVIEW.md` §5）。说 `P^codeOracle2 = PSPACE` 也要按 ① 的弱口径说。

---

## §3 `d = 0` 的写法

`d=0` 的预算是 `|x|^0 + 0 = 1`。

`init` 的初始格局空间：非空输入是 `|x|`，空输入是 1。
所以 `|x| ≥ 2` 时初始格局就超出预算，`runInSpace` 返回 `none`，`acceptsInSpace = false`。
`d=0` 的 `SpaceDecider` 只能覆盖 `|x| ≤ 1`。

正确写法：

> `d=0` 是**预算 1 的退化分支，只覆盖 `|x| ≤ 1`**。

不许写成：

> ~~`d=0` 是常数空间分支~~ / ~~`d=0` 对应 `SPACE(1)`~~

理由：教科书 `SPACE(1)` 能读完整输入，包含所有正则语言。`d=0` 这一片不是它。
`PSPACE` 作为并集不受影响：`d=1` 覆盖线性空间，`d ≥ c+1` 覆盖 `n^c`。

---

## §4 审稿人一句话口径

> 我们在 Lean 里机检了 `PSPACE_weak ⊆ P^codeOracle2`，其中 `PSPACE_weak` 是单带、输入计入空间、超时即拒绝的弱口径；它的严格子类 `DSPACEStrict`（单带、`n^d+d`、处处停机）也已机检塌缩。教科书 `PSPACE ⊆ P^A` 还差多带模拟与弱严格桥两层，未形式化。

### 禁止措辞清单

| 禁止 | 原因 | 改成 |
|---|---|---|
| 证明了 `PSPACE ⊆ P^A` | ① 不是教科书 PSPACE | `PSPACE_weak ⊆ P^codeOracle2`，或 ② |
| `d=0` 是常数空间 | 只覆盖 `|x| ≤ 1` | 预算 1 的退化分支（§3） |
| 等价于标准 `DSPACE` | 弱口径只是包含严格口径 | "严格子类已证，反方向未证" |
| `acceptsInSpace` 对空间单调 | 非停机机器上不单调 | 不提，或加"停机机器上单调" |
| `codeOracle2` 是标准 PSPACE 完全 oracle | 只是合法通用 oracle | "通用 oracle，不是标准完全 oracle" |
| 无条件证明了 `P = NP` / `P ≠ NP` | 本仓库没有这条 | 只陈述塌缩定理本身 |
| 覆盖所有空间类 | 只覆盖 ①② 两个类 | 点明两个类 |

---

_本文只新增 `SEMANTIC_BRIDGE.md`，未改任何 `.lean` 与已有文档。_
