# L20 · 新口径 `PSPACEWithB`：把查询串计入空间

对象：`PvsNP/PSPACEWithB.lean`（500 行，新增；**未改任何已存在 `.lean`**）。
基线：`6effa9b`（L19b，`SpaceInterp.lean` 588 行）。
判据：`lake env lean PvsNP/PSPACEWithB.lean` → EXIT=0、零 error、零 sorry、
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。

---

## 0. 一句话结论

L19b 钉死了旧口径的模型缺陷：`Cfg.space = |left|+1+|right|` **不含** `OCfg.buf`，
于是 `PSPACE^A` 的机器能在空间 `|x|+1` 里把查询写到长 `configCount ≥ 2^{n^d}`
（`spamOTM`）。新口径把 **`space + buf.length`** 记成空间，标准复杂度定义的读法。
买到的东西很具体：

* **查询长 ≤ `|x|^d + d` 由定义给出（无条件）** —— 旧口径要前提 `hQ`
  （`QueryBoundedRun`，且 `not_queryBoundedRun_spamOTM` 证它不自动成立）。
* `OracleP A ⊆ PSPACEWithB A` **无条件**（第 5 条），`queryBounded_of_pspaceB`
  **无条件**（第 6 条）。
* 旧链的三条前提 `hA + hQ + hSim` 压成 **`hA + hSim`**：模型层前提整个消失。

---

## 1. 定义（§1）

```
OAcceptsInSpaceB M A x S T  :=
    (M.orun A T (M.oinit x)).cfg.state = M.accept
  ∧ ∀ t ≤ T, (M.orun A t (M.oinit x)).cfg.space
             + (M.orun A t (M.oinit x)).buf.length ≤ S
```

与 `OAcceptsInSpace`（`OracleInline.lean`）**逐字相同，只换空间度量**。

关系（§1）：

| 定理 | 内容 | 状态 |
|---|---|---|
| `spaceB_imp_space_and_buf` | `spaceB ⇒ space` 且 `buf ≤ S` | ✅ 无条件 |
| `spaceB_mono` | `S ≤ S'` 单调 | ✅ 无条件 |
| `spaceB_transfer` | `spaceB ⇒ space`（同机同 `S` 同 `T`） | ✅ 无条件 |
| `space_does_not_imply_spaceB` | **反向不成立**，`spamAcceptOTM` 见证 | ✅ 无条件 |

**反向见证 `spamAcceptOTM`**：一步写一位缓冲（`buf = [true]`）后进接受态、头不动，
空间恒为初格局空间。在 `x = []`、`S = 1`、`T = 1` 上 `OAcceptsInSpace` 成立
（空间 `1 ≤ 1`），但 `space + buf = 1 + 1 = 2 > 1`，`OAcceptsInSpaceB` 不成立。
（和 L19b 的 `spamOTM` 是同一现象；这里额外要一台**会接受**的机器，故自建
一个两状态件，40 行，不重证 `spamOTM` 的轨迹。）

注意：**`space ≤ S` 与 `buf ≤ S` 不能相加**成 `space + buf ≤ S`（`S-1` 与 `1` 就是反例），
所以不能把 `spaceB` 拆成「旧口径 + 缓冲界」两半 —— 台账就是 `space + buf ≤ S` 这一条。

---

## 2. 两个类（§2–§3）

| 类 | 定义 | 用途 |
|---|---|---|
| `BufBudgetRun M A d` | **所有**输入、所有 `t ≤ T`：`space + buf ≤ |x|^d + d` | 标准读法 |
| `PSPACEWithB A` | `∃ k m M d, BufBudgetRun M A d ∧ (x ∈ L ↔ T 步接受)` | **标准读法**（所有输入记账） |
| `PSPACEWithRunB A` | `∃ k m M d, ∀ x, x ∈ L ↔ OAcceptsInSpaceB M A x S T` | **逐运行读法**（只在接受那次记账） |

`PSPACEWithB A ⊆ PSPACEWithRunB A`（`globB_subset_runB`，无条件）；反向要监视机（§5 讨论）。

**为什么把 `PSPACEWithB` 定成标准读法**：标准复杂度定义里空间界对**所有输入**成立
（否则那台机就不是空间-`S` 机），而且这样 `PSPACEWithB ⊆ PSPACEWith`（第 4 条）
才无条件成立。逐运行读法保留为 `PSPACEWithRunB`，因为 L19b 的 `PSPACEWith` 正是那个形状，
后续路线可能要从它接。

---

## 3. 无条件结果（第 4–6 条）

| 定理 | 内容 | 状态 |
|---|---|---|
| `subsetB_subset` | `PSPACEWithB A ⊆ PSPACEWith A` | ✅ **无条件** |
| `globB_subset_runB` | `PSPACEWithB A ⊆ PSPACEWithRunB A` | ✅ 无条件 |
| `pspace_subset_pspaceWithRunB` | `PSPACE ⊆ PSPACEWithRunB A` | ✅ 无条件（缓冲恒空） |
| `oracleP_subset_pspaceWithB` | **`OracleP A ⊆ PSPACEWithB A`**（第 5 条） | ✅ **无条件** |
| `oracleP_subset_pspaceWithRunB` | 同上，逐运行读法 | ✅ 无条件（合成） |
| `queryBounded_of_pspaceB` | **查询长 ≤ `|x|^d+d`**（第 6 条，所有输入/所有步） | ✅ **无条件** |
| `queryBounded_of_runB` | 逐运行版（只对 `x ∈ L` 断言） | ✅ 无条件 |
| `queryBoundedRun_of_bufBudget` | L19b 的 `QueryBoundedRun` 在新口径下是**推论** | ✅ 无条件 |

### 第 5 条的证明（无前提、无解释器）

同一台机、同一 oracle、同一字母表。设 `L` 由 `M` 在时间 `p.eval n` 判定。

1. **指数**：`D` 取 `q := C 2 * p + X + C 1` 的单项指数（`Growth.exists_pow_add_bound`），
   则 `q.eval n = 2·p.eval n + n + 1 ≤ n^D + D`（`exists_two_mul_eval_bound`）。
   这样**一个** `D` 同时吃掉时间项和空间项，不用手工凑指数。
2. **步数**：`p.eval n ≤ n^D + D ≤ 2^{n^D+D} ≤ configCount k m (n^D+D)`；
   `k, m ≥ 1` 由 `Fin.pos M.toTM.start` / `Fin.pos M.toTM.blank` 取（`Fin 0` 无法构造机器）。
3. **空间**：`space ≤ |x| + 1 + t`（`OTM.orun_space_le` + `OTM.oinit_space`）、
   `buf ≤ t`（`orun_buf_length_le_init`）⇒ `space + buf ≤ n + 1 + 2t`；`t ≤ p.eval n` 时
   `≤ n + 1 + 2·p.eval n ≤ S`。
4. **冻结**：`t > p.eval n` 时已停机（`ODecidesInTime`），
   `OTM.orun_eq_of_halted_le` 把轨迹拉回 `p.eval n`，再用第 3 步的界。

一个坑：`ODecidesInTime` 里预算是 `(fun n => p.eval n) x.length`，和 `p.eval x.length`
**定义相等但语法不同**，`omega` 会把它们当两个原子（第一版就是这里翻车）。
修法：先 `have hhalt0 : … (p.eval x.length) … := (hdec x).1` 把 β-归约后的形状钉住再 `rw`。

### 第 6 条

`BufBudgetRun` 逐字就是「`space + buf ≤ S`」，查询串 = `buf` 当且仅当状态是 `ask`
（`OTM.ostep` 只在 `ask` 分支清空 `buf`。查询**内容**就是当时的 `buf`）。
于是 `buf.length ≤ space + buf.length ≤ S`。**这就是新口径的全部收益**：
旧口径下这条要 `hQ`，而 `hQ` 被 `spamOTM` 证伪（L19b §8）。

---

## 4. 新旧链对照：还缺什么

| 前提 | 旧链（L19b §8） | 新口径 |
|---|---|---|
| `hA : oracleLang A ∈ PSPACE` | 必需（内联要 `A` 的判定器 `sA`；`SpaceInterp A ⇒ A ∈ PSPACE` 是硬约束） | **仍然必需**（内联路线本质如此） |
| `hQ : QueryBoundedRun`（模型补丁） | 必需，且**不自动成立**（`not_queryBoundedRun_spamOTM`） | **消失**（`queryBoundedRun_of_bufBudget`） |
| `hSim : InlineSimSpec`（有限状态通用模拟机） | 必需 | **仍必需**（`InlineSimSpecB`） |

落地成两条定理：

* `spaceInterpB_of_memPSPACE`：`hA` + `InlineSimSpecB` ⇒ `SpaceInterpB A`（**不出现 `hQ`**）。
  证明与 L19b 的 `spaceInterp` 同构：`oracle_eq_asDecider` → `peak_space_poly` 给 `e` →
  `hSim` 造机器。差别只在**没有** `hQ k m M d` 这一项要传。
* `pspaceWithRunB_eq_pspace_of_interpB`：`SpaceInterpB A` ⇒ `PSPACEWithRunB A = PSPACE`
  （`⊇` 无条件）。

所以**旧链在新口径下缺的东西只有一样**：那台**有限状态的通用模拟机**
（`InlineSimSpecB` / L19b 的 `InlineSimSpec` / `DeciderExists.UniversalSpaceSim`，
仓库自评 1500–3000 行，状态集必须有限 —— `Retract` 搬不了「状态里装整条带子」的
`UniversalSim.lean`）。**建模层已清零。**

---

## 5. 两个遗留点（给主线拍板）

1. **`PSPACEWithRunB ⊆ PSPACEWith` 不在本文件**（只有标准读法的 `subsetB_subset`）。
   逐运行读法要这个包含，就得造一台**监视机** `M'`：模拟 `M`，同时把「往 `buf` 写了
   几位」记在带上（一元计数器，或把 `buf` 每位在带上复制一格），一旦
   `space + buf > S` 就进拒绝死循环；这样旧口径的「空间 ≤ S'+常数」自动变成
   「`space + buf ≤ S`」。这**本身就是一个机器构造**（估 150–300 行 + 正确性证明），
   与 §4 的通用模拟机是两块不同的活。**判断：不做**，因为标准读法（`PSPACEWithB`）
   已经把第 4 条无条件拿到，且更符合教科书定义。
2. **`PSPACE ⊆ PSPACEWithB`（标准读法）也不在本文件**，同一个监视机问题
   （`plainOTM` 在旧口径下靠 `runInSpace` 卡空间，标准读法要求机器自己卡）。
   `PSPACE ⊆ PSPACEWithRunB` 已无条件给出（`pspace_subset_pspaceWithRunB`）。

**建议（拍板依据）**：
* 主线若只需要「`P^A ⊆ PSPACE^A_B`、查询界免费、包含旧类」——用 `PSPACEWithB`（标准读法），
  第 4/5/6 条全部无条件，可以往前走。
* 主线若要 `PSPACE^A_B = PSPACE` 的**双向**，两条路任选：
  (a) 监视机（上面第 1 点，150–300 行）；
  (b) 直接走 `SpaceInterpB`（通用模拟机，1500–3000 行，但那是**本来就要付**的账，
      旧链同样躲不掉）。
  建议 (b)：新口径已经把 `hQ` 这条「假前提」消掉，剩下的正是项目既有的唯一机器缺口。

---

## 6. 交付清单（10 条定理 + 6 个定义，全部 EXIT=0）

定义：`OAcceptsInSpaceB`、`BufBudgetRun`、`PSPACEWithB`、`PSPACEWithRunB`、
`spamAcceptOTM`、`SpaceInterpB`、`InlineSimSpecB`。

定理：`spaceB_imp_space_and_buf`、`spaceB_mono`、`spaceB_transfer`、
`space_does_not_imply_spaceB`、`buf_le_of_bufBudget`、`queryBoundedRun_of_bufBudget`、
`subsetB_subset`、`globB_subset_runB`、`pspace_subset_pspaceWithRunB`、
`exists_two_mul_eval_bound`、`oracleP_subset_pspaceWithB`、`oracleP_subset_pspaceWithRunB`、
`queryBounded_of_pspaceB`、`queryBounded_of_runB`、`pspaceWithRunB_subset_pspace_of_interpB`、
`spaceInterpB_of_subset`、`spaceInterpB_iff_subset`、`spaceInterpB_of_memPSPACE`、
`pspaceWithRunB_eq_pspace_of_interpB`。

依赖记录：`OAcceptsInSpaceB` 之外只 import `PvsNP.SpaceInterp`（取 `QueryBoundedRun`、
`orun_buf_length_le_init`、`configCount_ge_two_pow`、`peak_space_poly`、`plainOTM` 系列）
与 `PvsNP.Growth`。**没有改任何已存在文件**。
（注：`SpaceInterp.olean` 在 `.lake/build` 里缺失，本棒用
`lake env lean -o .lake/build/lib/lean/PvsNP/SpaceInterp.olean PvsNP/SpaceInterp.lean`
补编了一次 olean，源码未动。）
