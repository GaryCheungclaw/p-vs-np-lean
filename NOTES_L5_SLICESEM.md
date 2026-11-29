# NOTES_L5_SLICESEM —— 切片语义桥出口规格

文件：`PvsNP/SliceSemBridge.lean`（新，只读依赖 `PvsNP.CodeOracleRoute`）
gate：`lake env lean PvsNP/SliceSemBridge.lean` → **EXIT=0，零 error，零 sorry**
公理：12 条定理全部只 `propext / Classical.choice / Quot.sound`（逐条 `#print axioms` 验过）

自查等价件（防重复）：`TqbfRoute.lean:121 oracleSliceLang_upspace` 只覆盖
`A = upspaceOracle`（`rfl`）；对 `codeOracle2` **没有**任何展开引理。本文件补上。

---

## 1. 无条件得到的（可直接给 L2b 吃）

| 定理 | 内容 | 备注 |
|---|---|---|
| `queryEval_slice_unfold` | `eval A (.slice j q) x = true ↔ ∃ y, |y| = q.eval |x| ∧ enumDecider j 在 A 下接受 y` | 纯定义展开，任意 `A` |
| `mem_oracleSliceLang_iff_exists_relative` | `x ∈ oracleSliceLang A j q ↔ ∃ y, |y|=q.eval|x| ∧ y ∈ oracleRelativeLang A j` | 中间形态 |
| **`oracleSliceLang_codeOracle2_iff`** | **第 2 条硬出口**：`x ∈ oracleSliceLang codeOracle2 j q ↔ ∃ y, |y| = q.eval |x| ∧ ((enumDecider j).M.orun codeOracle2 (p.eval |y|) (oinit y)).cfg.state = accept` | **无条件真定理**，逐字就是 `AnsMachine.ansOTM_accept_iff` 的 RHS |
| `oracleSliceLang_codeOracle2_iff_decide` | 同上但把 RHS 写成 `@decide (∃ y, …) (Classical.propDecidable _) = true` | 便于定向 `simp`（不让 `decide_eq_true_eq` 先吃掉外层） |
| `codeOracle2_query_decide` | `codeOracle2 (codeQuery s z S) = true ↔ acceptsInSpace s.M z S` | 即 `codeOracle2_codeQuery`；**只对编码串成立** |
| `oracleRelativeLang_upspace` | `oracleRelativeLang upspaceOracle j = relativeLang j`（`rfl`） | 与 `Collapse` 的接口核对 |

**第 2 条成没成：成。** 无条件、零 sorry、公理干净。它与 `AnsMachine.lean:57` 的
`ansOTM_accept_iff` 右边的形状逐字相同（那边 `rw [hCore x, oracleSliceLang, Set.mem_ofPred_eq]; simp only [QueryKind.eval, decide_eq_true_eq]`，本文件的
`queryEval_slice_unfold` 就是那一步的独立定理版）。

### 一个必须说清的边界
`codeOracle2` 的 `decide` 命题**不能**在 `orun` 的整棵查询树上逐点替换。
`orun` 运行时问的串不一定是 `codeQuery s z S` 形（只有点值等式
`codeOracle2_codeQuery` 对**编码串**有效），所以「把 `codeOracle2` 换成显式 `∃ s z S`」
只发生在**单点**层面。这也是为什么内联应答机（把 oracle 消掉）比「点值等式拼装」贵：
要证「应答机等价于 `codeOracle2`」，必须对**任意**串给出应答语义，而不是只对编码串。

## 2. 条件式得到的（第 3 条）

| 定理 | 条件 | 结论 |
|---|---|---|
| `slice_lang_pspace_bound` | 无（定义翻面） | `oracleSliceLang A j q ∈ PSPACE ↔ ∃ s : SpaceDecider, ∀ x, acceptsInSpace s.M x (|x|^s.d+s.d) ↔ x ∈ L` |
| `slice_lang_pspace_of_decider` | `SliceGapFor A`（即 `CodeOracleObligations` 第二条） | 切片 `∈ PSPACE` |
| `pspace_bound_of_cert_decidable` | `CertPredSpaceDecidable A j q`：证书存在谓词 `∃ y, |y|=q.eval|x| ∧ y ∈ oracleRelativeLang A j` 被某台空间 `n^d+d` 机器判定 | 切片 `∈ PSPACE` |
| `codeOracle2_slice_gap_iff` | 无 | `SliceGapFor codeOracle2` 在 `(j,q)` 上 ↔ 该切片 `∈ PSPACE` |

**第 3 条给了什么条件：** 三个等价/蕴含层次，全部**真**、**不假设结论**：

1. `PSPACE` 归属 = 存在一台 `SpaceDecider` 判定它（定义层面，无缺口）；
2. 只要**证书存在谓词**空间可判定 → 切片 `∈ PSPACE`（纯语义条件，不造机器）；
3. 义务形态就是 `SliceGapFor codeOracle2`，与 `PSPACE` 归属逐字等价。

### 缺什么（明写）
- **缺 Savitch（NPSPACE ⊆ PSPACE）**。`m := q.eval |x|` 是 `|x|^k` 量级，长度 `m` 的证书有
  `2^{|x|^k}` 个；一台**确定性**空间 `n^d+d` 机器必须把这 `2^{|x|^k}` 个候选扫过去 ——
  这不是多项式空间能做到的，除非走「猜 + 验」= NPSPACE，再靠 Savitch 压回 PSPACE。
- 仓库现状：`Collapse.lean:109` 的 `sorry` 正是这一格；`SelfRefSem.lean` 的 `hsem_iff_enumSem`
  只做了「`hsem` ⟺ 枚举语义」的**换写法**（`EnumSem` 里 `∃ y` 仍在，只是搬进设备语义），
  并没有把 `2^m` 个候选压成一台多项式空间机器。
- 所以 `SliceGapFor codeOracle2` 在本轮仍是**义务**，不是定理。本文件只把它与
  `PSPACE` 归属接上（`codeOracle2_slice_gap_iff`），不声称能证。

## 3. 条件式得到的（第 4 条）

| 定理 | 条件 | 结论 |
|---|---|---|
| **`weak_lang_eq`** | `∀ y, y ∈ oracleRelativeLang codeOracle2 j ↔ y ∈ oracleRelativeLang upspaceOracle j` | **对任意 `q`**：`oracleSliceLang codeOracle2 j q = oracleSliceLang upspaceOracle j q` |
| `slice_lang_eq_of_relative_eq` | 任意 `A, B` 在 `relativeLang j` 上一致 | 所有 `q` 的切片一致（`weak_lang_eq` 的骨架） |
| `slice_lang_eq_of_oracle_eq` | `A = B`（`funext` 层） | 所有切片一致 |

**第 4 条给了什么条件：** 「`q` 的求值只依赖 `relativeLang j` 的成员关系」这个说法
可以**精确化**成上面第一条：`.slice j q` 分支里的 `orun A` 恰好就是 `.relative j` 分支的
同一段代码（`QueryKind.eval` 两个分支共用 `d.M.orun O (d.p.eval |y|) (d.M.oinit y)`），
所以切片语言**只经 `oracleRelativeLang` 依赖 `A`**。条件只需 `↔`（不需要 Boolean 相等），
且**对 `q` 无条件** —— `q` 只出现在 `∃ y, |y| = q.eval |x|` 这个长度约束里，两边共用。

推论（给下游的用法）：要证 `oracleSliceLang codeOracle2 j q ⊆ oracleSliceLang upspaceOracle j q`
（或反之），**只要**给出 `relativeLang j` 层面的包含/一致，不必碰切片内层的 `∃`。
把 `upspaceOracle` 换成任何「在 `relativeLang j` 上等价」的 oracle 也成立。

## 4. 建议的接入点（不改任何已存在文件）

- L2b 的 `ansOTM_accept_iff`：把 `hCore` 的右边直接 `rw [← oracleSliceLang_codeOracle2_iff]`
  （或反向），免掉它现在那段 `simp only [QueryKind.eval, decide_eq_true_eq]`。
- 若要证 `SliceGapFor codeOracle2`：先用 `mem_oracleSliceLang_iff_exists_relative` 把切片
  化成证书存在谓词，再攻 `CertPredSpaceDecidable codeOracle2 j q`（缺口 = Savitch + 应答机空间）。
- `weak_lang_eq` 的用法：把「切片语言」从 `codeOracle2` 搬到 `upspaceOracle`（那边有
  `oracleSliceLang_upspace`、`sliceLang` 的现成引理），代价只有 `relativeLang j` 的一致性。

## 5. 规矩遵守

- 未改任何已存在 `.lean`；新建仅 `PvsNP/SliceSemBridge.lean` + 本 NOTES。
- 未跑 `lake build` / `tools/gate.sh`；未开子代理；未碰 `AnsMachine.lean` /
  `LayoutInputTM.lean` / `SliceOAssemble.lean`。
- `git add` 只加这两个文件，`--amend` 未用。
