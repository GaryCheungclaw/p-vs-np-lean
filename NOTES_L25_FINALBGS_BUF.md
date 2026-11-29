# NOTES · L25 —— 终稿前提按 L24 改写：`hB`（类级）→ `hBufBdd`（机器级）

日期：2026-11-29 ｜ 文件：`PvsNP/FinalBGS.lean`（323 行）｜ **EXIT=0，零 error、零 sorry，公理白名单**

判据（原始输出）：

```
$ export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/FinalBGS.lean > /tmp/l25.log 2>&1; echo EXIT=$?
EXIT=0
```

`#print axioms` 全表（文件尾）：全部 ⊆ `{propext, Classical.choice, Quot.sound}`。

**只改了两个文件**：`PvsNP/FinalBGS.lean`（改）+ 本 NOTES（新增）。没碰任何别的 `.lean`。
（为了让 `import PvsNP.BufMon` 可用，跑了一次 `lake env lean -o .lake/build/lib/lean/PvsNP/BufMon.olean PvsNP/BufMon.lean`
——不是 `lake build`，只是给 L24 的模块补一个 olean。）

---

## 0. 一句话

**第 3 条前提从「类级 `PSPACEWith A ⊆ PSPACEWithB A`」（L24 判定很可能为假）改成
「L16 那台切片搜索机全程 `space + buf ≤ |x|^d + d`」（逐字 `BufBudgetRun M A d`）**，
装配重接后**结论不变**（`BGSPremises → ∃ A, P^A = NP^A`），前提仍是 **4 条（3 条未证）**。

---

## 1. 改完的四条前提交表

| # | 字段 | 精确陈述 | 级别 | 状态 | 供给 |
|---|---|---|---|---|---|
| 1 | `hPS` | `PSPACE ⊆ OracleP A` | 类级 | **已证（`A = codeOracle2`, `d=1`）**；一般 `A` 未证 | L15b `pspace_subset_oracleP_codeOracle2_d1` |
| 2 | `hInterpB` | `SpaceInterpB A`（每台 `OAcceptsInSpaceB` 机被某 `SpaceDecider` 模拟） | 类级 | **未证** | `A ∈ PSPACE` + `InlineSimSpecB`；本体 1500–3000 行 |
| 3 | **`hBufBdd`** | `∀ W q, W ∈ OracleP A → BufBudgetRun (sel W q).M A (sel W q).d` | **机器级** | **未证** | 监视机（`BufMon` 规格已绿，`OTM` 实体未造） |
| 4 | `hNP` | `SliceFamilyCorrect A sel`：`x ∈ sliceOf W q ↔ OAcceptsInSpace (sel W q).M A x (n^d+d) (configCount …)` | **机器级**（指名机） | **未证** | 证书枚举 + 内联验证器（≈1500–3000 行） |

- `sel : (W : Language) → ℕ[X] → SliceMachine` 是**数据**（L16 的机器族），不是命题前提
  —— 有了它，`hBufBdd` 才能**指名同一台机**说预算。前提计数仍是 4。
- 与 L23 的差别只在 #3：`hB : PSPACEWith A ⊆ PSPACEWithB A`（类级）**删掉**；
  `hNP` 从类级包含换成**指名机器**的形式（内容不变，见 §3）。

---

## 2. 为什么 #3 不能要类级版本（L24 的机检证据）

1. **类级版本很可能为假**。`not_bufBudgetRun_spamOTM`：`spamOTM` 空间恒 `|x|+1`、
   查询缓冲每步 +1，于是 `BufBudgetRun spamOTM A d` 对**任何** `d` 都假 ——
   旧口径的「空间」**完全不管缓冲**。旧口径机在空间 `n+1` 里能把 `buf` 写到长 `2^n`
   （问一个指数长的查询），新口径要求 `buf ≤ |x|^d + d`（多项式），连**命名**都做不到。
2. **闸门会改变语言**。`mon_rejects_accepted_witness`：`spamAcceptOTM` 1 步接受 `[]`，
   它预算 `0` 的监视机**拒绝** `[]`。所以「监视机 + 任意预算」≠ 原语言，
   无条件的桥接必须额外知道「**接受的那次运行**不超预算」。
3. ⇒ 能要的只有单机级：`BufMon.mem_spaceWithB_of_bufBudget`（同一台机 + `BufBudgetRun`
   ⇒ `∈ PSPACEWithB A`）。本文件的 `hBufBdd` 就是它的前提，逐字。

---

## 3. 新链条（与 L23 的对照）

```
OracleP A ⊆ PSPACEWithB A            free_oracleP_subset_pspaceWithB        （无条件）
OracleNP A ⊆ PSPACEWithB A           hNP + hBufBdd 经 mem_spaceWithB_of_bufBudget
PSPACEWithB A ⊆ PSPACEWithRunB A     free_globB_subset_runB                 （无条件）
PSPACEWithRunB A ⊆ PSPACE            hInterpB（pspaceWithRunB_subset_pspace_of_interpB）
PSPACE ⊆ OracleP A                   hPS
⇒ OracleP A = OracleNP A             OracleP_subset_OracleNP + antisymm（L7 Verifier）
```

**丢掉了什么（要明说）**：L23 的类级定理 `pspaceWith_subset_oracleP_of_premises`
（`PSPACEWith A ⊆ OracleP A`，吃 `hB`）**不再存在**。它正好等价于要那条被判定很可能
为假的 `hB`。现在只有 **`NP^A` 那一侧**被推过 `PSPACEWithB`：
`npOracle_subset_pspaceWithB_of_premises : OracleNP A ⊆ PSPACEWithB A`。
崩解只需要这一侧（`OracleP ⊆ OracleNP` 是定义），所以**结论强度没变**。

**同时保住的**：`npOracle_subset_pspaceWith_of_premises`（`OracleNP A ⊆ PSPACEWith A`）
现在是**推论**（经无条件 `subsetB_subset`），也就是 L23 的 `hNP` 从前提降成了定理 ——
这证明换机器级**没丢东西**；再加上 `npsliceSearchWith_of_sliceFamily`
（新的两条 ⇒ L16 原义务 `NPSliceSearchWith`），双向对上。

装配不再用 `p_eq_np_of_pspace_subset_p`（它的 `hSeg` 要类级 `PSPACEWith ⊆ OracleP`），
直接在 `collapse_of_premises'` 里写 `Set.Subset.antisymm`。

---

## 4. 诚实性检查（没有一条前提是结论换皮）

结论：`OracleP A = OracleNP A`。

1. `hPS`：只给 `⊆` 一半，量化里不出现 `OracleNP`，无「相等」。
2. `hInterpB`：只谈**单台机器**被 `SpaceDecider` 模拟，不出现 `OracleNP`、`OracleP`。
3. `hNP`（`SliceFamilyCorrect`）：L16 的真内容（路径 DFS 认切片语言），机器由 `sel` 指名；
   **单独不给** `NP^A ⊆ PSPACE^A` —— 那还要 #3。
4. `hBufBdd`（`SliceFamilyBudget`）：只有 `BufBudgetRun (sel W q).M A (sel W q).d`，
   一台指名机 + 一个指名 `d`，全程 `space + buf ≤ |x|^d + d`。
   **不含**任何类、任何包含关系、任何 oracle 语义。

⇒ 四条合起来才出结论。并且：`hNP` 与 `hBufBdd` **互不蕴含**
（语言正确性 vs 空间记账；`spamOTM` 就是「认得出但顶穿」的机检见证）。

---

## 5. 本文件新增/改名的定理

| 定理 | 陈述 | 前提 |
|---|---|---|
| `SliceMachine`（结构）、`sliceOf`、`mem_sliceOf` | 机器数据 / 切片语言 | 定义 |
| `SliceMachine.S` / `.T` / `.accepts_unfold` | 预算记号摊平回定义体 | `Iff.rfl` |
| `SliceFamilyCorrect` / `SliceFamilyBudget` | 上述 #4 / #3 的陈述 | 定义 |
| `npsliceSearchWith_of_sliceFamily` | 新 #4 ⇒ `NPSliceSearchWith A` | 无 |
| `npOracle_subset_pspaceWithB_of_premises` | `OracleNP A ⊆ PSPACEWithB A` | `hNP` + `hBufBdd` |
| `npOracle_subset_pspaceWith_of_premises` | `OracleNP A ⊆ PSPACEWith A` | 同上（推论） |
| `pspaceWithB_subset_oracleP_of_premises` | `PSPACEWithB A ⊆ OracleP A` | `hInterpB` + `hPS` |
| **`collapse_of_premises`** / `'` | **`BGSPremises → ∃ A, P^A = NP^A`** | 四条 |
| **`collapse_d1`** / `premises_of_d1` | `P^codeOracle2 = NP^codeOracle2` | `hd` + 三条 |

（`free_*` 与 `supply_*` 原样保留。）

---

## 6. 还剩什么

1. **造机器**（两条老账，行数不变）：`InlineSimSpecB` 本体（#2 的供给）；
   L16 切片搜索机 `sel` 的实体（#4 的供给）。
2. **新的第三台机**：#3 要求「那台切片搜索机**带预算**」。`BufMon` 给的是**规格**
   （`monStep`/`monRun`）不是 `OTM` 实体，且它的闸门**会改变语言** ——
   所以不能拿监视机顶替；要做的是把「搜索机本身写成顺手记 `buf` 账」的机器。
3. **模型层**（L24 §6 老账）：`Cfg.space` 不含 `buf`，这是「旧口径空间 ≠ 真实空间」的根；
   若改 `SpaceSim.lean:26` 把 `buf` 记进去，`hBufBdd` 会从前提变成定理（不在本棒范围）。
