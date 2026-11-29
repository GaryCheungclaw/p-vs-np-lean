# NOTES_L23_FINALBGS · 新口径终稿（一页纸）

日期：2026-11-29 ｜ 文件：`PvsNP/FinalBGS.lean`（215 行）｜ **EXIT=0，零 error、零 sorry，公理白名单**
没改任何已存在 `.lean`；只新增本文件和本 NOTES。

---

## 0. 现在能对外说什么（一句话，别多说）

> **在四条明确写出的前提成立时**，存在一个 oracle `A` 使 `P^A = NP^A`；
> 其中「`PSPACE ⊆ P^A`」这一条已经在 `A = codeOracle2`、`d = 1` 口径下**机检无条件**，
> 其余三条是新旧口径之间的**机器构造义务**（监视机 / 通用空间模拟机 / NP 切片搜索机），仓库尚未造。

**不能说的话**：不能对外说「证明了 `P = NP`」「证明了存在 oracle 使 `P^A = NP^A`（无条件）」
「BGS 崩解已机检」。`collapse_of_premises` 的前提是真的、未证的，不是装饰。

---

## 1. 已机检的定理清单（本文件内，全部 `EXIT=0`）

| 定理 | 陈述 | 前提 |
|---|---|---|
| `free_oracleP_subset_pspaceWithB` | `P^A ⊆ PSPACE^A_B` | 无（L20 §5） |
| `free_pspace_subset_pspaceWithRunB` | `PSPACE ⊆ PSPACE^A_RunB` | 无（L20 §4） |
| `free_globB_subset_runB` | `PSPACE^A_B ⊆ PSPACE^A_RunB` | 无（L20 §4） |
| `free_pspace_subset_oracleP_d1` | `PSPACE ⊆ P^codeOracle2` | `∀ s, s.d = 1`（L15b，**机检**） |
| `free_queryBounded_of_pspaceB` | `L ∈ PSPACE^A_B` ⇒ 见证机**全程**查询长 ≤ `|x|^d+d` | 无（L20 §6） |
| `supply_interpB` | `A ∈ PSPACE` + `InlineSimSpecB` ⇒ `SpaceInterpB A` | 零（供给路线） |
| `supply_np` | `NPSliceSearchWith A` ⇒ `OracleNP A ⊆ PSPACEWith A` | 零（供给路线） |
| `pspaceWith_subset_oracleP_of_premises` | `PSPACE^A ⊆ P^A` | `hB`+`hInterpB`+`hPS` |
| **`collapse_of_premises`** | **`BGSPremises → ∃ A, P^A = NP^A`** | 见 §2 |
| `collapse_of_premises'` | 同上，指明见证 `P.A` | 同上 |
| **`collapse_d1`** | **`OracleP codeOracle2 = OracleNP codeOracle2`** | `hd` + 三条 |
| `premises_of_d1` | 把 `hd` 塞进 `BGSPremises` 的构造器 | `hd` + 三条 |

反例/负面结果（引用，不在本文件）：`space_does_not_imply_spaceB`（L20 §2，退化的 `spamAcceptOTM`）、
`not_queryBoundedRun_spamOTM`（L19b，旧口径 `hQ` 假）—— 这两条是「为什么必须有新口径」的机检证据。

---

## 2. 四条前提：精确陈述 / 状态 / 谁在造 / 估计行数

| # | 字段 | 精确陈述 | 状态 | 谁在造 | 估计 |
|---|---|---|---|---|---|
| 1 | `hPS` | `PSPACE ⊆ OracleP A` | **已证（`A = codeOracle2`, `d=1`）**；一般 `A` 未证 | `ExactBlockD1.lean`（绿） | 0（已有） |
| 2 | `hInterpB` | `SpaceInterpB A`：`∀ k m M d, ∃ s : SpaceDecider, ∀ x, OAcceptsInSpaceB M A x (n^d+d) (configCount …) ↔ acceptsInSpace s.M x (n^s.d+s.d)` | **未证** | 供给路线 `A ∈ PSPACE` + `InlineSimSpecB` ⇒ 本条件（`PSPACEWithB.spaceInterpB_of_memPSPACE`）；`InlineSimSpecB` 本体 = 有限状态通用模拟机 | **1500–3000 行**（L19b/L20 自评） |
| 3 | `hB` | `PSPACEWith A ⊆ PSPACEWithB A`（旧口径 ⊆ 新口径） | **未证** | **监视机** `M'`：模拟 `M` 同时把 `buf` 记账、压回 `space+buf ≤ S`。L20 §5 讨论；L20 明确「不造」 | **150–300 行** + 正确性证明 |
| 4 | `hNP` | `OracleNP A ⊆ PSPACEWith A`（`NP^A ⊆ PSPACE^A`） | **未证（条件式）** | 由 `NPSliceSearchWith A` ⇒ 本条件（`NPOracleInPSPACE.npOracle_subset_pspaceOracle`，绿）；`NPSliceSearchWith` = 证书枚举 + 内联验证器，复用它仍是解释器 | 缺的那台机 ≈ **1500–3000 行**（同 `UniversalSpaceSim`） |

`collapse_d1` 的账：`hd : ∀ s, s.d = 1` 把 #1 消掉 ⇒ **只剩 3 条**（#2 #3 #4）。
`hd` 本身不是机器义务，是**口径约束**：仓库里 `SpaceDecider.d` 是自由字段，
`d = 1` 是「所有判定机都用线性空间刻度」这一读法，不是定理。

---

## 3. 诚实性检查（逐条，**结论不是前提的换皮**）

结论：`OracleP A = OracleNP A`。逐条对照：

1. **`hPS`** —— 只给 `⊆` 的一半，量化符号里**不出现 `OracleNP`**，也不含「相等」。
   它正是 BGS 论文的假设本身（`PSPACE ⊆ P^A`），是真数学内容，不是结论。
2. **`hInterpB`** —— 量化的是**单台机器**的模拟（`∀ k m M d, ∃ s`），
   两边都是 `SpaceDecider`/`OAcceptsInSpaceB`，**完全不提 `OracleP`/`OracleNP`**。
3. **`hB`** —— 两个空间类之间的包含，`NP` 字样都不出现。
4. **`hNP`** —— 含 `OracleNP`，但方向是 `NP^A → PSPACE^A`（DFS 压空间），
   目标类 `PSPACEWith` 与 `OracleP` 是两个不同定义，桥正是 #3+#2+#1。

**需要标红的一条（不是错，是读者必须知道）**：`hNP` 被结论**蕴含**
—— 因为 `OracleP A ⊆ PSPACEWith A` 无条件（`oracleP_subset_pspaceWith`），
结论 `P^A = NP^A` 直接给出 `NP^A ⊆ PSPACEWith A`。所以 #4 是**必要条件**，不是中间站；
它单独推不动任何东西（L16 已明说「只要两条会造出假链」）。
真正吃劲的是 #1 #2 #3；#4 是 L16 已经把语义做绿、只差机器的那一段。

**明确没做的事**（对照 `GAP_FINAL_AUDIT_20261129.md`）：没有把
`hSliceP : ∀ j q, 片 ∈ P^A` 这类**与结论等价**的前提塞进来充数。
本文件的四条里没有一条等价于结论，也没有一条比结论强。

---

## 4. 复现

```
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/FinalBGS.lean       # EXIT=0
```
（`PSPACEWithB` / `ExactBlockD1` 的 `.olean` 用 `lake env lean -o ...` 补进 `.lake/build/lib/lean/PvsNP/`。）

出口：`EXIT=0`，无 error，无 sorry，
`#print axioms` 全部落在 `[propext, Classical.choice, Quot.sound]`。
