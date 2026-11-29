# G2 · `ComputesBoolInSpace` 组合引理（洞#2）

对应 `GAP_AUDIT_2_20261128.md` §4 洞#2。文件：`PvsNP/ComputesCompose.lean`（`PvsNP.ComputesCompose`）。
验证：`lake env lean PvsNP/ComputesCompose.lean` → EXIT=0，零 sorry / 零 admit，无 warning。

## 1. 口径先说清楚（为什么这条不是免费的）

`ComputesBoolInSpace M f S`（`OracleAsk.lean:47`）要求**真停机**：
`∃ c, M.runInSpace (S |x|) (configCount k m (S |x|)) (M.init x) = some c ∧ 答案对`。
而 `acceptsInSpaceBound`（`SpaceSim.lean:58-66`）是 `match runInSpace ... with | none => false`。
两条口径不同：「爆空间」在后者里**静默变成 `false`**。洞#2 的「含爆空间→false」就是要把这条
语义写成定理，而不是默认它。

## 2. 三条定理

| 定理 | 内容 |
|---|---|
| `computesBool_overflow_false` | `M.runInSpace S tmax (M.init x) = none ⇒ M.acceptsInSpaceBound x S tmax = false`（口径逐字） |
| `computesBool_of_prepend` | **G3 不并行**：`(padCompose L M).init x = mapSt Sum.inl (L.init x)` **且** 跑 `k+1` 步后落在 `⟨Sum.inr M.start, (M.init layout).left/head/right⟩`（布局段就是同一台机的前缀，没有第二张带） |
| `computesBool_transfer_pad` | 布局+核心 ⇒ **同一台**复合机在 `configCount (card (Q1⊕Q2)) (card Γ) (S|x|)` 步内 `∃ c, runInSpace = some c` 且答案同一个 `b` |

配套：`computesBool_no_output_false`（`runInSpace` 没有 `some` 输出 ⇒ `false`，配套口径）、
`padCompose_init`、`padCompose_run_inr`（核心段镜像）、`padCompose_run_layout`（整段 = `k+1` 布局 + `t` 核心，
步数相加就是 `TM.run_add` 两刀）。

## 3. 复合机怎么造的（复用现成硬件）

`padCompose L M := seqBranch L M M.start M.reject`（`AskBranch.lean:104`，已验证的「分流串接」机）。
- `L` 接受 ⇒ 一步 `Dir.stay` 换到 `Sum.inr M.start`（同带子继续）；
- `L` 拒绝 ⇒ 落到 `Sum.inr M.reject` = 复合机的 `reject`（整机拒绝，不用另写一条）；
- 复合机 `blank := L.blank`、`inp := L.inp` ⇒ `init` 天然是 `L` 的初始格局换标号（`padCompose_init` 是 `rfl`）。

没有新造组合算子（`seqBranch` 已存在且带 `run` 级引理），所以没有「复合算子不存在」的坑。

## 4. 空间账怎么抬

`Cfg.space` 只看 `left.length / right.length`，而 `mapSt` 不动带子 ⇒ 复合机空间 = 底层机空间。
两步：
1. `hspace`：到 `k+1+t` 步为止逐点 `space ≤ S`（**这是要人给的假设**，不是免费的）；
2. 停机后格局冻结（`TM.run_stable` + `haltsWithin`）⇒ 从 `k+1+t` 步抬到 `configCount` 步；
3. `TM.runInSpace_eq_run` 把 `runInSpace` 换成 `run`，拿到 `some (run tmax …)`，再用 `run_stable` 折回 `k+1+t`。

## 5. 还差什么（不在这条洞里）

- **`Fin` 重标号**：`ComputesBoolInSpace` 的机器活在 `TM (Fin k) (Fin m)`，本文件给的是 `TM (Q1⊕Q2) Γ`
  上的同一算式（`configCount (card (Q1⊕Q2)) (card Γ)`）。`Q1⊕Q2 ≃ Fin (card Q1 + card Q2)` 的重标号
  是 **洞#3 `finitize`** 的活；接上后本定理逐字变成 `ComputesBoolInSpace (padCompose …) f S`。
- **`hspace` / `hbig` 的实际来源**：`hspace` 由各段机器的显式空间界给出（真实机器都得单独证）；
  `hbig`（`k+1+t ≤ configCount`）多数场合由 `configCount` 巨大直接成立，但要按参数证一次。
- `hL`（布局机沿途不触接受/拒绝）与 `hM`（核心机沿途不停机）：这是 `seqBranch_run_inl` /
  `seqBranch_step_inr` 的天然前提，真实机器用「入口态→出口态沿途无接受态」给。

## 6. 公理

`#print axioms`：`computesBool_overflow_false` / `computesBool_no_output_false` ⊆ `{propext}`；
`padCompose_run_inr` / `computesBool_of_prepend` / `padCompose_run_layout` ⊆ `{propext, Quot.sound}`；
`computesBool_transfer_pad` ⊆ `{propext, Classical.choice, Quot.sound}`。全部合法。
