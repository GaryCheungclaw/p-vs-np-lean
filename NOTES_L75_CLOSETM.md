# L75 · `closeTM` 两笔账：理想入口终点 + 停机机器版

文件：`PvsNP/EnumChainTMClose.lean`（405 行，新增；**未改动任何已存在 .lean**）

## 0. 一句话结论

`NOTES_L69_FINAL.md` §4 的第 2、3 条阻塞（`hideal` 的 `closeTM` 终点账、`hhalt` 的停机账）
在 `EnumChainTM` 层**已经闭合**，条件是枚举段那半台机给出三条事实
（`hloop` 空间 ≤ m+3、`hnr` 之前不落拒绝、`hch` 第 K 步停）。这三条正是
`SpaceBoundTM.loopTM_found_halt_space` / `EnumChainTM.loop_homeBlanks_found_space`
的结论形状，不需要任何新的机器构造。

- `hideal`：**可填** → `chainTM_space_le_handoff`（§3，`s` 任意）。
- `hhalt`：**可填** → `chainTM_ideal_halted_budget`（§3）+ `chainTM_ideal_halted_le`。
- `chainTM_steps`：**已给**（逐字格局，`s = (m+1)+(l.sum+l.length)+1+N`）。

## 1. `closeTM` 理想入口的终点（精确带形 + 空间）

| 定理 | 结论 |
|---|---|
| `closeTM_ideal_final` | `(closeTM B).run ((2m+2)+1+K) ((closeTM B).init (replicate m false)) = seqWrap c`，其中 `c = (loopTM B).run K (homeBlanks (inl start) (replicate m false) 1)` |
| `closeTM_ideal_final_space` | 上式终点 `.space = c.space`（`seqWrap` 不动带子） |
| `closeTM_ideal_space_le` | 给定 `c.space ≤ Bsp` 与 `hnr`，则 `∀ i ≤ N, space ≤ Bsp`。**`N` 任意**（停机后冻结；不需要 `N ≥ 停机时刻`） |

入口那半截是已有的 `EnumChainTM.close_init_space`：`(closeTM B).init (c::cs)).space = (c::cs).length`。
两个书挡合起来就是「理想入口格数 = 候选长 `m`，终点格数 = 枚举段终点格数」。

## 2. `closeTM` 停机机器版（喂 `hhalt`）

| 定理 | 结论 |
|---|---|
| `closeTM_ideal_halted` | `(closeTM B).halted (run ((2m+2)+1+K) (init (replicate m false)))`，前提只有 `hnr` + `hch : (loopTM B).halted c` |
| `closeTM_halted_le` | 沿 `HaltBound.halted_run` 抬到任意 `N ≥ (2m+2)+1+K` |
| `closeTM_ideal_halt_and_space` | 上面两条的合体（停机 ∧ 全程空间 ≤ Bsp） |

停机是**证出来的**：`seq_halted_seqWrap padBlankTM (loopTM B) c` 把「枚举段停」翻成「整条 `补空白 ▸ 枚举` 停」。
步数 `N` 的显式式子：**`(2m+2) + 1 + K`**（补空白 `2m+2`、交接 `1`、枚举 `K`）。

## 3. 搬到整链（`s = (m+1)+(l.sum+l.length)+1+N`）

| 定理 | 结论 |
|---|---|
| `chainTM_steps` | `run s (init …) = ⟨Sum.inr (closeTM 第 N 步).state, left, head, right⟩`（`stripClose_run` 的包装，步数账本体） |
| `chainTM_halted_iff_ideal` | 整链停机 ⟺ `closeTM` 从理想入口停机（只换状态） |
| `chainTM_ideal_halted_le` | 整链在 `s` 步停机（`N ≥ (2m+2)+1+K`） |
| `chainTM_ideal_halted_budget` | **`hhalt` 槽**：`s ≥ (m+1)+(l.sum+l.length)+1+N` → 整链在 `s` 步已停 |
| `chainTM_space_le_ideal` | 零空间假设的整链空间账：`∀ i ≤ (m+1)+(l.sum+l.length)+1+N, space ≤ 2·(|x|+1)^1` |
| `chainTM_space_le_handoff` | **`hideal` 槽**：只要 `Bsp0` 装得下 `2·(|x|+1)`，则 `∀ i ≤ s`（`s` 任意）`space ≤ Bsp0` |

`chainTM_space_le_handoff` 为什么 `s` 任意：`chainTM_ideal_halted_le` 给出链在
`(m+1)+(l.sum+l.length)+1+N` 步停机，之后格局冻结，所以预算 `s` 再大也装得下。
这对 `Assembly2.wholeChain_space_le_handoff` 是关键：`hideal` 的 `s` 不必和停机时刻挂钩。

## 4. `n^dT5 + dT5` 形（§4）

- `two_mul_succ_le_dT5`：`2(n+1) ≤ n^dT5 + dT5`（`2 ≤ 13` + `T5.thirteen_le_pow`）。
- `chainTM_space_le_dT5`：`∀ i ≤ (m+1)+(l.sum+l.length)+1+N, space ≤ |x|^dT5 + dT5`
  （`|x| = encInput 长度`）。
- `chainTM_ideal_bound_dT5`：`K ≤ |x|^dT5 + dT5` ⇒ 整链在
  `s = (m+1)+(l.sum+l.length)+1+(2m+2)+1+(|x|^dT5+dT5)` 步内**停机**且全程 `≤ |x|^dT5+dT5`。
  两个结论都没有 `∃ K`。

## 5. `1 ≤ m` 落在哪（逐条）

1. `replicate_false_cons hm`：`replicate m false = false :: replicate (m-1) false`
   （把「m 位全零候选」拆成 `c :: cs` 喂 `stripClose_run`）；
2. 上游 `closeTM_run_from_handoff` / `closeTM_step_handoff` 的 `pad_run_rep hm`（补空白 `2m+2` 步账）；
3. `chainTM_space_le` 的 `hlen : (c :: cs).length = m`。

`m = 0`（空候选、零预算前端）不在本文件覆盖范围，见 `NOTES_L72_FRONT0.md`。

## 6. 还没闭合的（如实）

本文件**没有**做的事：

1. `hloop` / `hnr` / `hch` 对**泛型** `B` 没有被造出来——它们是「内层机在候选上的逐串运行数据」，
   由 `loopTM_found_halt_space`（`b, C, D` 与 `∀ bs, |bs| = m → ∃ t ≤ b, …`）供给。
   本文件只把它们当**接口前提**收，没有假装给出一台新机器。
2. `hl : l ≠ []` 与 `htab : l.flatMap CodeBits.unary = a :: as`（切片表非空且编码对齐）仍是
   切片族那一侧的数据，本文件未触及。
3. `hPsp`（前端空间预算）与 `hclean` 的机器轨迹版（`CleanHaltsPTB` 语义版的补强）仍是 L69 §4
   的第 1 条阻塞，与本层无关。

## 7. gate 原始输出

```
$ export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/EnumChainTMClose.lean > /tmp/l75.log 2>&1; echo EXIT=$?
EXIT=0
warning: mathlib: repository has local changes:
  …/.lake/packages/mathlib
'PvsNP.EnumChain.closeTM_ideal_final' depends on axioms: [propext, Quot.sound]
'PvsNP.EnumChain.closeTM_ideal_final_space' depends on axioms: [propext, Quot.sound]
'PvsNP.EnumChain.closeTM_ideal_space_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.EnumChain.closeTM_ideal_halted' depends on axioms: [propext, Quot.sound]
'PvsNP.EnumChain.closeTM_halted_le' depends on axioms: [propext, Quot.sound]
'PvsNP.EnumChain.closeTM_ideal_halt_and_space' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.EnumChain.chainTM_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.EnumChain.chainTM_halted_iff_ideal' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.EnumChain.chainTM_ideal_halted_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.EnumChain.chainTM_space_le_ideal' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.EnumChain.chainTM_space_le_handoff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.EnumChain.chainTM_ideal_halted_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.EnumChain.two_mul_succ_le_dT5' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.EnumChain.chainTM_space_le_dT5' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.EnumChain.chainTM_ideal_bound_dT5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

零 sorry / 零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`。

## 8. 交接卡（给 L76 主线）

- 新文件：`PvsNP/EnumChainTMClose.lean`（import `PvsNP.EnumChainTM`、`PvsNP.HaltBound`）。
- `hideal` 用 `PvsNP.EnumChain.chainTM_space_le_handoff`（`Bsp0` 取前端预算，`hB` 证 `2(|x|+1) ≤ Bsp0`）。
- `hhalt` 用 `PvsNP.EnumChain.chainTM_ideal_halted_budget`。
- 需要喂的三条：`hloop : ∀ i ≤ K, loopTM space ≤ m+3`、`hnr`、`hch`，来自
  `loop_homeBlanks_found_space` / `loopTM_found_halt_space` 的结论项。
- `m` 一律取 `mOf x`，`1 ≤ mOf x` 由前端非空性给（L72 记录里 `mOf ≡ 0` 的空串分支另算）。
