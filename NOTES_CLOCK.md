# NOTES · 语义层地基之一：时钟接口 / 表驱动单步 / 单步空间账（2026-11-27 夜）

分支 `sem_261127`（起点 `50afd3f`）· 新增 `PvsNP/Clock.lean`（0 改既有文件，除根 `PvsNP.lean` 与 `Audit.lean` 各加登记）
· 零 sorry / 零 admit · 公理 ⊆ `[propext, Classical.choice, Quot.sound]`

---

## 0. 一句话

语义层的三块地基落地：**「预算内真停机」有了定义并与步钟等价**（`haltsInSpace_iff_steps`）；
**读表机走一步 = 被解释机器走一步**（`tableTM_step` / `step_sim`，读的表就是带子上那张
`tableList`，由 `Tape.readTable_codeBits` 供料）；**一步的带子增长有真数字：+1**
（`step_space_le`、`tableTM_step_space`）。`SpaceSim.lean` 的核心定义一个字没动。

---

## 1. 时钟接口（§1）

| 名字 | 形状 |
|---|---|
| `HaltsInSpace M x S` | `∃ c, M.runInSpace S (configCount k m S) (M.init x) = some c ∧ M.halted c` |
| `HaltsInTime M x t` | `M.halted (M.run t (M.init x))`（= `TM.haltsWithin`） |
| `spaceAt M x i` | `(M.run i (M.init x)).space` |
| `UsesSpace M x t S` | `∀ i ≤ t, spaceAt M x i ≤ S` |

关键定理：

* `haltsInSpace_iff_steps`：
  `HaltsInSpace M x S ↔ ∃ t ≤ configCount k m S, HaltsInTime M x t ∧ UsesSpace M x t S`
  —— 「空间钟停机」与「步钟响 + 空间不爆」逐字等价。**这条是以后所有 clocked 证明的入口**：
  要证 `HaltsInSpace`，只需给出一个显式步数 `t` 和两条账（步数 ≤ `configCount`、每步 ≤ `S`）。
* `haltsInSpace_of_haltsInTime`：上式的打包用法。
* `haltsInSpace_mono`：`S ≤ S'` 时预算单调（证明走 `haltsInSpace_iff_steps` +
  `configCount_mono`，没用旧审计里对 `runInSpace_some_mono_space` 的依赖）。
* `haltsInTime_mono`：步钟单调（`TM.run_stable`）。

## 2. 表驱动单步（§2）

链条（全部在值层面 `Q = Γ = ℕ`，不是 `opaque`、不是假设）：

1. `tableTM m start accept reject blank inp tbl`：一台**真机器**，`δ q g` 查 `tbl[q*m+g]?`
   （行主序），命中 `(q', g', dirCode)` 就走 `decDir` 解出的方向；`halted` 就是
   「状态号 = `accept` / `reject` 号」——与 `halted_iff_val` 逐字对应。
2. `tableTMOf M d`：用 `M` 的真实表 `tableList ⟨k,m,M,d⟩` 实例化。
   **这张表就是带子上读回的那张**：`Tape.readTable_codeBits` 给出
   `readTable k m (dropHead s z S (codeBits s z S)) = some (tableList s)`（本文件复用它，不重证）。
3. `tableTMOf_delta`：查表命中的正是 `M.δ q g`
   （`tableList_getElem` + `decDir_dirCode`）。
4. `castCfg_move`：值层面的 `TM.move` = 原机器 `move` 的抹索引（只用到 `blank`）。
5. **`tableTM_step`（单步模拟主定理）**：
   `¬ M.halted c → (tableTMOf M d).step (castCfg c) = castCfg (M.step c)`。
6. `tableTM_init`：`(tableTMOf M d).init x = castCfg (M.init x)`（输入符号按 `M.inp b` 的值编码）。
7. **`step_sim`（带子编码 ↔ 单步转移）**：
   `decCfgOf ((M.step c).space) (encCfgOf (M.step c)) = some (vtuple ((tableTMOf M d).step (castCfg c)))`
   —— 解码 `M` 走一步后的编码，正好解出读表机走一步的值。**这是「解释器在编码上跑一步
   = 被解释机器跑一步」的最小形态**（单步；多步留给下一轮）。

## 3. 一步的空间账（§3）

* `step_space_le`（通用）：`(M.step c).space ≤ c.space + 1`。
  三个分支：`stay` 不变；`right`/`left` 吃到端点空白时**恰好**新开一格，否则不变。
  即**上界是 +1，且这个 1 是真能发生的**（不是常数乱填）。
* `space_castCfg`：抹索引不改格数。
* `tableTM_step_space`：`((tableTMOf M d).step (castCfg c)).space ≤ c.space + 1`
  —— 解释器跑一步的增长上界同样是 **+1**。
  推论（没写成定理，明显的）：跑 `t` 步增长 ≤ `t`；再叠 `configCount` 步的预算就得到
  「空间 `S` 内模拟 `t` 步 ⇒ 解释器需要 `S + t`」这一层的骨架。

## 4. 没做的（下一条线，别在这里硬冲）

* **多步**：`run` 层对应（`(tableTMOf M d).run t (castCfg c) = castCfg (M.run t c)`），
  只需对 `tableTM_step` 归纳 + `tableTM_init`，但**要处理停机后的固定点**（两边都固定，
  用 `TM.step_of_halted`），是本轮刻意的边界外。
* **解码转移表的机器**（真的在带子上走格子读 `unary` 段）：`Tape.readTable_codeBits` 是
  语义层的表，机器层的读表机在 T1/T2 那条线上。
* 子机器完整执行、oracle 应答：不碰。

## 5. 下一个 20% 该做什么（一句话）

把 `tableTM_step` 抬到 `run` 层（多步模拟 + 停机固定点），并把
`haltsInSpace_iff_steps` 用到「模拟 `t` 步 ⇒ 空间 `S + t`」这条账上——
这是 `SliceGapStrictFor` 那个卡点的第一块。

---

## 6. 验收

* `lake build PvsNP`：3345 jobs 全绿。
* `Audit.lean`：本文件 14 条全部 `[propext]` 或 `[propext, Quot.sound]` 或
  `[propext, Classical.choice, Quot.sound]`，无 `sorryAx`。
* `bash tools/gate.sh`：三项全过。
