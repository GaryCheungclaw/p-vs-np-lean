# NOTES_P31_RUNTIME_WIRE · 执行半边接线（C2 线，2026-11-29）

起点 `acc47a7`；本棒交付 `a263ccf` + 本卡。仓库 `projects/frontier/p-vs-np-lean`。

## 0. 一句话

`stepHTM` 的**执行那一半**已经在仓库里，本棒把它**接成了一条链**（一台机、一个 `δ`、
零编译期参数），并把三件真缺的东西做完：**闭式步数的整步主规格**、**全程不停机（真证）**、
**与旧机的逐字一致性（前提写明）**。零 `sorry`，公理只有 `propext / Quot.sound /
Classical.choice`。`lake env lean PvsNP/UniformStepWire.lean` 零错。

## 1. 覆盖表：`GAP_AUDIT_2_20261128.md` §2 的每条缺口

| 缺口 | 现覆盖定理（文件） | 还缺什么 |
|---|---|---|
| A `patchSymFrom`（写符号+挪头标，`W/g'/q'/d` 从带上读） | `UniformStep.patchSymFrom_right` / `_stay` / `_left`（三向全绿，`UniformStep.lean:1222/1272/1323`） | 无 |
| A′ 参数区（三段一元块 + 方向块）on-tape | `UniformStep.pRegion` / `dblk` / `regionRight`；本文件 `pRegion_bridge`（`pRegion++hz::rest = hw :: regionRight`） | 无 |
| B `setStateFrom`（`q'` 从带上读、写 `encU q'`） | `UniformState.setStateFrom_run`（`2q'+2q+12`）/ `_run_zero`（`2q+12`） | 无（但有 2 步 `donePad` 填充，见 §4） |
| C `dirDecode`（方向三支） | `UniformState.DirDecode.dirDecode_run_left/_right`；`stay` 走 `patchSymFrom` 的 `.rD1` 内部支 | 无 |
| D 重述 `stepHSteps` / 出口式 / `stepHTM_run`（**整步一台机**） | **本文件** `stepRTM_run_right`（右向，闭式步数）+ `stepRTM_noHalt_right`（不停机）+ `stepRTM_run_glue`（相位拼接主引理） | **`stay`/`left` 的实例化**（机械，~30 行/向）**以及它们的闸门**（见 §5.1，这是唯一有分量的剩件） |
| D′ 整步内的「读 `q` 从表」 | 不在本线：`fetch3H`（`skipMulTM`/`read3TM`，已零参数，`RearmH.lean`/`RoundDrv.lean`） | 接线 150–250 行 |
| E `LayoutInputTM` / `finitize` / oracle 内联 | 不在本线 | 见 §5 |

三条「假声称」的处置：`83125b7` 的 `PhaseNoHalt` 文件头说 `h2nh` 上界应为 `2q'+2q+10`
而不是 `+12` —— **这条是对的**（本棒据此把不停机上界定在 `+10`）；但 `realR_round` 里
仍写 `+12` ⇒ 该前提当前不可满足（空真），这是**别的线**要修的洞，本棒没碰
`RoundSystemReal.lean`。

## 2. 接线方案（含上一棒「几何接不上」的死结）

上一棒（`scratch/wire_sibling_1049.lean`）认为 `patchSymFrom` 出口（头在 `hs`、格区在右）
与 `setStateFrom` 入口（状态段在左）**几何不兼容**，缺一段「参数区 → 左侧状态块」的转写。

**这一步不需要。** 理由：

* `patchSymFrom` 的入口左带 `L1` 是**任意**的，出口原样保留（`patchSymFrom_right`：
  `⟨pre, L1, hs, A ++ hm :: hw :: regionRight⟩` → `⟨halt, L1, hs, A' ++ hm :: hw :: regionRight⟩`）；
* 所以取 `L1 := entryL n q q'`（= 状态段）即可，物理带就是
  **左 = 状态段 | 头 = `hs` | 右 = 格区 ++ 参数区**——这正是 `setStateFrom` 的入口；
* `patchSymFrom` 从不读 `L1`，左行只撞 `hs` 停（`walkHomeL`），状态段原封不动。

于是整步 = `patchSymFrom ▸ 一步换相 ▸ setStateFrom`：

```
stepRTM : TM (PS ⊕ SSt) ΓH     -- 一台机、一个 δ
  δ (inl PS.halt) g = (inr SSt.s0, g, stay)          -- 唯一的相位交接（一步）
  δ (inl s) g = patchSymFrom.δ s g                   -- s ≠ halt
  δ (inr s) g = setStateFrom.δ s g
  accept = reject = inr SSt.done
```

（这台机与 `PvsNP.TM.seq patchSymFrom setStateFrom` 的 `δ` 逐分支同值——`Seq.lean` 的
`seq_run_nh` 是同一件事的现成封装；本文件保留自己的 `stepRTM` 是为了把「一次换相」写成
一步、并把「不停机」以 `NoHaltG` 形式给死。）

入口/出口带形：

```
入口: ⟨inl PS.pre, entryL n q q', hs, rtCellsIn W v u vsL vsR ++ hm :: hw :: regionRight W g' q' d rest⟩
出口: ⟨inr SSt.done, exitL n q q', hs, rtPayload W g' u vsL vsR ++ hm :: hw :: regionRight W g' q' d rest⟩

entryL n q q' = RoundDrv.stateIn  n q q'   （`entryL_eq_stateIn`，rfl）
exitL  n q q' = RoundDrv.stateOut n q q'   （`exitL_eq_stateOut`）
rtCellsIn W v u vsL vsR = cellsOf vsL ++ headcell W v ++ cell W u ++ cellsOf vsR
rtPayload W g' u vsL vsR = cellsOf vsL ++ cell W g' ++ headcell W u ++ cellsOf vsR
```

## 3. 主规格与步数

| 定理 | 内容 | 步数 |
|---|---|---|
| `stepRTM_run_right` | `Dir.right` 整步：入口带形 → 出口带形**逐字** | `stepsPS + 1 + (2q'+2q+12)` |
| `stepsPS W g' q' v u vsL vsR` | `patchSymFrom` 的前半 | `2·|rtCellsIn| + 2(W+g'+q'+5) + 2·|cellsOf vsL| + 2W + 10` |
| `stepsSSt q q'` | `setStateFrom` | `2q'+2q+12`（末 2 步 `donePad`） |
| `stepsSStReal q q'` | 真停机点（上界用） | `2q'+2q+10` |

前提（逐条，没有藏条件）：`1 ≤ n`（状态段前至少一格空白，`setStateFrom_run` 要求）、
`2 ≤ W`、`g'+3 ≤ W`、`v+2 ≤ W`、`1 ≤ g'`、`1 ≤ q'`。

**代价（如实说）**：新的一步比旧的多
`2·|格区| + 2(W+g'+q'+5) + 3` 步——参数区每步都要重读一遍（定位 + 回程两趟）。
这是「参数上带」的固有常数因子，不是证明瑕疵。

## 4. 全程不停机（真证）

`stepRTM_noHalt_right : NoHaltG stepRTM 入口带 (stepsPS + 1 + (2q'+2q+10))`，
即 `∀ i < N1+1+2q'+2q+10`，`stepRTM.run i` 的状态 ≠ `inr SSt.done`（= accept = reject）。

证明分三段（`NoHaltG.add` 拼）：

1. `PS` 相位：`gate_right` ← `PhaseNoHalt.PatchSeg.patchSymFrom_noHalt`（上界 `stepsPS`
   与 `patchSymFrom_right` **同一个数**：这台机没有填充步），经 `pRegion_bridge` 搬带形；
2. 换相那一步：`inl PS.halt` 本身不是停机态，一步后是 `inr SSt.s0` ≠ `inr done`；
3. `SSt` 相位：`run_inr` + `PhaseNoHalt.StateSeg.setStateFrom_noHalt`（上界 `2q'+2q+10`）。

⚠️ **上界的真话**：`setStateFrom_run` 的 `+12` 里末 2 步是 `donePad`（在 `done` 上原地踏步），
所以「不停机」的真命题只能到 `+10`。本文件**不声称**在第 `+10` 步就已经是 accept，
只证「`+10` 步之内确实没停」；主规格仍按 `setStateFrom_run` 的 `+12` 记法给端点。
（`PhaseNoHalt` 文件头用两个 `decide` 实例核过 `done` 落在 `+10`；本棒未在一般情形重证。）

## 5. 与旧机的逐字一致性（前提写明，不假装无条件）

**前提**：同一段带子上**显式给出 `q'` 与 `W`**——即入口右带 `hm` 之后紧接
`hw :: regionRight W g' q' d rest`（参数区，含 `hw^W`、`hw^g'`、`hw^q'`、方向块），
且状态段前有 `n ≥ q'+1` 格空白（旧机要拿空白换新段）。

| 定理 | 内容 |
|---|---|
| `agree_patchState_right` | 旧机 `patchStateTM q' W g' right`（= `applyTM ▸ setStateTM`，`PatchState.patchState_run`）在**同一带子**上的一步：右带出口 = `rtPayload ++ hm :: hw :: regionRight …`（与 `stepRTM` **同一个表达式**）；左带 = `reverse (hz^(n+q-q') ++ ho^(q'+1) ++ [hz])` |
| `agree_left_tape` | 新机出口左带 = 旧机出口左带 `++ hz^(q'+1)`：多出的 `q'+1` 格空白，正好是旧机烧在 `δ` 里、新机写在带上的 `hw^q' ++ [hz]` 那块被抹平；贴着 `hs` 的 `ho^(q'+1) :: [hz]` 两边**逐字相同** |

旧一步的步数：`2·|cellsOf vsL| + 2W + 5 + 1 + 2q + 2q' + 14`（`applyTM` + 交接 + `setStateTM`）；
新的：见 §3。**不一致的地方只有「参数区在不在带上」与「空白个数」，payload 区逐字同一。**

## 6. 剩余工作量（如实）

| # | 活 | 行数估计 | 备注 |
|---|---|---|---|
| 1 | `stay` / `left` 的**闸门**（不停机） | **300–600** | 唯一有分量的剩件。`PhaseNoHalt.patchSymFrom_noHalt` 只做了 `Dir.right`（入口/带形写死 `pRegion … Dir.right`）；`stay`（`+9`）与 `left`（`+9`、`wr` 后走 `seekL 2W`）相位不同，各需一份相位账；或者把 `patchSymFrom_noHalt` 改写成 `d`-通用（更省，但要动 `PhaseNoHalt`） |
| 2 | `stay` / `left` 的主规格实例化 | 40 | 照 `stepRTM_run_right` 抄（20 行/向） |
| 3 | 整步 = 「读 `q` 从表」（`fetch3H`）+ `stepRTM` | 150–250 | 表区变成常驻参数区的搬迁 |
| 4 | 与 `stepHTM` 出口对齐（`stepHSteps` / 整步 `run` 定理） | 50–100 | 出口已与 `RoundDrv.stateOut` 逐字一致（`exitL_eq_stateOut`），主要是把 `stepHTM` 的 5 件套换成 2 件套的记账 |
| 5 | `LayoutInputTM` / `finitize` / oracle 内联 | 不在本线 | 整回合接线 |

**建议的下一棒**：先做 #1 的 `d`-通用化（把 `patchSymFrom_noHalt` 的相位账按 `dblk d` 参数化，
放在新文件里、不动 `PhaseNoHalt`），#2 就白送；再做 #3/#4。

## 7. `ApplyRuntimeH.lean` 的处置

上一棒的 `PvsNP/ApplyRuntimeH.lean`（654 行，untracked）**已不在树里**（上一棒收尾时删除）。
本棒复核（删除前读过）：它自带另一套参数区编码（`prm W g' d`、`dirSym`、状态集 `RSt`、
闭式 `rtStepsR/S/L`），**用途与 `patchSymFrom` + `setStateFrom` 完全重叠但更弱**：
方向只 1 个符号（`patchSymFrom.dblk` 同样只用 2 个符号但复用 `dirDecode` 的两向编码 + `stay` 支）、
没有 `q'` 块（状态改写还是 `δ` 参数）、没有状态段相位。⇒ **不保留、不提交**。
若将来它又从别的分支冒出来，按重复件处理。

## 8. 复现

```bash
cd projects/frontier/p-vs-np-lean
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/UniformStepWire.lean     # 零错、零 sorry
```

`PvsNP.lean` 尚未登记本文件（本棒按分工只加自己的文件）；`lake build` 前需在聚合处加
`import PvsNP.UniformStepWire`。
