# diff_C · 2026-11-29 · GAP_AUDIT_2 的缺口 vs 仓库里已有的一致版

> 只读 + 逐条 grep（`[R]`：读过定义/定理陈述，未 build 全仓）。
> 结论先行：**`stepHTM` 的「执行那一半」不再需要新造机器**——`UniformStep.patchSymFrom` +
> `UniformState.setStateFrom` + `dirDecode` 已经把 A/B/C 全补掉了。真缺的只剩 **D（接线 + 全程不停机 + 出口逐字对齐）**，
> 以及（不在本线范围）`LayoutInputTM`、`finitize`、oracle 内联。

## 1. GAP_AUDIT_2 §1 的四个缺口 → 现在谁覆盖

| 缺口（审计原文） | 现覆盖 | 证据（文件:行） |
|---|---|---|
| A `patchSymFrom`：从 `o^a` 块搬值到格体、`W` 从带上读 | ✅ `patchSymFrom`（`TM PS ΓH`，零编译期参数） | `PvsNP/UniformStep.lean:127`（`PS` 13 态）、`:175` 区（`δ`）、`patchSymFrom_right :1222` / `_stay` / `_left`：入口 head=hs、`cells… ++ hm :: hw :: regionRight W g' q' d rest`，出口 `PS.halt`，**region 原样保留**；前置仅 `2≤W, g'+3≤W, v+2≤W, 1≤g', 1≤q'` |
| A 的算术子块（`c ≤ W−g'−2` 比较） | ✅ `wsymFrom_run`（值驱动 `cmpLe`） | `PvsNP/UniformApply.lean`（735 行，`UniformApply`） |
| A 的「按值改写格内符号」 | ✅ `patchAt_run`（`symOf` 值驱动） | `PvsNP/UniformPatch.lean`（2010 行） |
| B `setStateFrom`：`q'` 从带上读、写 `encU q'` | ✅ `setStateFrom_run` | `PvsNP/UniformState.lean:176`：`run (2*q' + 2*q + 12) ⟨s0, (hz^n ++ ho^(q+1) ++ [hz] ++ hw^q' ++ [hz]).reverse, hs, cells⟩ = ⟨done, (hz^n ++ hz^(q+1) ++ ho^(q'+1) ++ [hz]).reverse, hs, cells⟩`（**cells 完全不变**，可无损拼接） |
| C `dirDecode`：读方向三支 | ✅ `dirDecode` | `PvsNP/UniformState.lean`（`dirDecode`，`setStateFrom` 前段） |
| D 重述 `stepHSteps`/出口式/`stepHTM_run`（**整步一台机**） | ❌ **仍缺**（本文件交付其中一半，见 §2） | `StepHTM.lean:52,63`、`StepHSafe.stepHTM_run:551` 仍是 `(q' W g' : ℕ) (d)` 参数族 |

另：`ApplyDynTM`（`g'` 进控制态）、`RoundDyn`+`RoundDynRun`（`(q,v)` 进控制态、`δ` 现算）、
`StepDyn`+`StepDynRun`（回合机 + **停机闸门**）覆盖的是「同一族成员跑 T 步不停机」的结构，
**不是**「参数从带上读」；它们的状态类型是 `TM (Fin k) (Fin K)`，即仍以族成员 `M` 为参数。

## 2. 本线实际交付：`PvsNP/UniformStepWire.lean`（已编译通过，3329 jobs）

> 已删除旧稿 `PvsNP/ApplyRuntimeH.lean`（30.9 KB，自造 `applyRTM`，与 `patchSymFrom` 重复；备份 `/tmp/ApplyRuntimeH_backup_*.lean`）。

**已交（全部零 `sorry`、零 `admit`；`#print axioms` 实测只有 `propext` / `Quot.sound` / `Classical.choice`）**

| 定理 | 内容 |
|---|---|
| `stepδ` / `stepRTM : TM (PS ⊕ SSt) ΓH` | **一台**机：`PS` 相位走 `patchSymFrom.δ`；`PS.halt` 一步 `stay` 换相到 `SSt.s0`；此后走 `setStateFrom.δ`。零编译期参数 |
| `δ_inl` / `δ_switch` / `δ_inr` | 转移表三支拆分 |
| `move_inl` / `move_inr` / `patch_step_mv` / `sstate_step_mv` | `move` 级对齐（两机 `blank` 都是 `hz`，只差状态标签）+ 单步展开 |
| `step_inl` / `step_switch` / `step_inr` / `halted_inr_iff` | 单步运输；`step_inr` **无条件**（`done` 在两机里都是停机态） |
| `run_inl` | 带**显式闸门**（`N1` 步内不进 `PS.halt`）：`stepRTM` 就是 `patchSymFrom`（状态打 `Sum.inl`） |
| `run_inr` | **无条件**整段运输 |
| `stepRTM_run_glue` | 两半端点 + 闸门 ⇒ 整步机端点（抽象 glue） |
| `stepRTM_right_half` | `Dir.right` 的**第一半 + 换相**：`patchSymFrom_right` + `run_inl` + `step_switch` ⇒ 落在 `⟨SSt.s0, L1, hs, rtPayload ++ hm :: hw :: regionRight …⟩` |
| `rtPayload` / `rtPayload_applyTM_exit` | 出口 cell 区与 `ApplyTM.applyTM_right` 出口**同一表达式**（逐字对齐） |

## 2b. 本轮**新发现**的几何不兼容（关键，修正了我原来的乐观判断）

`patchSymFrom` 的出口带是
`⟨PS.halt, L1, hs, cells ++ hm :: hw :: regionRight W g' q' d rest⟩`（状态块在**右**侧、`L1` 原样），
而 `setStateFrom` 的入口带是
`⟨SSt.s0, reverse(hz^n ++ ho^{q+1} ++ hz ++ hw^{q'} ++ hz), hs, cells⟩`（状态块在**左**侧）。

⇒ 两半**不能直接对接**：中间缺一段「把右侧参数区转写成左侧状态块」的转写段 + 回家段。
所以 `stepRTM_run_right`（整步闭合）**没交**，只交到 `stepRTM_right_half`。
这是真缺，不是记账漏项。

## 3. 真缺（有序，已按本轮结果修正）

| # | 活 | 行数估计 | 阻塞谁 |
|---|---|---|---|
| 1 | **几何桥接段**：`patchSymFrom` 出口（状态块在右）→ `setStateFrom` 入口（状态块在左）。需一段「把 `hm :: hw :: regionRight …` 转写成 `reverse(hz^n ++ ho^{q+1} ++ hz ++ hw^{q'} ++ hz)` 并回家到 `hs`」的零参数段 | 300–500 | 2 |
| 2 | 桥接后 `stepRTM_run_right/stay/left` 三条实例化（右半照 `stepRTM_right_half` 接上去，各约 5 行） | 20 | 3 |
| 3 | **全程不停机**：`patchSymFrom` 在 N1 步内除末步外不进 `PS.halt`（`δ` 侧：`halt` 只从 `.home`@`hs` 进；`.err` 不进） | 250–400 | 2 |
| 4 | 把 `fetch3H`（已零参数）与桥接段串起来，再与 `stepHTM` 出口对齐 | 150–250 | — |

（#1 是本轮踩实的新结论：#3/#4 我原来以为只是“机械接线”，实际拼不上，因为两半的带形不对齐。）
