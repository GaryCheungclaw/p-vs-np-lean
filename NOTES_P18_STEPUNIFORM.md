# NOTES_P18_STEPUNIFORM —— 一次完整仿真步的一致版（`StepUniformH`）交付

日期：2026-11-29（第四棒，起点 `d5972a1`）
文件：`PvsNP/StepUniformH.lean`（**新增**）；另加 `PvsNP.lean` / `Audit.lean` 两行 import + 审计。
零 sorry、零 admit；公理只在 `propext` / `Classical.choice` / `Quot.sound`。

## 交付清单

| 名字 | 内容 |
|---|---|
| `pRegion_phys` | 桥：`pRegion W g' q' d ++ hz :: rest = hw :: regionRight W g' q' d rest`（三向打包 `pRegion_*_form`） |
| `stepUniform_run_right` | 完整一步（`d = right`），物理带形态 |
| `stepUniform_run_stay` | 完整一步（`d = stay`），步数少 1 |
| `stepUniform_run_left` | 完整一步（`d = left`），`vsL' ++ [w]` / `headcell W w ++ cell W g'` |
| `read_state_WGQ` | 三段一元块读完，状态 = `rD0 W g' q'`（`q'` 从带上数出来） |
| `stepUniform_state_is_q` | 三向版：`regionRight …` 读完 ⇒ 状态计数器就是 `q'` |
| `run_cellCount_le` | 通用：跑 `t` 步，`cellCount ≤ 初值 + t` |
| `stepUniform_space_right/stay/left` | 三向的 `cellCount` 步数形状粗界 |
| `demo_table_untouched` | `decide`：左带放「跳表段」`hhd :: hz`，`.pre` 两步一个符号不碰 |
| `demo_readRegion_left` | `decide`：`W=2, g'=1, q'=1, d=left`，9 步读完整段区，左带 = 区逆序 |

## 主规格（`right`）

```
A = cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
patchSymFrom.run (2·|A| + 2·(W+g'+q'+5) + 2·|cellsOf W vsL| + 2W + 10)
  ⟨PS.pre, L1, hs, A ++ hm :: (pRegion W g' q' right ++ hz :: rest)⟩
= ⟨PS.halt, L1, hs, cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
      ++ hm :: (pRegion W g' q' right ++ hz :: rest)⟩
```

- **符号已改**：占位格 `cell W u` 里的 `v`（`headcell W v`）换成 `g'`；
- **头已按方向摆**：`right` 头标进 `cell W u` 那位（`headcell W u`）；`stay` 头标原地（`headcell W g' ++ cell W u`）；`left` 头标进 `vsL' ++ [w]` 的末格；
- **状态段已换成 q'**：入口/出口的参数区第三段就是 `hw^q'`（`stepUniform_state_is_q`：读区结束状态 = `rD0 W g' q'`）；
- **参数区原样**：`pRegion W g' q' d ++ hz :: rest` 逐字相同（本机只读区、写回原符号）；
- **跳表段**：`L1` 任意（左带整步不动），`demo_table_untouched` 是实例。

步数拆解不变：`(|A|+2)` 定位 + `(W+g'+q'+5)` 读区 + `(|区|+1+|A|+2)` 回墙 + `core`。

## 下游怎么接

1. 出口带与入口带**同形**（参数区逐字原样），所以只需再有一台「回合驱动」把 `PS.halt` 拉回 `PS.pre`、
   并按需要改写状态段，就能 `run_add` 拼多步。
2. `q'` 的落地：真正的「旧状态段 → 新状态段」改写是 `UniformState.setStateFrom`，它的入口布局
   `hz^n | ho^(q+1) | hz | hw^q' | hz | hs | cells` 与本布局不同 → 中间要一台改形机（**未做**）。
3. 空间：`stepUniform_space_*` 只给「初值 + 步数」的粗界；`patchSymFrom` 实际长度不变（**未证**）。

## 未覆盖

- 参数区读机的空块：`g' = 0` / `q' = 0`（主规格 `1 ≤ g'`、`1 ≤ q'`；`rGzero` / `rQzero` 已就位）。
- 真正的状态段改写 / 改形机；多回合驱动；长度不变的精确空间账。
- 小机 `decide` 只做到「区读」层面（`W=2`）；完整 `core` 一步的 `decide`（`W≥4`）没做。

## 门禁

```
bash tools/gate.sh
1/3 全量构建：Build completed successfully (3453 jobs)   ✅
2/3 公理审计：1046 条定理，公理全在白名单内               ✅（4 条 sorryAx 是已知下游）
3/3 文档核对：16 条 suspicious（**全部是起点前就有的**；起点 d5972a1 是 19 条，本文件 0 条新增）
```

起点快照复核：`git archive d5972a1` 后跑 `tools/check_docs.py` = 19 条 ⇒ 文档步的红灯是历史遗留，与本轮无关。

## 复现

```
cd ~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/StepUniformH.lean    # 0 errors
```
