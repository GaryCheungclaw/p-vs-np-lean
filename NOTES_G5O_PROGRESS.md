# G5O skipMulTM — 乘法计数器跳项机（2026-11-27 21:0x）

## 一句话

把 `q*m+g` 并进计数相：**不需要 `mulTM` 上带、也不需要摊平适配机**，直接得到
「跳 `3*(q*m+g)` 个块」的计数器，跳完读头正好落在目标表项第一格（= `read3TM` 入口）。

## 交付（`PvsNP/SkipMulTM.lean`，零 sorry）

| 件 | 内容 |
|---|---|
| `segsH` / `blk` | 表项与计数器的 `hw` 编码：`hw^v z` 块串起来 |
| `cntRev q m g` | 计数器（最近优先）`hw^g ++ [hz] ++ ((hw^m [hz])^q)`，格数 = `q*m+g` |
| `skipMulTM` | 计数相：读 `hw` 状态 +3、读 `hz` 只擦不加、撞 `hctr` 转跳项相；跳项相：`hz` 减一、其余右移 |
| `countAux` / `countRun` | 计数相对任意 `{hw,hz}` 串归纳：`|cntRev|+1` 步后状态 = `2*(3*(q*m+g))+1` |
| `turnRun` / `crossGen` | 转身与穿擦痕区（与 `SkipDynTM` 同形，擦痕因 `hz` 也擦成 `hx` 而保持连续） |
| `stepGen_hw` / `scanAllH` / `skipOne` | 跳项相扫一项 `hw^v z`，`v+1` 步、计数减一 |
| `run_gen` | 跳项循环（对 `pre` 归纳），跳过的项原样留在左带（倒序） |
| **`skipMulTM_run`（主定理）** | `1 ≤ q*m+g`、`3*(q*m+g) ≤ |tbl|`：`cntSteps q m g + skipSteps (tbl.take (3*(q*m+g)))` 步后停机态 `0`，读头停在 `segsH (tbl.drop (3*(q*m+g)))` 首格 |
| `skipMulTM_halt` | 终态 = 接受态 |
| `skipMulSteps` | 闭式 `2*(g+1+q*(m+1)) + 3 + (take).sum + 3*(q*m+g)` |
| `demo_run` | `decide` 实跑 23 步（`q=m=g=1`，跳 6 块），与闭式对上 |

## 为什么这样设计（关键决定）

1. **乘法不进带子，进状态**。状态是 `ℕ`，`+3/hw` 就是常数时间；带上的乘法要多一台机器
   再加一台摊平机（`NOTES_G5N_PROGRESS.md` 缺口 1）。
2. **每 `hw` 加 3 而不是加 1**。表项是三个块，所以「跳过项数」×3 = 「跳过块数」，
   跳项相就还是「遇 `z` 减一」的老循环，一条都不用改。
3. **`hz` 也擦成 `hx`**。否则擦痕区断成 `hx^m hz hx^m ...`，`crossGen` 的连续性就没了。
4. **表项统一 `hw` 编码**。`segsH`（计数器）与表项同一个字形，跳项相把 `hw` 当项体放过
   （`dB_hw`），`z` 仍是唯一减计数符；`read3TM` 正好吃 `hw^a z hw^b z hw^c z` 并改写成
   `o`（下游 `copyRun` 只认 `o`）。← 这就消掉了 `NOTES_G5N_PROGRESS.md` 的缺口 2。

## 门禁

`bash tools/gate.sh --fast`：审计 625 条定理全白名单（+7）、文档 233 文件零假声称。

## 下一步

1. `fetch3H`：`skipMulTM ▸ read3TM` 拼成「算索引 + 定位 + 读三元组」一台，主定理给带子级闭式。
2. 动态单步机：拿三元组 `(q',g',dir)` 回到配置区改头标与状态段（`NOTES_INTERP_AUDIT.md` 缺件 1）。
3. 循环机 + 空间记账 + `SliceGapStrictFor codeOracle2` 装配。
