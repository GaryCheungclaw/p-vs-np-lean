# T3 单步机：装配总图（2026-11-25 21:0x）

一台「模拟内层机器走一步」的机器。所有阶段的约定：**进锚点、干活、回锚点**，
每段都有「走多少步 / 落在哪儿 / 中途不停机」三件套，用 `TM.seq` 串（见 `NOTES_T3_step.md`）。

## 阶段表

| # | 阶段 | 机器 / 定理 | 步数 | 状态 |
|---|---|---|---|---|
| 0 | 配置编码 | `CfgCodec.encCfgW` / `decCfgW_encCfgW` | — | ✅ |
| 1 | 读状态格 | `StepPhase.readState_run` | `W + 1` | ✅ |
| 2 | 找头格 + 回锚点 | `FindAndBack.findAndBack_run` | `(|A|*W + W + v + 3) + 1 + (v + |A|*W + 3)` | ✅ |
| 3 | 把标记搬到头格 | `StepMove.moveRight_run` / `moveLeft` | `npad + u + 3` | ✅ |
| 4 | 擦头格 | `StepErase.eraseCell_run` | `2v + 5` | ✅ |
| 5 | 把标记推到格左端 | `StepWrite.pushx_run` | `4*(v+1) + 2` | ✅ |
| 6 | 写新符号（搬运） | `StepCopy2.copyRun_run` | `(k+1)*(2*pad+8) + (pad+2k+8)` | ✅ |
| 7 | 还源（表只读） | `StepWrite.restore_run` | `k + 2` | ✅ |
| 8a | 表内导航（跳两段） | `SegNav.skip2_run` | `a + b + 4` | ✅ |
| 8b | 比较两段一元 | `CmpUnary.cmpU_eq` / `cmpU_ne`（**已合并 `f95c90a`**，741 行，零 sorry，公理 propext/choice/Quot.sound） | `O((a+b)²)` | ✅ |
| 8c | 五段表线性搜索 | `Lookup5` / `GapFill` / `Branch` / `SkipK` / `Search5` + `RunSafe` + `Search5Run`（单机 `search5 k`）+ `RoundBranch` + `BackSeg`（拒绝落点往左适配）+ `CmpSafe`（`cmpU` 前缀安全 eq/lt/gt/ne）+ `RoundFinal`（`round_full_run_hit_nohM` 零假设、`roundMiss = backSeg ▸ search5 4`） | 全部已合并 `4d609f1` / `1a1d3b8` / `5d750db` / `acd1ae9`；剩 `b < a` 镜像适配 + 状态嵌入组合子（做整回合单机） | 🟢 98% |
| 9 | 按 `dir` 移头标记 | `StepMove.moveRight` / `moveLeft` | `npad + u + 3` | ✅ |
| 10 | 写新状态 | 同 5–7（`copyRun` 复用） | 同上 | ✅ |
| 11 | 回锚点 | `StepBack.backToSep_run` + `BackSafe` | `|A|+3` | ✅ |
| — | **阶段 1→2 已串机** | `StepChain12.phase12_run_cfg`（`readState ▸ (phaseFindHead ▸ backToSep)`，`5d750db`） | `(W+1)+1+(\|A\|W+v+3)+1+(\|A\|W+v+3)` | ✅ |

**除了第 8 项（查表）和最后的「接线」，其余阶段全部证完**，且都有中途不停机的不变式
（`PhaseSafe` / `BackSafe` / 各自的 `..._run_state`）。

## 表格式（第 8 项的前提）

用 `SplitTable.entU5`：每项五段一元 `q | g | q' | g' | dir`。
理由：`Lookup.entU` 的第三段把 `(q',g',dir)` 打包成一个数，写格取不出 `g'` 单独一段
（拆包要一元除法）。五段表的往返定理 / 单射 / 长度都已证。

## 接线要注意

1. 每段的起始格局形状必须**逐字对上**（哪个符号当锚、左边 `left` 的具体形状）。
   串机时 `seq_run_accept_from'` 的 `c'` 要写成上一段 run 引理的**结论原样**。
2. 收尾的 `rw` 之前要 `dsimp only`（把 `{…}.left` 投影归约掉），
   再用 `rw [show M.start = 0 from rfl]` 把 `start` 换成字面量。
3. 状态号绝不能与 accept/reject 撞号。
4. 每段都要一个 `decide` 小实例验算（真跑一遍，比推理可靠）。

## 下一步顺序

1. 比较微码 `cmpU`（判两段一元相等；`PvsNP/CmpUnary.lean`，子代理在做）
2. 五段表的线性检索（用 `cmpU` 逐项比，命中后停在 `g'` 段前面）
3. 按上表 1→11 串机，得到 `stepTM`，主定理形如
   `stepTM.run K ⟨编码 c⟩ = ⟨编码 (step c)⟩`，`K` 显式给出
4. 填 `Collapse.lean:109`（`exists_slice_space_decider`），用 `stepTM` + T5 计数层 + T7 循环
