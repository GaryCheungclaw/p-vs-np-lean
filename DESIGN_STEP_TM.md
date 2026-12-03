# DESIGN_STEP_TM · `stepTM` 相位流水线（只读设计，未写 `.lean`／未 build／未 commit）

> 依据：`TapeV3` `ReadHeadV3TM` `ReadStateTM` `MatchKeyTM`/`MatchKeyFull` `WriteStateTM2`/`WriteStateRun`
> `WriteHeadV3TM`(未 commit) `SkipEntryTM` `TableV3` `SeqTM` `SimStepExact` + `git log`。
> 机器名/定理名均 grep 过；查不到的标「待核」。

## 0. 一句话结论
`stepTM` 只能是**一台机的多个相位**，不是若干机器 `seqTM` 硬串：`seqTM : TM Q₁ Γ → TM Q₂ Γ → TM (Q₁⊕Q₂) Γ`
**不传状态**（`SPEC_MATCH §4.6.4` 同结论）。故采用 **「融合相位 + 带面工作区」**：
运行期值（`h,s,q',a',d`）只以 k 位格形式活在带子固定工作区，相位内部用 `Fin` 状态算术搬运。

## 1. 相位流水线

带布局（**待写** `encodeStep`，本节是它的规格）：

```
start │ 表区 (LSym, encodeTable3) │ edge │ 左带格… │ hd │ cell h │ 右带格… │ endCfg │ cell s │ endSt │ 工作区 6 格 │ endWk
                                            └──────────── 配置区 = encodeV3 主体 ────────────┘
工作区 = cell h · cell s · cell q' · cell a' · cell d · cell flag        （flag: 0 无命中 / 1 有 / 2 坏）
```

| # | 相位 | 做什么 | 起点读头 | 终点读头 | 用哪台已有机器 | 缺什么 |
|---|---|---|---|---|---|---|
| F1 | 回带首＋良形闸 | 左扫到 `start`；顺带拒掉空带/无 `endWk` | 任意 | `start` 上 | `RewindTM.rewindTM : TM St (Option V2Sym)` | Γ 版（V2Sym→Γ 的符号映射，量小） |
| F2 | 读键 | 右扫到 `hd` 读 `h`、到 `endCfg` 右读 `s`，各写进工作区两格 | `start` | 工作区 `s` 格 | `ReadHeadV3TM.readHeadV3TM`（读 `h`）；`ReadStateTM.readStateTM`（读 `s`，**位序须反**） | 融合机 `readKeyTM k: TM (Fin (k·2^k+…)) Γ` |
| F3 | 匹配 | 右行到表区，逐项比 `(s,h)`；命中则取 `q',a',d` 进状态并置 `flag=1` | 工作区 | 命中项首 `sep`（或表尾 `endT`） | `MatchKeyTM.matchKeyTM (k q a)`（**键是常量参数**）；`TableV3.readEnt3`（纯函数） | `matchScanTM k`（键在状态，不是参数） |
| F4a | 写头值 | 走到 `hd` 右邻头格，覆盖 k 位为 `a'` | 表区 | `hd` 上 | `WriteHeadV3TM.writeHeadTM (k v)`（10:39 落盘、**未 commit**） | `writeHeadDynTM k`（`v` 在状态里，非参数） |
| F4b | 写状态 | 走到 `endCfg` 右状态格，覆盖 k 位为 `q'` | 头格 | `endSt` | `WriteStateTM2.writeStateTM (k n)` + `WriteStateRun.writeState_run` | `writeStateV3TM k`（现机是 `Option V2Sym` 且**高位在前**） |
| F5 | 挪头 | 按 `d` 把 `hd` 跨过一整格 | `endSt` | 新 `hd` 上 | `TapeV3.shiftLeftV3`/`shiftRightV3`（**纯函数**，`…_encode` 已证） | `shiftDynTM k`（真 TM；`d` 在带上）+ 两端补格 |
| F6 | 归位 | 回 `start`（供外层比对/重入） | 任意 | `start` | 复用 F1 | 复用 |

相位顺序与卡面 9 条一一对应：卡 1↔F1、2↔F2、3↔F2(读 `s` 半)、4/5↔F3、6↔F4a、7↔F4b、8↔F5、9↔F6。
**融合理由**：F2 把「读 `h`」与「写 `h`」合成一台，是因为 `h` 一旦离开状态就再也拿不回来（`seqTM` 交接只交带子）。

## 2. 状态怎么跨相位传（本设计核心）

| 方案 | 做法 | 代价 | 判决 |
|---|---|---|---|
| A 纯 `seqTM` 不传值 | 每相位事后重读带子 | `q',a',d` **无法重读**：它们只在「命中那一刻」的项里，走开就失去；只能整段重跑匹配（`|T|·5k` 一次），且 `d` 无家可归 | ✗ |
| B 一台大机 | 一个 δ 里全做 | 难点不是"状态爆炸"而是**证明不可分解**：一次 `run` 归纳要同时覆盖 8 个相位；且 `|T|` 不进状态 ⇒ 仍要扫表 ⇒ B 并不省相位，只省交接 | ✗ |
| C 融合相位 + 带面工作区 | 值以 k 位格存工作区；相位内用状态算术搬 | 每次跨相位多一趟 `O(N)` 走带（≈6 趟/步）；δ 表变 `4^k` 量级 | **✓ 推荐** |

推荐 C 的三条硬理由：
1. **`seqTM` 白送的只有带子**，故任何相位边界上必须"值在带上"；工作区 6 格是唯一能放下 `q',a',d` 的地方。
2. **`h,s` 可以不落工作区**：`s·2^k + h` 塞进 `Fin (4^k)` 状态即可（`k = O(log n)` ⇒ `4^k = poly(n)`）。
   但 `q',a',d` 必须落带，否则 F4/F5 无处取。
3. 融合后每台机**无运行期参数**（`v` 不进签名），这正是 `seqTM` 能拼的前提；卡面 `matchKeyTM (k q a)` 那种
   "键烘进 δ" 的写法**不能**进链（`q,a` 是运行期值），必须重做成 `matchScanTM k`。

## 3. 步数与空间账

记 `W = k+1`（格宽），`L=|left|`，`R=|right|`，`|T|` 表项数。
`N_t = |T|·W_t + 1`（`W_t`＝表项宽，`5k+1` 见风险①），`N_c = 4+(L+R+2)W`，`N_w = 6W+2`，`N = N_t+N_c+N_w+3`。

| 相位 | 步数（量级） | 说明 |
|---|---|---|
| F1 | `≤ N` | 最远位置到 `start`；`rewind_run` 已给出 `d+2` 的精确式 |
| F2 | `2N_c + k` | 右扫到 `endCfg`（`N_c`）＋左走回 `hd` 累加（`R·W+k`，`readHeadV3_run` 原式）＋写工作区 `2k` |
| F3 | `N_c + 2N_t + 2k` | 走到表区＋左扫 `|T|` 项各 `W_t` ＋命中项右读 3 块 |
| F4a | `N_t + N_c + k` | 表区→头格＋写 k 位 |
| F4b | `N_c + k` | 头格→状态格＋写 k 位 |
| F5 | `N_c + 2W` | 走到 `hd` ＋**旋转一格**（用状态当一格缓冲，`O(k)`，**不是** `O(k^2)`） |
| F6 | `≤ N` | 回 `start` |

合计 **`stepTM ≤ 2N + 6N_c + 3N_t + 2W + c ≤ 10N + 20k + c`**，即**单步 `O(N)`、常数 ≲10**。
外层 T 步 ⇒ `O(T·N) = O(T·(|T|·k + n·k))`，与 `PLAN_UNIV` 的 `O(T·n)` 口径一致（多一个表因子）。

空间：所有写都是**等宽覆盖**（`shiftLeftV3_encode_length`/`shiftRightV3_encode_length` 已证长度不变）⇒
带子**不增长**，唯一边界例外是「头走出两端」需要插一格（`xmove_left_nil`/`xmove_right_nil` 两支），
故 `cells ≤ N + 步数`。工作区是**布局期一次写好**，不参与增长。

## 4. 缺失清单（按依赖序）

1. **`lift`/`embed` 层**（Γ 统一）：现有机器分居 `Option V3Sym`／`Option V2Sym`／`Option LSym` 三套字母表，
   而 `seqTM` 要求同一个 Γ；建议 `Γ = Option (V3Sym ⊕ LSym)`（表区 `inr`、配置区 `inl`），需一条通用嵌入引理。
2. **`encodeStep`/`decodeStep` + 长度式**：表区与 `encodeV3` 主体的拼接与工作区，含 `endWk` 桩。
3. **F1 `rewindΓ`**：`RewindTM.rewindTM` 的符号改名版（`V2Sym.start→V3Sym.start`，其余原样左移）。
4. **F2 `readKeyTM k`**：读 `h`、读 `s`、写工作区两格；状态需 `(值, 位索引)` 对 ⇒ `k·2^k`。
5. **F3 `matchScanTM k`**：键在状态（`4^k`）、左扫表、命中读 `q',a',d`（再 `×3`）；替换掉"键烘进 δ"的 `matchKeyTM`。
6. **F4a `writeHeadDynTM k`**：V3 低位在前，值在状态（现 `writeHeadTM` 的 `v` 是参数，**待核**其位序是否已对）。
7. **F4b `writeStateV3TM k`**：低位在前 + 值在状态；`writeStateTM` 是**高位在前**且 `Option V2Sym`，不能直接用。
8. **F5 `shiftDynTM k`**：把 `shiftLeftV3`/`shiftRightV3` 做成真 TM（走到 `hd`、旋转一格、按 `d` 三路分派）。
9. **`extendTM`**：两端补空白格（`cell k 0`）；若外层预填 `+2T` 格空白则整条免掉（推荐 MVP 走预填）。
10. **`stepTM` 本体 + 组装定理**：8 段 `seqTM` 拼接、布局常量、`stepTM_run`（带面等于 `encodeStep` 新配置）。
11. **空间/时间账重推**：`SpaceBudget.univTapeLen_explicit = 2|T|+cells+7` 依赖「一项一格」，v3 已作废（**待核**由哪条线接）。
12. **`Fintype` 实例**：所有新机的 `Q` 要 `Fintype` 才能进空间论证。

即 **9 台机器 + 3 件非机器工件（1/2/11）**。

## 5. 风险（会崩的地方）

1. **表项宽两套、已对不上**：`TableV3.encodeEntry3_length = 5k+1`（带首 `sep`、块间无记号），
   而 `SkipEntryTM.skipN k = 5*(k+1)`（当成 5 个带 `sep` 的 `cell`）。差 4 格 ⇒ F3 与跳项机接链必错格。
   **必须在写 F3 之前把表布局 v4 定死**，否则两台机各自"证对了"却对不上。
2. **`seqTM` 只传 M₁ 的 reject**（`seqTM.reject := Sum.inl M₁.reject`；后段 reject 是 `stay` 自环）。
   故**良形判定只能放进 F1**，否则坏带子表现为"永不停机"而非 reject——对判定机是致命的。
3. **位序陷阱（编译通过、数学错）**：V3 格是**低位在前**（`TapeV3.bits`），`stateBlockR`/`writeStateTM` 是**高位在前**，
   `readStateTM` 还要求块**反序**。混用会静默得到位反转值。建议每个写/读相位配 `k=2, n=1` 的 `decide` 小测
   （`n=1` 的位反转是 `2`，一测即露）。
4. **`4^k` 状态必须用算式 δ**：若逐条列转移，源码与编译都会炸；必须像 `readHeadV3TM` 那样
   `if q.val < 2^k then … q.val*2+b`。代价是证明里要先建 `Fin` 分解引理（`s·2^k+h` 可拆）。
5. **端外空白**：`encodeV3` 无 `none` 位置，机器走出两端读到的是 `none` ⇒ 各机一律 reject。缺 `extendTM` 就会"第一步就 reject"。

## 6. 最小可行版（MVP）

**目标**：`k=1`、表 ≤2 项、只模拟一步，证明 `stepTM` 让带面**逐字**等于 `encodeStep` 的新配置。

砍掉的东西（逐条）：
- 砍 `extendTM`：**预填**左右各 2 格空白（`cell k 0`），把"越界"从步内问题变成布局问题；
- 砍 `d` 三路分派：只做 `d=0`（左移），`d=1/2` 走 `reject`；
- 砍 `h,s` 的 `4^k` 状态：`k=1` 时 `4^1=4`，直接 `Fin 12` 手铺 δ（可 `decide`）；
- 砍工作区 6 格 → 3 格（`h,s,a'`），`q'` 只在 `k=1` 下当 2 个特例硬编码；
- 砍 F3 的 `|T|` 扫描：只支持 **1 项表**（`|T|=1`），匹配退化为"一次比对"。

保住的东西：F1/F2/F4a/F4b/F5 五段真机 + `encodeStep` 布局 + `stepTM_run`（带面等式）。
这样 `O(N)` 的骨架、字母表统一、位序三坑全在 MVP 里被踩一遍；`|T|` 与 `4^k` 只是把常数从 1 放大到多项式。
