# NATIVE_CLEANUP_PLAN

- 日期 2026-12-06 23:40 起，工作树 HEAD `c966f03`；只调研，未改任何 `.lean`
- 输入 `paper/AXIOM_SWEEP_1206.md`：15 个文件 / 87 条常量 / 168 条不同 `native_decide.ax_*`
- 本文件只给计划；实测数据均为本轮在 `/tmp` 里用 `lake env lean` 跑出的真数

## 0 三行结论

1. **168 条里 165 条可清**（目标降到 3 条），但要分四批，且必须先做一次 `pc16` 闭式化改造。
2. 第一批零风险：`HakenTailBound` 一条改动（复用现成的 `HakenTailClean`），一条命令内清掉 135 条，连带 2 个文件自动归零。
3. 唯一不建议清的是 `Width3Capacity7Tables` 里 3 条 16 点全枚举；它们是整个 Width3 家族 7 个文件的公理源头，保留后全库落在 3 条。

## 1 三类判定（先分类，再排期）

- **A 纯算术**：`Nat.choose` / `Nat.pow` / 查表求和，无递归定义参与。内核 `decide` 可约简，已实测（见 §2）。这是最值得清的。
- **B 依赖 `pc16`**：`pc16` 是 `termination_by` 的良基递归，内核展开不了 `WellFounded.fix`，`decide` 直接停住。实测报错：`reduction got stuck at (pc16 (3 ^^^ 5)).beq 2`。这类必须先换定义（§5）。
- **C 超大枚举**：语义上仍是有限穷举，但内核每秒约 3 万次子集判定，65536 子集乘上几百次内层计算就是 3 分钟到半小时。超 600s 的不清。

## 2 实测证据（本轮真跑，可作为估算标尺）

| 目标 | 规模 | 手段 | 实测 |
|---|---|---|---|
| HakenBadCountGap 三条 `choose` 不等式 | 常数 | `decide` | 合计 < 1s |
| `arith_dichotomy`（2616 个四元组，查表） | 17^4 过滤 | `decide` | 27s |
| `arith_bound`（2616 组，16 次表查询） | 17^4 过滤 | `decide` | 30s |
| `maxCapacity4`（65536 个 A，含 maj 闭包） | 65536 | `decide` | 2m29s |
| `f4_fact` 改写版（65536 个 S，256 对） | 65536 | `decide` + 闭式 popcount | 3m08s |
| `pc16` 相关任意目标 | 1 例 | `decide` | 卡死不降（0.2s 报错） |
| 同目标改用闭式 `pc6` | 256 例 | `decide` | < 1s |

结论：**能不能清，几乎由“内层是否调用 `pc16`”和“子集总数是否超过 65536 一次”决定**，跟证明长短无关。

## 3 依赖结构（决定顺序）

- `HakenTailBound` 是 135 条的根；`HakenBipolarCount`、`HakenWideTail` 只是继承，自身源码零 `native_decide`。
- `Width3Capacity7Tables` 是 Width3 家族的根：`Extremal`、`Assembly`、`Exact` 都 import 它并用 `f4_fact` / `u4_fact` / `dg_le_four`。
- 所以 **`Tables` 只要留 1 条，下游 7 个文件的公理闭包就必然带这 3 条**，这是结构性的，不是偷懒。
- 其余继承链都很短：`Depth3LowerGeneral` ← `TermCapacity`；`Cor158` / `Summary` / `No307` / `Coverage` ← `Exact`。

## 4 分批计划

### B0 尾界（0 风险，先做）

| 文件 | native 常量 | 清掉 ax | 做法 | 工作量 | kernel |
|---|---:|---:|---|---|---|
| HakenTailBound | 8/22 | 135 | 把 `HakenTailClean` 里已验证的 `perClause_small` / `card_neq_none_clean` / `card_RV_eq_clean` 并回本文件，`perClause` 小 W 分支改 `interval_cases <;> unfold term <;> decide` | 30 分钟 | 约 4s |
| HakenBipolarCount | 5/31 | 135 | 不改，重编译即归零 | 0 | 0 |
| HakenWideTail | 2/21 | 133 | 不改；`hB_tail` 自动继承干净版 `perClause` | 0 | 0 |

收益：168 → 33。注意 `HakenTailClean` 保留不删，它是这条改动的备份与对照。

### B1 小算术（低风险）

| 文件 | native 常量 | 清掉 ax | 做法 | 工作量 | kernel |
|---|---:|---:|---|---|---|
| HakenBadCountGap | 3/57 | 3 | 三处 `by native_decide` 改 `by decide`；第 670 行 `#eval` 里的 `by native_decide` 一并改 | 10 分钟 | < 1s |
| HakenSurvivalProof | 2/17 | 1 | `cex_count` 改 `decide`（v=3 只有 27 个限制） | 10 分钟 | 毫秒 |
| TermCapacity | 2/20 | 1 | `maxCapacity4` 改 `decide` 并加 `set_option maxHeartbeats 0`；或走 §5 的数学重构 | 20 分钟 | 2m29s |
| Depth3LowerGeneral | 1/10 | 1 | 不改，自动跟随 | 0 | 0 |

收益：33 → 28。`TermCapacity` 是这一批唯一的预算风险：单文件吃掉 600s 上限的四分之一，且必须关 heartbeat 上限。

### B2 前置改造 + Extremal（中风险）

先做 `pc16` 闭式化（§5），再做：

| 文件 | native 常量 | 清掉 ax | 做法 | 工作量 | kernel |
|---|---:|---:|---|---|---|
| Width3Capacity7Extremal | 7/17 | 7 | `arith_same/adj/opp`（4096 对）、`step_pt`（256）改 `decide`；`lo_mem` / `lo_inj` 本来就是 `decide` | 40 分钟 | 约 3s |

### B3 Assembly（中风险，量最大）

| 文件 | native 常量 | 清掉 ax | 做法 | 工作量 | kernel |
|---|---:|---:|---|---|---|
| Width3Capacity7Assembly | 23/46 | 14 | 7 条 `arith_*` 改 `decide`；`arith_bound` 实测 30s；`range25_count`（625 对）；`arith_tight`（单点） | 1 小时 | 约 40s |

### B4 Exact 与四个薄壳（高风险，可拆半）

| 文件 | native 常量 | 清掉 ax | 做法 | 工作量 | kernel |
|---|---:|---:|---|---|---|
| Width3Capacity7Exact | 16/38 | 21 | `d6_eq`、`arith_dichotomy`（27s）、`size_mem`、`boundF_le_306`、`u4_EE/DE/ED` 改 `decide`；`cls_bound` 保留（§6） | 2 小时 | 估 2 到 10 分钟 |
| Cor158 / Summary / No307 / Coverage | 5/16, 1/1, 6/6, 2/2 | 0（继承） | 不改，自动跟随 | 0 | 0 |

`u4_EE/DE/ED` 是这一批的不确定项：要对 `ES p × ES q` 的显式极值集枚举，单例可能是 10^5 到 10^6 对。建议先单独跑一例测时间，再决定是否放弃。

## 5 `pc16` 闭式化（B2 的前置，方案与风险）

- 现状：`pc16` 是 `termination_by m` 的良基递归，内核不可展开，凡是用到它的目标一律无法 `decide`（`Extremal` 文件头也记了这条，当时把 4 处 `decide` 改回了 `native_decide`）。
- 建议：改成闭式 `def pc16 (m : Nat) : Nat := m%2 + (m/2)%2 + (m/4)%2 + (m/8)%2 + (m/16)%2 + (m/32)%2`，对本仓库所有用点（`m < 64`）语义完全相同。
- 已实测：闭式版对 256 例的 `step_pt`、`dg_le_four` 一律毫秒级通过；与旧 `pc16` 的逐点等价无法用 `decide` 证（旧定义卡住），只能用归纳证一条 `pc16_eq`，或直接替换定义后重编译全部用点。
- 风险：`pc16` 被 4 个文件引用（Tables 6 处、Extremal 16 处、Assembly 37 处、Exact 9 处），凡是靠 `rfl` 展开旧定义的证明会断。预计 1 小时，改动集中在一个 5 文件的小簇里，可控。
- 不建议的做法：把 16 点表做成“预算表 + 查表”。查表的值本身就是要证的东西，等于把 `native` 换成未验证的数据，比 `native` 更糟。

## 6 明确不该清（保留 native，并在文件头注明）

1. `Width3Capacity7Tables` 的 `f4_fact`、`u4_vec`、`u4_fact`（3 条 ax）。`f4_fact` 用闭式 popcount 实测 3m08；`u4_vec` / `u4_fact` 每个 S 还要算 17 个 q 的层积，估计 10 到 30 分钟，必超 600s。保留，注明“16 点 65536 子集全枚举机检”。
2. `Width3Capacity7Exact.cls_bound`（65536 个子集乘 256 项双和，估计 20 分钟以上）。`cls_allowed` 可清（只是表成员判定，估 1 到 2 分钟）；若嫌麻烦两条一起留。
3. `TermCapacity.maxCapacity4` 若不愿吃 2m29s，两条路：保留 native，或按 §7 的数学重构降到秒级。

保留这 3 条的代价是硬性的：`Extremal`、`Assembly`、`Exact`、`Cor158`、`Summary`、`No307`、`Coverage` 的公理闭包都会带同样 3 条，全库终点是 **168 → 3**，不是 0 到 3 之间随意。

## 7 可选加法：把 `maxCapacity4` 做成秒级

- 现在 `decide` 直接枚举 65536 个 A。可先把问题缩小：A ⊆ 奇点集（8 点）且 maj 封闭；card ≥ 5 时取 5 元子集 B ⊆ A，封闭性对子集遗传，故只需证“奇点集的任一 5 元子集不封闭”，共 C(8,5)=56 例。
- 56 例 `decide` 是毫秒级，数学上等价（需要一条“子集遗传”的小引理）。工作量约 1 小时，风险低，收益是把 B1 里最贵的一项变成最便宜的一项。
- 若不做，就按 B1 原样吃 2m29s 并在 `verify_all.sh` 里给该文件单独放宽时间。

## 8 验收（每批都要过）

1. `lake env lean` 单文件通过，且 `#print axioms` 只剩 `propext / Classical.choice / Quot.sound`（或更少）。
2. 对每个改动文件跑一次 `bash tools/axiom_sweep.sh` 的对应批，确认该文件 `native` 行消失、`dirty.tsv` 少对应条数。
3. 全库 `verify_all.sh` 通过，单文件耗时不超过 600s；超标就回退该文件的 native。
4. 每批单独 commit，commit message 写清“清掉 N 条 ax，来源文件，实测耗时”。

## 9 预算与顺序

| 批次 | 清掉 ax | 累计剩余 | 预计工时 | kernel 峰值 |
|---|---:|---:|---|---|
| B0 | 135 | 33 | 0.5h | 4s |
| B1 | 5 | 28 | 0.7h | 2.5min |
| B2 | 7 | 21 | 1.7h（含 pc16） | 3s |
| B3 | 14 | 7 | 1h | 40s |
| B4 | 4 | 3 | 2h | 10min（估） |

顺序不要换：B0 先落，因为它把最大一批公理清掉且零成本；B2 的 `pc16` 必须在 B3、B4 之前，否则后两批一处都清不动。
