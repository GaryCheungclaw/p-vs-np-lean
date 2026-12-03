# CARD L15ad — 一般 w 的主表轨迹（116 → 110 → …）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/MainTableTrace.lean`（唯一可写文件）

## 背景
L15aa（`PvsNP/BlockCeiling.lean`，commit `f5fbf56`）把「任意 w 的天花板」证死了：

- `end_lap_fails_general`：`w ≥ 1 → ¬ LapCloseable w (2^w−1)`，真证不是 decide
- `top_read_general`：顶圈读 `some (2^w−1)`，下圈读 `some 0`
- 交账一般端点：`w + 8` 步落到状态 `116`、读出 `2^w−1`

**它明确留的边界**：

> 端点圈 `k = 2^w − 2` 的一般版不闭合仍没证。只证了交账到 `116` 并读对；`116 → 110` 之后主表的一般 w 轨迹库里没有。L15y 的 `penultimate_laps_fail` 仍是 `w = 4/5` 的 `decide`。

这张卡补这段轨迹。

## 要做
1. `main_table_116_110`：从 `116` 出发到 `110` 的这段，对**任意 w** 形式化（每步状态码 + 头位 + 带面约束；如果这段其实与 w 无关，就证一条「w 无关性」引理并说明）
2. `trace_general_w`：把 `116 → 110 → …（主表各相位）` 串成一条对任意 `w` 成立的轨迹定理（可以只用状态码序列 + 每段的步数，不必展开每格内容）
3. `penultimate_general`：`w ≥ 1 → ¬ LapCloseable w (2^w − 2)`（把 L15y 那条 w=4/5 的 `decide` 一般化；证不动就明确报「卡在哪一段、缺哪条」）
4. 对照：`w = 4` 时这条轨迹与 L15y 的实测逐步对账（打印 `true`）；`w = 5` 同理
5. `#eval`：`w = 4, 5, 6` 各跑端点圈，打印最终状态码与 127 的差，全 true；并证 `110 ≠ 116` 之类具体不等

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/MainTableTrace.lean`；不改 `BlockCeiling.lean` / `Round15Stuck.lean`
- 只 `git add PvsNP/MainTableTrace.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.MainTableTrace`
- 零 sorry / admit / 新 axiom
- 若这段轨迹对 w 有依赖（不同 w 走不同的格），**必须写清依赖形式**，不许假设无关
- 编译过立刻 commit，message：`L15ad 主表一般轨迹: 116→110+任意w串链+端点圈一般版; 数字110≠116; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤9 行）
1..5 各成了没有｜这段轨迹真的 w 无关吗｜端点圈一般版证成没有（没成就报缺哪条）｜数字（带 ≠）｜commit｜行数｜EXIT｜公理表
