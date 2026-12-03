# CARD S2-N106 · 把 `SliceGapFor codeOracle2` 拆成最小子义务

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`9654a79`（`lake` 在 `~/.elan/bin/lake`，PATH 里没有）

**这是全库唯一剩下的具名前提**，第二步的最后一里。

必读（只读，不改）：
- `BREAKPOINT.md`（口径演进）
- `PvsNP/Collapse.lean`：`bgs_collapse`、`UpspaceSliceGap`
- `PvsNP/RelativizationBarrier.lean`：`oracleNP_eq_oracleP_of_sliceGap`、`exists_collapse_of_sliceGap`、`not_sliceGapFor_codeOracle2_of_no_collapse`
- `PvsNP/CodeOracleRoute.lean`：`CodeOracleObligations`、`codeOracle_route_of_obligations`、`codeOracle2_codeQuery`
- `PvsNP/CollapseAssembly.lean`、`SliceFinal.lean`、`CertSearch.lean`、`SliceGap*.lean`
- `PvsNP/CollapseExactD0Final.lean`：`pspace_subset_OracleP_unconditional_final`

## 1. 任务

新建 `PvsNP/SliceGapProbe.lean`（300–450 行），做三件事：

### ① 定位
把 `SliceGapFor codeOracle2` 的**逐字定义**抄出来（`#check` / `#print` 拿到真实签名），
并指出它在链路上被消费的**每一个**位置（定理名 + 行号）。

### ② 拆解
把它拆成若干条更小的命题 `Sub1 … Subk`，并机检等价或蕴含方向：
- 若 `Sub1 ∧ … ∧ Subk ↔ SliceGapFor codeOracle2`，就把双向都证出来
- 若只能证一个方向，**标明是哪个方向**，并给反例说明另一方向不成立（如果成立不了）

### ③ 判可推
对每条 `Subi`，机检它能不能从**已有定理**推出来。能推的写出定理（`Subi` 作为新定理，零 sorry）；
推不出的，精确写出「还缺什么」——缺哪条引理、那条引理的完整陈述、以及它是不是等价于 BGS 本身。

## 2. 最高优先：判断它是不是循环

`RelativizationBarrier.lean:189` 有一条 `not_sliceGapFor_codeOracle2_of_no_collapse`
（`∀A, P^A ≠ NP^A → ¬SliceGapFor …`）。**这条要重点核**：

- 它说明 `SliceGapFor` 与「存在坍缩」是不是**等价**？
- 如果等价，那用它证坍缩就是循环论证，**必须把这个结论明确写出来**（机检形式：`SliceGapFor A ↔ ∃ 坍缩`，若可证）
- 这一步的结论决定整条路线的生死，**不许含糊**

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/SliceGapProbe.lean`；不改任何已存在文件
- 300–450 行；单独一次 commit
- 验证只跑 `~/.elan/bin/lake env lean PvsNP/SliceGapProbe.lean`
- 不许 `lake build` / 全库 / `gate.sh`；缺 olean 只准 `-o` 一次一行
- 单次 lean 超 3 分钟就拆小引理

## 4. 形状别信我（今天第 9 次）

我已连错八次。开工前 `/tmp` 用 `example` 试真假、试空前提、试是否只证到界。逐条回答。

## 5. 汇报格式

1. commit + 行数
2. `SliceGapFor codeOracle2` 的逐字定义（贴原文）
3. 拆出的子义务清单 + 每条的可推性判定
4. **循环判定**：等价 / 严格更强 / 严格更弱，一句话结论 + 机检定理名
5. lean 退出码 + 三条自检 + 卡点
