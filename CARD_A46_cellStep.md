# CARD A46 — 补上单步局部更新引理，打通逐格对齐

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/SavitchCellStep.lean`（唯一可写文件）

## 背景（A45 报出的唯一断点）
A45（`PvsNP/SavitchDag.lean`，commit `12d5cbc`，497 行）已做到：

- `savitchAsDag w`：`w` 层 × 212 门（= 2×106，进位块 + 位块），门表全复用 A40
- `dag_out_eq_bits` / `dag_val_eq`：逐门求值出 `k+1` 的位向量，解码 = `k+1`
- `lap_dag_correct`：机器跑 `lapCostW w k` 步后状态 127、块 `some (k+1)`，DAG 解码同样 `k+1`
- 对齐层：**位向量 + 块读数 + 状态码**；**逐格对齐断了**

**断点原文**：「机器步语义 → 3 输入局部规则」——机器线只有 `run` 的整体闭式，`δ` 是 18 状态表，**没有单步 tape 局部更新引理**；要接 `cellDag` 得先把这条抽出来。

## 要做（只做这一条缝）
1. `step_local`：无论带多长，`step c` 之后**除头位置外**，只有「头当前位置」这一格可能被改写；其余格逐格不变
   - 形状建议：`∀ i, i ≠ head c → (step c).tape.get? i = c.tape.get? i`
   - 若 `tape` 是 `List` 而非 `FinMap`，用 `get?` / 长度引理写；必要时先补「步不改带长」的 `step_length`
2. `step_head_write`：头位置那一格的新值由 `δ` 的状态 + 当前符号决定（写出显式函数 `writeSym c`）
3. `step_head_move`：头新位置 = `head c + dir`（写出显式 `moveHead c`）
4. `step_decompose`：把上面三条合成一条——`step c` 完全由 `(新状态, 新头位置, 头格新值)` 决定，别处不动
5. `cellDag_agrees`：用 1–4 证「DAG 里的一格门 = 机器跑一步后该格的读数」（只对**单步**，不要求整圈）
6. `#eval`：`w = 4`、`k = 5`，跑 1 步后逐格对照（打印改动格数与预期是否一致），要全 `true`；并报改动格数（正常应为 1，若为 2 要解释清楚为什么）

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/SavitchCellStep.lean`；不改 `SavitchDag` / `CapstoneW5` / 机器定义
- 不要 `ls` 仓库；只读卡片 + `SavitchDag.lean` / `CapstoneW5.lean` 的相关签名 + 机器 `step` 的定义
- 只 `git add PvsNP/SavitchCellStep.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.SavitchCellStep`
- 零 sorry / admit / 新 axiom
- 不许假设「带长不变」除非先证了
- 编译过立刻 commit，message：`A46 单步局部更新: step只改头格+cellDag单步对齐; 数字1≠0; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤9 行）
1..6 各成了没有｜单步实际改动几格｜`step_decompose` 是否真能做到「完全由三元组决定」｜如果没成：卡在哪一条（一句话）｜数字（带 ≠）｜commit｜行数｜EXIT｜公理表
