# CARD A48 — 带长不是不变量：把逐格对齐降级成「相位对齐 + 带长单调界」

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/SavitchDagAlign.lean`（**唯一可写文件**）

## 背景（A46 报出的断点，直接接）
- A45（`PvsNP/SavitchDag.lean`，commit `12d5cbc`）：`savitchAsDag w` 单圈 DAG，`lap_dag_correct` 对到「状态码 127 + 块读数 `some (k+1)`」粒度。
- A46（`PvsNP/SavitchCellStep.lean`，commit `0afa5c6`）：`step_local` 证明了「一步 = 局部三输入规则」，`cellDag_agrees` 证明了**头不在那格**时 DAG 一格门 = 跑一步后该格读数。
  但 `step_cells_eq` 暴露了死点：**左端外延移动会让总格数 +1**，`tape_len_not_invariant : (3 : ℕ) ≠ 2`。
  ⇒ 逐格对齐在「带长会变」的世界里**不能全局成立**。

## 要做（正面处理，不许绕）
1. **降级对齐定义**：定义 `PhaseAligned w k N`（或你起的名字）——把带看作「长度 `N` 的窗口」，窗口内逐格对齐、窗口只允许**右端增长**。写清它比 A45 的粒度**强在哪、弱在哪**（一句话，不给模糊话）。
2. **带长单调界**（核心数字）：证「跑 `n` 步后总格数 ≤ 初始格数 + `n`」（每条左移最多加 1 格）。
   给出具体界：`cells_after_le : cells (run n c) ≤ cells c + n`。
3. **窗口够用**：对 `w = 4, k = 5` 与 `w = 5, k = 13`，用 `#eval` 打出「跑满一圈的步数 `lapCostW`、初始格数、最终格数、净增」，并证明净增 **严格小于** 步数（给出那个具体差数）。
4. **合成**：`lap_dag_correct_phase` —— 在 `PhaseAligned` 口径下，DAG 求值 = 机器跑一圈结果（窗口内逐格）。
5. 明确写一句：全局逐格对齐**在什么前提下**能恢复（例如「初始带两端各留 `lapCostW` 格空白时，窗口不增长 ⇒ 退化成 A45 的逐格」），能证就证，不能证就写清缺什么。

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- **只写 `PvsNP/SavitchDagAlign.lean`**；不改 `SavitchDag.lean` / `SavitchCellStep.lean` / `SavitchParamWidth.lean`
- 不要 `ls` 仓库；只读卡片 + `SavitchDag.lean` / `SavitchCellStep.lean` 的定理签名（`grep -n "^theorem"`）
- 只 `git add PvsNP/SavitchDagAlign.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.SavitchDagAlign`
- 零 sorry / admit / 新 axiom（公理 ⊆ `[propext, Classical.choice, Quot.sound]`）
- 编译过立刻 commit，message：`A48 逐格对齐降级: PhaseAligned + 带长 cells+n 界 + 净增<步数(具体差); 数字<带≠>; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤10 行）
`PhaseAligned` 强/弱各一句｜带长界的准确形式｜两个 `#eval` 的具体数字（净增、差数，带 ≠）｜`lap_dag_correct_phase` 成没成｜全局逐格能恢复的前提（证了/没证）｜commit｜行数｜EXIT｜公理表
