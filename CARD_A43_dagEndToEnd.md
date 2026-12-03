# CARD A43 — DAG 路线端到端：任意 f 的语义 → 多项式规模

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/DagEndToEnd.lean`（唯一可写文件）

## 背景
- A41（`PvsNP/SpaceTimeDagGen.lean`）：`fullDagGen f t` 每格 106 门，规模 `106·t·(2t+1)`，任意 `f,t` 良构
- A42（`PvsNP/SpaceTimeDagGenEval.lean`，commit `8fa0c26`）：任意 `f` 的三层语义——`gen_block_eval`、`gen_prefix_eval`、`gen_row_general`

**缺**：这两半还没接成一件事。现在能说「DAG 是良构的」「DAG 读对了」，但不能一句话说「**任意局部规则 f、任意 t，造出来的 DAG 既多项式规模、又逐格等于递归模型值**」。

## 要做
1. `dag_poly_size`：显式给出门数上界（`106·t·(2t+1)`）并证明它 ≤ 某个 `c·t²`（给出具体 `c`，例如从 `106·t·(2t+1) ≤ 106·t·3t` 得 `c = 318`，写清怎么算的）
2. `dag_eval_agrees`：任意 `f`、任意 `t`、任意格 `(ℓ,i)`，DAG 求值结果 = 递归模型 `cellValGen f t ℓ i`
3. `dag_end_to_end`：把 1、2 合成一条定理——`∀ f t, WellFormed (fullDagGen f t) ∧ size ≤ 318·t² ∧ ∀ 格, eval = 模型值`
4. `demo_not_general`：证 `fDemo` 只是特例（例如门表规模相同的另一条 `f` 也满足 1、2），防止有人以为只对一条规则成立
5. `#eval`：`t = 1, 2, 3` 三档，打印门数与 `318·t²` 的关键比值；并证一个具体不等（如 `318 ≠ 106`）

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/DagEndToEnd.lean`；不改 A41/A42 的文件
- 不要 `ls` 仓库；只读卡片 + 那两个文件的定理签名
- 只 `git add PvsNP/DagEndToEnd.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.DagEndToEnd`
- 零 sorry / admit / 新 axiom
- 不许把 `f` 固定成 demo（除了第 4 条的反面对照）
- 编译过立刻 commit，message：`A43 DAG端到端: 任意f多项式规模+语义对齐合并; 数字318≠106; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤9 行）
1..4 各成了没有｜c 是多少怎么算的｜任意 f 真成立没有｜数字（带 ≠）｜commit｜行数｜EXIT｜公理表
