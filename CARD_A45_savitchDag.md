# CARD A45 — 给 Savitch 机器造时空图 DAG（路线 B）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/SavitchDag.lean`（唯一可写文件）

## 背景（为什么要这张卡）
现在是两条互不相干的线：
- **DAG 线**：`dag_end_to_end`（A43）——任意局部规则 `f`、任意 `t`，造出的 DAG ≤ `318t²` 门且逐格等于递归模型值
- **机器线**：`realTM18b` 跑圈（L15 系列）——块、相位、回扫、天花板都证死了

**缺**：没人把 Savitch 机器**变成一张 DAG**，再证这张 DAG 的求值等于机器真跑。这是论文最硬的一节（「时空图与机器双向对应」）。

## 要做（范围控制：先做**单圈**，t 参数化）
1. `savitchAsDag (w : ℕ) : Dag`：把一圈的时空图写成 DAG——每个「格」是一个门，`f` 取 Savitch 的局部规则（引用 A40 的 106 门通用构造，不许从零手搭门表）
2. `dag_size_bound`：门数 ≤ `C · w`（给出具体 C 并写清怎么算的）
3. `dag_eval_eq_machine`：**核心**——DAG 求值结果 = 机器跑一圈后的配置（逐格相等；若只能对到某个相位粒度，必须写清是哪个粒度，不许模糊）
4. `lap_dag_correct`：合成一条——`0 < w → k < 2^w → DAG 求值 = 机器单圈结果`
5. `#eval`：`w = 4, 5` 各跑一次，打印 DAG 求值 vs 机器真跑的逐格对照，要求全 `true`
6. 若单圈都接不上（DAG 的格模型与带语义对不齐，像 L15l 那种粒度问题），**必须报出「对齐到哪一层就断了」**，并给出可用的弱版（例如只对齐「状态码 + 块读数」，不对齐逐格）

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- 只写 `PvsNP/SavitchDag.lean`；不改 DAG 线（`DagEndToEnd` / `SpaceTimeDagGen`）和机器线（`CapstoneW5` / `SavitchK14`）
- 不要 `ls` 仓库；只读卡片 + `SpaceTimeDagGen.lean` / `DagEndToEnd.lean` / `CapstoneW5.lean` 的定理签名
- 只 `git add PvsNP/SavitchDag.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.SavitchDag`
- 零 sorry / admit / 新 axiom
- 编译过立刻 commit，message：`A45 机器变DAG: 单圈时空图+求值等于真跑+规模C·w; 数字<带≠>; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤10 行）
1..5 各成了没有｜对齐到哪一层（逐格 / 状态码+块 / 更粗）｜C 是多少怎么算的｜如果没接上：断在哪一层的一句话｜数字（带 ≠）｜commit｜行数｜EXIT｜公理表
