# CARD A50 — `318t²` 的常数账（把 A43 的规模界拆到每一项都可核）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件：`PvsNP/DagCostLedger.lean`（**唯一可写文件**）

## 背景（硬事实）
- `dag_end_to_end`（A43，commit `24c5b03`）：任意局部规则 `f`、任意 `t`，造出的 DAG 门数 ≤ **`318 · t²`**，且逐格等于递归模型值。当时只报了 `318 ≠ 106`。
- 论文 §5 现在写的是 `318 t²` 这个裸数字。**审稿人一定会问 318 是怎么来的** —— 这张卡把 318 拆成可核的项。

## 要做
1. 去 `PvsNP/SpaceTimeDagGen.lean` / `PvsNP/DagEndToEnd.lean` 里把实际计数结构找出来（`grep -n "^def\|^theorem"` 找门数/层数/宽度的定义），**按真实结构拆**，不许凑数：
   - 每格一个门：`t` 个时间层 × 每层宽度 `W(t)` ⇒ 主项
   - 每门读常数个前驱：接线/常数门的附加项
   - 输出/入口的固定开销
2. 定义一张**常数表**（Lean 里的 `def` 或定理结论都行），形如 `C_main + C_wire + C_entry = 318`，并逐项用 `decide` / `norm_num` 证死。
3. **主定理**：`cost_decomposition : dagCost t ≤ (C_main + C_wire + C_entry) * t^2`，其中三个常数是你拆出来的真实值；必须证 `C_main + C_wire + C_entry = 318`（如果拆出来**不是** 318，就如实报「实际是 N，原界松了 `318 − N`」，这比凑数有价值）。
4. `#eval`：`t = 1, 2, 3, 4` 各打一次「实际门数 / 界值 / 差」，差必须单调且写进报告（带 ≠）。
5. **诚实边界**：如果某一部分的计数在原文件里根本没有显式常数（是 `Finset.card` 直接估出来的），就明确写「这一项没有可拆的常数，只能给界」，不许编。

## 硬规矩
- `export PATH="$HOME/.elan/bin:$PATH"`
- **只写 `PvsNP/DagCostLedger.lean`**；不改 `DagEndToEnd.lean` / `SpaceTimeDagGen.lean` / `SavitchDag.lean`
- 不要 `ls` 仓库；只读卡片 + 那两个文件的定理/定义签名
- 只 `git add PvsNP/DagCostLedger.lean`，严禁 `git add -A`
- 只跑本文件 `lake env lean` + `lake build PvsNP.DagCostLedger`
- 零 sorry / admit / 新 axiom（公理 ⊆ `[propext, Classical.choice, Quot.sound]`）
- 编译过立刻 commit，message：`A50 318t²常数账: 拆成 a+b+c=318 逐项decide + t=1..4实测门数; 数字<带≠>; 零sorry零axiom lake env lean+build EXIT=0`

## 报告（≤10 行）
三项各是多少（加起来 = 318 还是 N）｜哪一项没常数只能给界｜`t=1..4` 的实际门数与差值（带 ≠）｜`cost_decomposition` 成没成｜commit｜行数｜EXIT｜公理表
