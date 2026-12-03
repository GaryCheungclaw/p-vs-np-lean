# CARD L2 · 机器链收口：`InlineSimSpec` 实例本体

## 0. 交接卡

- 工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- HEAD：`e5f3549`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean PvsNP/<文件>.lean`
- 🔴 不许跑全库 `lake build`（抢锁）；🔴 不许通读仓库；只读点名文件
- 🔴 不改已存在文件；新文件用 `PvsNP/InlineSimInstance.lean`

## 1. 前情（已机检）

| 文件 | 内容 | 状态 |
|---|---|---|
| `PvsNP/CollapseCodeQuerySim.lean` | `InlineSimSpec` 的**定义**所在的组装面（读它的 §规格 部分） | 已证 `InlineSimSpec ⇒ CodeQuerySim` |
| `PvsNP/InlineCertCompiler.lean`（452 行） | 解码器函数级规格：`decodeQueryCert` ⟺ `codeQuery`、`certOf`/`toTM` 往返、`decodeCert` 九段一元 + `3km` 表项精确刻画 | 已证，端到端实例未交 |
| `PvsNP/FiniteDeckTM.lean`（577 行） | `deckTM : TM (Fin 11) (Fin 4)` 前九段一元铺带 + 精确步数 | 已证 |
| `PvsNP/TableDeckTM.lean`（818 行） | `tblTM`：机器 + 转移表 + walk3/6/7/11/12 + itemZ/itemGen/itemAny/item3 + `tblTM_support` | **缺 `tblTM_spec` 本体、tabOK 逐项界、仿真机、接线** |
| `PvsNP/UnaryArithTM.lean`（968 行） | `addTM_spec`、`leTM_accept/reject` 有主定理；`mulTM_spec` 未证 | — |

## 2. 任务（按顺序做，做完一段就提交）

### 2.1 先做 `tblTM_spec`（最硬）
把 §1 的 `tblTM` 行为规格写成定理：**输入 = deckTM 布局，输出接受 ⟺ 表长恰为 `3*k*m` 且逐项合法**。
先写清「接受态 ⟹ 表刚好 3km」和「表刚好 3km ⟹ 接受态」两个方向。
⚠️ 若发现某项界需要 `tabOK` 的前提，就把 `tabOK` 一起定义并证，别绕。

### 2.2 tabOK 逐项界
每一项 `1^n 0` 的 `n` 需要落在 `[0, m]` 之类，按 `InlineCertCompiler.WF` 里真正的约束写，不要自造。

### 2.3 仿真机 + 实例
按 `InlineSimSpec` 的真实字段（去 `CollapseCodeQuerySim.lean` 抄字段名），
把 「deckTM 铺带 → tblTM 消费 → 收尾相」串成一个 `TM`，给出步数上界（多项式，写清常数），
然后 `def inlineSimSpec_codeOracle2 : InlineSimSpec := …` 并证三条义务。

### 2.4 接线（最后）
只在**新文件**里 import 并暴露一条：
`theorem codeQuerySim_via_machine : CodeQuerySim := …`（如果组装面已有的定理名不同，以实际为准）。

## 3. 判据
- `lake env lean PvsNP/InlineSimInstance.lean` EXIT=0，零 error / 零 warning
- 零 `sorry`/`admit`/新 `axiom`/`native_decide`；`#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
- **每 12 分钟 commit**（子线 20–22 分钟会被截断）
- `git add` 只加自己新建的文件
- 允许「先交 2.1，2.2/2.3 下一段」；但 2.1 没成之前不许跳去写实例

## 5. 报告（≤ 25 行）
commit、行数、每条定理、EXIT、公理表、还差什么。
